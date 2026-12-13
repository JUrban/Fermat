# seglink.py: THE LINK CHECK of the segments of one traced session, beside HOLTrace's C checker
# holtrace-verify. It does not use HOL Light. holtrace-verify judges each segment alone: it
# takes every axiom line (X) as given and knows only the definitions of that file. This tool
# reads all segments IN ORDER and checks what joins them:
#  (1) every axiom line of a segment states one of the three axioms of HOL Light (built in
#      below), or the statement of a theorem WITHOUT HYPOTHESES that an EARLIER segment names
#      (a line "/"); statements are compared for EQUALITY (same names of bound variables: the
#      tracer writes the statement of the same object; the replay judges the same way);
#  (2) a constant has ONE definition over all segments (the term of its line C is the same in
#      every segment that defines it), and so has a type (line A: the same names of the type,
#      of abs and rep and of the type variables, the same representing type and predicate, the
#      same statement of the inhabitation theorem); a name is not a constant here and the abs
#      or rep of a type there;
#  (3) with --top NAME: the LAST segment names a theorem NAME, without hypotheses; its
#      statement is printed (with --top-file F: also written to F) for the comparison with the
#      expected statement.
# With holtrace-verify accepting every segment, (1) and (2) make the segments one proof from
# the three axioms: an axiom line is then a theorem proved earlier about the same constants.
# Terms are compared by SHA-256 of their structure (names and types at the leaves; the type
# that a line e or f carries is not part of it: holtrace-verify checks that type).
#
#   python3 -I seglink.py [--top NAME] [--top-file F] [--jobs N] [--sum DIR] SEGMENT ..
# (segments in order; or --manifest M: the tracer's manifest). Pass 1 reads each segment by
# itself (N at a time) and keeps its axiom lines, names and definitions (with --sum DIR as a
# file DIR/k.sum, reused if newer than the segment); pass 2 joins them in order.
# Output: one line "SEG k .." per segment, then "LINK-OK .." (exit 0) or "LINK-REFUSED .."
# (exit 1) with the segment, the line and the statement.
import sys, os, re, hashlib, pickle
from array import array

H = lambda b: hashlib.sha256(b).digest()
TOK = re.compile(rb'[!@#$%^&*()]|-?[0-9A-V]+')
SPECIAL = b'!@#$%^&*()'

def val(tok, cur):
    """the number that an encoded argument means, relative to the counter cur"""
    c = tok[0]
    if c == 45:                       # '-'
        return cur - int(tok[1:], 32)
    i = SPECIAL.find(c)
    if i >= 0:
        return cur - 1 - i
    return int(tok, 32)

# ---- digests of types and terms (the same function for the built-in axioms and the lines)
def d_tyvar(name): return H(b'a' + name)
def d_tyapp(name, args): return H(b'b' + name + b'\0' + b''.join(args))
def d_const(name, ty): return H(b'c' + name + b'\0' + ty)
def d_var(name, ty): return H(b'd' + name + b'\0' + ty)
def d_comb(f, x): return H(b'e' + f + x)
def d_abs(v, t): return H(b'f' + v + t)

# ---- the three axioms of HOL Light (class.ml: ETA_AX, SELECT_AX; nums.ml: INFINITY_AX)
def hol_axioms():
    bool_ = d_tyapp(b'bool', [])
    ind = d_tyapp(b'ind', [])
    fn = lambda a, b: d_tyapp(b'fun', [a, b])
    A, Bv = d_tyvar(b'A'), d_tyvar(b'B')
    eq = lambda ty: d_const(b'=', fn(ty, fn(ty, bool_)))
    forall = lambda ty: d_const(b'!', fn(fn(ty, bool_), bool_))
    binop = lambda c, l, r: d_comb(d_comb(c, l), r)
    # ETA_AX: !t:A->B. (\x. t x) = t
    t, x = d_var(b't', fn(A, Bv)), d_var(b'x', A)
    eta = d_comb(forall(fn(A, Bv)),
                 d_abs(t, binop(eq(fn(A, Bv)), d_abs(x, d_comb(t, x)), t)))
    # SELECT_AX: !P (x:A). P x ==> P((@) P)
    P = d_var(b'P', fn(A, bool_))
    imp = d_const(b'==>', fn(bool_, fn(bool_, bool_)))
    sel = d_const(b'@', fn(fn(A, bool_), A))
    select = d_comb(forall(fn(A, bool_)), d_abs(P, d_comb(forall(A),
                 d_abs(x, binop(imp, d_comb(P, x), d_comb(P, d_comb(sel, P)))))))
    # INFINITY_AX: ?f:ind->ind. ONE_ONE f /\ ~(ONTO f)
    ii = fn(ind, ind)
    f = d_var(b'f', ii)
    ex = d_const(b'?', fn(fn(ii, bool_), bool_))
    conj = d_const(b'/\\', fn(bool_, fn(bool_, bool_)))
    neg = d_const(b'~', fn(bool_, bool_))
    one_one, onto = d_const(b'ONE_ONE', fn(ii, bool_)), d_const(b'ONTO', fn(ii, bool_))
    infinity = d_comb(ex, d_abs(f, binop(conj, d_comb(one_one, f),
                                         d_comb(neg, d_comb(onto, f)))))
    return {eta: 'ETA_AX', select: 'SELECT_AX', infinity: 'INFINITY_AX'}

class Refused(Exception):
    pass

def scan(path):
    """pass 1: the axiom lines, names and definitions of one segment (digests of the terms)"""
    tyd, tmd = bytearray(), bytearray()        # 32 bytes a type, a term
    concl, nhyp = array('q'), array('H')       # of each theorem line
    nty = ntm = nth = 0
    xs, names, consts, tydefs = [], [], [], []
    ln = 1
    def rng(i, n):
        if not 0 <= i < n:
            raise Refused('%s line %d: a number out of range' % (path, ln))
        return i
    with open(path, 'rb') as f:
        if f.readline() != b'HOLTrace 1\n':
            raise Refused('%s: not a HOLTrace file' % path)
        for line in f:
            ln += 1
            t = line[0]
            if t == 101 or t == 102:                          # e, f
                toks = TOK.findall(line, 1)
                a, b = rng(val(toks[1], ntm), ntm), rng(val(toks[2], ntm), ntm)
                tmd += H((b'e' if t == 101 else b'f') + tmd[32*a:32*a+32] + tmd[32*b:32*b+32])
                ntm += 1
            elif t == 116:                                    # t
                toks = TOK.findall(line, 1)
                concl.append(rng(val(toks[-1], ntm), ntm))
                nhyp.append(min(len(toks) - 1, 65535))
                nth += 1
            elif t == 99 or t == 100:                         # c, d
                m = TOK.match(line, 1)
                ty = rng(val(m.group(), nty), nty)
                p = m.end() + (line[m.end()] == 32)
                tmd += H((b'c' if t == 99 else b'd') + line[p:-1] + b'\0' + tyd[32*ty:32*ty+32])
                ntm += 1
            elif t == 97:                                     # a
                tyd += H(b'a' + line[1:-1])
                nty += 1
            elif t == 98:                                     # b
                m = TOK.match(line, 1)
                n, p, args = int(m.group(), 32), m.end(), []
                for _ in range(n):
                    m = TOK.match(line, p + (line[p] == 32))
                    a = rng(val(m.group(), nty), nty)
                    args.append(bytes(tyd[32*a:32*a+32]))
                    p = m.end()
                p += (line[p] == 32)
                tyd += H(b'b' + line[p:-1] + b'\0' + b''.join(args))
                nty += 1
            elif t == 88:                                     # X
                i = rng(val(TOK.match(line, 1).group(), ntm), ntm)
                xs.append((ln, i, bytes(tmd[32*i:32*i+32])))
            elif t == 67 or t == 47:                          # C, /
                m = TOK.match(line, 1)
                p = m.end() + (line[m.end()] == 32)
                if t == 67:
                    i = rng(val(m.group(), ntm), ntm)
                    consts.append((ln, line[p:-1], i, bytes(tmd[32*i:32*i+32])))
                else:
                    i = rng(val(m.group(), nth), nth)
                    c = concl[i]
                    names.append((ln, line[p:-1], i, nhyp[i], c, bytes(tmd[32*c:32*c+32])))
            elif t == 65:                                     # A
                m = TOK.match(line, 1)
                ty = rng(val(m.group(), nty), nty)
                m = TOK.match(line, m.end() + (line[m.end()] == 32))
                tm = rng(val(m.group(), ntm), ntm)
                m = TOK.match(line, m.end() + (line[m.end()] == 32))
                th = rng(val(m.group(), nth), nth)
                w = line[m.end() + (line[m.end()] == 32):-1].split(b']')
                if len(w) < 5 or w[0] != b'' or w[-1] != b'':
                    raise Refused('%s line %d: a misformatted line A' % (path, ln))
                c = concl[th]
                tydefs.append((ln, w[1], w[2], w[3], tuple(w[4:-1]), bytes(tyd[32*ty:32*ty+32]),
                               bytes(tmd[32*tm:32*tm+32]), bytes(tmd[32*c:32*c+32]), nhyp[th], tm))
    return dict(path=path, lines=ln, types=nty, terms=ntm, thms=nth, x=xs, names=names,
                consts=consts, tydefs=tydefs)

def structure(path):
    """the types and terms of a segment as trees (for printing a statement)"""
    types, tag, ta, tb, nm = [], bytearray(), array('q'), array('q'), {}
    with open(path, 'rb') as f:
        f.readline()
        for line in f:
            t = line[0]
            if t == 101 or t == 102:
                toks = TOK.findall(line, 1)
                n = len(tag)
                tag.append(t); ta.append(val(toks[1], n)); tb.append(val(toks[2], n))
            elif t == 99 or t == 100:
                m = TOK.match(line, 1)
                p = m.end() + (line[m.end()] == 32)
                nm[len(tag)] = line[p:-1].decode()
                tag.append(t); ta.append(val(m.group(), len(types))); tb.append(-1)
            elif t == 97:
                types.append((line[1:-1].decode(), None))
            elif t == 98:
                m = TOK.match(line, 1)
                n, p, args = int(m.group(), 32), m.end(), []
                for _ in range(n):
                    m = TOK.match(line, p + (line[p] == 32))
                    args.append(val(m.group(), len(types))); p = m.end()
                p += (line[p] == 32)
                types.append((line[p:-1].decode(), args))
    def ty(i):
        name, args = types[i]
        if args is None: return name
        if name == 'fun': return '(%s->%s)' % (ty(args[0]), ty(args[1]))
        return name if not args else '(%s)%s' % (','.join(ty(a) for a in args), name)
    def show(i, typed, budget=[2000]):
        budget[0] -= 1
        if budget[0] < 0: return '..'
        t = tag[i]
        if t == 99 or t == 100:
            return nm[i] + (':' + ty(ta[i]) if typed else '')
        if t == 101: return '(%s %s)' % (show(ta[i], typed, budget), show(tb[i], typed, budget))
        return '(\\%s. %s)' % (show(ta[i], typed, budget), show(tb[i], typed, budget))
    def names(i):
        """the constants and the type constructors that the term i uses"""
        cs, ts, seen, tseen, todo = set(), set(), set(), set(), [i]
        def tynames(j):
            stack = [j]
            while stack:
                j = stack.pop()
                if j in tseen: continue
                tseen.add(j)
                name, args = types[j]
                if args is not None:
                    ts.add(name); stack.extend(args)
        while todo:
            i = todo.pop()
            if i in seen: continue
            seen.add(i)
            t = tag[i]
            if t == 99 or t == 100:
                if t == 99: cs.add(nm[i])
                tynames(ta[i])
            else:
                todo.append(ta[i]); todo.append(tb[i])
        return cs, ts
    return (lambda i, typed=False: show(i, typed, [2000])), names

def join(sums, top, topfile):
    """pass 2: the segments in order"""
    axioms, seen_axioms = hol_axioms(), set()
    named = {}       # statement without hypotheses -> (segment, name) of its first name
    consts = {}      # constant -> (digest of its definition term, segment, line)
    types = {}       # type -> (its line A, segment, line)
    kind = {}        # constant -> 'C' or the type it is abs or rep of
    def refuse(k, ln, what, tid=None):
        s = ''
        if tid is not None:
            s = ': ' + structure(sums[k - 1]['path'])[0](tid)[:600]
        raise Refused('segment %d (%s) line %d: %s%s' % (k, sums[k - 1]['path'], ln, what, s))
    for k, s in enumerate(sums, 1):
        nax = nlink = 0
        for (ln, tid, d) in s['x']:
            if d in axioms:
                nax += 1; seen_axioms.add(axioms[d])
            elif d in named:
                nlink += 1
            else:
                refuse(k, ln, 'this axiom line states neither an axiom of HOL Light nor a theorem '
                       'without hypotheses that an earlier segment names', tid)
        for (ln, name, tid, d) in s['consts']:
            n = name.decode()
            if kind.get(name, 'C') != 'C':
                refuse(k, ln, 'the constant %s is abs or rep of the type %s in an earlier segment'
                       % (n, kind[name].decode()))
            if name in consts and consts[name][0] != d:
                refuse(k, ln, 'the constant %s is defined otherwise than in segment %d (line %d)'
                       % (n, consts[name][1], consts[name][2]), tid)
            consts.setdefault(name, (d, k, ln)); kind[name] = 'C'
        for (ln, tyname, absname, repname, tyvars, dty, dtm, dth, nh, _) in s['tydefs']:
            sig = (tyname, absname, repname, tyvars, dty, dtm, dth)
            n = tyname.decode()
            if nh != 0:
                refuse(k, ln, 'the inhabitation theorem of the type %s has hypotheses' % n)
            if tyname in types and types[tyname][0] != sig:
                refuse(k, ln, 'the type %s is defined otherwise than in segment %d (line %d)'
                       % (n, types[tyname][1], types[tyname][2]))
            for c in (absname, repname):
                if kind.get(c, tyname) != tyname:
                    refuse(k, ln, 'the constant %s (abs or rep of the type %s) is defined '
                           'otherwise in an earlier segment' % (c.decode(), n))
                kind[c] = tyname
            types.setdefault(tyname, (sig, k, ln))
        # the names of this segment count for LATER segments only
        nnamed = 0
        for (ln, name, thid, nh, ctid, d) in s['names']:
            if nh == 0:
                nnamed += 1
                named.setdefault(d, (k, name))
        print('SEG %d %s lines=%d thms=%d axiom_lines=%d (HOL Light axioms %d, linked %d) '
              'names=%d (without hypotheses %d) constants=%d types=%d'
              % (k, s['path'], s['lines'], s['thms'], len(s['x']), nax, nlink,
                 len(s['names']), nnamed, len(s['consts']), len(s['tydefs'])), flush=True)
    if top is not None:
        k, s = len(sums), sums[-1]
        hit = [x for x in s['names'] if x[1] == top.encode()]
        if not hit:
            raise Refused('the last segment (%s) names no theorem %s' % (s['path'], top))
        (ln, name, thid, nh, ctid, d) = hit[0]
        if nh != 0:
            refuse(k, ln, 'the top theorem %s has %d hypotheses' % (top, nh))
        show, names = structure(s['path'])
        text = 'TOP %s hypotheses=0 sha256=%s\n|- %s\nwith types:\n|- %s\n' % (
            top, d.hex(), show(ctid), show(ctid, True))
        # the definitions that the statement rests on, as the last segment gives them (every
        # constant and type that a segment uses is defined in it; (2) makes them the same in
        # all segments)
        cdef = {n.decode(): tid for (_, n, tid, _) in s['consts']}
        tdef = {t[1].decode(): t for t in s['tydefs']}
        absrep = {}
        for t in s['tydefs']:
            absrep[t[2].decode()] = absrep[t[3].decode()] = t[1].decode()
        seen_c, seen_t, out, todo = set(), set(), [], [('term', ctid)]
        while todo:
            what, x = todo.pop()
            if what == 'term':
                cs, ts = names(x)
                todo += [('c', c) for c in cs] + [('t', t) for t in ts]
            elif what == 'c' and x not in seen_c:
                seen_c.add(x)
                if x in cdef:
                    out.append('DEFINITION %s: %s' % (x, show(cdef[x])))
                    todo.append(('term', cdef[x]))
                elif x in absrep:
                    todo.append(('t', absrep[x]))
                elif x not in ('=', '@'):
                    out.append('UNDEFINED constant %s' % x)
            elif what == 't' and x not in seen_t:
                seen_t.add(x)
                if x in tdef:
                    t = tdef[x]
                    out.append('TYPE %s (abs %s, rep %s, type variables %s): the terms that '
                               'satisfy %s' % (x, t[2].decode(), t[3].decode(),
                               ','.join(v.decode() for v in t[4]) or 'none', show(t[9])))
                    todo.append(('term', t[9]))
                elif x not in ('bool', 'fun', 'ind'):
                    out.append('UNDEFINED type %s' % x)
        text += ('the %d definitions under the statement, as the last segment gives them:\n%s\n'
                 % (len(out), '\n'.join(sorted(out))))
        if topfile:
            open(topfile, 'w').write(text)
            print(text[:text.index('the %d definitions' % len(out))] +
                  '(%d definitions under the statement: see %s)' % (len(out), topfile))
        else:
            print(text, end='')
    print('LINK-OK segments=%d constants=%d types=%d statements_named=%d axioms_of_HOL_Light_met=%s'
          % (len(sums), len(consts), len(types), len(named), ','.join(sorted(seen_axioms))))

def scan_cached(arg):
    path, sumfile = arg
    try:
        if sumfile and os.path.exists(sumfile) and \
           os.path.getmtime(sumfile) >= os.path.getmtime(path):
            s = pickle.load(open(sumfile, 'rb'))
            if s.get('path') == path and s.get('size') == os.path.getsize(path):
                return s
        s = scan(path)
        s['size'] = os.path.getsize(path)
        if sumfile:
            pickle.dump(s, open(sumfile + '.tmp', 'wb'))
            os.replace(sumfile + '.tmp', sumfile)
        return s
    except Refused as e:
        return str(e)

def main(argv):
    sys.setrecursionlimit(20000)
    top = topfile = sumdir = manifest = None
    jobs, segs, i = 1, [], 0
    while i < len(argv):
        a = argv[i]
        if a in ('--top', '--top-file', '--jobs', '--sum', '--manifest'):
            v = argv[i + 1]; i += 2
            if a == '--top': top = v
            elif a == '--top-file': topfile = v
            elif a == '--jobs': jobs = int(v)
            elif a == '--sum': sumdir = v
            else: manifest = v
        else:
            segs.append(a); i += 1
    if manifest:
        segs += [l.split()[2] for l in open(manifest) if l.startswith('SEG ')]
    if not segs:
        print(__doc__ or 'usage: seglink.py [--top NAME] [--top-file F] [--jobs N] [--sum DIR] '
              '[--manifest M] SEGMENT ..'); return 2
    args = [(p, os.path.join(sumdir, '%04d.sum' % k) if sumdir else None)
            for k, p in enumerate(segs, 1)]
    if jobs > 1:
        import multiprocessing
        multiprocessing.set_start_method('fork')
        with multiprocessing.Pool(jobs) as pool:
            sums = pool.map(scan_cached, args, 1)
    else:
        sums = [scan_cached(a) for a in args]
    try:
        for s in sums:
            if isinstance(s, str):
                raise Refused(s)
        join(sums, top, topfile)
    except Refused as e:
        print('LINK-REFUSED %s' % e)
        return 1
    return 0

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
