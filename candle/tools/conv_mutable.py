#!/usr/bin/env python3
"""conv_mutable.py FILE... : rewrite OCaml record types of FILEs into Candle's datatype records.

Candle has records only as constructor arguments (type t = C of {f : ty}), with projection
x.C.f, construction C {f = e} and update C {x with f = e}, and no mutable fields. For every
`type t = {...}` in the FILEs (converted together, as one file may use another's fields):
  type t = {f : ty; mutable g : ty'}  ->  type t = T_t of {f : ty; g : (ty') ref}
  x.f                                 ->  (x.T_t.f)
  x.g (mutable)                       ->  (!(x.T_t.g))
  x.g <- e (mutable)                  ->  x.T_t.g := e
  {f = a; g = b}                      ->  T_t {f = a; g = ref (b)}
  {x with f = a}                      ->  T_t {x with f = a}
Chains x.f.g work from the left. Field names must be distinct across the types; accesses must
start at an identifier (checked: anything else is reported). Comments, strings and quotations
are left alone (codescan.blank). The constructor is CONSTR from --con TYPE=CONSTR, else the type
name capitalized."""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from codescan import blank

def match_close(b, i, o="{", c="}"):
    d = 0
    for j in range(i, len(b)):
        if b[j] == o: d += 1
        elif b[j] == c:
            d -= 1
            if d == 0: return j
    raise ValueError("unbalanced at %d" % i)

def split_top(b, a, z, sep=";"):
    """split b[a:z] at depth-0 separators; return list of (start, end) spans"""
    out, d, st = [], 0, a
    for j in range(a, z):
        ch = b[j]
        if ch in "([{": d += 1
        elif ch in ")]}": d -= 1
        elif ch == sep and d == 0:
            out.append((st, j)); st = j + 1
    out.append((st, z))
    return out

TYPE_RE = re.compile(r"\btype\s+([a-z_][A-Za-z0-9_']*)\s*=\s*\{")

def main():
    args = sys.argv[1:]; cons = {}
    while args and args[0] == "--con":
        t, c = args[1].split("="); cons[t] = c; args = args[2:]
    files = args
    srcs = {f: open(f).read() for f in files}
    blks = {f: blank(srcs[f]) for f in files}
    fields = {}      # field -> (constr, mutable)
    decls = {f: [] for f in files}
    for f in files:
        b = blks[f]
        for m in TYPE_RE.finditer(b):
            t = m.group(1); con = cons.get(t, t[0].upper() + t[1:])
            lb = m.end() - 1; rb = match_close(b, lb)
            fl = []
            for a, z in split_top(b, lb + 1, rb):
                fm = re.match(r"\s*(mutable\s+)?([a-z_][A-Za-z0-9_']*)\s*:", b[a:z])
                if not fm:
                    assert not b[a:z].strip(), (f, b[a:z]); continue
                name = fm.group(2); mut = bool(fm.group(1))
                assert name not in fields, ("field name used twice", name)
                fields[name] = (con, mut)
                ty_a = a + fm.end(); ty_z = z
                while b[ty_a].isspace(): ty_a += 1
                while b[ty_z - 1].isspace(): ty_z -= 1
                fl.append((a + (fm.start(1) if mut else 0), a + (fm.end(1) if mut else 0), ty_a, ty_z, mut))
            decls[f].append((m.start(), lb, rb, con, fl))
    fre = "|".join(sorted(fields, key=len, reverse=True))
    chain_re = re.compile(r"(?<![\w'.])([a-z_][A-Za-z0-9_']*)((?:\.(?:%s)(?![\w']))+)" % fre)
    lone_re = re.compile(r"\.(%s)(?![\w'])" % fre)
    for f in files:
        s, b = srcs[f], blks[f]
        edits = []   # (start, end, text), non-overlapping
        # type declarations
        for (ts, lb, rb, con, fl) in decls[f]:
            edits.append((lb, lb, con + " of\n "))
            for (ma, mz, ta, tz, mut) in fl:
                if mut:
                    # drop "mutable " (and the space after it), wrap the type
                    edits.append((ma, mz, ""))
                    edits.append((ta, ta, "("))
                    edits.append((tz, tz, ") ref"))
        in_decl = [(lb, rb) for (_, lb, rb, _, _) in decls[f]]
        def inside_decl(p): return any(a <= p <= z for a, z in in_decl)
        # record literals
        lit_spans = []
        for i, ch in enumerate(b):
            if ch != "{" or inside_decl(i): continue
            rb = match_close(b, i)
            items = split_top(b, i + 1, rb)
            first = b[items[0][0]:items[0][1]]
            wm = re.match(r"\s*(.*?)\s+with\s", first, re.S)
            con = None; parts = []
            for k, (a, z) in enumerate(items):
                seg = b[a:z]
                if k == 0 and wm:
                    a = a + wm.end(); seg = b[a:z]
                im = re.match(r"\s*([a-z_][A-Za-z0-9_']*)\s*=", seg)
                if not im:
                    assert not seg.strip(), (f, "record item", seg); continue
                fn = im.group(1)
                assert fn in fields, (f, "unknown field", fn)
                c, mut = fields[fn]
                assert con in (None, c); con = c
                if mut: parts.append((a + im.end(), z))
            edits.append((i, i, con + " "))
            for (va, vz) in parts:
                while b[va].isspace(): va += 1
                while b[vz - 1].isspace(): vz -= 1
                edits.append((va, va, "ref ("))
                edits.append((vz, vz, ")"))
            lit_spans.append((i, rb))
        # accesses
        for m in chain_re.finditer(b):
            if inside_decl(m.start()): continue
            base = m.group(1); names = m.group(2).split(".")[1:]
            after = b[m.end():]
            write = re.match(r"\s*<-", after)
            e = base
            for k, fn in enumerate(names):
                con, mut = fields[fn]
                last = k == len(names) - 1
                if last and write:
                    assert mut, (f, "write to immutable", fn)
                    e = "%s.%s.%s :=" % (e, con, fn)
                elif mut:
                    e = "(!(%s.%s.%s))" % (e, con, fn)
                else:
                    e = "(%s.%s.%s)" % (e, con, fn)
            if write:
                edits.append((m.start(), m.end() + write.end(), e))
            else:
                edits.append((m.start(), m.end(), e))
        # anything left: a field after something other than an identifier
        covered = [(a, z) for (a, z, _) in edits if z > a]
        for m in lone_re.finditer(b):
            if inside_decl(m.start()): continue
            if not any(a <= m.start() < z for a, z in covered):
                ln = b.count("\n", 0, m.start()) + 1
                print("%s:%d: unconverted access .%s: %s" % (f, ln, m.group(1), s.splitlines()[ln - 1].strip()), file=sys.stderr)
        # apply (insertions at the same point keep their order of creation)
        order = sorted(range(len(edits)), key=lambda k: (edits[k][0], edits[k][1], k))
        out, pos = [], 0
        for k in order:
            a, z, t = edits[k]
            assert a >= pos, (f, "overlapping edits", a, pos, t)
            out.append(s[pos:a]); out.append(t); pos = z
        out.append(s[pos:])
        open(f, "w").write("".join(out))
        print("%s: %d types, %d edits" % (f, len(decls[f]), len(edits)))

if __name__ == "__main__":
    main()
