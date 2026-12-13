# make_controls.py: four CONTROLS from the segments of a finished run. Each control is a changed
# COPY of one segment that says something false about what joins the segments. holtrace-verify
# accepts each of them (it judges one segment by itself); the replay and the link check must
# refuse them.
#   python3 -I make_controls.py MANIFEST REPLAYLOG LINKS OUTDIR
# MANIFEST: the tracer's manifest; REPLAYLOG: the log of the good replay; LINKS: its file of
# links (lines "k j name": an axiom line of segment k was answered by the theorem name of
# segment j). In OUTDIR:
#   a.50   an AXIOM: a segment with one more axiom line at its end; its statement is S = htc_v,
#          where S is the statement of an axiom line that the replay answered by a theorem of an
#          earlier segment, and htc_v is a variable of type bool;
#   b.50   a MISSING NAME: a segment without one of its name lines HTL_n that a later segment
#          uses;
#   c.50   ANOTHER DEFINITION: a segment with one more definition at its end: a constant that
#          segment 1 defines and this segment does not, defined as (\p:bool. p) = (\p:bool. p);
#   c2.50  ANOTHER DEFINITION OF THE SAME TYPE: a segment in which the constant F is defined as
#          T (two term lines changed in place: the definition and its theorem);
#   controls.txt   a line per control: its name, the segment that it replaces, the last segment
#          of the list that shows the refusal, the file, and what was changed.
import re, sys

manifest, replaylog, links, outdir = sys.argv[1:5]
segs = [l.split()[2] for l in open(manifest) if l.startswith('SEG ')]
if len(segs) < 3:
    sys.exit('the controls need a run of three segments or more')
B32 = '0123456789ABCDEFGHIJKLMNOPQRSTUV'
SPECIAL = '!@#$%^&*()'

def b32(n):
    s = ''
    while n > 0:
        s = B32[n % 32] + s
        n //= 32
    return s or '0'

def subid(s, pos, cur):
    """one encoded number at s[pos:], relative to the counter cur: (value, next position)"""
    c = s[pos]
    if c in SPECIAL:
        return cur - 1 - SPECIAL.index(c), pos + 1
    neg = (c == '-')
    if neg:
        pos += 1
    v = 0
    while pos < len(s) and s[pos] in B32:
        v = 32 * v + B32.index(s[pos]); pos += 1
    if pos < len(s) and s[pos] == ' ':
        pos += 1
    return (cur - v if neg else v), pos

def scan(path):
    """the lines of a segment; the number of its terms; its axiom lines (line index, term of
       the statement); the constants that it defines; its name lines"""
    lines = open(path).read().split('\n')
    assert lines[0] == 'HOLTrace 1' and lines[-1] == ''
    lines = lines[:-1]
    ntm = 0
    xs, cnames, names = [], set(), {}
    for i, l in enumerate(lines[1:], 1):
        t = l[0]
        if t in 'cdef':
            ntm += 1
        elif t == 'X':
            xs.append((i, subid(l, 1, ntm)[0]))
        elif t == 'C':
            cnames.add(l[subid(l, 1, ntm)[1]:])
        elif t == '/':
            names[l[subid(l, 1, 1 << 60)[1]:]] = i
    return lines, ntm, xs, cnames, names

def write(name, lines):
    open(outdir + '/' + name, 'w').write('\n'.join(lines) + '\n')

# the events of the good replay, by segment: M = an axiom of the session, L = answered by a link
events, cur = {}, 1
for l in open(replaylog, errors='replace'):
    if l.startswith('matching axiom'):
        events.setdefault(cur, []).append('M')
    elif l.startswith('axiom link including types'):
        events.setdefault(cur, []).append('L')
    elif '@@RESTORED seg=' in l:
        cur = int(re.search(r'@@RESTORED seg=(\d+)', l).group(1)) + 1
linklines = [l.split() for l in open(links)]
out = open(outdir + '/controls.txt', 'w')

# ---- a: a linked axiom line with a changed statement, at the end of segment K
K = max(2, len(segs) // 2)
lines, ntm, xs, cnames, names = scan(segs[K - 1])
ev = events.get(K, [])
assert len(ev) == len(xs), (len(ev), len(xs))
idx = max(i for i in range(len(xs)) if ev[i] == 'L')
S = xs[idx][1]
write('a.50', lines + ['b0bool', 'b2!!fun', 'b2@!fun', 'c!=', 'e@!' + b32(S), 'd#htc_v',
                       'e#@!', 'X!', 't!'])
out.write('a %d %d a.50 : segment %d with 9 lines more: the axiom line (S = htc_v), where S is '
          'the statement of its axiom line no. %d (file line %d), which the replay answered by '
          'a theorem of an earlier segment\n' % (K, K, K, idx + 1, xs[idx][0] + 1))

# ---- c: a constant of segment 1 defined otherwise at the end of segment K
cnames1 = scan(segs[0])[3]
cname = sorted(c for c in cnames1 - cnames if c != 'T' and re.fullmatch(r'[A-Za-z_]+', c))[0]
write('c.50', lines + ['b0bool', 'b2!!fun', 'b2@!fun', 'c!=', 'd#' + cname, 'e@@!', 'b2@#fun',
                       'b2#!fun', 'c!=', 'd%p', 'f$!!', 'e@#!', 'e%!@', 'e%^!', 'C!' + cname,
                       'c%' + cname, 'e$)!', 'e%!$', 't!'])
out.write('c %d %d c.50 : segment %d with 19 lines more: the constant %s (defined in segment '
          '1, not defined in segment %d) defined as (\\p:bool. p) = (\\p:bool. p)\n'
          % (K, K, K, cname, K))
del lines

# ---- b: a name line taken out of segment j0, used by the first segment k0 that links to it
k0 = min(int(l[0]) for l in linklines)
j0 = min(int(l[1]) for l in linklines if int(l[0]) == k0)
n0 = max(int(l[2][4:]) for l in linklines if int(l[0]) == k0 and int(l[1]) == j0)
linesj, _, _, _, namesj = scan(segs[j0 - 1])
i0 = namesj['HTL_%d' % n0]
write('b.50', linesj[:i0] + linesj[i0 + 1:])
out.write('b %d %d b.50 : segment %d without its line %d (%s): the name HTL_%d, which segment '
          '%d uses\n' % (j0, k0, j0, i0 + 1, linesj[i0], n0, k0))
del linesj

# ---- c2: in a copy of a later segment the constant F is defined as T (its type stays bool):
# the right side of the definition term of the line "C..F" and of the statement of the theorem
# line behind it now is the constant T
def c2(k):
    lines = open(segs[k - 1]).read().split('\n')[:-1]
    ntm, termline, tconst, cline, D, E = 0, [], None, None, None, None
    for i, l in enumerate(lines[1:], 1):
        t = l[0]
        if t in 'cdef':
            if t == 'c' and tconst is None and l[subid(l, 1, 1 << 60)[1]:] == 'T':
                tconst = ntm
            termline.append(i); ntm += 1
        elif t == 'C' and cline is None and l[subid(l, 1, ntm)[1]:] == 'F':
            cline, D = i, subid(l, 1, ntm)[0]
        elif t == 't' and cline is not None and i > cline:
            E = subid(l, 1, ntm)[0]
            break
    if tconst is None or E is None or not tconst < D:
        return False
    for tid in (D, E):
        l = lines[termline[tid]]
        if l[0] != 'e':
            return False
        p1 = subid(l, 1, 1 << 60)[1]          # behind the type
        p2 = subid(l, p1, tid)[1]             # behind the function term
        lines[termline[tid]] = l[:p2].rstrip(' ') + '-' + b32(tid - tconst)
    write('c2.50', lines)
    out.write('c2 %d %d c2.50 : segment %d with two term lines changed: its definition of the '
              'constant F (line %d) and the theorem line behind it now say F = T\n'
              % (k, k, k, cline + 1))
    return True

if not any(c2(k) for k in [K] + [k for k in range(2, len(segs) + 1) if k != K]):
    sys.exit('no segment behind the first defines F after it has used T')
out.close()
print(open(outdir + '/controls.txt').read(), end='')
