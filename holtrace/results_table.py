# results_table.py: the tables of a run of run_holtrace.sh, as README.md shows them for our run.
#   python3 -I results_table.py RUN_DIR
# RUN_DIR holds seg.manifest (the tracer's line per closed segment), ccheck.txt (the C checker's
# line per segment) and replay.log (the log of the replay). Output, in Markdown: a table of the
# segments with the numbers of the C checker's lines; a table of the links between them (alive:
# theorems alive at the cut; named: those that got a name HTL_n; linked: axiom lines answered by
# a theorem of an earlier segment; axioms: axiom lines matched with an axiom of the session;
# constants and types matched with the session's or new in it; cpu time of the restore); and
# the last lines of the replay.
import os, re, sys

def num(n):
    return '{:,}'.format(n)

def fields(s):
    """the fields name=value of a log line"""
    return dict(x.split('=', 1) for x in s.split() if '=' in x)

MANIFEST = ('bytes', 'types', 'terms', 'thms', 'infs', 'alive', 'named', 'hyp', 'imports',
            'hypimports', 'redecl')

def read_manifest(path):
    """one entry per closed segment, from the tracer's lines SEG k file name=value .."""
    segs = []
    for l in open(path):
        w = l.split()
        if len(w) > 3 and w[0] == 'SEG' and 'redecl=' in l:
            f = fields(l)
            s = dict((a, int(f[a])) for a in MANIFEST)
            s.update(k=int(w[1]), file=w[2], inside='inside' in w, last=(w[-1] == 'last'))
            segs.append(s)
    return segs

CHECK = re.compile(r'^CHECK (\d+) (\S+) verified (\d+) bytes, (\d+) lines, (\d+) types, '
                   r'(\d+) terms, (\d+) infs, (\d+) thms, (\d+) typedefs(.*)$')
CHECKED = ('bytes', 'lines', 'types', 'terms', 'infs', 'thms', 'typedefs')

def read_ccheck(path):
    """segment -> the numbers of the line of holtrace-verify, where it says verified"""
    out = {}
    for l in (open(path) if os.path.exists(path) else []):
        m = CHECK.match(l)
        if m:
            c = dict((a, int(m.group(i + 3))) for i, a in enumerate(CHECKED))
            f = fields(m.group(10))
            c.update(time=f.get('time'), maxrss=f.get('maxrss'))
            out[int(m.group(1))] = c
    return out

STAT = re.compile(r'^(axioms|typedefs|constants): (\d+) = matching (\d+) \+ creating (\d+)')
MARKS = ('FLT-EXPECTED', 'FLT', 'FLTTHM', 'FLT-MISSING', 'NAMES', 'NAMES-CHECK', 'NAME-MISSING',
         'NAME-DIFFERENT', 'AXIOM', 'REPLAY-DONE', 'REPLAY-REFUSED', 'LINK-FAILED',
         'FOLLOW-GAVE-UP')

def read_replay(path):
    """segment -> the counts of its restore; and the marked lines of the log (without @@)"""
    segs, cur, marks, more = {}, {}, [], None
    for l in (open(path, errors='replace') if os.path.exists(path) else []):
        l = l.rstrip('\n')
        if more is not None:                  # a marked line that goes on over several lines
            more += '\n' + l
            if l.endswith('@@'):
                marks.append(more[:-2]); more = None
            continue
        m = STAT.match(l)
        if m:
            cur[m.group(1)] = (int(m.group(3)), int(m.group(4)))
            continue
        i = l.find('@@')
        if i < 0:
            continue
        body = l[i + 2:]
        word = body.split(' ')[0].rstrip('@')
        if word == 'RESTORED':
            f = fields(body[:-2])
            r = dict(cur, htl=int(f['names_HTL']), linked=int(f['axiom_lines_answered']),
                     cpu=float(f['cpu']), rss=int(f['rss_kb']))
            segs[int(f['seg'])] = r
            cur = {}
        elif word in MARKS:
            if body.endswith('@@'):
                marks.append(body[:-2])
            else:
                more = body
    return segs, marks

def row(cells):
    return '| ' + ' | '.join(str(c) for c in cells) + ' |'

def tables(run):
    """the two tables of the run directory, and what they were made from"""
    segs = read_manifest(os.path.join(run, 'seg.manifest'))
    cc = read_ccheck(os.path.join(run, 'ccheck.txt'))
    rlog = os.path.join(run, 'replay.log')
    if not os.path.exists(rlog):
        rlog = os.path.join(run, 'r', 'replay.log')
    rp, marks = read_replay(rlog)
    t1 = [row(['segment', 'bytes', 'lines', 'types', 'terms', 'inferences', 'type definitions',
               'C checker']), row(['---'] * 8)]
    t2 = [row(['segment', 'alive', 'named', 'linked', 'axioms', 'constants matched', 'new',
               'types matched', 'new', 'cpu']), row(['---'] * 10)]
    tot1, tot2, nver, nrest = [0] * 6, [0] * 8, 0, 0
    for s in segs:
        k, c, r = s['k'], cc.get(s['k']), rp.get(s['k'])
        ok = c is not None and c['bytes'] == s['bytes']
        nver += ok
        v = [s['bytes'], c['lines'] if ok else None, s['types'], s['terms'],
             c['infs'] if ok else s['thms'], c['typedefs'] if ok else None]
        tot1 = [a + (b or 0) for a, b in zip(tot1, v)]
        t1.append(row([k] + [num(x) if x is not None else '' for x in v]
                      + ['verified' if ok else '']))
        w = [s['alive'], s['named']] + [0] * 6
        if r is not None and len(r) >= 7:
            nrest += 1
            w[2:] = [r['linked'], r['axioms'][0], r['constants'][0], r['constants'][1],
                     r['typedefs'][0], r['typedefs'][1]]
            t2.append(row([k] + [num(x) for x in w] + [num(round(r['cpu'])) + ' s']))
        else:
            t2.append(row([k, num(s['alive']), num(s['named'])] + [''] * 7))
        tot2 = [a + b for a, b in zip(tot2, w)]
    t1.append(row(['all'] + [num(x) for x in tot1] + ['%d of %d' % (nver, len(segs))]))
    cpu = sum(r['cpu'] for r in rp.values())
    t2.append(row(['all'] + [num(x) for x in tot2] + [num(round(cpu)) + ' s']))
    info = dict(segs=segs, cc=cc, rp=rp, marks=marks, verified=nver, restored=nrest,
                complete=bool(segs) and segs[-1]['last'])
    return '\n'.join(t1), '\n'.join(t2), info

if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: python3 -I results_table.py RUN_DIR')
    t1, t2, info = tables(sys.argv[1])
    print(t1 + '\n\n' + t2 + '\n')
    print('```')
    for m in info['marks']:
        if m.split(' ')[0] not in ('FLT-EXPECTED', 'NAMES'):
            print(m)
    print('```')
    if not info['complete']:
        print('\n(the trace is not complete: the manifest has no last segment)')
