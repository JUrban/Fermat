#!/usr/bin/env python3
"""parsecheck.py CANDLE_ROOT OUTDIR [WORKERS]: parse every top-level phrase of the files that Fermat loads (the list of
fm/seg/index.tsv, read from CANDLE_ROOT, so with the Candle versions of files) with that Candle's OCaml parser, without
running HOL Light: each worker is a bare Candle (no hol.ml, heap 2000 MB) that reads its files' phrases on standard
input, where an error does not stop the REPL.  Phrases that load files (needs, loads, loadt, #use) are left out.  Every
phrase then fails or not for its own reasons (most names are undefined), but only "Parsing failed" counts: it is
reported with the file and the phrase.  A marker phrase before each file and at the end checks that every worker read
everything.  Output: OUTDIR/wN.in, OUTDIR/wN.out, and the report on standard output."""
import os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fm_seg import blank

root, out = sys.argv[1], sys.argv[2]
nw = int(sys.argv[3]) if len(sys.argv) > 3 else 8
os.makedirs(out, exist_ok=True)
files = []
for l in open("/project/work/fm/seg/index.tsv"):
    f = l.split("\t")[1]
    if f not in files:
        files.append(f)
DIRECTIVE = re.compile(r"\s*(needs|loads|loadt|#use)\b")
phr = {}
for f in files:
    t = open(os.path.join(root, f)).read()
    b = blank(t)
    ps, a = [], 0
    for m in re.finditer(r";;", b):
        if not DIRECTIVE.match(b[a:m.start()]):
            ps.append((t.count("\n", 0, a) + 1, t[a:m.end()]))
        a = m.end()
    phr[f] = ps
# balance the workers by size
order = sorted(files, key=lambda f: -sum(len(p) for _, p in phr[f]))
load = [0] * nw; work = [[] for _ in range(nw)]
for f in order:
    k = load.index(min(load)); work[k].append(f); load[k] += sum(len(p) for _, p in phr[f])
procs = []
for k in range(nw):
    with open(os.path.join(out, "w%d.in" % k), "w") as w:
        for f in work[k]:
            w.write('\nprint "\\n=FILE= %s\\n";;\n' % f)
            for line, p in phr[f]:
                w.write(p + "\n")
        w.write('\nprint "\\n=END=\\n";;\n')
    env = dict(os.environ, CML_HEAP_SIZE="2000")
    procs.append(subprocess.Popen([os.path.join(root, "candle.sh")], cwd=root, env=env,
                                  stdin=open(os.path.join(out, "w%d.in" % k)),
                                  stdout=open(os.path.join(out, "w%d.out" % k), "w"), stderr=subprocess.STDOUT))
for p in procs:
    p.wait()
bad, total = 0, sum(len(v) for v in phr.values())
for k in range(nw):
    o = open(os.path.join(out, "w%d.out" % k), errors="replace").read()
    if "\n=END=" not in o:
        print("worker %d did not reach its end (last file: %s)" % (k, (re.findall(r"=FILE= (\S+)", o) or ["?"])[-1]))
        bad += 1
    cur = None
    for i, l in enumerate(o.split("\n")):
        m = re.match(r"=FILE= (\S+)", l)
        if m:
            cur = m.group(1); continue
        if "Parsing failed" in l:
            ctx = o.split("\n")[i:i + 5]
            print("PARSE FAIL in %s: %s" % (cur, " | ".join(x.strip() for x in ctx if x.strip())[:300]))
            bad += 1
print("%d files, %d phrases, %d workers: %d problems" % (len(files), total, nw, bad))
