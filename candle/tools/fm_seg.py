#!/usr/bin/env python3
"""fm_seg.py CANDLE_ROOT TOP OUTDIR: split the files that loading TOP (relative to CANDLE_ROOT, as set up by
candle/setup.sh, so the Candle versions of files are used) loads into segments at their load statements
(needs/loads/loadt "F";;), and list the segments in the order in which HOL Light executes them: a file's
segment before a load statement, then (recursively) the file loaded, then the next segment.  needs loads a file
once, loads/loadt every time.  Loading the segments one after the other at top level runs every phrase in the
same state as loading TOP does, and allows a checkpoint between any two segments.  A segment ends only where a
file is loaded; a needs of a file loaded before does nothing, and is blanked out of its segment (Candle's own needs
would load it again: it has not seen the file, only its segments).

Writes OUTDIR/sNNNNN.ml (the segments, verbatim; segments with no code are left out), OUTDIR/index.tsv
(id, file, part, first line, bytes, bytes of the file) in order of execution."""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from codescan import blank
LOAD_RE = re.compile(r'\b(needs|loads|loadt)\s+"([^"]+)"')

# Fixes for the lane only, whose sessions are restored from checkpoints made before a fix of Candle's lexer (a
# restored session keeps the parser it was started with): file -> [(regex on code, replacement)].
#   ;- in FLT/cyclotomic_class.ml ([1;-1]): Candle read ;- as one operator before hol-light-18bf208 acb7add
#   e; in in FLT/ectorsred.ml and FLT/tatelocal_fourier.ml: a sequence ending with ; parses since 808824c
LANE_FIXES = {"FLT/cyclotomic_class.ml": [(r";(?=-)", "; ")],
              "FLT/ectorsred.ml": [(r"(?<!;);(?=\s*in\b)", "")],
              "FLT/tatelocal_fourier.ml": [(r"(?<!;);(?=\s*in\b)", "")],
              # let rec (f:tactic) = fun g -> e  as  let rec f g = e  (the lane's parser has no typed let rec)
              "FLT/cbd_bad_slice.ml": [(r"let rec \((\w+):tactic\) = fun g ->", r"let rec \1 g =")],
              # e THEN if c then ALL_TAC else failwith "next"  with the if in parentheses (the lane's parser has
              # no if after an infix operator); the string is blanked where the pattern is matched
              "FLT/cbd_lp_partner.ml": [(r"THEN(\s+)if can \(find_term", r"THEN\1(if can (find_term"),
                                        (r"then ALL_TAC else failwith .{6}\)", 'then ALL_TAC else failwith "next"))')]}

def lane_fix(name, text):
    for pat, rep in LANE_FIXES.get(name, []):
        b = blank(text)
        for m in reversed(list(re.finditer(pat, b))):
            text = text[:m.start()] + m.expand(rep) + text[m.end():]
    return text

def main():
    root, top, out = sys.argv[1:4]
    # A running lane reads each piece when it reaches it: nothing is removed before the end, and a changed piece is
    # replaced at once (written aside, then renamed)
    os.makedirs(out, exist_ok=True)
    loaded, rows = set(), []
    sys.setrecursionlimit(100000)
    def emit(name, part, src, a, e, size, holes):
        text = src[a:e]
        for x, y in reversed([h for h in holes if a <= h[0] and h[1] <= e]):
            text = text[:x - a] + re.sub(r"[^\n]", " ", text[x - a:y - a]) + text[y - a:]
        if not re.sub(r";;", "", blank(text)).strip():
            return
        text = lane_fix(name, text)
        sid = "s%05d" % len(rows)
        # write only what changed: a running lane may be reading a piece (it reads each when it reaches it)
        path = os.path.join(out, sid + ".ml")
        try:
            same = open(path).read() == text
        except OSError:
            same = False
        if not same:
            open(path + ".tmp", "w").write(text)
            os.replace(path + ".tmp", path)
        rows.append((sid, name, part, src.count("\n", 0, a) + 1, len(text.encode()), size))
    def visit(name, how):
        path = os.path.join(root, name)
        if not os.path.exists(path):
            raise SystemExit("not found: " + name)
        if how == "needs" and name in loaded:
            return
        loaded.add(name)
        src = open(path, errors="replace").read()
        b = blank(src)
        size = len(src.encode())
        prev, part, holes = 0, 0, []
        for m in LOAD_RE.finditer(src):
            if b[m.start():m.start() + len(m.group(1))] != m.group(1):
                continue    # in a comment or a string
            t = re.match(r"\s*;;", src[m.end():])
            before = b[max(0, m.start() - 2000):m.start()]
            if not t or not (re.search(r";;\s*$", before) or not b[:m.start()].strip()):
                raise SystemExit("%s:%d: a load statement that is not a phrase of its own"
                                 % (name, src.count("\n", 0, m.start()) + 1))
            if m.group(1) == "needs" and m.group(2) in loaded:
                holes.append((m.start(), m.end() + t.end()))
                continue
            emit(name, part, src, prev, m.start(), size, holes); part += 1
            visit(m.group(2), m.group(1))
            prev = m.end() + t.end()
        emit(name, part, src, prev, len(src), size, holes)
    visit(top, "loads")
    with open(os.path.join(out, "index.tsv.tmp"), "w") as f:
        for r in rows:
            f.write("\t".join(map(str, r)) + "\n")
    os.replace(os.path.join(out, "index.tsv.tmp"), os.path.join(out, "index.tsv"))
    # only now the pieces that are no longer made
    keep = {r[0] + ".ml" for r in rows}
    for f in os.listdir(out):
        if re.match(r"s\d+\.ml$", f) and f not in keep:
            os.remove(os.path.join(out, f))
    print("%d segments of %d files" % (len(rows), len(loaded)))

if __name__ == "__main__":
    main()
