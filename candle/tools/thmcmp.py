#!/usr/bin/env python3
"""thmcmp.py HL_OUT CANDLE_LOG...: compare the theorems that the two systems print at top level, as a check of
everything between the source and the kernel (in particular Candle's OCaml parser).  HOL Light prints
'val NAME : thm =' and the statement (on the same line or indented lines below); Candle prints 'val NAME = ...: thm'.
Colours, white space (dropped next to punctuation) and the numbers of generated type variables are normalized.

With a HOL Light run of tools/hl_make.sh (HLBEGIN/HLEND lines) and logs of the lane (pieces fm/seg/sNNNNN.ml,
listed in fm/seg/index.tsv with their files), every binding is compared with the binding of the same name at the
same place: in the same file, the k-th binding of that name in it.  Only files that both runs have finished are
compared (with several lane logs, later ones win for each piece).  Without HLBEGIN lines: by name only (a Candle
statement agrees if HOL Light printed the same statement for that name at some binding).
Prints the counts, then each disagreement."""
import re, sys
ANSI = re.compile(r"\x1b\[[0-9;]*m")
ROOTS = ("/project/repos/Fermat/", "/project/work/hl18/", "/project/work/hl18z/", "/project/work/wt/fm-run/", "/project/work/wt/fm-final/")
SEGDIR = "/project/work/fm/seg/"


def norm(s):
    # generated type variables ?N are numbered by a counter that differs between runs: renumber them in order
    s = " ".join(ANSI.sub("", s).split())
    # the printers differ in spaces next to punctuation ({a, d | ..} in Candle, {a,d | ..} in HOL Light)
    s = re.sub(r"\s*([,;()\[\]{}])\s*", r"\1", s)
    ren = {}
    return re.sub(r"\?\d+", lambda m: ren.setdefault(m.group(0), "?%d" % (len(ren) + 1)), s)


def nows(s):
    return re.sub(r"\s+", "", s)



def toks(s):
    return re.findall(r"[()\[\]{},;]|[^\s()\[\]{},;]+", s)


def elided_match(c, h):
    """HOL Light's printer has set_max_boxes 100: what is nested deeper is printed as the ellipsis '.'.  True if
    HOL Light's statement h is Candle's c with some balanced, non-empty runs of tokens replaced by '.', and h has
    at least one '.' token (a binder's dot is part of the variable's token, as in 'x.')."""
    C, H = toks(c), toks(h)
    if "." not in H:
        return False
    OPEN, CLOSE = "([{", ")]}"
    memo = {}
    def m(i, j):
        stack = [(i, j)]
        while stack:
            # iterative: follow exact tokens, branch only at ellipses
            i, j = stack.pop()
            while i < len(H) and H[i] != "." and j < len(C) and H[i] == C[j]:
                i += 1; j += 1
            if i == len(H) and j == len(C):
                return True
            if i == len(H) or H[i] != "." or (i, j) in memo:
                continue
            memo[(i, j)] = True
            d = 0
            for k in range(j, len(C)):
                d += (C[k] in OPEN) - (C[k] in CLOSE)
                if d < 0:
                    break
                if d == 0 and (i + 1 == len(H) or k + 1 == len(C) or H[i + 1] == "." or C[k + 1] == H[i + 1]):
                    stack.append((i + 1, k + 1))
        return False
    return m(0, 0)

def short(f):
    for r in ROOTS:
        if f.startswith(r):
            return f[len(r):]
    return f


def hol_light(path):
    """[(file or None, name, statement)] in order, and the set of files finished (HLEND)."""
    out, done, stack, cur, pend = [], set(), [], None, None
    def flush():
        out.append((stack[-1] if stack else None, cur[0], norm(" ".join(cur[1]))))
    for l in open(path, errors="replace"):
        l = l.rstrip("\r\n")
        if cur is not None:
            if l[:1] in (" ", "\t"):
                cur[1].append(l); continue
            flush(); cur = None
        if l.startswith("HLBEGIN\t"):
            stack.append(short(l.split("\t")[1])); continue
        if l.startswith("HLEND\t"):
            if stack:
                done.add(stack.pop())
            continue
        # a long name: "val NAME :" and "  thm =" on the next line
        if pend is not None:
            m = re.match(r"\s+thm =(.*)$", l)
            if m:
                cur = (pend, [m.group(1)])
            pend = None
            if m:
                continue
        m = re.match(r"val ([\w']+) : thm =(.*)$", l)
        if m:
            cur = (m.group(1), [m.group(2)]); continue
        m = re.match(r"val ([\w']+) :\s*$", l)
        if m:
            pend = m.group(1)
    if cur is not None:
        flush()
    return out, done


def candle(paths):
    """{piece: [(name, statement)]} (later logs win), and the pieces finished; pieces not from fm/seg go to None."""
    pieces, finished = {}, set()
    for path in paths:
        cur, piece, here = None, None, {}
        for l in open(path, errors="replace"):
            l = l.rstrip("\r\n")
            m = re.match(r"- Loading (\S+)", l)
            if m:
                piece = m.group(1)[len(SEGDIR):-3] if m.group(1).startswith(SEGDIR) else None
                if piece:
                    here[piece] = []
                cur = None; continue
            m = re.match(r"- Finished loading (\S+)", l)
            if m:
                if piece and m.group(1).startswith(SEGDIR):
                    pieces[piece] = here[piece]; finished.add(piece)
                piece, cur = None, None; continue
            m = re.match(r"val ([\w']+) = (.*)$", l)
            if m:
                cur = (m.group(1), [])
                l = m.group(2)
            elif cur is None:
                continue
            elif re.match(r"(val |# |- Loading|OK |FAIL )", l) or len(cur[1]) > 100000:
                cur = None; continue
            if l.endswith(": thm"):
                cur[1].append(l[:-5])
                # "it": HOL Light prints an unnamed value as "- : thm =", not as a binding
                if piece and cur[0] != "it":
                    here[piece].append((cur[0], norm(" ".join(cur[1]))))
                cur = None
            else:
                cur[1].append(l)
    return pieces, finished



def candle_files(paths):
    """For logs of whole-file loads (the final run): {file: [(name, statement)]} by the innermost file being loaded,
    and the files finished; a file loaded more than once keeps its bindings in order."""
    out, finished = {}, set()
    for path in paths:
        stack, cur = [], None
        for l in open(path, errors="replace"):
            l = l.rstrip("\r\n")
            m = re.match(r"- Loading (\S+)", l)
            if m:
                stack.append(short(m.group(1))); cur = None; continue
            m = re.match(r"- Finished loading (\S+)", l)
            if m:
                if stack:
                    finished.add(stack.pop())
                cur = None; continue
            m = re.match(r"val ([\w']+) = (.*)$", l)
            if m:
                cur = (m.group(1), [])
                l = m.group(2)
            elif cur is None:
                continue
            elif re.match(r"(val |# |- Loading|OK |FAIL )", l) or len(cur[1]) > 100000:
                cur = None; continue
            if l.endswith(": thm"):
                cur[1].append(l[:-5])
                if stack and cur[0] != "it":
                    out.setdefault(stack[-1], []).append((cur[0], norm(" ".join(cur[1]))))
                cur = None
            else:
                cur[1].append(l)
    return out, finished

def by_name(hl_list, cd_pieces):
    hl = {}
    for f, n, st in hl_list:
        hl.setdefault(n, set()).add(st)
    seen, same, ws, nohl, diff = set(), 0, 0, [], []
    for p in sorted(cd_pieces):
        for name, st in cd_pieces[p]:
            if (name, st) in seen:
                continue
            seen.add((name, st))
            if name not in hl:
                nohl.append(name)
            elif st in hl[name]:
                same += 1
            elif nows(st) in {nows(h) for h in hl[name]}:
                ws += 1
            else:
                diff.append((name, st, p))
    print("by name: HOL Light %d names; Candle %d (name, statement) pairs: %d agree, %d agree up to white space, "
          "%d differ, %d names not (yet) printed by HOL Light" % (len(hl), len(seen), same, ws, len(diff), len(nohl)))
    for name, st, p in diff:
        print("DIFF %s (%s)\n  candle: %s\n  hl:     %s" % (name, p, st[:600], " | ".join(sorted(hl[name]))[:600]))


def main():
    hl_list, hl_done = hol_light(sys.argv[1])
    cd_pieces, cd_finished = candle(sys.argv[2:])
    if not hl_done:
        by_name(hl_list, cd_pieces); return
    seg = [l.rstrip("\n").split("\t") for l in open(SEGDIR + "index.tsv")]
    files = {}
    for r in seg:
        files.setdefault(r[1], []).append(r[0])
    if not cd_pieces:
        # logs of whole-file loads: each file is its own piece
        byfile, fin = candle_files(sys.argv[2:])
        files = {f: [f] for f in files}
        cd_pieces = {f: byfile.get(f, []) for f in files if f in fin}
        cd_finished = set(cd_pieces)
    # files that both have finished: every piece of the file loaded in the lane, HLEND in HOL Light
    both = [f for f in files if f in hl_done and all(p in cd_finished for p in files[f])]
    hlb = {}
    for f, n, st in hl_list:
        if f is not None:
            hlb.setdefault((f, n), []).append(st)
    cdb = {}
    for f in both:
        for p in files[f]:
            for n, st in cd_pieces[p]:
                cdb.setdefault((f, n), []).append(st)
    keys = sorted(set(k for k in cdb) | set(k for k in hlb if k[0] in set(both)))
    same = ws = el = 0; diffs = []; only_c = []; only_h = []
    for k in keys:
        a, b = cdb.get(k, []), hlb.get(k, [])
        for i in range(max(len(a), len(b))):
            if i >= len(b):
                only_c.append((k, i, a[i]))
            elif i >= len(a):
                only_h.append((k, i, b[i]))
            elif a[i] == b[i]:
                same += 1
            elif nows(a[i]) == nows(b[i]):
                ws += 1
            elif elided_match(a[i], b[i]):
                el += 1
            else:
                diffs.append((k, i, a[i], b[i]))
    nc = sum(len(cd_pieces[p]) for f in both for p in files[f])
    print("by place: %d files finished in both (of %d in the lane's list; HOL Light finished %d, Candle %d): "
          "%d bindings printed by Candle there; %d agree, %d agree up to white space, %d agree up to HOL Light's elision "
          "of terms nested more than 100 boxes deep, %d differ; %d printed only by Candle, %d only by HOL Light"
          % (len(both), len(files), len(hl_done), sum(all(p in cd_finished for p in files[f]) for f in files),
             nc, same, ws, el, len(diffs), len(only_c), len(only_h)))
    for (f, n), i, a, b in diffs:
        print("DIFF %s #%d in %s\n  candle: %s\n  hl:     %s" % (n, i + 1, f, a[:600], b[:600]))
    for (f, n), i, a in only_c[:30]:
        print("ONLY CANDLE %s #%d in %s: %s" % (n, i + 1, f, a[:200]))
    for (f, n), i, b in only_h[:30]:
        print("ONLY HOL LIGHT %s #%d in %s: %s" % (n, i + 1, f, b[:200]))


if __name__ == "__main__":
    main()
