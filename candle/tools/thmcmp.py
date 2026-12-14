#!/usr/bin/env python3
"""thmcmp.py HL_OUT CANDLE_LOG...: compare the theorems that the two systems print at top level, as a check of
everything between the source and the kernel (in particular Candle's OCaml parser).  HOL Light prints
'val NAME : thm =' and the statement (on the same line or indented lines below); Candle prints 'val NAME = ...: thm'.
Colours, white space (dropped next to punctuation) and the numbers of generated type variables are normalized.  A name may be bound several times: a Candle statement agrees if HOL Light
printed the same statement for that name at some binding.  Prints the counts, then each disagreement."""
import re, sys
ANSI = re.compile(r"\x1b\[[0-9;]*m")
def norm(s):
    # generated type variables ?N are numbered by a counter that differs between runs: renumber them in order
    s = " ".join(ANSI.sub("", s).split())
    # the printers differ in spaces next to punctuation ({a, d | ..} in Candle, {a,d | ..} in HOL Light)
    s = re.sub(r"\s*([,;()\[\]{}])\s*", r"\1", s)
    ren = {}
    return re.sub(r"\?\d+", lambda m: ren.setdefault(m.group(0), "?%d" % (len(ren) + 1)), s)
def hol_light(path):
    d, cur = {}, None
    for l in open(path, errors="replace"):
        l = l.rstrip("\r\n")
        if cur is not None:
            if l[:1] in (" ", "\t"):
                cur[1].append(l); continue
            d.setdefault(cur[0], set()).add(norm(" ".join(cur[1]))); cur = None
        m = re.match(r"val ([\w']+) : thm =(.*)$", l)
        if m:
            cur = (m.group(1), [m.group(2)])
    if cur is not None:
        d.setdefault(cur[0], set()).add(norm(" ".join(cur[1])))
    return d
def candle(paths):
    out = []
    for path in paths:
        cur = None
        for l in open(path, errors="replace"):
            l = l.rstrip("\r\n")
            m = re.match(r"val ([\w']+) = (.*)$", l)
            if m:
                cur = (m.group(1), [])
                l = m.group(2)
            elif cur is None:
                continue
            elif re.match(r"(val |# |- Loading|OK |FAIL )", l) or len(cur[1]) > 400:
                cur = None; continue
            if l.endswith(": thm"):
                cur[1].append(l[:-5]); out.append((cur[0], norm(" ".join(cur[1])), path)); cur = None
            else:
                cur[1].append(l)
    return out
hl = hol_light(sys.argv[1])
cd = candle(sys.argv[2:])
def nows(s):
    return re.sub(r"\s+", "", s)
seen, same, ws, nohl, diff = set(), 0, 0, [], []
for name, st, path in cd:
    if (name, st) in seen:
        continue
    seen.add((name, st))
    if name not in hl:
        nohl.append(name)
    elif st in hl[name]:
        same += 1
    elif nows(st) in {nows(h) for h in hl[name]}:
        # the printers break lines in different places (a break after an infix $ or .. becomes a space)
        ws += 1
    else:
        diff.append((name, st, path))
print("HOL Light: %d names; Candle: %d (name, statement) pairs: %d agree, %d agree up to white space, %d differ, "
      "%d names not (yet) printed by HOL Light" % (len(hl), len(seen), same, ws, len(diff), len(nohl)))
for name, st, path in diff:
    print("DIFF %s (%s)\n  candle: %s\n  hl:     %s" % (name, path, st[:600], " | ".join(sorted(hl[name]))[:600]))
