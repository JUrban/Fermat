#!/usr/bin/env python3
"""sites.py ORDER PATTERN...: list code sites (outside comments, strings, quotations) of the files of a
loadorder.py list matching any of the regex PATTERNs, as 'file:line: text' (tag ROOT = Fermat, HOL = HOL Light)."""
import re, sys, os, bisect
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from codescan import blank
order, pats = sys.argv[1], [re.compile(p) for p in sys.argv[2:]]
FM, HL = os.environ.get("FM", "/project/repos/Fermat/"), os.environ.get("HL", "/project/work/hl18/")
seen = set()
for l in open(order):
    tag, name = l.rstrip("\n").split("|"); name = name.replace(" *", "")
    if (tag, name) in seen: continue
    seen.add((tag, name))
    p = (FM if tag == "ROOT" else HL) + name
    s = open(p, errors="replace").read(); b = blank(s)
    nl = [i for i, c in enumerate(b) if c == "\n"]; lines = s.split("\n")
    for pat in pats:
        for m in pat.finditer(b):
            ln = bisect.bisect_left(nl, m.start()) + 1
            print("%s %s:%d: %s" % (tag, name, ln, lines[ln - 1].strip()[:150]))
