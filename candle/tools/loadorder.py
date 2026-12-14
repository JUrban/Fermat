#!/usr/bin/env python3
"""loadorder.py ROOT HOLDIR TOP [out]: the order in which HOL Light loads the files reached from TOP (relative
to ROOT) through loads/loadt/needs, as HOL Light resolves them: a name is looked up first in ROOT (the current
directory of the session) and then in HOLDIR. With POSTORDER=1 in the environment: in order of the end of loading. needs loads a file once; loadt/loads load it every time (the
list then shows it again, marked with '*'). FORGET=A=B[,C=D...] in the environment: when A has been loaded,
forget that B was (as Elliptic/ecdensity.ml does for Library/agm.ml), so the next needs of B loads it again.
Prints 'ROOT|HOL name' per file, in order of the start of loading."""
import re, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from codescan import blank

LOAD_RE = re.compile(r'\b(needs|loads|loadt)\s+"([^"]+)"')

def main():
    root, holdir, top = sys.argv[1:4]
    out = open(sys.argv[4], "w") if len(sys.argv) > 4 else sys.stdout
    loaded = set(); order = []
    forget = [x.split("=") for x in os.environ.get("FORGET", "").split(",") if x]
    def where(name):
        if os.path.exists(os.path.join(root, name)): return "ROOT", os.path.join(root, name)
        if os.path.exists(os.path.join(holdir, name)): return "HOL", os.path.join(holdir, name)
        raise SystemExit("not found: " + name)
    def visit(name, how):
        tag, path = where(name)
        key = (tag, name)
        if how == "needs" and key in loaded:
            return
        again = key in loaded
        loaded.add(key); order.append((tag, name, again)); start = len(order) - 1
        src = open(path, errors="replace").read()
        b = blank(src)
        # blank() blanks strings too: find load calls in the source where the keyword is code
        for m in LOAD_RE.finditer(src):
            if b[m.start():m.start() + len(m.group(1))] != m.group(1):
                continue
            visit(m.group(2), m.group(1))
        post.append(order[start])
        for done, forgotten in forget:
            if name == done:
                loaded.discard((where(forgotten)[0], forgotten))
    post = []
    visit(top, "loadt")
    if os.environ.get("POSTORDER"): order = post
    for tag, name, again in order:
        print("%s|%s%s" % (tag, name, " *" if again else ""), file=out)

if __name__ == "__main__":
    main()
