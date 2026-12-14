#!/usr/bin/env python3
"""codescan.py LIST ROOT [REV]: for each file of LIST (paths relative to ROOT, or read from git REV of ROOT),
blank out comments, strings and term quotations (prelex.ocaml_tokens) and count the OCaml constructs that Candle
handles differently. Prints per construct the number of files and occurrences, and the files."""
import sys, re, subprocess, collections
sys.path.insert(0, __import__("os").path.dirname(__file__))
from prelex import ocaml_tokens
PATS = {
  "for-loop": r"\bfor\s+[a-z_][A-Za-z0-9_']*\s*=", "while-loop": r"\bwhile\b", "lazy": r"\blazy\b|\bLazy\.",
  "array-assign": r"\)\s*<-", "field-assign": r"\.[a-z_][A-Za-z0-9_']*\s*<-", "mutable": r"\bmutable\b",
  "record-type": r"=\s*\{\s*(mutable\s+)?[a-z_][A-Za-z0-9_']*\s*:", "Printf": r"\bPrintf\.", "Format": r"\bFormat\.",
  "Hashtbl": r"\bHashtbl\.", "Array": r"\bArray\.", "setify": r"\bsetify\b", "undefined": r"\bundefined\b",
  "|->/|=>": r"\|->|\|=>", "compare": r"\bcompare\b", "sort": r"\bsort\b|\bmergesort\b|List\.sort",
  "Match_failure": r"Match_failure", "Gc": r"\bGc\.", "max/min": r"\bmax\b|\bmin\b", "uniq/union": r"\b(uniq|union|subtract|intersect|insert)\b",
  "String.": r"\bString\.[a-z_]+", "List.": r"\bList\.[a-z_0-9]+", "exception-decl": r"^\s*exception\b",
  "loadt": r"\bloadt\b", "include": r"^\s*include\b", "open": r"^\s*open\b", "Sys.": r"\bSys\.", "float": r"\d\.\d|\*\.|\+\.|float",
}
def blank(src):
    semis, quotes, dirs, comments, strings = ocaml_tokens(src)[:5]
    s = list(src)
    for a, b in comments + strings + quotes:
        for k in range(a, min(b, len(s))):
            if s[k] != '\n': s[k] = ' '
    return "".join(s)
def main():
    lst, root = sys.argv[1], sys.argv[2]; rev = sys.argv[3] if len(sys.argv) > 3 else None
    files = [l.strip() for l in open(lst) if l.strip()]
    cnt = collections.Counter(); occ = collections.Counter(); where = collections.defaultdict(list)
    for f in files:
        if rev: src = subprocess.run(["git", "-C", root, "show", rev + ":" + f], capture_output=True, text=True, errors="replace").stdout
        else: src = open(root + "/" + f, errors="replace").read()
        code = blank(src)
        for k, p in PATS.items():
            m = re.findall(p, code, re.M)
            if m: cnt[k] += 1; occ[k] += len(m); where[k].append(f)
    for k in PATS:
        if cnt[k]: print("%-14s files %4d  occurrences %6d   e.g. %s" % (k, cnt[k], occ[k], " ".join(where[k][:6])))
    if len(sys.argv) > 4:
        import json; json.dump(where, open(sys.argv[4], "w"), indent=1)
if __name__ == "__main__": main()
