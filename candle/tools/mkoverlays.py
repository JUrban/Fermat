#!/usr/bin/env python3
"""mkoverlays.py [--check]: make the Candle versions of Fermat's files, candle/<path> for <path> of this repository,
from the originals by the edits listed below, each with the number of times it must apply.  candle/setup.sh links
them in place of the originals.  With --check, only report overlays that differ from what this script makes.

Kinds of edit (see candle/REPORT.md for why):
  SETIFY    setify f l -> setify Term.(<=) (f l): Candle's setify takes an order (all these lists are of terms)
  PRINTF    Printf.printf/sprintf "fmt" a1 .. an -> print_string ("..." ^ string_of_int (a1) ^ ...): no Printf
  QSTRING   {|...|} -> "...": Candle's lexer has no quoted strings
  REPLACE   a literal replacement (old, new, count)"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from codescan import blank
ROOT = os.path.dirname(os.path.dirname(HERE))

# Files whose setify calls (all on lists of terms) get the order Term.(<=), with the number of calls
SETIFY = {
    "FLT/adjointzero.ml": 1, "FLT/gstatenakayama.ml": 1, "FLT/levelbounds.ml": 1, "Elliptic/algebra.ml": 2,
    "Elliptic/ectors.ml": 1, "Elliptic/ecweil.ml": 1, "Elliptic/nftate.ml": 1, "Elliptic/tate.ml": 3,
    "FLT/ecdivpoly.ml": 7, "FLT/eclegendrevr.ml": 2, "FLT/modcurve_laurentderiv.ml": 1,
    "FLT/modcurve_eisen4.ml": 1, "FLT/ecgoodmodel.ml": 1, "FLT/manin_symbols.ml": 1, "FLT/gsbound.ml": 1,
    "FLT/mg_selmer_pair.ml": 1, "FLT/weilconst.ml": 1, "FLT/cbd_ann_cutoff.ml": 1,
}

# Files whose Printf calls are converted, with the number of calls
PRINTF = {
    "FLT/zsigmondy.ml": 4, "FLT/modcurve_tateorigin.ml": 3, "FLT/ml_aut_rungsq_tside.ml": 2,
    "FLT/ml_aut_rungln_tside.ml": 2, "FLT/ml_aut_rungln_tside_p.ml": 2, "FLT/ml_aut_rungln_pline.ml": 1,
    "FLT/ml_aut_cut_rung_sq.ml": 2, "FLT/ml_q_iacurve.ml": 1,
}

# Files whose {|...|} strings become ordinary strings, with the number of them
QSTRING = {"FLT/ml_p_refine_sign.ml": 138}

STRCMP_VW = ("sort (fun v w -> fst(dest_var v) < fst(dest_var w))",
             "sort (fun v w -> compare (fst(dest_var v)) (fst(dest_var w)) < 0)")
STRCMP_AB = ("sort (fun a b -> fst(dest_var a) < fst(dest_var b))",
             "sort (fun a b -> compare (fst(dest_var a)) (fst(dest_var b)) < 0)")
FREES = ("sort (<) (frees ", "sort Term.(<) (frees ")

# Literal replacements: file -> [(old, new, count)]
REPLACE = {
    # sorting: < on terms is Term.(<); < on strings is compare (the same order as OCaml's)
    "FLT/ml_aut_t3h.ml": [FREES + (1,)],
    "FLT/ml_rt_chain3_gen.ml": [FREES + (1,)],
    "FLT/cbd_rs_unfold.ml": [FREES + (10,)],
    "FLT/ml_aut_cut_rung_sq.ml": [STRCMP_VW + (1,)],
    "FLT/ml_aut_cut_rung_ln.ml": [STRCMP_VW + (1,)],
    "FLT/ml_aut_rhostrict_cut_p.ml": [STRCMP_AB + (1,)],
    "FLT/ml_rt_chain2_strict_rungs.ml": [STRCMP_AB + (1,)],
    "FLT/ml_rt_chain3_min_strict.ml": [STRCMP_AB + (1,)],
    # HOL Light's needs keeps the list loaded_files, which this file edits so that the next needs of agm.ml
    # loads it again; Candle keeps that list to itself.  The next needs of agm.ml in the order of loading of
    # make.ml is the one of FLT/modcurve_cuspmap.ml (tools: FORGET in loadorder.py), which loads it instead.
    # (So this holds for loading make.ml; a target that reaches cuspmap without ecdensity before it would
    # load agm.ml once more, where HOL Light would not.)
    "Elliptic/ecdensity.ml": [(
        'loaded_files := filter (fun (b,_) -> b <> "agm.ml") !loaded_files;;',
        '(* Candle: FLT/modcurve_cuspmap.ml loads agm.ml again in the place of this *)', 1)],
    # Candle's needs is a directive, a phrase of its own; here floor.ml is loaded long before (as HOL Light
    # does the needs, it does nothing), and the phrases below do the same
    "Elliptic/qheight.ml": [(
        """let () =
  let tie = !type_invention_error in
  type_invention_error := false;
  (try needs "Library/floor.ml"
   with e -> type_invention_error := tie; raise e);
  type_invention_error := tie;;""",
        """(* Candle: needs is a phrase of its own *)
let qheight_floor_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := qheight_floor_tie;;""", 1)],
    # CakeML does not generalize local lets: fail_on (term -> 'a in OCaml) is used for a string and for a thm
    "Elliptic/ectors.ml": [(
        "let nm = try fst(dest_const op) with Failure _ -> fail_on tm in",
        "let nm = try fst(dest_const op) with Failure _ ->\n        failwith (\"EC_FAT_RULE: no value for \"^string_of_term tm) in", 1)],
    # value restriction: CakeML rejects a type variable left open at top level (the labels of asl), where
    # OCaml makes it weak; asl is the assumption list of a goal
    "Elliptic/ecmultred.ml": [(
        """let MRC_VAL_RULES =
  let is_c s t = try fst(dest_const(fst(strip_comb t))) = s
                 with Failure _ -> false in
  fun asl ->""",
        """let MRC_VAL_RULES =
  let is_c s t = try fst(dest_const(fst(strip_comb t))) = s
                 with Failure _ -> false in
  fun (asl:(string*thm)list) ->""", 1)],
    # camlp5 (HOL Light) reads "fun p as x ->" as "fun (p as x) ->"; OCaml and Candle need the parentheses
    "FLT/mg_x0moduli_base.ml": [(
        "  fun (asl,w) as gl ->\n", "  fun ((asl,w) as gl) ->\n", 1)],
    "FLT/modcurve_cuspmap.ml": [(
        'needs "Library/agm.ml";;',
        '(* Candle: loads, as needs would in HOL Light after Elliptic/ecdensity.ml *)\nloads "Library/agm.ml";;', 1)],
}

def code_positions(src, pat):
    """Matches of pat in the code of src (not in comments, strings or quotations)."""
    b = blank(src)
    return [m for m in re.finditer(pat, b)]

def edit_setify(src, n):
    ms = code_positions(src, r"\bsetify\b(?!\s*Term\.)")
    assert len(ms) == n, ("setify", len(ms), n)
    for m in reversed(ms):
        sep = "" if src[m.end():m.end() + 1].isspace() else " "
        src = src[:m.end()] + " Term.(<=)" + sep + src[m.end():]
    return src

def printf_args(s, i, b):
    """Arguments from s[i:] (b: s blanked) up to the end of the call: a ';' or ';;' or 'in' at depth 0, or a
    ')' or ']' that closes an enclosing bracket."""
    args, depth, j, start = [], 0, i, None
    while j < len(s):
        c = b[j]
        if depth == 0 and (c == ";" or re.match(r"in\b", b[j:j + 3]) and b[j - 1].isspace()):
            break
        if c in "([{":
            depth += 1
        elif c in ")]}":
            if depth == 0:
                break
            depth -= 1
        if depth == 0 and c.isspace() and s[j].isspace():
            if start is not None:
                args.append(s[start:j]); start = None
        elif start is None:
            start = j
        if depth > 0 and start is None:
            start = j
        j += 1
    if start is not None:
        args.append(s[start:j].rstrip())
    return [a.strip() for a in args if a.strip()], j

def split_format(fmt):
    """The raw text of a format string -> list of ('lit', text) and ('conv', letter)."""
    out, lit, k = [], "", 0
    while k < len(fmt):
        if fmt[k] == "%":
            d = fmt[k + 1]
            if d == "%":
                lit += "%"; k += 2; continue
            if d == "!":
                k += 2; continue
            if lit:
                out.append(("lit", lit)); lit = ""
            out.append(("conv", d)); k += 2
        else:
            lit += fmt[k]; k += 1
    if lit:
        out.append(("lit", lit))
    return out

def edit_printf(src, n):
    b = blank(src)
    pat = re.compile(r'Printf\.(printf|sprintf)\s*"((?:[^"\\]|\\.|\\\n)*)"', re.S)
    calls = []
    for m in pat.finditer(src):
        if b[m.start():m.start() + 6] != "Printf":
            continue
        args, end = printf_args(src, m.end(), b)
        calls.append((m.start(), end, m.group(1), m.group(2), args))
    assert len(calls) == n, ("printf", len(calls), n)
    for start, end, kind, fmt, args in reversed(calls):
        pieces, ai = [], 0
        for k, v in split_format(fmt):
            if k == "lit":
                pieces.append('"%s"' % v)
            else:
                a = args[ai]; ai += 1
                pieces.append({"b": "string_of_bool (%s)", "d": "string_of_int (%s)", "s": "(%s)"}[v] % a)
        assert ai == len(args), (fmt, args)
        e = "(" + " ^ ".join(pieces) + ")"
        new = e if kind == "sprintf" else "print_string " + e
        tail = src[end:]
        src = src[:start] + new + (" " if tail[:1] not in ("", " ", "\n", ";", ")", "]") else "") + tail
    return src

def edit_qstring(src, n):
    out, k, cnt = [], 0, 0
    b = blank(src)
    while True:
        i = src.find("{|", k)
        if i < 0:
            break
        if b[i] != "{":      # inside a comment or a string
            out.append(src[k:i + 2]); k = i + 2; continue
        j = src.index("|}", i + 2)
        body = src[i + 2:j].replace("\\", "\\\\").replace('"', '\\"')
        out.append(src[k:i]); out.append('"' + body + '"'); k = j + 2; cnt += 1
    out.append(src[k:])
    assert cnt == n, ("qstring", cnt, n)
    return "".join(out)

def make(path):
    src = open(os.path.join(ROOT, path)).read()
    if path in QSTRING:
        src = edit_qstring(src, QSTRING[path])
    if path in SETIFY:
        src = edit_setify(src, SETIFY[path])
    if path in PRINTF:
        src = edit_printf(src, PRINTF[path])
    for old, new, n in REPLACE.get(path, []):
        assert src.count(old) == n, (path, old, src.count(old), n)
        src = src.replace(old, new)
    return src

def main():
    check = "--check" in sys.argv
    files = sorted(set(SETIFY) | set(PRINTF) | set(QSTRING) | set(REPLACE))
    bad = 0
    for path in files:
        new = make(path)
        dst = os.path.join(ROOT, "candle", path)
        if check:
            if not os.path.exists(dst) or open(dst).read() != new:
                print("differs: candle/" + path); bad += 1
            continue
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        open(dst, "w").write(new)
    print("%d overlays %s" % (len(files), "checked, %d differ" % bad if check else "written"))
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
