# Native simple type theory or emulated Lean? The HOL Light FLT development

14 December 2026. Written by Claude from the sources (method below), in answer to the question whether this
proof uses simple type theory directly or encodes Lean's type theory and emulates the Lean proof.  Not part of
the Candle port.

## Short answer

The mathematics is written directly in HOL's simple type theory, using HOL Light's own algebra library. The sources contain no deep embedding of Lean, CIC, universes, typing judgments or proof terms. The repository does say openly that part of it was **ported** from a Lean 4 proof. In every case checked, the port happened at the level of statements and names: the theorem was restated in HOL vocabulary and proved again with HOL tactics. Lean's logic is not encoded anywhere.

Method: Claude read the sources and documentation of [hol-light-family/Fermat](https://github.com/hol-light-family/Fermat) at upstream commit a447aa4 (14 Dec 2026), and HOL Light 18bf208 for what is standard library. The README and doc passages, the final theorem, the absence of axioms and holtrace's replay result were re-checked against the files. Nothing was run.

## 1. How the mathematics is represented

The foundation is HOL Light's own library at commit 18bf208, not something this repository adds. `A ring` and `A group` are HOL types of carrier-set structures: a set `s:A->bool` plus operations, introduced by `new_type_definition` (HOL Light `Library/ringtheory.ml:16-37`). The 2,834 files of Fermat add only one `new_type_definition` (`measure_space`) and six small datatypes.

Representative definitions:

- **Frey curve.** It is a 5-tuple of integers: `frey_curve_int (a,b,c,p) = (&1,(b pow p - &1 - a pow p) div &4,&0,--(a pow p * b pow p) div &16,&0):int#int#int#int#int` (`Elliptic/freypkg.ml:56`). The group of points is `group(ec_points(...),NONE,ec_neg(...),ec_add(...))` on `(A#A)option` (`Elliptic/ecgroup.ml:159`).
- **Modular forms.** They are sets of functions `complex->complex`, defined over a set `G:int^2^2->bool` of matrices (`Modular/modular_forms.ml:333`). Gamma_0(N) is `{m:int^2^2 | m IN group_carrier(special_linear_group integer_ring) /\ &n divides m$2$1}` (`Library/matrix_groups.ml:1328`).
- **Galois groups and representations.** A Galois group is a group of automorphisms `B->B` (HOL Light `Library/galois.ml:23`). A Galois representation is an ordinary HOL function `r:(B->B)->R^N^N` into `general_linear_group a`. Its rank is the type variable `N`, read through `dimindex` (`FLT/galrep.ml:3-4, 207`).
- **Curves and Jacobians.** A curve is its function field, and a place is a valuation subring `w:B->bool` (`FLT/curveplace.ml:56`). The Jacobian is a `quotient_group` of the `free_abelian_group` on places (`FLT/curvedivisor.ml:58`).
- **"Modular".** This is defined concretely: there is a normalized weight-2 eigenform on Gamma_0(N) whose q-coefficients equal `ec_ap w p`, the trace computed over `integer_mod_ring p` (`FLT/mfnotions.ml:29-41`, `FLT/ecnotions.ml:40`).

How the development copes with dependent-type-like needs:

- **Indices are plain arguments.** The level `N:num`, the weight `k:int`, and Z/n as `integer_mod_ring n` (a ring on `int`) are all ordinary arguments, so no type depends on a number. Rank lives in a type variable (`R^N^N`, `int^2^2`).
- **Quotients are sets of representatives** inside ordinary types. Fraction-field elements are `(A#A)->bool`, and adic completions are sequences of cosets `num->A->bool`. This builds types such as `((num->A->bool)#(num->A->bool)->bool)^2^2` (matrices over a completed field, `FLT/basechangeinert.ml:2949`) and `((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool` (classes of J_0(n), `FLT/mg_ribet_jzero.ml:137`). There are 407 `new_type_abbrev`s naming such types.
- **"A structure on some type" is handled by fixing a large type and proving a transport lemma.**
    - `flat_galois_module` puts its Hopf algebra on `(num->A) ring` (`FLT/finflat.ml:7589`). `FLAT_GALOIS_MODULE_ANY_TYPE` (`FLT/finflat.ml:7600`) transports one from any type `B` by a cardinality argument.
    - The algebraic closure of Q is a field on `(real#num)ring` (`QBAR_SETTING_EXISTS`, `FLT/qbarclosure.ml:59`).

## 2. Searching for an encoded calculus

**Negative results.** All `.ml` files of the repository were searched, case-insensitively, for:

- Lean and Mathlib: `lean`, `lean4`, `mathlib`, `.lean`.
- Logic terms: `calculus of inductive|constructions`, `universe`, `type theory`, `dependent type`, `typing judg/judgment`, `proof term`, `de bruijn`, `emulat`, `deep(ly) embed`.
- Lean syntax: `:= by`, `simp only`, `sorry`, `namespace`, `@[simp]`, `Type u`, `Prop`.
- Mathlib names: `Finset`, `ZMod`, `IsUnit`, `WeierstrassCurve`, `FreyPackage`, `CerednikDrinfeld`.
- Any non-ASCII character.

Every search gave 0 real hits. The only matches were false positives:

- `"cic"` as a tactic label.
- "a port of HOL Light's Examples/pell.ml".
- "Prop. 5" in citations.

Other checks:

- There are no `new_axiom`, `mk_thm`, `CHEAT_TAC` or `Obj.magic`.
- The six `define_type`s are an enumeration, the Kodaira symbols, and two tiny polynomial-formula syntaxes for the MRDP/Hilbert's-10th material (`Elliptic/mrdp.ml:50,63`; `Elliptic/nfdioph.ml:1476,1479`). According to `doc/LAYOUT.md`, the top theorem does not reach these.
- There is no type of terms with binders, no typing relation, and no soundness theorem for any object logic.

**The caveat.** The negative searches for "Lean" do not settle the question of provenance. The documentation says the Lean labels were removed from comments on purpose (`doc/DIFFERENCES.md:92-94`), and that "part of this proof was ported" from "Fermat's Last Theorem in Lean 4" (`README.md:89`, `doc/PROOF.md:21`). Traces remain in names:

- `EXISTS_ISNORMOF_OF_NOT_ISSQUARE_DISCR_OF_RAMIFICATIONIDX_EQ_ONE` (`FLT/basechangeinert.ml:2947`).
- `is_localized_module`, whose three clauses match those of Mathlib's `IsLocalizedModule` (`FLT/iharalocal.ml:27`).
- `FINRANK` in 41 theorem names and `ZMOD` in 18.

Each of these is stated with HOL constants (`number_field`, `ring_of_integers`, `galois_group`, carrier-set modules `B group#(A->B->B)`) and proved with an ordinary tactic script.

The docs give the extent of the porting (`doc/DIFFERENCES.md` §2):

- 1,185 of 2,834 files (1.47M of 4.06M lines) were "written against the Lean proof".
- 989 of 50,132 theorems had a Lean label directly in front of them.

Large parts take routes the Lean proof does not:

- no schemes (none of the 3,158 constants is named scheme, sheaf, Neron, and so on);
- no Cerednik–Drinfeld or Shimura curves;
- no universal deformation rings;
- no GL3 base change.

A mechanical emulation of the Lean proof could not take different routes.

## 3. What the proofs look like

The proofs are ordinary HOL Light tactic scripts. Counts over 2,834 files and 4,057,214 lines:

| Item | Count |
|---|---|
| Top-level `let NAME = prove(...)` theorems (docs say 50,132) | about 49,800 |
| `prove` calls in all, including local lemmas inside ML functions | 61,399 |
| `new_definition` | 2,548 |
| `define` | 209 |
| `new_inductive_definition` | 9 |
| `new_recursive_definition` | 5 |
| `new_specification` | 3 |
| `new_axiom` | 0 |

- **Proof length.** The median proof is 30 lines and 90% are at most 135 lines. 333 proofs are at least 500 lines; the longest is 3,512 (`LOCAL_BRAUER_INVARIANTS_RESTRICTION`).
- **Most-used tactics.** ASM_REWRITE_TAC 226k, MP_TAC 217k, REWRITE_TAC 187k, MATCH_MP_TAC 151k, ASM_SIMP_TAC 134k.
- **Automation.** ASM_SMT_TAC 24k, which is HOL Light's own `smt.ml`, a derived rule whose result is re-derived by primitive inference. Also ASM_MESON_TAC 16k and SET_TAC 9k.
- **Style.** The tactic vocabulary is HOL Light's own. Compared with HOL Light's library, per thousand lines this development uses labelled assumptions (LABEL_TAC, USE_THEN) about 7–10 times as often, and MESON and SET_TAC 3–5 times less. That is a more explicit, step-by-step style.
- **Metaprogramming.** In places, statements are built from strings in OCaml (`mlrep_reduced_tq_stm`, `FLT/ml_aut_repchi.ml:2435`). This is ordinary LCF-style programming; every theorem still comes from `prove`.

A typical deep-ish proof is the Sturm bound (`FLT/mf_gamma0.ml:491`):

```
let STURM_GAMMA0 = prove
 (`!N k f. ~(N = 0) /\ modular_form k (congruence_subgroup_0 N) f /\
     (!n. 12 * n <= CARD (group_cosets modular_group (congruence_subgroup_0 N)) * k
          ==> qcoefficient (&1) f n = Cx(&0))
     ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ...
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `m:num`]
    QEXPANSION_ORDER_BOUND) THEN ...
```

Another example is `ST3_STEP_THREE` (Mazur's step three, `FLT/mg_step_three.ml:132`), which is stated over `ec_group (k, ring_of_int k A1, ...)` and `galois_group(subfield_generated k {},k) I`.

## 4. Architecture and provenance

- **The final theorem.** `FERMAT_LAST_THEOREM` (`FLT/fermat_last_theorem.ml:61`) states `!n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0) ==> ~(x EXP n + y EXP n = z EXP n)` over `num`. Its proof is 14 lines, using exponent 4, exponent 3, or a prime p ≥ 5.
- **Narrower than Wiles.** Modularity is proved only for semistable curves with a_3 = 0 and a_5 = ±2 (`doc/PROOF.md` §3).
- **Size.** 4.68M lines are loaded in all, and the top theorem depends on 3.71M of them.

The main chain for p ≥ 5 (`FLT/fermat_reduction_sqf.ml:447-496`):

1. A counterexample gives a `frey_package`.
2. The Frey curve is modular (`EC_SEMISTABLE_MODULAR_SQF`):
    - Langlands–Tunnell at 3 (`ML_H_LT_SQF_JOIN`);
    - modularity lifting at 3 and at 5, using rings generated by traces rather than universal deformation rings (`ML_H_ML3_SQF`, `ML_H_ML_SQF`);
    - the 3–5 switch.
3. The p-torsion is irreducible (`MAZUR_FREY_SMALL` for p ≤ 13, `MAZUR_FREY_OF_STEP_THREE` above that).
4. Level lowering gives a nonzero weight-2 cusp form on Gamma_0(2) (`MG_H_RIBET`).
5. There is none (`S2_GAMMA0_2`).

Provenance:

- `LICENSE` reads "(c) Copyright, John Harrison 2026".
- The upstream history is one squashed commit, "Fermat's Last Theorem in HOL Light" (3bce51c, 13 Dec 2026), plus three commits for documentation and holtrace.
- The README does not say how the code was written.

The `holtrace/` directory is an independent re-check using D. J. Bernstein's HOLTrace. The proof is loaded once and every kernel inference is recorded, cut into 20 segments (6.4 GB, 207,528,356 inferences). According to `holtrace/README.md`:

- HOLTrace's C checker, written independently of HOL Light, verified all 20 segments;
- a replay through an unmodified HOL Light kernel gave `FLT hypotheses=0 statement_equal=true` with exactly the three axioms (`holtrace/README.md:274-280`);
- a Python link check also accepted the segments.

## 5. Conclusion

The development is native simple type theory, not an emulation; the Lean proof shaped many statements and names but none of the logic.

**Verified by reading the source:**

- The objects are defined natively: carrier-set structures over polymorphic types, HOL functions, `dimindex` for rank, quotients as sets, and transport to fixed large types.
- The proofs are ordinary HOL Light tactic scripts.
- There is no datatype or semantics for any foreign logic, and there are no axioms.

**What should convince a sceptic:**

- Emulating Lean would require an object-language type of terms with typing rules and a soundness bridge back to HOL. None exists.
- The theorems along the main chain are about HOL-native objects such as `cusp_form 2 (congruence_subgroup_0 2) f` with `f:complex->complex`.
- Large parts take routes the Lean proof does not.

**What does not fit, or could not be determined:**

- The Lean influence is real: statements and names were ported for roughly a third of the lines, and the Lean labels were stripped from the comments.
- The Lean proof is not in the repository, so the claims about it are unchecked.
- The sources do not show how 4M lines and about 50k theorems were produced (by hand or with automated assistance).
- The "native" encoding has costs of its own: deeply nested types, statement constants, 407 type abbreviations.
- Neither HOL Light nor HOLTrace was run for this report; the results in section 4 are as the README reports them.

## Appendix: key citations

Fermat paths link to [hol-light-family/Fermat](https://github.com/hol-light-family/Fermat) at commit a447aa4; HOL Light paths are at HOL Light commit 18bf208.

| Source | What it shows |
|---|---|
| HOL Light `Library/ringtheory.ml:16-37` | HOL Light's `A ring` type (carrier + ops) |
| HOL Light `Library/ringtheory.ml:14044, :22169` | `fraction_ring`; `integer_mod_ring n` on `int` |
| HOL Light `Library/galois.ml:23` | `galois_group` as automorphisms `B->B` |
| HOL Light `smt.ml:1873-1875` | `SMT_TAC` / `ASM_SMT_TAC` (HOL Light derived rule) |
| [FLT/fermat_last_theorem.ml:61](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/fermat_last_theorem.ml#L61) | `FERMAT_LAST_THEOREM` and its 14-line proof |
| [FLT/fermat_reduction_sqf.ml:269, 447, 475](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/fermat_reduction_sqf.ml#L269) | modularity; `FREY_PACKAGE_IMPOSSIBLE_SQF`; `FERMAT_PRIME_EXPONENT_SQF` |
| [Elliptic/freypkg.ml:44, 56](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/Elliptic/freypkg.ml#L44) | `frey_package`, `frey_curve_int` |
| [Elliptic/ecgroup.ml:49, 159](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/Elliptic/ecgroup.ml#L49) | `ec_points`, `ec_group` |
| [Modular/modular_forms.ml:333, 342](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/Modular/modular_forms.ml#L333) | `modular_forms`, `cusp_forms` as function sets |
| [Library/matrix_groups.ml:348, 1328](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/Library/matrix_groups.ml#L348) | `general_linear_group` on `A^N^N`; `congruence_subgroup_0` |
| [FLT/galrep.ml:1-5, 142, 207](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/galrep.ml#L1) | Galois reps `(B->B)->R^N^N`, rank via `dimindex` |
| [FLT/curveplace.ml:56](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/curveplace.ml#L56); [FLT/curvedivisor.ml:58](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/curvedivisor.ml#L58) | places as valuation rings; `curve_pic0` quotient group |
| [FLT/mfnotions.ml:29-41](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/mfnotions.ml#L29); [FLT/ecnotions.ml:40](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/ecnotions.ml#L40) | definition of "modular"; `ec_ap` |
| [FLT/finflat.ml:7589, 7600](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/finflat.ml#L7589) | `flat_galois_module` on `(num->A) ring`; transport lemma |
| [FLT/qbarclosure.ml:27, 59](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/qbarclosure.ml#L27) | `qbar_setting`; Qbar exists on `(real#num)ring` |
| [FLT/mg_ribet_jzero.ml:137](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/mg_ribet_jzero.ml#L137); [FLT/mf_group.ml:50](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/mf_group.ml#L50) | nested type for J_0 classes; `mat2 = int^2^2` |
| [FLT/basechangeinert.ml:2947](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/basechangeinert.ml#L2947) | Lean-style name, native HOL statement and proof |
| [FLT/iharalocal.ml:27](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/iharalocal.ml#L27) | `is_localized_module` (Mathlib concept, HOL encoding) |
| [FLT/ml_aut_repchi.ml:2435](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/ml_aut_repchi.ml#L2435) | OCaml-built statement term (`_stm`) |
| [FLT/mf_gamma0.ml:491, 666](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/mf_gamma0.ml#L491) | `STURM_GAMMA0`; `S2_GAMMA0_2` |
| [FLT/mg_step_three.ml:132](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/FLT/mg_step_three.ml#L132) | `ST3_STEP_THREE` (Mazur step three) |
| [Elliptic/mrdp.ml:50, 63](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/Elliptic/mrdp.ml#L50); [Elliptic/nfdioph.ml:1476, 1479](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/Elliptic/nfdioph.ml#L1476) | the only syntax datatypes (Diophantine formulas) |
| [README.md:89, 115-117, 119-127](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/README.md#L89) | "ported" from Lean 4; sizes; holtrace summary |
| [doc/PROOF.md:21-25](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/doc/PROOF.md#L21) | Lean proof described; "files ... do not name it" |
| [doc/DIFFERENCES.md:88-119, 140-141](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/doc/DIFFERENCES.md#L88) | labels removed; 1,185/2,834 files counted; no schemes |
| [doc/LAYOUT.md (§1)](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/doc/LAYOUT.md) | 1,229 FLT files pruned; MRDP files not reached |
| [holtrace/README.md:206, 274-280, 293](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/holtrace/README.md#L206) | 207.5M inferences; replay: 0 hypotheses, 3 axioms |
| [LICENSE:3](https://github.com/hol-light-family/Fermat/blob/a447aa43e40b05068df797862f6ede2061a26f23/LICENSE#L3) | copyright John Harrison 2026 |
