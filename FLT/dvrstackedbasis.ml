(* ========================================================================= *)
(* Stacked bases for submodules of finite free modules over a DVR: a         *)
(* submodule N of span b (b finite, independent) containing t^n span b,      *)
(* t irreducible, has a basis f of span b with exponents k such that the     *)
(* t^(k x) x (x IN f) are a basis of N; the variant with a given             *)
(* element u of N outside t span b in the basis with exponent 0; finite      *)
(* separating families of functionals (no new definitions).                  *)
(* The full-rank hypothesis (t^n span b SUBSET N) is assumed; the general    *)
(* form (any submodule N, a basis of N given by a subset of f) needs a       *)
(* separate rank and content argument, so it is not done here.               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 9 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Library/pidmodules.ml";;
needs "ANT/dedekind_struct.ml";;
type_invention_error := true;;

let dvrstackedbasis_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An element of the span of a finite set is a linear combination of it.     *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_FINITE_COMBINATION = prove
 (`!r G (e:A->B->B) b x.
        module r (G,e) /\ FINITE b /\ b SUBSET group_carrier G /\
        x IN module_span r (G,e) b
        ==> ?c. (!v. v IN b ==> c v IN ring_carrier r) /\
                x = group_sum G b (\v. e (c v) v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abelian_group (G:B group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[module_def]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier r /\ x IN group_carrier G
          ==> (e:A->B->B) a x IN group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[module_def]; ALL_TAC] THEN
  SPEC_TAC(`x:B`,`x:B`) THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  SPEC_TAC(`b:B->bool`,`b:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `(\v. ring_0 r):B->A` THEN
    REWRITE_TAC[NOT_IN_EMPTY; GROUP_SUM_CLAUSES_EXISTS] THEN
    SUBGOAL_THEN `module_span r (G,e:A->B->B) {} SUBSET {group_id G}`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w:B`; `s:B->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `a:A`; `y:B`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\v:B. if v = w then a else (c:B->A) v` THEN
  CONJ_TAC THENL [REWRITE_TAC[IN_INSERT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT] THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Stacked bases over a DVR with a given element u of N, not t times an      *)
(* element of span b, in the basis with exponent 0.                          *)
(* ------------------------------------------------------------------------- *)

the_interface := dvrstackedbasis_saved_interface;;
