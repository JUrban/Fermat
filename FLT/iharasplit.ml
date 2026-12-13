(* ========================================================================= *)
(* Idempotent splittings of finite algebras. A finite algebra B over a       *)
(* noetherian ring O, complete for a maximal ideal m, has an idempotent      *)
(* splitting: one idempotent for each maximal ideal of B, orthogonal,        *)
(* summing to 1, each outside its own maximal ideal and inside the others.   *)
(* The idempotent of a maximal ideal is unique and has an index in every     *)
(* splitting. Over a ring O that is precomplete for an ideal j, every        *)
(* finitely generated O-module is precomplete for j. The file needs          *)
(* FLT/iharacorner.ml and Algebra/completelocal.ml.                          *)
(*                                                                           *)
(*   IHARA_EXISTS_IDEMPOTENT_SPLITTING_OF_FINITE: the splitting.             *)
(*                                                                           *)
(*   IHARA_IDEMPOTENT_OF_MAXIMAL_UNIQUE,                                     *)
(*   IHARA_EXISTS_IDEMPOTENT_OF_MAXIMAL and                                  *)
(*   IHARA_IDEMPOTENT_SPLITTING_INDEX_OF_MAXIMAL: the idempotent of a        *)
(*   maximal ideal.                                                          *)
(*                                                                           *)
(*   IHARA_PRECOMPLETE_OF_FINITE: precompleteness.                           *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

needs "FLT/iharacorner.ml";;
needs "Algebra/completelocal.ml";;

(* ------------------------------------------------------------------------- *)
(* The splitting (IHARA_EXISTS_IDEMPOTENT_SPLITTING_OF_FINITE).              *)
(* FINITE_ALGEBRA_COMPLETE_LOCAL_IDEMPOTENTS (Algebra/completelocal.ml)      *)
(* gives finitely many maximal ideals n of B with idempotents f n,           *)
(* orthogonal, summing to 1, and f n in n' exactly when n is not n'; an      *)
(* enumeration of the maximal ideals by the numbers below their number       *)
(* (HAS_SIZE_INDEX) turns them into an ihara_idempotent_splitting.           *)
(* ------------------------------------------------------------------------- *)

let IHARA_EXISTS_IDEMPOTENT_SPLITTING_OF_FINITE = prove
 (`!(r:A ring) (b:B ring) h m.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        finite_algebra (r,b) h
        ==> ?n e mb. ihara_idempotent_splitting b n e mb`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_ALGEBRA_COMPLETE_LOCAL_IDEMPOTENTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `f:(B->bool)->B` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`{n:B->bool | maximal_ideal b n}`;
                 `CARD {n:B->bool | maximal_ideal b n}`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `mb:num->B->bool` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `!i j. i < CARD {n:B->bool | maximal_ideal b n} /\
          j < CARD {n:B->bool | maximal_ideal b n} /\
          (mb:num->B->bool) i = mb j
          ==> i = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(mb:num->B->bool) j` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "?!")) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`CARD {n:B->bool | maximal_ideal b n}`;
    `(f:(B->bool)->B) o (mb:num->B->bool)`; `mb:num->B->bool`] THEN
  REWRITE_TAC[ihara_idempotent_splitting; o_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    MP_TAC(ISPECL [`b:B ring`; `mb:num->B->bool`; `f:(B->bool)->B`;
                   `{i:num | i < CARD {n:B->bool | maximal_ideal b n}}`]
      RING_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `IMAGE (mb:num->B->bool) {i | i < CARD {n:B->bool | maximal_ideal b n}} =
      {n | maximal_ideal b n}`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `J:B->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 SUBST1_TAC
        ASSUME_TAC)) THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN ASM_MESON_TAC[]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `J:B->bool` THEN DISCH_TAC THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]]);;
