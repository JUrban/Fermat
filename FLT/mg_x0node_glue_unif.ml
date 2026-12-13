(* ========================================================================= *)
(* A surjective homomorphism of a valuation ring onto a field, and a         *)
(* uniformizer of the coefficient ring over the prime field.                 *)
(*                                                                           *)
(* Let v be a valuation subring of a field k0 and red a ring homomorphism of *)
(* v ONTO a field k.                                                         *)
(*   VALUATION_SUBRING_SURJECTIVE_KERNEL  the kernel of red is the set of    *)
(*       nonunits of v: red c = 0 iff c = 0 or 1/c is not in v;              *)
(*   VALUATION_SUBRING_SURJECTIVE_KERNEL_NONUNITS  the same with the units   *)
(*       of the ring v;                                                      *)
(*   COEFF_SUBRING_PRIME_SUBFIELD_RED_UNIFORMIZER  if k0 has characteristic  *)
(*       0 and k has prime characteristic, the coefficient ring of v over    *)
(*       the prime field of k0, a number field, has an element vpi whose     *)
(*       multiples are the kernel of red on it.                              *)
(* Proofs: if c is a nonunit of v and red c is not 0, choose b in v with     *)
(* red b = 1/red c; then b c is a nonunit, 1 - b c is a unit of v            *)
(* (VALUATION_SUBRING_NONUNIT_CLAUSES) and red(1 - b c) = 0, but a unit is   *)
(* not in the kernel. The third statement is                                 *)
(* COEFF_SUBRING_EXISTS_RED_UNIFORMIZER at the prime field                   *)
(* (NUMBER_FIELD_PRIME_SUBFIELD).                                            *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)
let mg_x0node_glue_unif_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_node_annulus.ml";;
type_invention_error := false;;
needs "FLT/nodecoeffuniformizer.ml";;
type_invention_error := true;;

let mg_x0node_glue_unif_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The kernel of a surjective homomorphism of a valuation ring onto a field  *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_SURJECTIVE_KERNEL = prove
 (`!(k0:B ring) v (k:A ring) (red:B->A).
     valuation_subring k0 v /\ field k /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     IMAGE red v = ring_carrier k
     ==> !c. c IN v
             ==> (red c = ring_0 k <=>
                  c = ring_0 k0 \/ ~(ring_inv k0 c IN v))`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs fk hr sur" THEN
  USE_THEN "vs" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated (k0:B ring) v) = v`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN v ==> (red:B->A) x IN ring_carrier k`
  (LABEL_TAC "hc") THENL
   [USE_THEN "sur" (SUBST1_TAC o SYM) THEN SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  USE_THEN "hr" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN INTRO_TAC "h0 h1 hn ha hm" THEN
  SUBGOAL_THEN `~(ring_1 (k:A ring) = ring_0 k)` (LABEL_TAC "nt") THENL
   [MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier k0` (LABEL_TAC "vc") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  (* A unit of v is not in the kernel.                                       *)
  SUBGOAL_THEN
   `!u:B. u IN v /\ ~(u = ring_0 k0) /\ ring_inv k0 u IN v
          ==> ~((red:B->A) u = ring_0 k)`
  (LABEL_TAC "unit") THENL
   [X_GEN_TAC `u:B` THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "ru") THEN
    USE_THEN "hm" (MP_TAC o SPECL [`u:B`; `ring_inv k0 u:B`]) THEN
    SUBGOAL_THEN `ring_mul k0 u (ring_inv k0 u):B = ring_1 k0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "ru" SUBST1_TAC THEN USE_THEN "h1" SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  X_GEN_TAC `c:B` THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    ASM_CASES_TAC `c:B = ring_0 k0` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN USE_THEN "unit" (MP_TAC o SPEC `c:B`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [USE_THEN "h0" ACCEPT_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `(red:B->A) c = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  (* b in v with red b = 1 / red c                                           *)
  SUBGOAL_THEN `?b:B. b IN v /\ (red:B->A) b = ring_inv k (red c)`
  (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `ring_inv k ((red:B->A) c) IN IMAGE red v` MP_TAC THENL
     [USE_THEN "sur" SUBST1_TAC THEN MATCH_MP_TAC RING_INV THEN
      USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 k0 IN v /\ ring_mul k0 b c IN v /\
    ring_neg k0 (ring_mul k0 b c) IN (v:B->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_1; IN_SUBRING_NEG; IN_SUBRING_MUL]; ALL_TAC] THEN
  (* b c is a nonunit of v, so 1 - b c is a unit                             *)
  USE_THEN "vs" (fun th ->
    let c2,c3 = CONJ_PAIR(CONJUNCT2
      (MATCH_MP VALUATION_SUBRING_NONUNIT_CLAUSES th)) in
    MP_TAC(SPECL [`ring_1 k0:B`; `ring_mul k0 b c:B`] c3) THEN
    MP_TAC(SPECL [`b:B`; `c:B`] c2)) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "mn")]) THEN
  (ANTS_TAC THENL
    [ASM_SIMP_TAC[RING_INV_1; FIELD_NONTRIVIAL]; ALL_TAC]) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(red:B->A) (ring_sub k0 (ring_1 k0) (ring_mul k0 b c)) = ring_0 k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_sub] THEN
    ASM_SIMP_TAC[FIELD_MUL_LINV; RING_ADD_RNEG; RING_1];
    ALL_TAC] THEN
  USE_THEN "unit" (MP_TAC o
    SPEC `ring_sub k0 (ring_1 k0) (ring_mul k0 b c):B`) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_SUB]; ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_glue_unif_saved_interface;;
type_invention_error := mg_x0node_glue_unif_saved_tie;;
