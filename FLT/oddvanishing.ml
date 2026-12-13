(* ========================================================================= *)
(* Odd vanishing at a prime (V0 and V1).                                     *)
(*                                                                           *)
(* For a number field k and a nonzero prime p of its integers, a function f  *)
(* on GL_2 of the adeles of k is odd at p when it vanishes wherever the      *)
(* p-adic valuation of the determinant is even. Over an extension l of k     *)
(* along h, semilocal_det_order is the p-adic valuation of the idelic norm   *)
(* of the determinant of g in GL_2 of the adeles of l, and a function on     *)
(* GL_2 of the adeles of l is odd above p when it vanishes wherever that     *)
(* order is even. V0: the order as a sum over the primes of l above p        *)
(* weighted by residue degrees, its additivity, its value on scalar          *)
(* matrices and on global points. V1: the central and unipotent parts of     *)
(* the adelic kernel of a function odd at p vanish.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 13 theorems of this file are kept.   *)

needs "Multivariate/measure.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/complexes.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/adele_basechange.ml";;
needs "FLT/semilocal_ideles.ml";;
needs "FLT/adelickernel.ml";;

(* ------------------------------------------------------------------------- *)
(* Helpers on adele units, determinants and the idelic norm.                 *)
(* ------------------------------------------------------------------------- *)

let ADELE_RING_MUL_SND = prove
 (`!(l:B ring) (x:((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)#(num->B->bool)->bool)) y.
        SND(ring_mul (adele_ring l) x y) =
        ring_mul (finite_adele_ring (ring_of_integers l)) (SND x) (SND y)`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING]);;

let FINITE_ADELE_UNIT_COMPONENT_NONZERO = prove
 (`!(r:A ring) (P:A->bool) (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_unit (finite_adele_ring r) a
        ==> ~(a P = ring_0(fraction_ring(adic_completion_ring r P)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING] THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~trivial_ring(fraction_ring(adic_completion_ring (r:A ring) P))`
  MP_TAC THENL
   [ASM_SMT_TAC[FIELD_IMP_NONTRIVIAL_RING; FRACTION_FIELD;
                  DEDEKIND_IMP_INTEGRAL_DOMAIN];
    MESON_TAC[RING_UNIT_0]]);;

(* ------------------------------------------------------------------------- *)
(* Squares of adele units and conjugated scalar determinants.                *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL_CONJ_SCALAR_DET = prove
 (`!(k:A ring) (x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
    (c:A^2^2) z.
        number_field k /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        c IN group_carrier(general_linear_group k) /\
        ring_unit (adele_ring k) z
        ==> ring_matrix_det (adele_ring k)
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k)
                 (group_inv (general_linear_group(adele_ring k)) x)
                 (ring_matrix_map (adele_map k) c))
               (ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) x)) =
            ring_mul (adele_ring k) (adele_map k (ring_matrix_det k c))
             (ring_mul (adele_ring k) z z)`,
  let lemma = prove
   (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_mul r a d = ring_1 r
        ==> ring_mul r (ring_mul r a b) (ring_mul r c d) = ring_mul r b c`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) then CONJUNCTS_THEN ASSUME_TAC th else NO_TAC)) THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k) (ring_matrix_map (adele_map k) (c:A^2^2)) /\
    ring_matrix_det (adele_ring k) (ring_matrix_map (adele_map k) c) =
    adele_map k (ring_matrix_det k c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `k:A ring`;
      MATCH_MP_TAC RING_MATRIX_DET_MAP] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_INV;
               RING_MATRIX_MAP; RING_MATRIX_SCALAR; RING_MATRIX_DET_INV;
               RING_MATRIX_DET_SCALAR;
               RING_UNIT_IN_CARRIER; DIMINDEX_2; RING_POW_2] THEN
  MATCH_MP_TAC lemma THEN
  ASM_SIMP_TAC[RING_MUL_LINV; RING_INV; RING_MUL; RING_UNIT_IN_CARRIER] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MATRIX_DET;
                RING_UNIT_IN_CARRIER]);;
