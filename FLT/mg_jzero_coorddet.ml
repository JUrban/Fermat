(* ========================================================================= *)
(* The determinant of a Frobenius element on the rational Tate module of     *)
(* J_0(N), at a prime that does not divide the level.                        *)
(*                                                                           *)
(* Let k be an algebraically closed field, algebraic over the rationals, p a *)
(* prime, {b0,b1} a basis of the rational Tate module of J_0(N) at p over    *)
(* its rational Hecke algebra, and sg a Frobenius element at a prime l that  *)
(* divides neither N nor p, with sg b0 = a b0 + c b1 and sg b1 = b b0 +      *)
(* d b1. Then a d - b c = l in the algebra                                   *)
(* (COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JZERO_OF_NOT_DVD).            *)
(*                                                                           *)
(* J_0(N) is the Jacobian of the curve of level Gamma_H(N) for the subgroup  *)
(* H of all units modulo N (FLT/mg_bridge_hecke.ml), its rational Hecke      *)
(* algebra is the algebra of the operators of that level                     *)
(* (FLT/mg_bridge_algebra.ml), and the diamond operators of that level       *)
(* are the identity. So the statement is the case H = all units of the       *)
(* determinant twisted by the diamond operator on J_H(N)                     *)
(* (FLT/mg_pair_det_end.ml).                                                 *)
(*                                                                           *)
(* The identity of the rational Hecke algebra of a module over hecke_alg     *)
(* is the identity map of the rational Tate module                           *)
(* (RATIONAL_HECKE_ALGEBRA_RING_1).                                          *)
(* No new definitions.                                                       *)
(* ========================================================================= *)

let mg_jzero_coorddet_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_bridge_algebra.ml";;
type_invention_error := false;;
needs "FLT/mg_pair_det_end.ml";;

let mg_jzero_coorddet_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The identity of the rational Hecke algebra.                               *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HECKE_ALGEBRA_RING_1 = prove
 (`!(G:A group) p (e:((num->num)->int)->A->A).
        prime p /\ module hecke_alg (G,e)
        ==> ring_1 (rational_hecke_algebra G p e) =
            RESTRICTION (group_carrier (FST (rational_tate_module G p)))
                        (\y. y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rational_hecke_algebra;
              COHCARRIER_HECKEDATA_OP_SUBALGEBRA_EXPAND] THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `e:((num->num)->int)->A->A`]
    RATIONAL_HECKE_REP_ENDOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `FST(rational_tate_module (G:A group) p)`;
    `SND(rational_tate_module (G:A group) p)`;
    `IMAGE (rational_hecke_rep (e:((num->num)->int)->A->A))
           (ring_carrier hecke_alg)`]
   MODULE_BICOMMUTANT_FAMILY) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The determinant at a prime that does not divide the level.                *)
(* ------------------------------------------------------------------------- *)

let COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JZERO_OF_NOT_DVD = prove
 (`!(k:B ring) (h:real->B) (N:num) (p:num) b0 b1 (l:num) v m sg a b c d.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    (!q. prime q ==> hecke_inputs_along k h N q) /\
    hecke_operators_commute_bar k h N /\
    ~(b0 = b1) /\
    module_basis
     (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N))
     (FST(rational_tate_module (jzero k h N) p),(\t y. t y)) {b0,b1} /\
    prime l /\ ~(l = p) /\ ~(l divides N) /\
    valuation_lies_over k (v,m) l /\
    is_frobenius_at (rational_field,k) h (v,m) l sg /\
    a IN ring_carrier
          (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N)) /\
    b IN ring_carrier
          (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N)) /\
    c IN ring_carrier
          (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N)) /\
    d IN ring_carrier
          (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N)) /\
    rational_galois_rep
      (\s. IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) s)))) sg b0 =
    group_mul (FST(rational_tate_module (jzero k h N) p)) (a b0) (c b1) /\
    rational_galois_rep
      (\s. IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) s)))) sg b1 =
    group_mul (FST(rational_tate_module (jzero k h N) p)) (b b0) (d b1)
    ==> ring_sub
          (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N))
          (ring_mul
            (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N))
            a d)
          (ring_mul
            (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N))
            b c) =
        ring_of_num
          (rational_hecke_algebra (jzero k h N) p (hecke_module_bar k h N))
          l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sg IN group_carrier(galois_group (rational_field,k) (h:real->B))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [is_frobenius_at]) THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) (h:real->B) N`; `p:num`;
    `hecke_module_bar (k:B ring) (h:real->B) N`]
   RATIONAL_HECKE_ALGEBRA_RING_1) THEN
  ASM_SIMP_TAC[MODULE_HECKE_MODULE_BAR] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC_ALL(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `{x:int | coprime(x,&N)}`; `p:num`;
    `{}:num->bool`]
   DIAMOND_MUL_COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JH)) THEN
  ASM_SIMP_TAC[CB1_PIC0_UNITS; CB1_ALGEBRA_UNITS; CB1_UNITS; FINITE_EMPTY;
               NOT_IN_EMPTY; HECKE_DIAMOND_INPUTS_H_ALL] THEN
  ASM_SIMP_TAC[gen_op_h; DIAMOND_H_BAR_UNITS; ETA_AX] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_SUB; RING_MUL]);;

the_interface := mg_jzero_coorddet_saved_interface;;
type_invention_error := mg_jzero_coorddet_saved_tie;;
