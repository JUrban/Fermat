(* ========================================================================= *)
(* Fourier coefficients of a weight 2 cusp form of level Gamma0(N) and       *)
(* traces of Frobenius of an elliptic curve: if a Hecke eigensystem chi      *)
(* (an eigenform g) and an elliptic curve E = (A1,A2,A3,A4,A6) have          *)
(* Galois representations r on the same coefficient ring O whose             *)
(* Frobenius characteristic polynomials are X^2 - a X + l with               *)
(* a = iota(chi(T_l)) and with a = ec_ap E l, then the l-th q-coefficient    *)
(* of g is ec_ap E l at every good prime l (not dividing N, not in S).       *)
(*                                                                           *)
(*   VALUATION_LIES_OVER_EXISTS (helper)                                     *)
(*   CUSP_FORM_QCOEFF_EQ_EC_AP_FROBENIUS_CHARPOLY                            *)
(*     (Qbar is an algebraically closed field L of characteristic 0, Galois  *)
(*     over its prime field).                                                *)
(*                                                                           *)
(* Proof: a lying-over valuation (VALUATION_SUBRING_DOMINATES) and a         *)
(* Frobenius element (IS_FROBENIUS_AT_EXISTS) at l; evaluating both          *)
(* characteristic polynomials at 1 gives iota(chi(T_l)) = a; iota is         *)
(* injective on the image of chi, which contains the integers.               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "Library/matrix_groups.ml";;
needs "FLT/galrep.ml";;
needs "FLT/ecnotions.ml";;
needs "FLT/mf_forms.ml";;
needs "FLT/mf_heckealgebra.ml";;

(* Helper: every prime has a lying-over valuation in a field of          *)
(* characteristic 0 (VALUATION_SUBRING_DOMINATES over the image of Z).   *)

let VALUATION_LIES_OVER_EXISTS = prove
 (`!(L:B ring) l.
        field L /\ ring_char L = 0 /\ prime l
        ==> ?v m. valuation_lies_over L (v,m) l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `prime_ideal integer_ring {n:int | &l divides n}`
  ASSUME_TAC THENL
   [REWRITE_TAC[prime_ideal; proper_ideal; ring_ideal; INTEGER_RING;
                IN_UNIV; SUBSET_UNIV; IN_ELIM_THM; EXTENSION;
                NOT_FORALL_THM] THEN
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC INTEGER_RULE) THEN
    REWRITE_TAC[PSUBSET; SUBSET_UNIV; EXTENSION; IN_UNIV; IN_ELIM_THM;
                NOT_FORALL_THM] THEN
    EXISTS_TAC `&1:int` THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPEC `L:B ring` RING_MONOMORPHISM_INTEGER_RING_OF_INT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM RING_ISOMORPHISM_ONTO_IMAGE] THEN
  ABBREV_TAC `a = ring_image(integer_ring,L) (ring_of_int L:int->B)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `subring_generated L (a:B->bool)`;
                 `ring_of_int L:int->B`; `{n:int | &l divides n}`]
         PRIME_IDEAL_ISOMORPHIC_IMAGE_EQ) THEN
  ASM_REWRITE_TAC[INTEGER_RING; SUBSET_UNIV] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `a:B->bool`;
                 `IMAGE (ring_of_int L:int->B) {n:int | &l divides n}`]
         VALUATION_SUBRING_DOMINATES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN
    MATCH_MP_TAC SUBRING_RING_IMAGE THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  REWRITE_TAC[valuation_lies_over] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:B->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:B->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (SET_RULE
   `(a:B->bool) INTER m = p ==> p SUBSET m`)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONV_TAC INTEGER_RULE);;
