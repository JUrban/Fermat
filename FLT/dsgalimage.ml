(* ========================================================================= *)
(* Frobenius elements over an algebraic closure of the rationals: an         *)
(* algebraically closed field k of characteristic zero that is Galois over   *)
(* its prime field has, for every prime p, a valuation subring lying over p  *)
(* and a Frobenius element at it (the valuation lies-over existence is a     *)
(* local copy, as in mf_heckeqcoeffap.ml). One theorem.                      *)
(* ========================================================================= *)

needs "FLT/galrep.ml";;

(* ------------------------------------------------------------------------- *)
(* An algebraically closed field k of characteristic zero, Galois over its   *)
(* prime field, has for every prime p a valuation subring v of k with a      *)
(* maximal ideal m lying over p, and a Frobenius element f at (v,m) over p.  *)
(* ------------------------------------------------------------------------- *)

let QBAR_VALUATION_LIES_OVER_FROBENIUS_EXISTS =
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
    DISCH_THEN MATCH_MP_TAC THEN CONV_TAC INTEGER_RULE) in
  prove
 (`!(k:A ring) (p:num).
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        prime p
        ==> ?v m f. valuation_lies_over k (v,m) p /\
                    is_frobenius_at (subfield_generated k {},k) I
                      (v,m) p f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] VALUATION_LIES_OVER_EXISTS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[algebraically_closed_field]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IS_FROBENIUS_AT_EXISTS THEN ASM_REWRITE_TAC[]);;
