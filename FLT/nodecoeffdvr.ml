(* ========================================================================== *)
(* Valuation subrings of a field k restricted to a number field K inside k:   *)
(* the coefficient subring v INTER K is either all of K or a discrete         *)
(* valuation ring (the localization of the ring of integers of K at a nonzero *)
(* prime).                                                                    *)
(*                                                                            *)
(* Definition and theorem: coeff_subring and COEFF_SUBRING_EQ_OR_DVR.        *)
(* ========================================================================== *)

needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/permutations.ml";;
needs "Library/products.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/iter.ml";;
needs "Library/matroids.ml";;

let nodecoeffdvr_saved_interface = !the_interface;;
prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* coeff_subring: the coefficient subring v INTER K of a valuation subring v *)
(* and a subfield K.                                                         *)
(* -------------------------------------------------------------------------- *)

let coeff_subring = new_definition
 `coeff_subring (v:A->bool) (K:A->bool) = v INTER K`;;

(* -------------------------------------------------------------------------- *)
(* COEFF_SUBRING_EQ_OR_DVR: for a valuation subring v of a field k and a      *)
(* number subfield K of k, the coefficient subring v INTER K is K or a DVR.   *)
(* -------------------------------------------------------------------------- *)

let COEFF_SUBRING_EQ_OR_DVR = prove
 (`!(k:A ring) v K.
     valuation_subring k v /\ K subfield_of k /\
     number_field(subfield_generated k K)
     ==> coeff_subring v K = K \/
         DVR(subring_generated k (coeff_subring v K))`,
  let subring_sub = prove
   (`!r s t:A->bool.
        t subring_of r /\ t SUBSET ring_carrier(subfield_generated r s)
        ==> subring_generated (subfield_generated r s) t =
            subring_generated r t`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBRING_GENERATED;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 SUBRING_OF_SUBFIELD_GENERATED_EQ]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[coeff_subring] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `?m:A->bool. maximal_ideal (subring_generated k v) m`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MAXIMAL_IDEAL_EXISTS; TRIVIAL_RING_10; SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `K:A->bool`]
    VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPEC `subfield_generated (k:A ring) K`
    RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (k:A ring) K) = K`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(ring_of_integers(subfield_generated (k:A ring) K)) SUBSET K`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      check (can (term_match [] `ring_monomorphism(r,k) (I:A->A)`) o
             concl)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN `K SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_IMP_SUBRING_OF; subring_of]; ALL_TAC] THEN
  ASM_CASES_TAC
   `m INTER ring_carrier(ring_of_integers(subfield_generated (k:A ring) K)) =
    {ring_0 k}`
  THENL
   [DISCH_TAC THEN DISJ1_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[INTER_SUBSET] THEN FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [field_of_fractions] o
      check (can (term_match [] `field_of_fractions(r,k) (I:A->A)`) o
             concl)) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; I_THM; CONJUNCT2 SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `m INTER
        ring_carrier(ring_of_integers(subfield_generated (k:A ring) K)) =
        {ring_0 k}` THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_SING] THEN
      DISCH_THEN(MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_EQ_MUL THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    DISCH_THEN(K ALL_TAC) THEN DISJ2_TAC THEN
    MP_TAC(ISPECL
     [`ring_of_integers(subfield_generated (k:A ring) K)`;
      `subfield_generated (k:A ring) K`; `I:A->A`;
      `m INTER ring_carrier(ring_of_integers(subfield_generated (k:A ring) K))`]
     DEDEKIND_VALUATION_RING_DVR) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; CONJUNCT2 SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `subring_generated (subfield_generated k K) (v INTER K:A->bool)` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
      X_GEN_TAC `x:A` THEN ASM_CASES_TAC `x:A = ring_0 k` THEN
      ASM_REWRITE_TAC[] THENL
       [ASM_MESON_TAC[IN_SUBRING_0; SUBFIELD_IMP_SUBRING_OF];
        ASM_CASES_TAC `(x:A) IN K` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC VALUATION_SUBRING_NUMBER_SUBFIELD_VALUATION THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC subring_sub THEN
      ASM_SIMP_TAC[SUBRING_OF_INTER; SUBFIELD_IMP_SUBRING_OF] THEN
      SET_TAC[]]]);;

the_interface := nodecoeffdvr_saved_interface;;
