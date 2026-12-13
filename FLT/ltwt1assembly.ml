(* ========================================================================= *)
(* Langlands-Tunnell: lemmas for the weight one statement LT_WT1 from the    *)
(* output of the two cyclic descents (assembly).                             *)
(*                                                                           *)
(* LT_TOWER (FLT/ltgalois.ml) gives the number field L cut out by rho and e  *)
(* with rho g = e(g restricted to L); the determinant dictionary for L, e    *)
(* follows from det rho = the cyclotomic character (LTWA_DET_DICTIONARY_ROW: *)
(* LT_FROB_LIFT and QBAR_CYCLOTOMIC_FROBENIUS of FLT/cyclochar.ml). A        *)
(* Frobenius element g of k at a valuation (v,m) over p restricts to the     *)
(* Frobenius element of L at m INTER O_L (LTWA_FROBENIUS_RESTRICTION).       *)
(*                                                                           *)
(* Three general lemmas of the proof are in the library:                     *)
(* PRIME_SUBFIELD_IDEAL_NORM_INTEGER (ANT/ring_of_integers.ml),              *)
(* NUMBER_FIELD_PRIME_IDEAL_ABOVE_Q_EXISTS (ANT/prime_split.ml) and          *)
(* NUMBER_FIELD_FROBENIUS_ELEMENT_Q (ANT/nf_decomposition.ml). Copies of     *)
(* local lemmas of other files are marked in the section comments. The file  *)
(* needs FLT/ltresidual.ml (first, so that the common closure is read in     *)
(* the numeral priorities of a fresh load of that file) and                  *)
(* FLT/adele_haarprod.ml; it sets its own priorities after the needs lines   *)
(* and restores the interface at the end.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

needs "FLT/ltresidual.ml";;
needs "FLT/adele_haarprod.ml";;

let ltwt1assembly_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* lt_iota (FLT/ltgalois.ml) is an injective ring homomorphism from          *)
(* Z[sqrt -2] to C, with lt_iota(x,0) = x. LTWA_IOTA_RING_HOMOMORPHISM is a  *)
(* step of the proof of WEIGHT_ONE_CHI3_REALIZED_ZERO in FLT/ltcond.ml;      *)
(* LTWA_IOTA_INJ and LTWA_IOTA_REAL are the local lemmas W1C_LT_IOTA_INJ     *)
(* and W1C_LT_IOTA_REAL of WEIGHT_ONE_CUSP_FORM_OF_IS_CUSP_GENERAL in        *)
(* FLT/cuspw1general.ml (copies).                                            *)
(* ------------------------------------------------------------------------- *)

let LTWA_IOTA_RING_HOMOMORPHISM = prove
 (`ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) lt_iota`,
  REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET_UNIV] THEN
  REWRITE_TAC[LT_IOTA_HOMOMORPHISM] THEN
  REWRITE_TAC[ZSQRTD_RING; lt_iota; FORALL_PAIR_THM; FST; SND] THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; IN_UNIV] THEN
  CONV_TAC COMPLEX_RING);;

let LTWA_IOTA_INJ = prove
 (`!x y:int#int. lt_iota x = lt_iota y <=> x = y`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; lt_iota; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`x1:int`; `x2:int`; `y1:int`; `y2:int`] THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL; COMPLEX_EQ; RE_ADD; IM_ADD;
              RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
  REWRITE_TAC[REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID; int_eq] THEN
  SIMP_TAC[REAL_EQ_MUL_RCANCEL; SQRT_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ]);;

let LTWA_IOTA_REAL = prove
 (`!x:int. lt_iota(x,&0) = Cx(real_of_int x)`,
  REWRITE_TAC[lt_iota; FST; SND; int_of_num_th; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* The primes lt_rat_prime k p of the integers of the prime subfield of a    *)
(* field k of characteristic 0: for a number field L the weight              *)
(* lt_chi3_weight L at lt_rat_prime L p is chi_neg_three p.                  *)
(* ------------------------------------------------------------------------- *)

let LTWA_CHI3_WEIGHT_RAT_PRIME = prove
 (`!(L:A ring) p.
        number_field L /\ prime p
        ==> lt_chi3_weight L (lt_rat_prime L p) = (chi_neg_three p,&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LT_CHI3_WEIGHT THEN
  ASM_REWRITE_TAC[LT_RAT_PRIME] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `p:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[GSYM lt_rat_prime] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`ring_of_integers(subfield_generated (L:A ring) {})`;
    `lt_rat_prime (L:A ring) p`; `p:num`] RING_OF_NUM_IN_PRIME_IDEAL) THEN
  MP_TAC(ISPECL
   [`ring_of_integers(subfield_generated (L:A ring) {})`;
    `lt_rat_prime (L:A ring) p`; `q:num`] RING_OF_NUM_IN_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED;
                  LT_RAT_PRIME] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* From the algebraic closure k to the number field L of LT_TOWER. The       *)
(* determinant dictionary lt_det_dictionary_row L e holds when e composed    *)
(* with the restriction to L has determinant the cyclotomic character mod 3  *)
(* (LT_FROB_LIFT, then QBAR_CYCLOTOMIC_FROBENIUS as in the proof of          *)
(* LT_DET_LIFT_CHI3 in FLT/ltcond.ml). A Frobenius element of k at a         *)
(* valuation (v,m) over a prime p that is unramified in L restricts to the   *)
(* Frobenius element of L at the prime m INTER O_L. This is the statement    *)
(* of the local lemma LT_G5_FROB_RESTRICT_ALL of LT_PINNING_OF_RESIDUAL_DS   *)
(* in FLT/ltresidual.ml, without the two hypotheses that follow from         *)
(* qbar_setting and with three facts on m INTER O_L added to the             *)
(* conclusion. The proof keeps the steps of that lemma for the restriction   *)
(* of f (and its local lemma LT_G5_SUBFIELD_OPS); the prime m INTER O_L      *)
(* comes from VALUATION_SUBRING_NUMBER_SUBFIELD of ANT/valuation_residue.ml  *)
(* and the Frobenius element from NUMBER_FIELD_FROBENIUS_ELEMENT_Q,          *)
(* in place of the detour through LT_FROB_LIFT.                              *)
(* ------------------------------------------------------------------------- *)

let LTWA_DET_DICTIONARY_ROW = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2) L (e:(A->A)->int^2^2).
        qbar_setting k /\
        (!g. g IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                 cyclotomic_character k 3 g) /\
        L = subfield_generated k (ring_carrier L) /\ number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        (!g. g IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
             ==> rho g = e(\x. if x IN ring_carrier L then g x else x))
        ==> lt_det_dictionary_row L e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "det") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "tow")))))) THEN
  REWRITE_TAC[lt_det_dictionary_row] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `Q:A->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `L:A ring`; `l:num`; `Q:A->bool`]
    LT_FROB_LIFT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    (X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_abs(lhs(concl th)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`; `l:num`;
                 `g:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:A->A) IN group_carrier
        (decomposition_group(subfield_generated k {},k) I
           (m INTER ring_carrier(ring_of_integers k)))` THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  REMOVE_THEN "det" (MP_TAC o SPEC `g:A->A`) THEN
  REMOVE_THEN "tow" (MP_TAC o SPEC `g:A->A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `3`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`; `3`;
                 `z:A`; `g:A->A`] QBAR_CYCLOTOMIC_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_3]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[INTEGER_MOD_RING_OF_NUM]);;

let LTWA_FROBENIUS_RESTRICTION =
  let roi_ops = prove
   (`!k:A ring.
       ring_sub(ring_of_integers k) = ring_sub k /\
       ring_pow(ring_of_integers k) = ring_pow k`,
    REWRITE_TAC[ring_of_integers; RING_SUB_SUBRING_GENERATED;
                RING_POW_SUBRING_GENERATED])
  and subfield_ops = prove
   (`!(k:A ring) L.
       L = subfield_generated k (ring_carrier L)
       ==> ring_sub L = ring_sub k /\ ring_pow L = ring_pow k /\
           ring_of_num L = ring_of_num k /\
           (!x. x IN ring_carrier(ring_of_integers L) <=>
                x IN ring_carrier(ring_of_integers k) /\
                x IN ring_carrier L)`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
                RING_OF_NUM_SUBFIELD_GENERATED;
                RING_OF_INTEGERS_SUBFIELD_GENERATED; IN_INTER]) in
  prove
   (`!(k:A ring) (L:A ring) p v m f.
       qbar_setting k /\
       L = subfield_generated k (ring_carrier L) /\ number_field L /\
       galois_extension(subfield_generated L {},L) I /\
       prime p /\ valuation_lies_over k (v,m) p /\
       is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
       (!Q. prime_ideal (ring_of_integers L) Q /\ ring_of_num L p IN Q
            ==> ramification_index (integer_ring,ring_of_integers L)
                  (ring_of_int L) Q = 1)
       ==> prime_ideal (ring_of_integers L)
             (m INTER ring_carrier(ring_of_integers L)) /\
           ring_of_num L p IN m INTER ring_carrier(ring_of_integers L) /\
           FINITE(ring_carrier
                   (quotient_ring (ring_of_integers L)
                      (m INTER ring_carrier(ring_of_integers L)))) /\
           (\x. if x IN ring_carrier L then f x else x) =
           frobenius_element(subfield_generated L {},L) I
             (ring_of_integers L)
             (m INTER ring_carrier(ring_of_integers L))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `ring_monomorphism(L,k) (I:A->A)` ASSUME_TAC THENL
     [SUBST1_TAC(ASSUME
       `L = subfield_generated (k:A ring) (ring_carrier L)`) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; I_THM; IMAGE_I;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
      REWRITE_TAC[SUBFIELD_GENERATED] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `valuation_subring (k:A ring) v /\
      maximal_ideal (subring_generated k v) m /\ ring_of_num k p IN m`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `valuation_lies_over (k:A ring) (v,m) p` THEN
      SIMP_TAC[valuation_lies_over; RING_OF_INT_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(L:A ring) subfield_of k` ASSUME_TAC THENL
     [SUBST1_TAC(ASSUME
       `L = subfield_generated (k:A ring) (ring_carrier L)`) THEN
      MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_carrier(L:A ring)`]
     VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
    REWRITE_TAC[SYM(ASSUME
     `L = subfield_generated (k:A ring) (ring_carrier L)`)] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC `&p:int` o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `ring_char(L:A ring) = 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `Q1 = m INTER ring_carrier(ring_of_integers (L:A ring))` THEN
    SUBGOAL_THEN
     `ramification_index (integer_ring,ring_of_integers L) (ring_of_int L)
        (Q1:A->bool) = 1`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(ring_carrier(quotient_ring (ring_of_integers L) (Q1:A->bool)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`L:A ring`; `Q1:A->bool`]
        NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `ring_of_num (L:A ring) p IN Q1` THEN
        ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; RING_OF_NUM_EQ_0;
                        DIVIDES_ZERO] THEN
        ASM_MESON_TAC[PRIME_IMP_NZ];
        MESON_TAC[]];
      ALL_TAC] THEN
    REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    MP_TAC(ISPECL [`L:A ring`; `Q1:A->bool`; `p:num`]
      NUMBER_FIELD_FROBENIUS_ELEMENT_Q) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    SUBGOAL_THEN
     `(\x. if x IN ring_carrier L then (f:A->A) x else x) IN
      group_carrier(galois_group(subfield_generated L {},L) I)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `galois_group(subfield_generated k {},k) I =
        galois_group(subfield_generated L {},k) (I:A->A)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN REWRITE_TAC[IMAGE_I] THEN
        CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL [`L:A ring`; `k:A ring`; `I:A->A`]
          PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
        ASM_REWRITE_TAC[IMAGE_I];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(f:A->A) IN
        group_carrier(galois_group(subfield_generated L {},k) I)`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(f:A->A) IN group_carrier(decomposition_group
            (subfield_generated k {},k) I
            (m INTER ring_carrier(ring_of_integers k)))` THEN
        REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated L {}:A ring`;
                     `k:A ring`; `ring_carrier L:A->bool`]
        GALOIS_GROUP_RESTRICTION_HOMOMORPHISM) THEN
      SUBST1_TAC(SYM(ASSUME
        `L = subfield_generated (k:A ring) (ring_carrier L)`)) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[IMAGE_I; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
          MATCH_MP_TAC GALOIS_IMP_NORMAL_EXTENSION THEN
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `f:A->A` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y:A. y IN ring_carrier L ==> f y IN ring_carrier L`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(\x. if x IN ring_carrier L then (f:A->A) x else x) y IN
        ring_carrier L`
      MP_TAC THENL
       [UNDISCH_TAC
         `(\x. if x IN ring_carrier L then (f:A->A) x else x) IN
          group_carrier(galois_group(subfield_generated L {},L) I)` THEN
        REWRITE_TAC[IN_GALOIS_GROUP] THEN
        ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                      RING_HOMOMORPHISM_IN_CARRIER];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [CONJUNCT2(CONJUNCT2(CONJUNCT2(MATCH_MP subfield_ops (ASSUME
       `L = subfield_generated (k:A ring) (ring_carrier L)`))))]) THEN
    SUBGOAL_THEN `(f:A->A) x IN ring_carrier(ring_of_integers L)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `!x:A. x IN ring_carrier(ring_of_integers (k:A ring))
            ==> ring_sub k ((f:A->A) x) (ring_pow k x p) IN m` THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXPAND_TAC "Q1" THEN REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [REWRITE_TAC[MATCH_MP subfield_ops (ASSUME
       `L = subfield_generated (k:A ring) (ring_carrier L)`)] THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REWRITE_RULE[roi_ops]
                    (ISPEC `ring_of_integers L:A ring` RING_SUB);
                   REWRITE_RULE[roi_ops]
                    (ISPEC `ring_of_integers L:A ring` RING_POW)]]);;

the_interface := ltwt1assembly_saved_interface;;
