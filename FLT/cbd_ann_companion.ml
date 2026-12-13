(* ========================================================================= *)
(* Langlands-Tunnell: THE COMPANION written out (the pieces cbd_comp_list,   *)
(* cbd_comp_card, cbd_comp_fin, cbd_comp_wave, cbd_comp_arch,                *)
(* cbd_comp_scalar of FLT/cbd_defs.ml) and its properties.                   *)
(*                                                                           *)
(* For a number field k without real places and a nonzero integer a of k     *)
(* the companion of a pure test function f = fa (x) ff is the sum, over the  *)
(* compositions [i1;..;ir] (lists of parts >= 1) of the numbers n <= NN =    *)
(* 2^(number of primes of a + number of infinite places), of the pure        *)
(* tensors with the component fs p * pw(i1 h_p) * .. * pw(ir h_p) at the     *)
(* primes p of a (power sums of the spherical Hecke algebra, h_p the         *)
(* valuation of a) and the archimedean factor coef * W_i1(..(W_ir fa)..),    *)
(* W_i the wave operators with the parameters i log |a|_v at all infinite    *)
(* places v, coef = prod_t (-(gam^i_t) / (i_t + .. + i_r)), gam the inverse  *)
(* of the product of the |a|_v (Newton's identities solved).                 *)
(*                                                                           *)
(* PART 1, general lemmas:                                                   *)
(*   COMPOSITIONS_UPTO_HAS_SIZE: there are 2^n compositions of the numbers   *)
(*     <= n (a composition of n + 1 is CONS (n + 1 - sum t) t for a          *)
(*     composition t of a number <= n).                                      *)
(*   RING_NEWTON_RECURSION_COMPOSITIONS: in a commutative ring in which      *)
(*     1..nb are units, the sums D_m over the compositions [i1;..;ir] of m   *)
(*     of prod_t (q(i_t) / (i_t + .. + i_r)) satisfy D_0 = 1 and m D_m =     *)
(*     sum_{j=1..m} q(j) D_(m-j) for m <= nb (the compositions of m with     *)
(*     first part j are the CONS j t, t a composition of m - j).             *)
(*   LIST_OF_SET_EL_INJECTIVE: the list of a finite set has no repetition.   *)
(*   MEASURE_INTEGRAL_CX_LMUL, HECKE_INDICATOR_ID_IN_HECKE_FUNCTIONS,        *)
(*   COMPLEX_FUNCTION_SPAN_CMUL, ARCH_FACTOR_CUT_SUBMODULE_CMUL,             *)
(*   IS_ARCH_FACTOR_BI_FINITE_CMUL, ARCH_BI_INVARIANT_CMUL: a real scalar    *)
(*     passes through measure_integral without a hypothesis; the unit of a   *)
(*     Hecke algebra; scalar multiples in the spans, cut submodules and      *)
(*     bi-invariant factors at infinity.                                     *)
(* PART 2, the pieces:                                                       *)
(*   CBDANN5_ARCH_ACCEPTED_CMUL: a scalar multiple of a factor that the      *)
(*     companion accepts is accepted.                                        *)
(*   CBDANN5_FOLD: operators on archimedean factors that preserve the        *)
(*     accepted factors, are linear on the values on GL2 of the infinite     *)
(*     adeles and pass through cbd_arch_convolution on both sides compose    *)
(*     (ITLIST over a list); CBDANN5_ARCH_WAVE_OPERATOR,                     *)
(*     CBDANN5_COMP_WAVE_OPERATOR, CBDANN5_COMP_ARCH_FOLD: the wave operator *)
(*     in one variable, the piece of i at infinity and the composites of     *)
(*     pieces are such operators (from the statements of                     *)
(*     FLT/cbd_ann_complex.ml).                                              *)
(*   ANN_COMP_LIST, ANN_COMP_WAVE_ACCEPTED, ANN_COMP_PIECES.                 *)
(* PART 3, the companion:                                                    *)
(*   ANN_COMP_EXISTS (C0), ANN_COMP_CONV (C2), ANN_COMP_CLASS (C3)           *)
(*     (interface; see the sections for what each rests on).                 *)
(*   (C1) ANN_COMP_ANNIHILATED, the companion is annihilated by a, is proved *)
(*   in FLT/cbd_ann_companion_kernel.ml.                                     *)
(*                                                                           *)
(* Loading: FLT/cbd_ann_defs.ml brings the closure of                        *)
(* FLT/cbd_defs.ml (about 90 minutes); FLT/orbscalar.ml is needed            *)
(* for LOCAL_INTEGRAL_SET_EQ_IMAGE and COMPACT_OPEN_LOCAL_INTEGRAL_SET,      *)
(* FLT/cbd_gps_defs.ml for the vocabulary of the statements of the           *)
(* files on the trace formula. type_invention_error is switched off before   *)
(* every needs line and on for the text of this file; the entry value is put *)
(* back at the end. The file pins the numeral priorities after the needs     *)
(* lines and restores the interface at the end.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 67 of the 70 theorems of this file are kept.  *)

let cbd_ann_companion_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_ann_defs.ml";;
type_invention_error := false;;
needs "Library/symmetric_sums.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_algebra.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_wave.ml";;
type_invention_error := false;;
needs "FLT/orbscalar.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
(* ANN_PLACE_DATUM, ANN_POWER_SUM_SPHERICAL (the completion at a prime; the  *)
(* power sums).                                                              *)
type_invention_error := false;;
needs "FLT/cbd_ann_finite.ml";;
(* The wave operator in one variable: ANN_ARCH_WAVE_VALUES, _ACCEPTED,       *)
(* _LINEAR, _CONVOLUTION.                                                    *)
type_invention_error := false;;
needs "FLT/cbd_ann_complex.ml";;
(* HECKE_CONVOLUTION_HAAR_INTEGRAL (the bridge from Haar integrals to the    *)
(* Hecke convolution).                                                       *)
type_invention_error := false;;
needs "FLT/cbd_reg_vanish.ml";;
(* The files on the trace formula: STF_LEVEL_UNIT_PURE,                      *)
(* STF_CONVOLUTION_CONV_OP, STF_PURE_REPLACE, STF_CONV_OP_VSUM,              *)
(* STF_CLASS_ARCH_FACTOR (cbd_stf_testfn.ml), STF_CONV_PURE                  *)
(* (cbd_stf_convolution.ml), GPS_CLASS_MEMBER, GPS_CLASS_LEVEL_UNIT,         *)
(* GPS_CLASS_SUBSPACE (cbd_gps_class.ml), STF_CONVOLUTION_VSUM in the        *)
(* constants of FLT/cbd_defs.ml (cbd_gps_kernel_folded.ml).                  *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_kernel_folded.ml";;
(* LP_POWER_SUM_SPHERICAL_CLASS (a power sum on a spherical component acts   *)
(* on a class space by the Satake power sum).                                *)
type_invention_error := false;;
needs "FLT/cbd_lp_class.ml";;
type_invention_error := true;;

let cbd_ann_companion_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* PART 1. General lemmas.                                                   *)
(*                                                                           *)
(* 1a. Compositions of natural numbers as lists of parts >= 1: their         *)
(* number, the solution of Newton's recursion as a sum over compositions; a  *)
(* list of a finite set has no repetition.                                   *)
(* ------------------------------------------------------------------------- *)

let COMPOSITION_SUM_EQ_0 = prove
 (`!l:num list.
        ALL (\i. 1 <= i) l /\ ITLIST (\i n. i + n) l 0 = 0 <=> l = []`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; ITLIST; NOT_CONS_NIL; ADD_EQ_0] THEN
  MESON_TAC[ARITH_RULE `~(1 <= 0)`]);;

let COMPOSITION_SUM_EQ_SUC = prove
 (`!n (l:num list).
        ALL (\i. 1 <= i) l /\ ITLIST (\i n. i + n) l 0 = SUC n <=>
        ?t. l = CONS (SUC n - ITLIST (\i n. i + n) t 0) t /\
            ALL (\i. 1 <= i) t /\ ITLIST (\i n. i + n) t 0 <= n`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; ITLIST; NOT_CONS_NIL; GSYM NOT_CONS_NIL; CONS_11] THENL
   [ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `t:num list` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ARITH_RULE
     `1 <= h /\ h + s = SUC n ==> h = SUC n - s /\ s <= n`];
    DISCH_THEN(X_CHOOSE_THEN `u:num list` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ARITH_RULE
     `s <= n ==> 1 <= SUC n - s /\ (SUC n - s) + s = SUC n`]]);;

let COMPOSITIONS_UPTO_HAS_SIZE = prove
 (`!n. {l:num list | ALL (\i. 1 <= i) l /\ ITLIST (\i n. i + n) l 0 <= n}
       HAS_SIZE 2 EXP n`,
  INDUCT_TAC THENL
   [REWRITE_TAC[LE; COMPOSITION_SUM_EQ_0; SING_GSPEC; EXP; HAS_SIZE;
                FINITE_SING; CARD_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{l:num list | ALL (\i. 1 <= i) l /\
                  ITLIST (\i n. i + n) l 0 <= SUC n} =
    IMAGE (\t. CONS (SUC n - ITLIST (\i n. i + n) t 0) t)
          {l | ALL (\i. 1 <= i) l /\ ITLIST (\i n. i + n) l 0 <= n} UNION
    {l | ALL (\i. 1 <= i) l /\ ITLIST (\i n. i + n) l 0 <= n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM; LE;
                LEFT_OR_DISTRIB; COMPOSITION_SUM_EQ_SUC];
    ALL_TAC] THEN
  REWRITE_TAC[EXP; MULT_2] THEN MATCH_MP_TAC HAS_SIZE_UNION THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[CONS_11];
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE;
                IN_ELIM_THM] THEN
    X_GEN_TAC `l:num list` THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `t:num list` STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[ITLIST] THEN
    ASM_MESON_TAC[ARITH_RULE `s <= n ==> ~((SUC n - s) + s <= n)`]]);;

let FINITE_COMPOSITIONS = prove
 (`!m. FINITE {l:num list | ALL (\i. 1 <= i) l /\
                            ITLIST (\i n. i + n) l 0 = m}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{l:num list | ALL (\i. 1 <= i) l /\ ITLIST (\i n. i + n) l 0 <= m}` THEN
  REWRITE_TAC[REWRITE_RULE[HAS_SIZE] COMPOSITIONS_UPTO_HAS_SIZE] THEN
  SIMP_TAC[SUBSET; IN_ELIM_THM; LE_REFL]);;

let COMPOSITIONS_EQ_UNIONS = prove
 (`!m. 1 <= m
       ==> {l:num list | ALL (\i. 1 <= i) l /\
                         ITLIST (\i n. i + n) l 0 = m} =
           UNIONS {IMAGE (CONS j)
                         {t | ALL (\i. 1 <= i) t /\
                              ITLIST (\i n. i + n) t 0 = m - j} |
                   j | j IN 1..m}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; ITLIST; NOT_CONS_NIL; GSYM NOT_CONS_NIL; CONS_11] THENL
   [UNDISCH_TAC `1 <= m` THEN ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[LE_ADD; ADD_SUB2] THEN EXISTS_TAC `t:num list` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `u:num list` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(j:num) <= m` THEN ARITH_TAC]);;

(* The term of a composition in the solution of Newton's recursion: its     *)
(* running sum, the term of CONS j t, and its membership in the ring.        *)

let COMPOSITION_TERM_SND = prove
 (`!(r:A ring) (q:num->A) l.
        SND(ITLIST
             (\i cs. (ring_mul r
                        (ring_mul r (ring_inv r (ring_of_num r (i + SND cs)))
                                    (q i))
                        (FST cs),
                      i + SND cs))
             l (ring_1 r,0)) =
        ITLIST (\i n. i + n) l 0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; SND]);;

let COMPOSITION_TERM_CONS = prove
 (`!(r:A ring) (q:num->A) j t.
        FST(ITLIST
             (\i cs. (ring_mul r
                        (ring_mul r (ring_inv r (ring_of_num r (i + SND cs)))
                                    (q i))
                        (FST cs),
                      i + SND cs))
             (CONS j t) (ring_1 r,0)) =
        ring_mul r
          (ring_mul r
             (ring_inv r (ring_of_num r (j + ITLIST (\i n. i + n) t 0)))
             (q j))
          (FST(ITLIST
                (\i cs. (ring_mul r
                           (ring_mul r
                              (ring_inv r (ring_of_num r (i + SND cs)))
                              (q i))
                           (FST cs),
                         i + SND cs))
                t (ring_1 r,0)))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ITLIST] THEN
  REWRITE_TAC[FST; COMPOSITION_TERM_SND]);;

let COMPOSITION_TERM_IN_CARRIER = prove
 (`!(r:A ring) (q:num->A) nb.
        (!i. 1 <= i /\ i <= nb ==> q i IN ring_carrier r)
        ==> !l. ALL (\i. 1 <= i) l /\ ITLIST (\i n. i + n) l 0 <= nb
                ==> FST(ITLIST
                         (\i cs. (ring_mul r
                                    (ring_mul r
                                       (ring_inv r
                                          (ring_of_num r (i + SND cs)))
                                       (q i))
                                    (FST cs),
                                  i + SND cs))
                         l (ring_1 r,0)) IN ring_carrier r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; FST; RING_1]; ALL_TAC] THEN
  REWRITE_TAC[COMPOSITION_TERM_CONS] THEN REWRITE_TAC[ALL; ITLIST] THEN
  STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN SIMP_TAC[RING_INV; RING_OF_NUM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ARITH_RULE `(h:num) + s <= nb ==> h <= nb`];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ARITH_RULE `(h:num) + s <= nb ==> s <= nb`]]);;

let COMPOSITION_TERM_SUM_CONS = prove
 (`!(r:A ring) (q:num->A) nb m j.
        (!i. 1 <= i /\ i <= nb ==> q i IN ring_carrier r) /\
        1 <= j /\ j <= m /\ m <= nb
        ==> ring_sum r
              (IMAGE (CONS j)
                     {t:num list | ALL (\i. 1 <= i) t /\
                                   ITLIST (\i n. i + n) t 0 = m - j})
              (\l. FST(ITLIST
                        (\i cs. (ring_mul r
                                   (ring_mul r
                                      (ring_inv r
                                         (ring_of_num r (i + SND cs)))
                                      (q i))
                                   (FST cs),
                                 i + SND cs))
                        l (ring_1 r,0))) =
            ring_mul r (ring_mul r (ring_inv r (ring_of_num r m)) (q j))
              (ring_sum r
                 {t:num list | ALL (\i. 1 <= i) t /\
                               ITLIST (\i n. i + n) t 0 = m - j}
                 (\l. FST(ITLIST
                           (\i cs. (ring_mul r
                                      (ring_mul r
                                         (ring_inv r
                                            (ring_of_num r (i + SND cs)))
                                         (q i))
                                      (FST cs),
                                    i + SND cs))
                           l (ring_1 r,0))))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [MESON_TAC[CONS_11]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_COMPOSITIONS; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN SIMP_TAC[RING_INV; RING_OF_NUM] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`1 <= j`; `(j:num) <= m`; `(m:num) <= nb`] THEN
      ARITH_TAC;
      X_GEN_TAC `t:num list` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `t:num list` o
        MATCH_MP COMPOSITION_TERM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `(m:num) <= nb` THEN ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:num list` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPOSITION_TERM_CONS] THEN
  ASM_SIMP_TAC[ARITH_RULE `(j:num) <= m ==> j + (m - j) = m`]);;

let RING_NEWTON_RECURSION_COMPOSITIONS = prove
 (`!(r:A ring) (q:num->A) nb.
     (!i. 1 <= i /\ i <= nb
          ==> q i IN ring_carrier r /\ ring_unit r (ring_of_num r i))
     ==> ring_sum r {l:num list | ALL (\i. 1 <= i) l /\
                                  ITLIST (\i n. i + n) l 0 = 0}
           (\l. FST(ITLIST
                     (\i cs. (ring_mul r
                                (ring_mul r
                                   (ring_inv r (ring_of_num r (i + SND cs)))
                                   (q i))
                                (FST cs),
                              i + SND cs))
                     l (ring_1 r,0))) = ring_1 r /\
         !m. 1 <= m /\ m <= nb
             ==> ring_mul r (ring_of_num r m)
                   (ring_sum r {l:num list | ALL (\i. 1 <= i) l /\
                                             ITLIST (\i n. i + n) l 0 = m}
                      (\l. FST(ITLIST
                                (\i cs. (ring_mul r
                                           (ring_mul r
                                              (ring_inv r
                                                 (ring_of_num r (i + SND cs)))
                                              (q i))
                                           (FST cs),
                                         i + SND cs))
                                l (ring_1 r,0)))) =
                 ring_sum r (1..m)
                   (\j. ring_mul r (q j)
                          (ring_sum r
                             {l:num list | ALL (\i. 1 <= i) l /\
                                           ITLIST (\i n. i + n) l 0 = m - j}
                             (\l. FST(ITLIST
                                       (\i cs. (ring_mul r
                                                  (ring_mul r
                                                     (ring_inv r
                                                        (ring_of_num r
                                                           (i + SND cs)))
                                                     (q i))
                                                  (FST cs),
                                                i + SND cs))
                                       l (ring_1 r,0)))))`,
  let lemma = prove
   (`!(r:A ring) n n' x d.
        n IN ring_carrier r /\ n' IN ring_carrier r /\
        x IN ring_carrier r /\ d IN ring_carrier r /\
        ring_mul r n n' = ring_1 r
        ==> ring_mul r n (ring_mul r (ring_mul r n' x) d) = ring_mul r x d`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul r (ring_mul r (ring_mul r n n') x) d:A` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul (r:A ring) n (ring_mul r (ring_mul r n' x) d) =
        ring_mul r (ring_mul r (ring_mul r n n') x) d`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_LID]]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPOSITION_SUM_EQ_0; SING_GSPEC; RING_SUM_SING; ITLIST;
                FST; RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:num` COMPOSITIONS_EQ_UNIONS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(fun (asl,w) ->
     let tf = rand(rand(lhand w)) in
     MP_TAC(BETA_RULE(ISPECL
       [`r:A ring`; tf;
        `\j. IMAGE (CONS j)
               {t:num list | ALL (\i. 1 <= i) t /\
                             ITLIST (\i n. i + n) t 0 = m - j}`;
        `1..m`] RING_SUM_UNIONS_PAIRWISE_DISJOINT))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN CONJ_TAC THENL
     [SIMP_TAC[FINITE_IMAGE; FINITE_COMPOSITIONS];
      REWRITE_TAC[pairwise; DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY;
                  IN_IMAGE] THEN
      MESON_TAC[CONS_11]];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_OF_NUM; FINITE_NUMSEG; RING_SUM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `q:num->A`; `nb:num`; `m:num`; `j:num`]
    COMPOSITION_TERM_SUM_CONS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(q:num->A) j IN ring_carrier r /\ ring_unit r (ring_of_num r m)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LE_TRANS]; ALL_TAC] THEN
  MATCH_MP_TAC lemma THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_INV; RING_SUM; RING_MUL_RINV]);;

let EL_INJECTIVE_CARD_SET_OF_LIST = prove
 (`!l:A list.
        CARD(set_of_list l) = LENGTH l
        ==> !i j. i < j /\ j < LENGTH l ==> ~(EL i l = EL j l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; set_of_list] THENL
   [REWRITE_TAC[CONJUNCT1 LT]; ALL_TAC] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_SET_OF_LIST] THEN
  COND_CASES_TAC THENL
   [DISCH_TAC THEN MP_TAC(ISPEC `t:A list` CARD_SET_OF_LIST_LE) THEN
    ASM_REWRITE_TAC[ARITH_RULE `~(SUC n <= n)`];
    ALL_TAC] THEN
  REWRITE_TAC[SUC_INJ] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `j':num` SUBST1_TAC)
    (SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[CONJUNCT1 LT; LT_SUC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `i':num` SUBST1_TAC)
    (SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[LT_0; LT_SUC; EL; HD; TL] THENL
   [ASM_MESON_TAC[MEM_EL; IN_SET_OF_LIST];
    ASM_MESON_TAC[]]);;

let LIST_OF_SET_EL_INJECTIVE = prove
 (`!(s:A->bool) i j.
        FINITE s /\ i < j /\ j < CARD s
        ==> ~(EL i (list_of_set s) = EL j (list_of_set s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `list_of_set (s:A->bool)` EL_INJECTIVE_CARD_SET_OF_LIST) THEN
  ASM_SIMP_TAC[LIST_OF_SET_PROPERTIES] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A scalar multiple of an archimedean test factor is one: the proof of      *)
(* SPM_ARCH_TEST_FACTOR_CMUL of FLT/archsplitfam.ml (a file outside the      *)
(* closure of this one), copied with the variable qq renamed to fz (qq is a  *)
(* constant of Examples/apery.ml). When both files are in one closure the    *)
(* copy can be replaced by that theorem.                                     *)
(* ------------------------------------------------------------------------- *)

let CBDANN5_ARCH_TEST_FACTOR_CMUL =
  let dl = prove
   (`!(f:real^1->complex) f' a x.
       (f has_vector_derivative f') (at x)
       ==> ((\t. a * f t) has_vector_derivative (a * f')) (at x)`,
    (* Multivariate/canal.ml *)
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL]) in
  prove
 (`!(l:B ring) (phia:((B->complex)->complex)^2^2->complex) (a:complex).
     number_field l /\ is_arch_test_factor l phia
     ==> is_arch_test_factor l (\g. a * phia g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `d:(((B->complex)->complex)^2^2->complex)->bool`
      STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `c:(((B->complex)->complex)^2^2)->bool`
      STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `c:(((B->complex)->complex)^2^2)->bool` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO]] THEN
  EXISTS_TAC
   `{fz:((B->complex)->complex)^2^2->complex |
       ?q. q IN d /\
           !x. x IN group_carrier(general_linear_group(infinite_adele_ring l))
               ==> fz x = a * q x}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `phia:((B->complex)->complex)^2^2->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `fz:((B->complex)->complex)^2^2->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((B->complex)->complex)^2^2->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qe"))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:((B->complex)->complex)^2^2->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "du")) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\x:((B->complex)->complex)^2^2.
                  a * (q:((B->complex)->complex)^2^2->complex) x` THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
     [USE_THEN "qe" (fun th -> SIMP_TAC[th]);
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV]];
    ALL_TAC] THEN
  X_GEN_TAC `u:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
  REMOVE_THEN "du" (MP_TAC o SPEC `u:((B->complex)->complex)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(infinite_adele_ring l))
        ==> ((\t:real^1. (fz:((B->complex)->complex)^2^2->complex) ((lambda i
            j. RESTRICTION (complex_embeddings l)
            (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx (drop t) *
                ((u:((B->complex)->complex)^2^2)$i$j) e))
          :((B->complex)->complex)^2^2))
             has_vector_derivative
             (a * vector_derivative
                   (\t:real^1. (q:((B->complex)->complex)^2^2->complex)
                       ((lambda i j. RESTRICTION (complex_embeddings l)
            (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx (drop t) *
                ((u:((B->complex)->complex)^2^2)$i$j) e))
          :((B->complex)->complex)^2^2))
                   (at (lift(&0)))))
            (at (lift(&0)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
      `u:((B->complex)->complex)^2^2`] GL_INFINITE_ADELE_LINE_OPEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    EXISTS_TAC
     `\t:real^1. a * (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
         RESTRICTION (complex_embeddings l)
            (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx (drop t) *
                ((u:((B->complex)->complex)^2^2)$i$j) e))
          :((B->complex)->complex)^2^2)` THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN BETA_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "qe" MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `dist(t:real^1,lift(&0)) < e` THEN
      REWRITE_TAC[DIST_REAL; GSYM drop; LIFT_DROP; REAL_SUB_RZERO];
      MATCH_MP_TAC dl THEN REWRITE_TAC[GSYM VECTOR_DERIVATIVE_WORKS] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[has_vector_derivative; differentiable];
    EXISTS_TAC `\x:((B->complex)->complex)^2^2.
       vector_derivative
        (\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
            RESTRICTION (complex_embeddings l)
            (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx (drop t) *
                ((u:((B->complex)->complex)^2^2)$i$j) e))
          :((B->complex)->complex)^2^2))
        (at (lift(&0)))` THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* 1b. Scalar multiples.                                                     *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_CX_LMUL = prove
 (`!(m:A measure_space) (h:A->complex) c.
        measure_integral m (\y. Cx c * h y) = Cx c * measure_integral m h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
  ASM_CASES_TAC `c = &0` THENL
   [ASM_REWRITE_TAC[VECTOR_MUL_LZERO; MEASURE_INTEGRAL_0]; ALL_TAC] THEN
  ASM_CASES_TAC `measure_integrable m (h:A->complex)` THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_CMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `~measure_integrable m (\y:A. c % (h:A->complex) y)`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `inv c:real` o MATCH_MP
     (MESON[MEASURE_INTEGRAL_CMUL]
       `!m (f:A->complex).
            measure_integrable m f
            ==> !c. measure_integrable m (\x. c % f x)`)) THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV; VECTOR_MUL_LID; ETA_AX];
    ASM_REWRITE_TAC[measure_integral; VECTOR_MUL_RZERO]]);;

let HECKE_INDICATOR_ID_IN_HECKE_FUNCTIONS = prove
 (`!(G:A group) u (r0:R ring).
        u subgroup_of G
        ==> hecke_indicator G u r0 (group_id G) IN hecke_functions G u r0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
  ASM_SIMP_TAC[RIGHT_COSET_ID] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{u:A->bool}` THEN
  REWRITE_TAC[FINITE_SING; SUBSET; FORALL_IN_GSPEC; IN_SING] THEN
  ASM_MESON_TAC[LEFT_COSET_EQ_SUBGROUP; SUBSET]);;

let COMPLEX_FUNCTION_SPAN_CMUL = prove
 (`!(s:(B->complex)->bool) f a.
        f IN complex_function_span s
        ==> (\x. a * f x) IN complex_function_span s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
    (X_CHOOSE_THEN `g0:num->B->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `\i:num. a * (c:num->complex) i`; `g0:num->B->complex`] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; COMPLEX_MUL_ASSOC]);;

let ARCH_FACTOR_CUT_SUBMODULE_CMUL = prove
 (`!(k:A ring) tys f a.
        f IN arch_factor_cut_submodule k tys
        ==> (\x. a * f x) IN arch_factor_cut_submodule k tys`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_FUNCTION_SPAN_CMUL]);;

let IS_ARCH_FACTOR_BI_FINITE_CMUL = prove
 (`!(k:A ring) tys fa a.
        is_arch_factor_bi_finite k tys fa
        ==> is_arch_factor_bi_finite k tys (\x. a * fa x)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_factor_dual_cut_submodule] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x. if x IN group_carrier
                    (general_linear_group(infinite_adele_ring (k:A ring)))
           then a * (fa:((A->complex)->complex)^2^2->complex)
                      (group_inv
                         (general_linear_group(infinite_adele_ring k)) x)
           else Cx(&0)) =
      (\x. a * (\x. if x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                    then fa(group_inv
                              (general_linear_group(infinite_adele_ring k))
                              x)
                    else Cx(&0)) x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO];
      MATCH_MP_TAC ARCH_FACTOR_CUT_SUBMODULE_CMUL THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC ARCH_FACTOR_CUT_SUBMODULE_CMUL THEN ASM_REWRITE_TAC[]]);;

let ARCH_BI_INVARIANT_CMUL = prove
 (`!(k:A ring) fa a.
        arch_bi_invariant k fa ==> arch_bi_invariant k (\x. a * fa x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_bi_invariant] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PART 2. The pieces of the companion.                                      *)
(*                                                                           *)
(* 2a. Scalar multiples of the factors that the companion accepts.           *)
(* ------------------------------------------------------------------------- *)

let CBDANN5_ARCH_ALGEBRA_CMUL = prove
 (`!(k:A ring) chis fa a.
        number_field k /\ fa IN cbd_arch_algebra k chis
        ==> (\x. a * fa x) IN cbd_arch_algebra k chis`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
     `faj:num->((A->complex)->complex)^2^2->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`;
    `\(j:num) (x:((A->complex)->complex)^2^2).
        a * (faj:num->((A->complex)->complex)^2^2->complex) j x`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CBDANN5_ARCH_TEST_FACTOR_CMUL THEN
      ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC IS_ARCH_FACTOR_BI_FINITE_CMUL THEN
      ASM_REWRITE_TAC[ETA_AX]];
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT]]);;

let CBDANN5_ARCH_PURE_TENSOR_CMUL = prove
 (`!(k:A ring) (f:(A->real)->complex^2^2->complex) a w0.
        FINITE(infinite_places k) /\ w0 IN infinite_places k
        ==> cbd_arch_pure_tensor k
              (\w m. (if w = w0 then a else Cx(&1)) * f w m) =
            (\x. a * cbd_arch_pure_tensor k f x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_arch_pure_tensor] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  ASM_SIMP_TAC[CPRODUCT_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`\w:A->real. if w = w0 then a else Cx(&1)`;
                 `infinite_places (k:A ring)`; `w0:A->real`]
         CPRODUCT_DELETE_GEN) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(COMPLEX_RING `y = Cx(&1) ==> a * y = a`) THEN
  MATCH_MP_TAC CPRODUCT_EQ_1 THEN SIMP_TAC[IN_DELETE]);;

let CBDANN5_ARCH_TENSORS_CMUL = prove
 (`!(k:A ring) fa a.
        number_field k /\ fa IN cbd_arch_tensors k
        ==> (\x. a * fa x) IN cbd_arch_tensors k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
     `ft:num->(A->real)->complex^2^2->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
  SUBGOAL_THEN `?w0:A->real. w0 IN infinite_places k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY; infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`;
    `\(j:num) (w:A->real) (z:complex^2^2).
        (if w = w0 then a else Cx(&1)) *
        (ft:num->(A->real)->complex^2^2->complex) j w z`] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `w:A->real`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `w:A->real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `if (w:A->real) = w0 then a else Cx(&1)` o
      MATCH_MP CBDANN3_CLASS_CMUL) THEN
    REWRITE_TAC[];
    ASM_SIMP_TAC[CBDANN5_ARCH_PURE_TENSOR_CMUL] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[ETA_AX]]);;

let CBDANN5_ARCH_ACCEPTED_CMUL = prove
 (`!(k:A ring) fa a.
        number_field k /\ fa IN cbd_arch_accepted k
        ==> (\x. a * fa x) IN cbd_arch_accepted k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[CBDANN5_ARCH_ALGEBRA_CMUL; ARCH_BI_INVARIANT_CMUL;
               CBDANN5_ARCH_TENSORS_CMUL] THEN
  ASM_MESON_TAC[]);;

let CBDANN5_ARCH_CONVOLUTION_LMUL = prove
 (`!(k:A ring) c fa fb x.
        cbd_arch_convolution k (\y. Cx c * fa y) fb x =
        Cx c * cbd_arch_convolution k fa fb x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_convolution] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; MEASURE_INTEGRAL_CX_LMUL]);;

let CBDANN5_ARCH_CONVOLUTION_RMUL = prove
 (`!(k:A ring) c fa fb x.
        cbd_arch_convolution k fa (\y. Cx c * fb y) x =
        Cx c * cbd_arch_convolution k fa fb x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_convolution] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[COMPLEX_RING `a * Cx c * b = Cx c * a * b`;
              MEASURE_INTEGRAL_CX_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* 2b. Operators on archimedean factors that preserve the accepted factors,  *)
(* are linear on their values on GL2 of the infinite adeles and pass through *)
(* the convolution on both sides; such operators compose (a fold over a      *)
(* list).                                                                    *)
(* ------------------------------------------------------------------------- *)

let cbdann5_label (s:string) : thm_tactic =
  fun th ->
    let cs = CONJUNCTS th in
    EVERY(map2 (fun i c -> LABEL_TAC (s ^ string_of_int i) c)
               (1--length cs) cs);;

let CBDANN5_FOLD = prove
 (`!(k:A ring)
    (op:B->(((A->complex)->complex)^2^2->complex)
        ->((A->complex)->complex)^2^2->complex) l.
      (!b. MEM b l
           ==> (!fa. fa IN cbd_arch_accepted k
                     ==> op b fa IN cbd_arch_accepted k) /\
               (!c1 c2 fa fb f3 x.
                   fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
                   x IN group_carrier
                          (general_linear_group(infinite_adele_ring k)) /\
                   (!y. y IN group_carrier
                               (general_linear_group(infinite_adele_ring k))
                        ==> f3 y = c1 * fa y + c2 * fb y)
                   ==> op b f3 x = c1 * op b fa x + c2 * op b fb x) /\
               (!fa fb f3 x.
                   fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
                   x IN group_carrier
                          (general_linear_group(infinite_adele_ring k)) /\
                   (!y. y IN group_carrier
                               (general_linear_group(infinite_adele_ring k))
                        ==> f3 y = cbd_arch_convolution k fa fb y)
                   ==> op b f3 x = cbd_arch_convolution k (op b fa) fb x) /\
               (!fa fb f3 x.
                   fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
                   x IN group_carrier
                          (general_linear_group(infinite_adele_ring k)) /\
                   (!y. y IN group_carrier
                               (general_linear_group(infinite_adele_ring k))
                        ==> f3 y = cbd_arch_convolution k fa fb y)
                   ==> op b f3 x = cbd_arch_convolution k fa (op b fb) x))
      ==> (!fa. fa IN cbd_arch_accepted k
                ==> ITLIST op l fa IN cbd_arch_accepted k) /\
          (!c1 c2 fa fb f3 x.
              fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
              x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> f3 y = c1 * fa y + c2 * fb y)
              ==> ITLIST op l f3 x =
                  c1 * ITLIST op l fa x + c2 * ITLIST op l fb x) /\
          (!fa fb f3 x.
              fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
              x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> f3 y = cbd_arch_convolution k fa fb y)
              ==> ITLIST op l f3 x =
                  cbd_arch_convolution k (ITLIST op l fa) fb x) /\
          (!fa fb f3 x.
              fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
              x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> f3 y = cbd_arch_convolution k fa fb y)
              ==> ITLIST op l f3 x =
                  cbd_arch_convolution k fa (ITLIST op l fb) x)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST] THEN DISCH_THEN(K ALL_TAC) THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MEM];
    DISCH_THEN(cbdann5_label "t")] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:B`) THEN REWRITE_TAC[MEM] THEN
  DISCH_THEN(cbdann5_label "h") THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "h1" MATCH_MP_TAC THEN
    USE_THEN "t1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "h2" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "t1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "t1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "t2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "h3" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "t1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "t3" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "h4" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "t1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "t4" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;
(* ------------------------------------------------------------------------- *)
(* 2c. The wave operator in one variable and the piece of i at infinity are  *)
(* such operators (from the statements of FLT/cbd_ann_complex.ml).           *)
(* ------------------------------------------------------------------------- *)

let CBDANN5_ARCH_WAVE_OPERATOR = prove
 (`!(k:A ring) (v:A->real) c r.
      number_field k /\ real_infinite_places k = {} /\
      v IN infinite_places k /\ &0 < r
      ==> (!fa. fa IN cbd_arch_accepted k
                ==> cbd_arch_wave k v c r fa IN cbd_arch_accepted k) /\
          (!c1 c2 fa fb f3 x.
              fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
              x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> f3 y = c1 * fa y + c2 * fb y)
              ==> cbd_arch_wave k v c r f3 x =
                  c1 * cbd_arch_wave k v c r fa x +
                  c2 * cbd_arch_wave k v c r fb x) /\
          (!fa fb f3 x.
              fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
              x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> f3 y = cbd_arch_convolution k fa fb y)
              ==> cbd_arch_wave k v c r f3 x =
                  cbd_arch_convolution k (cbd_arch_wave k v c r fa) fb x) /\
          (!fa fb f3 x.
              fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
              x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> f3 y = cbd_arch_convolution k fa fb y)
              ==> cbd_arch_wave k v c r f3 x =
                  cbd_arch_convolution k fa (cbd_arch_wave k v c r fb) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((v:A->real) IN real_infinite_places (k:A ring))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
      `fa:((A->complex)->complex)^2^2->complex`]
     ANN_ARCH_WAVE_ACCEPTED) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
      `f3:((A->complex)->complex)^2^2->complex`;
      `\y:((A->complex)->complex)^2^2.
          c1 * (fa:((A->complex)->complex)^2^2->complex) y +
          c2 * (fb:((A->complex)->complex)^2^2->complex) y`]
     ANN_ARCH_WAVE_VALUES) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `c:real`; `r:real`; `c1:complex`;
      `c2:complex`; `fa:((A->complex)->complex)^2^2->complex`;
      `fb:((A->complex)->complex)^2^2->complex`;
      `x:((A->complex)->complex)^2^2`]
     ANN_ARCH_WAVE_LINEAR) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
      `f3:((A->complex)->complex)^2^2->complex`;
      `cbd_arch_convolution (k:A ring) fa fb`]
     ANN_ARCH_WAVE_VALUES) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `fb:((A->complex)->complex)^2^2->complex`;
      `x:((A->complex)->complex)^2^2`]
     ANN_ARCH_WAVE_CONVOLUTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
      `f3:((A->complex)->complex)^2^2->complex`;
      `cbd_arch_convolution (k:A ring) fa fb`]
     ANN_ARCH_WAVE_VALUES) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `fb:((A->complex)->complex)^2^2->complex`;
      `x:((A->complex)->complex)^2^2`]
     ANN_ARCH_WAVE_CONVOLUTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

let CBDANN5_COMP_WAVE_OPERATOR = prove
 (`!(k:A ring) a i.
      number_field k /\ real_infinite_places k = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
      ==> (!fa. fa IN cbd_arch_accepted k
                ==> cbd_comp_wave k a i fa IN cbd_arch_accepted k) /\
          (!c1 c2 fa fb f3 x.
              fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
              x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> f3 y = c1 * fa y + c2 * fb y)
              ==> cbd_comp_wave k a i f3 x =
                  c1 * cbd_comp_wave k a i fa x +
                  c2 * cbd_comp_wave k a i fb x) /\
          (!fa fb f3 x.
              fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
              x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> f3 y = cbd_arch_convolution k fa fb y)
              ==> cbd_comp_wave k a i f3 x =
                  cbd_arch_convolution k (cbd_comp_wave k a i fa) fb x) /\
          (!fa fb f3 x.
              fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
              x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> f3 y = cbd_arch_convolution k fa fb y)
              ==> cbd_comp_wave k a i f3 x =
                  cbd_arch_convolution k fa (cbd_comp_wave k a i fb) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_comp_wave] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\(v:A->real) (fb:((A->complex)->complex)^2^2->complex).
        cbd_arch_wave (k:A ring) v (&i * log(v (a:A)))
                      (inv(sqrt(v a)) pow i) fb`;
    `list_of_set (infinite_places (k:A ring))`] CBDANN5_FOLD) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `v:A->real` THEN
  ASM_SIMP_TAC[MEM_LIST_OF_SET; FINITE_INFINITE_PLACES] THEN DISCH_TAC THEN
  MATCH_MP_TAC CBDANN5_ARCH_WAVE_OPERATOR THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC REAL_LT_INV THEN
  MATCH_MP_TAC SQRT_POS_LT THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `a:A`] INFINITE_PLACES_POS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

(* The composite of the pieces of the parts of a list.                       *)

let CBDANN5_COMP_ARCH_FOLD = prove
 (`!(k:A ring) a l.
      number_field k /\ real_infinite_places k = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
      ==> (!fa. fa IN cbd_arch_accepted k
                ==> ITLIST (\i fb. cbd_comp_wave k a i fb) l fa IN
                    cbd_arch_accepted k) /\
          (!c1 c2 fa fb f3 x.
              fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
              x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> f3 y = c1 * fa y + c2 * fb y)
              ==> ITLIST (\i fb. cbd_comp_wave k a i fb) l f3 x =
                  c1 * ITLIST (\i fb. cbd_comp_wave k a i fb) l fa x +
                  c2 * ITLIST (\i fb. cbd_comp_wave k a i fb) l fb x) /\
          (!fa fb f3 x.
              fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
              x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> f3 y = cbd_arch_convolution k fa fb y)
              ==> ITLIST (\i fb. cbd_comp_wave k a i fb) l f3 x =
                  cbd_arch_convolution k
                    (ITLIST (\i fb. cbd_comp_wave k a i fb) l fa) fb x) /\
          (!fa fb f3 x.
              fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
              x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> f3 y = cbd_arch_convolution k fa fb y)
              ==> ITLIST (\i fb. cbd_comp_wave k a i fb) l f3 x =
                  cbd_arch_convolution k fa
                    (ITLIST (\i fb. cbd_comp_wave k a i fb) l fb) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\(i:num) (fb:((A->complex)->complex)^2^2->complex).
        cbd_comp_wave (k:A ring) a i fb`;
    `l:num list`] CBDANN5_FOLD) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC CBDANN5_COMP_WAVE_OPERATOR THEN ASM_REWRITE_TAC[]);;

(* The same with the operator in eta-reduced form, the form that higher     *)
(* order matching and ETA_AX leave in a goal.                                *)

let CBDANN5_COMP_ARCH_FOLD_ETA =
  REWRITE_RULE[ETA_AX] CBDANN5_COMP_ARCH_FOLD;;

(* ------------------------------------------------------------------------- *)
(* 2d. The pieces at the primes of a are spherical.                          *)
(* ------------------------------------------------------------------------- *)

let CBDANN5_COMP_FIN_SPHERICAL = prove
 (`!(k:A ring) (p:A->bool) e l.
        number_field k /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ITLIST (\i y. hecke_convolution
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring
                                   (ring_of_integers k) p)))
                            (local_integral_set k p) complex_ring
                            (cbd_hecke_power_sum k p (i * e)) y)
                   l
                   (hecke_indicator
                      (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p)))
                      (local_integral_set k p) complex_ring
                      (group_id
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring
                               (ring_of_integers k) p))))) IN
            cbd_local_spherical k p`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_local_spherical] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THENL
   [MATCH_MP_TAC HECKE_INDICATOR_ID_IN_HECKE_FUNCTIONS THEN
    REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP];
    MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
    ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP] THEN
    MP_TAC(SPECL [`k:A ring`; `p:A->bool`; `(h:num) * e`]
      ANN_POWER_SUM_SPHERICAL) THEN
    ASM_REWRITE_TAC[cbd_local_spherical]]);;

(* ------------------------------------------------------------------------- *)
(* 2e. The statements on the pieces.                                         *)
(* ------------------------------------------------------------------------- *)

let ANN_COMP_LIST = prove
 (`!(k:A ring) a.
     (!l. MEM l (cbd_comp_list k a) <=>
          l IN {l:num list | ALL (\i. 1 <= i) l /\
                             ITLIST (\i n. i + n) l 0 <=
                             2 EXP (CARD(cbd_ann_primes k a) +
                                    CARD(infinite_places k))}) /\
     (!i j. i < j /\ j < cbd_comp_card k a
            ==> ~(EL i (cbd_comp_list k a) = EL j (cbd_comp_list k a))) /\
     cbd_comp_card k a =
     2 EXP (2 EXP (CARD(cbd_ann_primes k a) + CARD(infinite_places k)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_comp_card; cbd_comp_list] THEN
  MP_TAC(SPEC `2 EXP (CARD(cbd_ann_primes (k:A ring) a) +
                      CARD(infinite_places k))`
           COMPOSITIONS_UPTO_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MEM_LIST_OF_SET; LENGTH_LIST_OF_SET] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  W(fun (asl,w) ->
      let t = find_term (fun t -> is_comb t && is_const(rator t) &&
                                  fst(dest_const(rator t)) = "list_of_set")
                        w in
      MP_TAC(ISPECL [rand t; `i:num`; `j:num`] LIST_OF_SET_EL_INJECTIVE)) THEN
  ASM_REWRITE_TAC[]);;

let ANN_COMP_PIECES = prove
 (`!(k:A ring) a.
       number_field k /\ real_infinite_places k = {} /\
       a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
       ==> (!j p. j < cbd_comp_card k a /\ p IN cbd_ann_primes k a
                  ==> cbd_comp_fin k a j p IN cbd_local_spherical k p) /\
           (!j fa. j < cbd_comp_card k a /\ fa IN cbd_arch_accepted k
                   ==> cbd_comp_arch k a j fa IN cbd_arch_accepted k) /\
           (!j c1 c2 fa fb x.
               j < cbd_comp_card k a /\
               fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
               x IN group_carrier
                      (general_linear_group(infinite_adele_ring k))
               ==> cbd_comp_arch k a j (\y. c1 * fa y + c2 * fb y) x =
                   c1 * cbd_comp_arch k a j fa x +
                   c2 * cbd_comp_arch k a j fb x) /\
           (!j fa fb.
               j < cbd_comp_card k a /\
               fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
               (!x. x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                    ==> fa x = fb x)
               ==> !x. x IN group_carrier
                              (general_linear_group(infinite_adele_ring k))
                       ==> cbd_comp_arch k a j fa x =
                           cbd_comp_arch k a j fb x) /\
           (!j fa fb x.
               j < cbd_comp_card k a /\
               fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
               x IN group_carrier
                      (general_linear_group(infinite_adele_ring k))
               ==> cbd_comp_arch k a j (cbd_arch_convolution k fa fb) x =
                   cbd_arch_convolution k (cbd_comp_arch k a j fa) fb x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a:A`] CBDANN5_COMP_ARCH_FOLD_ETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fold") THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `p:A->bool`] THEN
    REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[cbd_comp_fin] THEN
    MATCH_MP_TAC CBDANN5_COMP_FIN_SPHERICAL THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[IN_SING];
    MAP_EVERY X_GEN_TAC
     [`j:num`; `fa:((A->complex)->complex)^2^2->complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[cbd_comp_arch] THEN
    MATCH_MP_TAC CBDANN5_ARCH_ACCEPTED_CMUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    USE_THEN "fold" (fun th -> MATCH_MP_TAC(CONJUNCT1(SPEC_ALL th))) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`j:num`; `c1:complex`; `c2:complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `fb:((A->complex)->complex)^2^2->complex`;
      `x:((A->complex)->complex)^2^2`] THEN
    STRIP_TAC THEN REWRITE_TAC[cbd_comp_arch; ETA_AX] THEN
    USE_THEN "fold" (fun th -> MP_TAC(ISPECL
     [`c1:complex`; `c2:complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `fb:((A->complex)->complex)^2^2->complex`;
      `\y:((A->complex)->complex)^2^2.
          c1 * (fa:((A->complex)->complex)^2^2->complex) y +
          c2 * (fb:((A->complex)->complex)^2^2->complex) y`;
      `x:((A->complex)->complex)^2^2`]
     (CONJUNCT1(CONJUNCT2
       (SPEC `EL j (cbd_comp_list (k:A ring) a)` th))))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING];
    MAP_EVERY X_GEN_TAC
     [`j:num`; `fa:((A->complex)->complex)^2^2->complex`;
      `fb:((A->complex)->complex)^2^2->complex`] THEN
    STRIP_TAC THEN X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
    DISCH_TAC THEN REWRITE_TAC[cbd_comp_arch; ETA_AX] THEN AP_TERM_TAC THEN
    USE_THEN "fold" (fun th -> MP_TAC(ISPECL
     [`Cx(&1)`; `Cx(&0)`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `fb:((A->complex)->complex)^2^2->complex`;
      `x:((A->complex)->complex)^2^2`]
     (CONJUNCT1(CONJUNCT2
       (SPEC `EL j (cbd_comp_list (k:A ring) a)` th))))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
                      COMPLEX_ADD_RID] THEN
      ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING];
    MAP_EVERY X_GEN_TAC
     [`j:num`; `fa:((A->complex)->complex)^2^2->complex`;
      `fb:((A->complex)->complex)^2^2->complex`;
      `x:((A->complex)->complex)^2^2`] THEN
    STRIP_TAC THEN
    REWRITE_TAC[cbd_comp_arch; CBDANN5_ARCH_CONVOLUTION_LMUL] THEN
    REWRITE_TAC[ETA_AX] THEN AP_TERM_TAC THEN
    USE_THEN "fold" (fun th -> MATCH_MP_TAC
     (CONJUNCT1(CONJUNCT2(CONJUNCT2
       (SPEC `EL j (cbd_comp_list (k:A ring) a)` th))))) THEN
    ASM_REWRITE_TAC[]]);;

(* The same on the other side of the convolution, and the value of a piece   *)
(* at a factor that vanishes on GL2 of the infinite adeles.                  *)

let CBDANN5_COMP_ARCH_CONVOLUTION_RIGHT = prove
 (`!(k:A ring) a j fa fb x.
       number_field k /\ real_infinite_places k = {} /\
       a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
       fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
       x IN group_carrier(general_linear_group(infinite_adele_ring k))
       ==> cbd_comp_arch k a j (cbd_arch_convolution k fa fb) x =
           cbd_arch_convolution k fa (cbd_comp_arch k a j fb) x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cbd_comp_arch; CBDANN5_ARCH_CONVOLUTION_RMUL] THEN
  REWRITE_TAC[ETA_AX] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a:A`; `EL j (cbd_comp_list (k:A ring) a)`]
    CBDANN5_COMP_ARCH_FOLD_ETA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

let CBDANN5_COMP_ARCH_ZERO = prove
 (`!(k:A ring) a j fa.
       number_field k /\ real_infinite_places k = {} /\
       a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
       fa IN cbd_arch_accepted k /\
       (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> fa x = Cx(&0))
       ==> !x. x IN group_carrier
                      (general_linear_group(infinite_adele_ring k))
               ==> cbd_comp_arch k a j fa x = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_comp_arch] THEN
  MP_TAC(SPECL [`k:A ring`; `a:A`; `EL j (cbd_comp_list (k:A ring) a)`]
    CBDANN5_COMP_ARCH_FOLD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`Cx(&0)`; `Cx(&0)`; `fa:((A->complex)->complex)^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `x:((A->complex)->complex)^2^2`] o CONJUNCT1 o CONJUNCT2) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_MUL_RZERO]);;
(* ------------------------------------------------------------------------- *)
(* PART 3. The companion.                                                    *)
(*                                                                           *)
(* 3a. (C0) ANN_COMP_EXISTS: the terms exist and are pure test functions of  *)
(* the level. From STF_PURE_REPLACE (FLT/cbd_stf_testfn.ml): the tensor      *)
(* with another archimedean factor                                           *)
(* of the algebra and spherical functions in the place of the components at  *)
(* the primes of a, which are outside the bad set of the level, is again a   *)
(* pure test function; its side conditions (the new factor vanishes where    *)
(* the old one does) hold by CBDANN5_COMP_ARCH_ZERO and because a            *)
(* convolution with a function that vanishes on the group vanishes.          *)
(* ------------------------------------------------------------------------- *)

(* The free variable of the goal with a given name.                          *)

let cbdann5_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("cbdann5_fv: no free variable "^name);;

let HECKE_CONVOLUTION_EQ_0_LEFT = prove
 (`!(G:A group) u (f1:A->complex) f2 x.
        u subgroup_of G /\
        (!y. y IN group_carrier G ==> f1 y = Cx(&0))
        ==> hecke_convolution G u complex_ring f1 f2 x = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_convolution] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  MATCH_MP_TAC(REWRITE_RULE[COMPLEX_RING_CLAUSES; IN_UNIV]
    (ISPEC `complex_ring` RING_SUM_EQ_0)) THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(@z:A. z IN left_coset G y u) IN left_coset G y u`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN EXISTS_TAC `y:A` THEN
    ASM_MESON_TAC[IN_LEFT_COSET_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN `left_coset G (y:A) u SUBSET group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LEFT_COSET THEN ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(f1:A->complex) (@z. z IN left_coset G y u) = Cx(&0)`
  SUBST1_TAC THENL
   [ASM_MESON_TAC[SUBSET]; REWRITE_TAC[COMPLEX_MUL_LZERO]]);;

let ANN_COMP_EXISTS = prove
 (`!(k:A ring) a.
       number_field k /\ real_infinite_places k = {} /\
       a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
       ==> (!ul s mi s1 f fa fq fs.
               cbd_level k s ul /\ cbd_annihilator_element k ul mi a /\
               (!p. p IN s ==> ~(a IN p)) /\
               cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
               is_unit_factorization k s1 f fa fq fs /\
               fa IN cbd_arch_accepted k /\
               (!p. p IN cbd_ann_primes k a
                    ==> p IN s1 /\ fs p IN cbd_local_spherical k p)
               ==> ?fj f'. cbd_companion_terms k a (cbd_comp_card k a)
                             (cbd_comp_fin k a) (cbd_comp_arch k a)
                             s1 fa fq fs f fj f' /\
                           !j. j < cbd_comp_card k a
                               ==> cbd_pure_test_fn k (cbd_ktypes k) ul s1
                                     (fj j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(cbdann5_label "h") THEN
  MP_TAC(SPECL [`k:A ring`; `a:A`] ANN_COMP_PIECES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sph")
    (CONJUNCTS_THEN2 (LABEL_TAC "acc") (K ALL_TAC))) THEN
  USE_THEN "h4" (LABEL_TAC "pr" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  SUBGOAL_THEN
   `!j. j < cbd_comp_card (k:A ring) a
        ==> ?fj'. (!y. ~(y IN group_carrier
                                (general_linear_group(adele_ring k)))
                       ==> fj' y = Cx(&0)) /\
                  (?fq'. is_unit_factorization k s1 fj'
                           (cbd_comp_arch k a j fa) fq'
                           (\p. if a IN p
                                then hecke_convolution
                                       (general_linear_group
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)))
                                       (local_integral_set k p) complex_ring
                                       (fs p) (cbd_comp_fin k a j p)
                                else fs p)) /\
                  cbd_pure_test_fn k (cbd_ktypes k) ul s1 fj'`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL
       [v "k"; v "s"; v "ul"; v "s1"; v "f"; v "fa"; v "fq"; v "fs";
        `cbd_comp_arch (k:A ring) a j fa`;
        `\p:A->bool.
            if a IN p
            then hecke_convolution
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring
                          (ring_of_integers (k:A ring)) p)))
                   (local_integral_set k p) complex_ring
                   (fs p) (cbd_comp_fin k a j p)
            else fs p`] STF_PURE_REPLACE)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [USE_THEN "acc" (MP_TAC o SPECL
         [`j:num`; `fa:((A->complex)->complex)^2^2->complex`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; SIMP_TAC[cbd_arch_accepted; IN_ELIM_THM]];
        DISCH_TAC THEN MATCH_MP_TAC CBDANN5_COMP_ARCH_ZERO THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
        ASM_CASES_TAC `(a:A) IN p` THEN ASM_REWRITE_TAC[] THEN
        DISJ2_TAC THEN
        SUBGOAL_THEN
         `prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 k})`
        STRIP_ASSUME_TAC THENL
         [USE_THEN "pr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(p:A->bool) IN cbd_ann_primes (k:A ring) a`
        ASSUME_TAC THENL
         [ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM]; ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "h3" (MP_TAC o SPEC `p:A->bool`) THEN
          UNDISCH_TAC `(a:A) IN p` THEN CONV_TAC TAUT;
          REWRITE_TAC[cbd_local_spherical] THEN
          MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
          REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP;
                      GSYM cbd_local_spherical] THEN
          CONJ_TAC THENL
           [FIRST_ASSUM(fun pth ->
              USE_THEN "h7" (fun th -> REWRITE_TAC[MATCH_MP th pth]));
            USE_THEN "sph" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          DISCH_TAC THEN GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
          MATCH_MP_TAC HECKE_CONVOLUTION_EQ_0_LEFT THEN
          ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP]]];
      DISCH_THEN(X_CHOOSE_THEN
        `f1:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
       (X_CHOOSE_THEN
        `fq1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC
       `f1:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
      THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC
       `fq1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
      THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC
   `fj:num->(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
  THEN DISCH_THEN(LABEL_TAC "sk") THEN
  MAP_EVERY EXISTS_TAC
   [`fj:num->(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `\y:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        vsum {j | j < cbd_comp_card (k:A ring) a}
             (\j. (fj:num->(((A->complex)->complex)#
                            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                           ^2^2->complex) j y)`] THEN
  ASM_REWRITE_TAC[cbd_companion_terms] THEN
  CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun jth ->
    USE_THEN "sk" (fun th -> REWRITE_TAC[MATCH_MP th jth])));;
(* ------------------------------------------------------------------------- *)
(* 3b. A function with a unit factorization is determined on GL2 of the      *)
(* adeles by its archimedean factor on GL2 of the infinite adeles and its    *)
(* components; so the terms of a companion are the pure test functions of    *)
(* (C0).                                                                     *)
(* ------------------------------------------------------------------------- *)

let CBDANN5_UNIT_FACTORIZATION_FIN = prove
 (`!(k:A ring) s f f' fa fa' fq fq' fs fs'.
        is_unit_factorization k s f fa fq fs /\
        is_unit_factorization k s f' fa' fq' fs' /\
        (!p. p IN s ==> fs p = fs' p)
        ==> !h. h IN group_carrier
                       (general_linear_group
                         (finite_adele_ring(ring_of_integers k)))
                ==> fq h = fq' h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN STRIP_TAC THEN
  X_GEN_TAC
   `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2` THEN
  DISCH_TAC THEN
  ASM_CASES_TAC
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\
        ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN s)
        ==> (lambda i j.
               ((h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                $i$j) p):((num->A->bool)#(num->A->bool)->bool)^2^2 IN
            local_integral_set k p`
  THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP; GSYM CONJ_ASSOC] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[]]);;

let CBDANN5_UNIT_FACTORIZATION_UNIQUE = prove
 (`!(k:A ring) s f f' fa fa' fq fq' fs fs'.
        is_unit_factorization k s f fa fq fs /\
        is_unit_factorization k s f' fa' fq' fs' /\
        (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> fa x = fa' x) /\
        (!p. p IN s ==> fs p = fs' p)
        ==> !y. y IN group_carrier(general_linear_group(adele_ring k))
                ==> f y = f' y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC
   `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(lambda i j.
       FST((y:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           $i$j)):((A->complex)->complex)^2^2 IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring))) /\
    (lambda i j. SND(y$i$j))
      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2 IN
    group_carrier
      (general_linear_group(finite_adele_ring(ring_of_integers k)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING;
                ring_matrix_map];
    ALL_TAC] THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "s"; v "f"; v "f'"; v "fa"; v "fa'"; v "fq"; v "fq'";
      v "fs"; v "fs'"] CBDANN5_UNIT_FACTORIZATION_FIN)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `(lambda i j.
       SND((y:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           $i$j)):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC
   `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` o
    last o CONJUNCTS o GEN_REWRITE_RULE I [is_unit_factorization])) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CBDANN5_UNIT_FACTORIZATION_UNIQUE_SAME = prove
 (`!(k:A ring) s f f' fa fq fq' fs.
        is_unit_factorization k s f fa fq fs /\
        is_unit_factorization k s f' fa fq' fs
        ==> !y. y IN group_carrier(general_linear_group(adele_ring k))
                ==> f y = f' y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CBDANN5_UNIT_FACTORIZATION_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`s:(A->bool)->bool`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `fq':((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
  THEN ASM_REWRITE_TAC[]);;

let CBDANN5_TERMS_PURE = prove
 (`!(k:A ring) a ul s mi s1 f fa fq fs fj f'.
        number_field k /\ real_infinite_places k = {} /\
        a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
        cbd_level k s ul /\ cbd_annihilator_element k ul mi a /\
        (!p. p IN s ==> ~(a IN p)) /\
        cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
        cbd_companion_terms k a (cbd_comp_card k a) (cbd_comp_fin k a)
          (cbd_comp_arch k a) s1 fa fq fs f fj f'
        ==> !j. j < cbd_comp_card k a
                ==> cbd_pure_test_fn k (cbd_ktypes k) ul s1 (fj j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_companion_terms]) THEN
  DISCH_THEN(cbdann5_label "c") THEN
  MP_TAC(SPECL [`k:A ring`; `a:A`] ANN_COMP_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun gl -> let v = cbdann5_fv gl in
    DISCH_THEN(MP_TAC o SPECL
     [v "ul"; v "s"; v "mi"; v "s1"; v "f"; v "fa"; v "fq"; v "fs"])) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`fj0:num->(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
          ->complex`;
    `f0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
  THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (cbdann5_label "d" o REWRITE_RULE[cbd_companion_terms])
    (LABEL_TAC "pure0")) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun jth ->
    USE_THEN "c4" (fun th -> MP_TAC(MATCH_MP th jth)) THEN
    USE_THEN "d4" (fun th -> MP_TAC(MATCH_MP th jth))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z0")
   (X_CHOOSE_THEN
     `q0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
     (LABEL_TAC "u0"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z")
   (X_CHOOSE_THEN
     `q1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
     (LABEL_TAC "u"))) THEN
  SUBGOAL_THEN
   `(fj:num->(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
         ->complex) j = fj0 j`
   (fun th -> REWRITE_TAC[th] THEN USE_THEN "pure0" MATCH_MP_TAC THEN
              ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC
   `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  ASM_CASES_TAC
   `(y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  THENL
   [USE_THEN "u" (fun u -> USE_THEN "u0" (fun u0 ->
      MP_TAC(MATCH_MP CBDANN5_UNIT_FACTORIZATION_UNIQUE_SAME
               (CONJ u u0)))) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(fun nth ->
      USE_THEN "z" (fun th -> USE_THEN "z0" (fun th0 ->
        REWRITE_TAC[MATCH_MP th nth; MATCH_MP th0 nth])))]);;
(* ------------------------------------------------------------------------- *)
(* 3c. Local convolutions of spherical functions: for the Haar measure with  *)
(* measure 1 on the integral units the convolution of the definitions is the *)
(* convolution of the Hecke algebra (HECKE_CONVOLUTION_HAAR_INTEGRAL), and   *)
(* the Hecke algebra is commutative and associative.                         *)
(* ------------------------------------------------------------------------- *)

let CBDANN5_HECKE_CONVOLUTION_SWAP = prove
 (`!(k:A ring) (p:A->bool) f1 f2 d.
        number_field k /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        f1 IN cbd_local_spherical k p /\ f2 IN cbd_local_spherical k p /\
        d IN cbd_local_spherical k p
        ==> hecke_convolution
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
              (local_integral_set k p) complex_ring
              (hecke_convolution
                 (general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) p)))
                 (local_integral_set k p) complex_ring f1 d)
              f2 =
            hecke_convolution
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
              (local_integral_set k p) complex_ring f1
              (hecke_convolution
                 (general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) p)))
                 (local_integral_set k p) complex_ring f2 d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `p:A->bool`] ANN_PLACE_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
                       ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cbd_local_spherical]) THEN
  MP_TAC(ISPECL
   [`general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `local_integral_set (k:A ring) p`; `complex_ring`;
    `f1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `d:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `f2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
   HECKE_CONVOLUTION_ASSOC) THEN
  ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) p`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) p)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}`;
    `complex_ring`;
    `d:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `f2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
   GL2_LOCAL_HECKE_MUL_COMM) THEN
  ASM_REWRITE_TAC[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE]);;
(* ------------------------------------------------------------------------- *)
(* 3d. (C2) ANN_COMP_CONV: the companion passes through the convolution.     *)
(* The terms are pure test functions (3b), so cbd_convolution is additive    *)
(* over them (STF_CONVOLUTION_VSUM); the                                     *)
(* j-th terms on both sides are convolutions of pure tensors, with unit      *)
(* factorizations by STF_CONV_PURE whose archimedean factors agree on GL2 of *)
(* the infinite adeles (the pieces pass through cbd_arch_convolution on both *)
(* sides) and whose components agree (3c); both are 0 off GL2 of the adeles. *)
(* ------------------------------------------------------------------------- *)

let CBDANN5_PURE_CC = prove
 (`!(k:A ring) chis ul s1 f.
        cbd_pure_test_fn k chis ul s1 f
        ==> continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean) f /\
            (?cpt. compact_in
                     (general_linear_topology (adele_ring k)
                        (adele_topology k)) cpt /\
                   !g. ~(g IN cpt) ==> f g = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN SMT_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* 3e. (C3) ANN_COMP_CLASS: on a class space the companion acts by the       *)
(* scalar cbd_comp_scalar. Preliminaries: conv_op at the zero function; the  *)
(* members of a class space are continuous; the pieces at infinity without   *)
(* the bound on the index.                                                   *)
(* ------------------------------------------------------------------------- *)

let CBDANN5_CONV_OP_ZERO = prove
 (`!(k:A ring) f. conv_op k f (\x. Cx(&0)) = (\x. Cx(&0))`,
  REWRITE_TAC[conv_op; right_convolution; FUN_EQ_THM; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0; COND_ID]);;

let CBDANN5_CLASS_MEMBER_CONTINUOUS = prove
 (`!(k:A ring) s0 xc ul s chis tb v.
        v IN cbd_class_space k s0 xc ul s chis tb
        ==> continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean) v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP GPS_CLASS_MEMBER) THEN
  SIMP_TAC[cbd_cont_members; cont_member_submodule; IN_ELIM_THM]);;

let CBDANN5_ACCEPTED_IN_ALGEBRA = prove
 (`!(k:A ring) fa.
        fa IN cbd_arch_accepted k
        ==> fa IN cbd_arch_algebra k (cbd_ktypes k)`,
  SIMP_TAC[cbd_arch_accepted; IN_ELIM_THM]);;

let CBDANN5_COMP_ARCH_ACCEPTED = prove
 (`!(k:A ring) a j fa.
       number_field k /\ real_infinite_places k = {} /\
       a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
       fa IN cbd_arch_accepted k
       ==> cbd_comp_arch k a j fa IN cbd_arch_accepted k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_comp_arch] THEN
  MATCH_MP_TAC CBDANN5_ARCH_ACCEPTED_CMUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MP_TAC(SPECL [`k:A ring`; `a:A`; `EL j (cbd_comp_list (k:A ring) a)`]
    CBDANN5_COMP_ARCH_FOLD_ETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

let CBDANN5_COMP_ARCH_CONVOLUTION_LEFT = prove
 (`!(k:A ring) a j fa fb x.
       number_field k /\ real_infinite_places k = {} /\
       a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
       fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
       x IN group_carrier(general_linear_group(infinite_adele_ring k))
       ==> cbd_comp_arch k a j (cbd_arch_convolution k fa fb) x =
           cbd_arch_convolution k (cbd_comp_arch k a j fa) fb x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cbd_comp_arch; CBDANN5_ARCH_CONVOLUTION_LMUL] THEN
  REWRITE_TAC[ETA_AX] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a:A`; `EL j (cbd_comp_list (k:A ring) a)`]
    CBDANN5_COMP_ARCH_FOLD_ETA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* The two convolutions of level units with one piece moved are equal.       *)

let CBDANN5_LEVEL_UNIT_CONVOLUTION = prove
 (`!(k:A ring) a j s ul fa fb.
       number_field k /\ real_infinite_places k = {} /\
       a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
       cbd_level k s ul /\
       fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k
       ==> cbd_convolution k
             (cbd_level_unit k ul (cbd_comp_arch k a j fa))
             (cbd_level_unit k ul fb) =
           cbd_convolution k
             (cbd_level_unit k ul fa)
             (cbd_level_unit k ul (cbd_comp_arch k a j fb))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cbd_comp_arch (k:A ring) a j fa IN cbd_arch_accepted k /\
    cbd_comp_arch k a j fb IN cbd_arch_accepted k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDANN5_COMP_ARCH_ACCEPTED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` STF_CONV_PURE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "cp"))) THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_level] th) in
    LABEL_TAC "fin" (el 3 cs) THEN LABEL_TAC "pr" (el 4 cs)) THEN
  SUBGOAL_THEN
   `!fc. fc IN cbd_arch_accepted (k:A ring)
         ==> ?fq. is_unit_factorization k s (cbd_level_unit k ul fc) fc fq
                    (\p x. if x IN IMAGE (local_at k p) ul
                           then Cx(&1) else Cx(&0))`
  (LABEL_TAC "lu") THENL
   [REPEAT STRIP_TAC THEN
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(SPECL [v "k"; v "s"; v "ul"; v "fc"] STF_LEVEL_UNIT_PURE)) THEN
    ASM_SIMP_TAC[CBDANN5_ACCEPTED_IN_ALGEBRA];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC
   `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  ASM_CASES_TAC
   `(y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  THENL [ALL_TAC; ASM_REWRITE_TAC[cbd_convolution]] THEN
  REMOVE_THEN "lu" (fun th ->
    MP_TAC(SPEC `cbd_comp_arch (k:A ring) a j fb` th) THEN
    MP_TAC(SPEC `fa:((A->complex)->complex)^2^2->complex` th) THEN
    MP_TAC(SPEC `fb:((A->complex)->complex)^2^2->complex` th) THEN
    MP_TAC(SPEC `cbd_comp_arch (k:A ring) a j fa` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `q1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (LABEL_TAC "e1")) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `q2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (LABEL_TAC "e2")) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `q3:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (LABEL_TAC "e3")) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `q4:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (LABEL_TAC "e4")) THEN
  USE_THEN "cp" (fun cp -> USE_THEN "fin" (fun fin -> USE_THEN "pr" (fun pr ->
    USE_THEN "e1" (fun e1 -> USE_THEN "e2" (fun e2 ->
    USE_THEN "e3" (fun e3 -> USE_THEN "e4" (fun e4 ->
      MP_TAC(MATCH_MP cp (CONJ fin (CONJ pr (CONJ e3 e4)))) THEN
      MP_TAC(MATCH_MP cp (CONJ fin (CONJ pr (CONJ e1 e2)))))))))))
  THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ql:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (LABEL_TAC "fl")) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `qr:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (LABEL_TAC "fr")) THEN
  USE_THEN "fl" (fun fl -> USE_THEN "fr" (fun fr ->
    MP_TAC(MATCH_MP
     (ONCE_REWRITE_RULE[TAUT
        `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c /\ d ==> e`]
        CBDANN5_UNIT_FACTORIZATION_UNIQUE) (CONJ fl fr)))) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(SPECL [v "k"; v "a"; v "j"; v "fa"; v "fb"; v "x"]
             CBDANN5_COMP_ARCH_CONVOLUTION_LEFT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CBDANN5_COMP_ARCH_CONVOLUTION_RIGHT THEN ASM_REWRITE_TAC[]);;
(* On a class space that is not 0 the ratio ch(piece of fa) / ch(fa) does    *)
(* not depend on the accepted factor fa: the level units of the level act    *)
(* by a positive constant times ch, and the two convolutions above are       *)
(* equal.                                                                    *)

let CBDANN5_CLASS_RATIO = prove
 (`!(k:A ring) a j s0 xc ul s ev chi cht fa fb v y0.
       number_field k /\ real_infinite_places k = {} /\
       a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
       cbd_level k s ul /\ hecke_character k xc /\
       fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
       v IN cbd_class_space k s0 xc ul s (cbd_ktypes k) (ev,chi,cht) /\
       ~(v y0 = Cx(&0))
       ==> cht(cbd_comp_arch k a j fa) * cht fb =
           cht(cbd_comp_arch k a j fb) * cht fa`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cbd_comp_arch (k:A ring) a j fa IN cbd_arch_accepted k /\
    cbd_comp_arch k a j fb IN cbd_arch_accepted k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDANN5_COMP_ARCH_ACCEPTED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN5_CLASS_MEMBER_CONTINUOUS) THEN
  SUBGOAL_THEN
   `!fc. fc IN cbd_arch_accepted (k:A ring)
         ==> continuous_map
               (general_linear_topology (adele_ring k) (adele_topology k),
                euclidean) (cbd_level_unit k ul fc) /\
             (?cpt. compact_in
                      (general_linear_topology (adele_ring k)
                         (adele_topology k)) cpt /\
                    !g. ~(g IN cpt) ==> cbd_level_unit k ul fc g = Cx(&0))`
  (LABEL_TAC "cc") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CBDANN5_PURE_CC THEN
    W(fun gl -> let v = cbdann5_fv gl in
      MAP_EVERY EXISTS_TAC [`cbd_ktypes (k:A ring)`; v "ul"; v "s"] THEN
      MP_TAC(SPECL [v "k"; v "s"; v "ul"; v "fc"] STF_LEVEL_UNIT_PURE)) THEN
    ASM_SIMP_TAC[CBDANN5_ACCEPTED_IN_ALGEBRA];
    ALL_TAC] THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(SPECL [v "k"; v "s"; v "ul"] GPS_CLASS_LEVEL_UNIT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lv"))) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "s0"; v "xc"; v "s"; v "ul";
      mk_pair(v "ev",mk_pair(v "chi",v "cht"))] GPS_CLASS_SUBSPACE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "sm" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!c1 c2. (\x. c1 * c2 *
                 (v:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                    ->complex) x) IN
            cbd_class_space (k:A ring) s0 xc ul s (cbd_ktypes k)
              (ev,chi,cht)`
  (LABEL_TAC "sm2") THENL
   [REPEAT GEN_TAC THEN
    USE_THEN "sm" (fun sm -> FIRST_ASSUM(fun vth ->
      ACCEPT_TAC(BETA_RULE(SPEC `c1:complex`
        (MATCH_MP sm (SPEC `c2:complex` (MATCH_MP sm vth)))))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `conv_op (k:A ring) (cbd_level_unit k ul (cbd_comp_arch k a j fa))
      (conv_op k (cbd_level_unit k ul fb) v) =
    conv_op k (cbd_level_unit k ul fa)
      (conv_op k (cbd_level_unit k ul (cbd_comp_arch k a j fb)) v)`
  MP_TAC THENL
   [W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL
       [v "k"; `cbd_level_unit (k:A ring) ul fa`;
        `cbd_level_unit (k:A ring) ul (cbd_comp_arch k a j fb)`; v "v"]
       STF_CONVOLUTION_CONV_OP) THEN
      MP_TAC(ISPECL
       [v "k"; `cbd_level_unit (k:A ring) ul (cbd_comp_arch k a j fa)`;
        `cbd_level_unit (k:A ring) ul fb`; v "v"]
       STF_CONVOLUTION_CONV_OP)) THEN
    REPLICATE_TAC 2
     (ANTS_TAC THENL
       [ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CBDANN5_LEVEL_UNIT_CONVOLUTION THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun gl -> let v = cbdann5_fv gl in
    let sp = [v "s0"; v "xc"; v "ev"; v "chi"; v "cht"] in
    REMOVE_THEN "lv" (fun lv ->
      MP_TAC(ISPECL (sp @
        [`fa:((A->complex)->complex)^2^2->complex`;
         `\x. Cx c0 * cht(cbd_comp_arch (k:A ring) a j fb) *
              (v:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                 ->complex) x`]) lv) THEN
      MP_TAC(ISPECL (sp @
        [`cbd_comp_arch (k:A ring) a j fa`;
         `\x. Cx c0 * cht(fb:((A->complex)->complex)^2^2->complex) *
              (v:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                 ->complex) x`]) lv) THEN
      MP_TAC(ISPECL (sp @ [`cbd_comp_arch (k:A ring) a j fb`; v "v"]) lv) THEN
      MP_TAC(ISPECL (sp @
        [`fb:((A->complex)->complex)^2^2->complex`; v "v"]) lv))) THEN
  REPLICATE_TAC 4
   (ANTS_TAC THENL
     [ASM_SIMP_TAC[CBDANN5_ACCEPTED_IN_ALGEBRA];
      DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
   `y0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(c = Cx(&0)) /\ ~(w = Cx(&0))
    ==> c * a1 * c * b * w = c * a * c * b1 * w ==> a1 * b = b1 * a`) THEN
  ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]);;
(* The component of a term at a prime of a as a chain of convolutions with   *)
(* power sums on the right: it is spherical, vanishes with the component it  *)
(* starts from, and is the component of the definition.                      *)

let CBDANN5_POWER_FOLD_SPHERICAL = prove
 (`!(k:A ring) (p:A->bool) e c l.
        number_field k /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        c IN cbd_local_spherical k p
        ==> ITLIST (\i y. hecke_convolution
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring
                                   (ring_of_integers k) p)))
                            (local_integral_set k p) complex_ring
                            y (cbd_hecke_power_sum k p (i * e)))
                   l c IN
            cbd_local_spherical k p`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST] THEN
  REWRITE_TAC[cbd_local_spherical] THEN
  MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
  ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; GSYM cbd_local_spherical]
    THEN
  MP_TAC(SPECL [`k:A ring`; `p:A->bool`; `(h:num) * e`]
    ANN_POWER_SUM_SPHERICAL) THEN
  ASM_REWRITE_TAC[]);;

let CBDANN5_POWER_FOLD_ZERO = prove
 (`!(k:A ring) (p:A->bool) e c l.
        (!x. x IN group_carrier
                    (general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) p)))
             ==> c x = Cx(&0))
        ==> !x. x IN group_carrier
                       (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p)))
                ==> ITLIST (\i y. hecke_convolution
                                    (general_linear_group
                                      (fraction_ring
                                        (adic_completion_ring
                                           (ring_of_integers k) p)))
                                    (local_integral_set k p) complex_ring
                                    y (cbd_hecke_power_sum k p (i * e)))
                           l c x = Cx(&0)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_EQ_0_LEFT THEN
  ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP]);;

let CBDANN5_COMP_FIN_FOLD = prove
 (`!(k:A ring) (p:A->bool) e c l.
        number_field k /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        c IN cbd_local_spherical k p
        ==> hecke_convolution
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
              (local_integral_set k p) complex_ring c
              (ITLIST (\i y. hecke_convolution
                               (general_linear_group
                                 (fraction_ring
                                   (adic_completion_ring
                                      (ring_of_integers k) p)))
                               (local_integral_set k p) complex_ring
                               (cbd_hecke_power_sum k p (i * e)) y)
                      l
                      (hecke_indicator
                         (general_linear_group
                           (fraction_ring
                             (adic_completion_ring (ring_of_integers k) p)))
                         (local_integral_set k p) complex_ring
                         (group_id
                           (general_linear_group
                             (fraction_ring
                               (adic_completion_ring
                                  (ring_of_integers k) p)))))) =
            ITLIST (\i y. hecke_convolution
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring
                                   (ring_of_integers k) p)))
                            (local_integral_set k p) complex_ring
                            y (cbd_hecke_power_sum k p (i * e)))
                   l c`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THENL
   [MATCH_MP_TAC HECKE_CONVOLUTION_RID THEN
    ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; GSYM cbd_local_spherical];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CBDANN5_HECKE_CONVOLUTION_SWAP THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`k:A ring`; `p:A->bool`; `(h:num) * e`]
        ANN_POWER_SUM_SPHERICAL) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CBDANN5_COMP_FIN_SPHERICAL THEN ASM_REWRITE_TAC[]]]);;

(* Pure test functions vanish off GL2 of the adeles and are determined by    *)
(* their factorization data.                                                 *)

let CBDANN5_PURE_ZERO_OFF = prove
 (`!(k:A ring) chis ul s1 f.
        cbd_pure_test_fn k chis ul s1 f
        ==> !y. ~(y IN group_carrier(general_linear_group(adele_ring k)))
                ==> f y = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `c0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE)
                    ASSUME_TAC)) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
  ASM_MESON_TAC[]);;

let CBDANN5_PURE_UNIQUE = prove
 (`!(k:A ring) chis chis' ul ul' s1 f f' fa fq fq' fs fs'.
        cbd_pure_test_fn k chis ul s1 f /\
        cbd_pure_test_fn k chis' ul' s1 f' /\
        is_unit_factorization k s1 f fa fq fs /\
        is_unit_factorization k s1 f' fa fq' fs' /\
        (!p. p IN s1 ==> fs p = fs' p)
        ==> f = f'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC
   `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  ASM_CASES_TAC
   `(y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  THENL
   [W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL
       [v "k"; v "s1"; v "f"; v "f'"; v "fa"; v "fa"; v "fq"; v "fq'";
        v "fs"; v "fs'"] CBDANN5_UNIT_FACTORIZATION_UNIQUE)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[CBDANN5_PURE_ZERO_OFF]]);;
(* One prime of a: on a class space the tensor whose component at p is the   *)
(* chain of right convolutions of the component of f1 with the power sums    *)
(* of the parts acts by the product of the power sums satake_pow of the      *)
(* parameters times the action of f1 (LP_POWER_SUM_SPHERICAL_CLASS step by   *)
(* step; the intermediate tensors exist by STF_PURE_REPLACE).                *)

let CBDANN5_COND_ABSORB = prove
 (`!b (x:A) y z.
        (if b then x else (if b then y else z)) = (if b then x else z)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let CBDANN5_PURE_UNIQUE_IMP = ONCE_REWRITE_RULE
 [TAUT `a /\ b /\ c /\ d /\ e ==> w <=> a /\ b /\ c /\ d ==> e ==> w`]
 CBDANN5_PURE_UNIQUE;;

let CBDANN5_CLASS_POWER_FOLD = prove
 (`!(k:A ring) alpha beta s0 xc md ul s nt ea eb chi cht s1 fa (p:A->bool) e
    f1 q1 cs v.
      number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
      hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s ul /\
      prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
      ~(p IN s) /\ p IN s1 /\
      fa IN cbd_arch_algebra k (cbd_ktypes k) /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f1 /\
      is_unit_factorization k s1 f1 fa q1 cs /\
      cs p IN cbd_local_spherical k p /\
      v IN cbd_class_space k s0 xc ul s (cbd_ktypes k) ((nt,ea,eb),chi,cht)
      ==> !l f2 q2.
            cbd_pure_test_fn k (cbd_ktypes k) ul s1 f2 /\
            is_unit_factorization k s1 f2 fa q2
              (\q. if q = p
                   then ITLIST (\i y. hecke_convolution
                                        (general_linear_group
                                          (fraction_ring
                                            (adic_completion_ring
                                               (ring_of_integers k) p)))
                                        (local_integral_set k p) complex_ring
                                        y (cbd_hecke_power_sum k p (i * e)))
                               l (cs p)
                   else cs q)
            ==> conv_op k f2 v =
                (\x. ITLIST (\i z. satake_pow complex_ring (i * e)
                                     (ea p) (eb p) * z)
                            l (Cx(&1)) *
                     conv_op k f1 v x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann5_label "h") THEN
  LIST_INDUCT_TAC THENL [ALL_TAC; POP_ASSUM(LABEL_TAC "ih")] THEN
  REWRITE_TAC[ITLIST] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pf2") (LABEL_TAC "uf2")) THENL
   [USE_THEN "pf2" (fun pf2 -> USE_THEN "h11" (fun p1 ->
     USE_THEN "uf2" (fun uf2 -> USE_THEN "h12" (fun u1 ->
       MP_TAC(MATCH_MP CBDANN5_PURE_UNIQUE_IMP
               (CONJ pf2 (CONJ p1 (CONJ uf2 u1)))))))) THEN
    ANTS_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX]];
    ALL_TAC] THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "s"; v "ul"; v "s1"; v "f1"; v "fa"; v "q1"; v "cs"; v "fa";
      `\q:A->bool.
          if q = p
          then ITLIST (\i y. hecke_convolution
                               (general_linear_group
                                 (fraction_ring
                                   (adic_completion_ring
                                      (ring_of_integers (k:A ring)) p)))
                               (local_integral_set k p) complex_ring
                               y (cbd_hecke_power_sum k p (i * e)))
                      t (cs p)
          else cs q`] STF_PURE_REPLACE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(q:A->bool) = p` THENL
     [POP_ASSUM SUBST_ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CBDANN5_POWER_FOLD_SPHERICAL THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC CBDANN5_POWER_FOLD_ZERO THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f3:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (X_CHOOSE_THEN
    `q3:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (LABEL_TAC "u3") (LABEL_TAC "p3"))))) THEN
  USE_THEN "ih" (fun ih -> USE_THEN "p3" (fun p3 -> USE_THEN "u3" (fun u3 ->
    LABEL_TAC "e3" (MATCH_MP ih (CONJ p3 u3))))) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(REWRITE_RULE[CBDANN5_COND_ABSORB] (ISPECL
     [v "k"; v "p"; `(h:num) * e`; v "alpha"; v "beta"; v "s0"; v "xc";
      v "md"; v "ul"; v "s"; v "nt"; v "ea"; v "eb"; v "chi"; v "cht";
      v "s1"; v "f3"; v "fa"; v "q3";
      `\q:A->bool.
          if q = p
          then ITLIST (\i y. hecke_convolution
                               (general_linear_group
                                 (fraction_ring
                                   (adic_completion_ring
                                      (ring_of_integers (k:A ring)) p)))
                               (local_integral_set k p) complex_ring
                               y (cbd_hecke_power_sum k p (i * e)))
                      t (cs p)
          else cs q`;
      v "f2"; v "q2"; v "v"] LP_POWER_SUM_SPHERICAL_CLASS))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDANN5_POWER_FOLD_SPHERICAL THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "e3" SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC]);;
(* A unit factorization depends on its components only at the primes of its *)
(* set.                                                                      *)

let CBDANN5_FACTORIZATION_COMPS_EQ = prove
 (`!(k:A ring) s f fa fq fs fs'.
        is_unit_factorization k s f fa fq fs /\
        (!p. p IN s ==> fs p = fs' p)
        ==> is_unit_factorization k s f fa fq fs'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "eq")) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun pth -> USE_THEN "eq" (fun th ->
      SUBST1_TAC(SYM(MATCH_MP th pth)))) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(fun cth -> FIRST_ASSUM(fun th ->
      SUBST1_TAC(MATCH_MP th cth))) THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(fun pth -> USE_THEN "eq" (fun th ->
      REWRITE_TAC[MATCH_MP th pth]))]);;

let CBDANN5_FACTORIZATION_COMPS_EQ_IMP = prove
 (`!(k:A ring) s f fa fq fs.
        is_unit_factorization k s f fa fq fs
        ==> !fs'. (!p. p IN s ==> fs p = fs' p)
                  ==> is_unit_factorization k s f fa fq fs'`,
  MESON_TAC[CBDANN5_FACTORIZATION_COMPS_EQ]);;

let CBDANN5_ANN_PRIME_FACTS = prove
 (`!(k:A ring) a s s1
    (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p.
        ~(a = ring_0 k) /\ (!p. p IN s ==> ~(a IN p)) /\
        (!p. p IN cbd_ann_primes k a
             ==> p IN s1 /\ fs p IN cbd_local_spherical k p) /\
        p IN cbd_ann_primes k a
        ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
            ~(p IN s) /\ p IN s1 /\ fs p IN cbd_local_spherical k p /\
            a IN p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN
  SMT_TAC[IN_SING]);;

(* All primes of a: induction over the finite subsets of cbd_ann_primes.     *)

let CBDANN5_CLASS_PRIMES = prove
 (`!(k:A ring) a alpha beta s0 xc md ul s nt ea eb chi cht s1 fa l
    f1 q1 fs v.
      number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
      hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s ul /\
      (!p. p IN s ==> ~(a IN p)) /\ ~(a = ring_0 k) /\
      fa IN cbd_arch_algebra k (cbd_ktypes k) /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f1 /\
      is_unit_factorization k s1 f1 fa q1 fs /\
      (!p. p IN cbd_ann_primes k a
           ==> p IN s1 /\ fs p IN cbd_local_spherical k p) /\
      v IN cbd_class_space k s0 xc ul s (cbd_ktypes k) ((nt,ea,eb),chi,cht)
      ==> !t. FINITE t
              ==> t SUBSET cbd_ann_primes k a
                  ==> !f2 q2.
                        cbd_pure_test_fn k (cbd_ktypes k) ul s1 f2 /\
                        is_unit_factorization k s1 f2 fa q2
                         (\q. if q IN t
                              then hecke_convolution
                                    (general_linear_group
                                      (fraction_ring
                                        (adic_completion_ring
                                           (ring_of_integers k) q)))
                                    (local_integral_set k q) complex_ring
                                    (fs q)
                                    (ITLIST
                                      (\i y. hecke_convolution
                                               (general_linear_group
                                                 (fraction_ring
                                                   (adic_completion_ring
                                                      (ring_of_integers k)
                                                      q)))
                                               (local_integral_set k q)
                                               complex_ring
                                               (cbd_hecke_power_sum k q
                                                 (i * num_of_int
                                                    (dedekind_valuation
                                                      (ring_of_integers k,k)
                                                      I q a)))
                                               y)
                                      l
                                      (hecke_indicator
                                        (general_linear_group
                                          (fraction_ring
                                            (adic_completion_ring
                                               (ring_of_integers k) q)))
                                        (local_integral_set k q)
                                        complex_ring
                                        (group_id
                                          (general_linear_group
                                            (fraction_ring
                                              (adic_completion_ring
                                                 (ring_of_integers k)
                                                 q))))))
                              else fs q)
                        ==> conv_op k f2 v =
                            (\x. cproduct t
                                  (\p. ITLIST
                                        (\i z. satake_pow complex_ring
                                                 (i * num_of_int
                                                    (dedekind_valuation
                                                      (ring_of_integers k,k)
                                                      I p a))
                                                 (ea p) (eb p) * z)
                                        l (Cx(&1))) *
                                 conv_op k f1 v x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann5_label "h") THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES; COMPLEX_MUL_LID; ETA_AX;
                EMPTY_SUBSET] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pf2") (LABEL_TAC "uf2")) THEN
    USE_THEN "pf2" (fun pf2 -> USE_THEN "h9" (fun p1 ->
     USE_THEN "uf2" (fun uf2 -> USE_THEN "h10" (fun u1 ->
       MP_TAC(MATCH_MP CBDANN5_PURE_UNIQUE_IMP
               (CONJ pf2 (CONJ p1 (CONJ uf2 u1)))))))) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p0:A->bool`; `t:(A->bool)->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih0") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sub")) THEN
  USE_THEN "ih0" (fun th -> USE_THEN "sub" (fun sth ->
    LABEL_TAC "ih" (MATCH_MP th sth))) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL [v "k"; v "a"; v "s"; v "s1"; v "fs"; v "p0"]
             CBDANN5_ANN_PRIME_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pf2") (LABEL_TAC "uf2")) THEN
  USE_THEN "ih" (fun ih ->
    let cst = rand(rand(lhand(snd(strip_forall(concl ih))))) in
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL
       [v "k"; v "s"; v "ul"; v "s1"; v "f1"; v "fa"; v "q1"; v "fs";
        v "fa"; cst] STF_PURE_REPLACE))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(q:A->bool) IN t` THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL [v "k"; v "a"; v "s"; v "s1"; v "fs"; v "q"]
               CBDANN5_ANN_PRIME_FACTS)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[cbd_local_spherical] THEN
      MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; GSYM cbd_local_spherical]
        THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CBDANN5_COMP_FIN_SPHERICAL THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
      MATCH_MP_TAC HECKE_CONVOLUTION_EQ_0_LEFT THEN
      ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f3:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (X_CHOOSE_THEN
    `q3:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (LABEL_TAC "u3") (LABEL_TAC "p3"))))) THEN
  USE_THEN "ih" (fun ih -> USE_THEN "p3" (fun p3 -> USE_THEN "u3" (fun u3 ->
    LABEL_TAC "e3" (MATCH_MP ih (CONJ p3 u3))))) THEN
  USE_THEN "ih" (fun ih ->
    let cst = rand(rand(lhand(snd(strip_forall(concl ih))))) in
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL
       [v "k"; v "alpha"; v "beta"; v "s0"; v "xc"; v "md"; v "ul"; v "s";
        v "nt"; v "ea"; v "eb"; v "chi"; v "cht"; v "s1"; v "fa"; v "p0";
        `num_of_int(dedekind_valuation
                      (ring_of_integers (k:A ring),k) I (p0:A->bool) a)`;
        v "f3"; v "q3"; cst; v "v"] CBDANN5_CLASS_POWER_FOLD))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  W(fun gl -> let v = cbdann5_fv gl in
    DISCH_THEN(MP_TAC o SPECL [v "l"; v "f2"; v "q2"])) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "pf2" ACCEPT_TAC;
      USE_THEN "uf2" (fun th -> MATCH_MP_TAC
        (MATCH_MP CBDANN5_FACTORIZATION_COMPS_EQ_IMP th)) THEN
      X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[IN_INSERT] THEN
      ASM_CASES_TAC `(q:A->bool) = p0` THENL
       [POP_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC CBDANN5_COMP_FIN_FOLD THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "e3" SUBST1_TAC THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; COMPLEX_MUL_ASSOC]);;
(* ------------------------------------------------------------------------- *)
(* 3h. The twin of a term of the companion: the pure tensor with the         *)
(* archimedean factor of f itself and the components of the j-th term. On a  *)
(* class space it acts as f does, times the product over the primes of a of  *)
(* the power sums of the parameters along the j-th composition.              *)
(* ------------------------------------------------------------------------- *)

let CBDANN5_TERM_TWIN = prove
 (`!(k:A ring) a j ul s s1 f fa fq fs.
      number_field k /\ ~(a = ring_0 k) /\ cbd_level k s ul /\
      (!p. p IN s ==> ~(a IN p)) /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
      is_unit_factorization k s1 f fa fq fs /\
      fa IN cbd_arch_accepted k /\
      (!p. p IN cbd_ann_primes k a
           ==> p IN s1 /\ fs p IN cbd_local_spherical k p)
      ==> ?f2 q2.
            cbd_pure_test_fn k (cbd_ktypes k) ul s1 f2 /\
            is_unit_factorization k s1 f2 fa q2
              (\p. if a IN p
                   then hecke_convolution
                          (general_linear_group
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers k) p)))
                          (local_integral_set k p) complex_ring
                          (fs p) (cbd_comp_fin k a j p)
                   else fs p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann5_label "h") THEN
  USE_THEN "h5" (LABEL_TAC "pr" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  W(fun (asl,w) ->
    let cj = rand(rand(snd(strip_exists w))) in
    let v = cbdann5_fv (asl,w) in
    MP_TAC(ISPECL
     [v "k"; v "s"; v "ul"; v "s1"; v "f"; v "fa"; v "fq"; v "fs";
      v "fa"; cj] STF_PURE_REPLACE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CBDANN5_ACCEPTED_IN_ALGEBRA THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(a:A) IN p` THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 k})`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "pr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(p:A->bool) IN cbd_ann_primes (k:A ring) a` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM]; ALL_TAC] THEN
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL [v "k"; v "a"; v "s"; v "s1"; v "fs"; v "p"]
               CBDANN5_ANN_PRIME_FACTS)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[cbd_local_spherical] THEN
      MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; GSYM cbd_local_spherical]
        THEN
      ASM_REWRITE_TAC[cbd_comp_fin] THEN
      MATCH_MP_TAC CBDANN5_COMP_FIN_SPHERICAL THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
      MATCH_MP_TAC HECKE_CONVOLUTION_EQ_0_LEFT THEN
      ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f3:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (X_CHOOSE_THEN
    `q3:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`f3:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `q3:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let CBDANN5_CLASS_TWIN_PRIMES = prove
 (`!(k:A ring) a j alpha beta s0 xc md ul s nt ea eb chi cht s1 f fa fq fs
    f2 q2 v.
      number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
      hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s ul /\
      (!p. p IN s ==> ~(a IN p)) /\ ~(a = ring_0 k) /\
      fa IN cbd_arch_algebra k (cbd_ktypes k) /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
      is_unit_factorization k s1 f fa fq fs /\
      (!p. p IN cbd_ann_primes k a
           ==> p IN s1 /\ fs p IN cbd_local_spherical k p) /\
      v IN cbd_class_space k s0 xc ul s (cbd_ktypes k) ((nt,ea,eb),chi,cht) /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f2 /\
      is_unit_factorization k s1 f2 fa q2
        (\p. if a IN p
             then hecke_convolution
                    (general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) p)))
                    (local_integral_set k p) complex_ring
                    (fs p) (cbd_comp_fin k a j p)
             else fs p)
      ==> conv_op k f2 v =
          (\x. cproduct (cbd_ann_primes k a)
                 (\p. ITLIST
                        (\i z. satake_pow complex_ring
                                 (i * num_of_int
                                        (dedekind_valuation
                                           (ring_of_integers k,k) I p a))
                                 (ea p) (eb p) * z)
                        (EL j (cbd_comp_list k a)) (Cx(&1))) *
               conv_op k f v x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann5_label "h") THEN
  USE_THEN "h9" (fun th ->
    let cl = CONJUNCTS(GEN_REWRITE_RULE I [cbd_pure_test_fn] th) in
    LABEL_TAC "fin" (el 0 cl) THEN LABEL_TAC "pr" (el 1 cl)) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "a"; v "alpha"; v "beta"; v "s0"; v "xc"; v "md"; v "ul";
      v "s"; v "nt"; v "ea"; v "eb"; v "chi"; v "cht"; v "s1"; v "fa";
      `EL j (cbd_comp_list (k:A ring) a)`; v "f"; v "fq"; v "fs"; v "v"]
     CBDANN5_CLASS_PRIMES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `cbd_ann_primes (k:A ring) a`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s1:(A->bool)->bool` THEN
    CONJ_TAC THENL [USE_THEN "fin" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun pth -> USE_THEN "h11" (fun th ->
      REWRITE_TAC[MATCH_MP th pth]));
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET_REFL] THEN
  W(fun gl -> let v = cbdann5_fv gl in
    DISCH_THEN(MP_TAC o SPECL [v "f2"; v "q2"])) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "h13" ACCEPT_TAC;
      USE_THEN "h14" (fun th -> MATCH_MP_TAC
        (MATCH_MP CBDANN5_FACTORIZATION_COMPS_EQ_IMP th)) THEN
      X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[cbd_comp_fin; cbd_ann_primes; IN_ELIM_THM] THEN
      FIRST_ASSUM(fun qth -> USE_THEN "pr" (fun th ->
        REWRITE_TAC[MATCH_MP th qth]))];
    DISCH_THEN ACCEPT_TAC]);;
(* ------------------------------------------------------------------------- *)
(* 3i. One term of the companion on a class space: the scalar is the product *)
(* over the primes of a of the power sums of the parameters along the j-th   *)
(* composition, times the ratio of the values of the archimedean character   *)
(* at the image of an accepted factor and at that factor (independent of the *)
(* factor: 3f).                                                              *)
(* ------------------------------------------------------------------------- *)

let CBDANN5_RATIO_ALGEBRA = prove
 (`!c1 c2 c3 c4 c5 c6 c7.
        ~(c2 = Cx(&0)) /\ c1 * c2 = c3 * c4 /\ c5 * c6 = c4 * c7
        ==> c1 * c7 = (c5 * c3 / c2) * c6`,
  CONV_TAC COMPLEX_FIELD);;

let CBDANN5_CLASS_TERM = prove
 (`!(k:A ring) a j alpha beta s0 xc md ul s nt ea eb chi cht s1 f fa fq fs
    f1 q1 v y0.
      number_field k /\ real_infinite_places k = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      is_slab_fundamental_domain k alpha beta s0 /\
      hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s ul /\
      (!p. p IN s ==> ~(a IN p)) /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
      is_unit_factorization k s1 f fa fq fs /\
      fa IN cbd_arch_accepted k /\
      (!p. p IN cbd_ann_primes k a
           ==> p IN s1 /\ fs p IN cbd_local_spherical k p) /\
      is_unit_factorization k s1 f1 (cbd_comp_arch k a j fa) q1
        (\p. if a IN p
             then hecke_convolution
                    (general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) p)))
                    (local_integral_set k p) complex_ring
                    (fs p) (cbd_comp_fin k a j p)
             else fs p) /\
      v IN cbd_class_space k s0 xc ul s (cbd_ktypes k) ((nt,ea,eb),chi,cht) /\
      ~(v y0 = Cx(&0))
      ==> !y. y IN group_carrier(general_linear_group(adele_ring k))
              ==> conv_op k f1 v y =
                  (cproduct (cbd_ann_primes k a)
                     (\p. ITLIST
                            (\i z. satake_pow complex_ring
                                     (i * num_of_int
                                            (dedekind_valuation
                                               (ring_of_integers k,k) I p a))
                                     (ea p) (eb p) * z)
                            (EL j (cbd_comp_list k a)) (Cx(&1))) *
                   cht(cbd_comp_arch k a j
                        (@fa. fa IN cbd_arch_accepted k /\
                              ~(cht fa = Cx(&0)))) /
                   cht(@fa. fa IN cbd_arch_accepted k /\
                            ~(cht fa = Cx(&0)))) *
                  conv_op k f v y`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann5_label "h") THEN
  USE_THEN "h12" (LABEL_TAC "alg" o MATCH_MP CBDANN5_ACCEPTED_IN_ALGEBRA) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL [v "k"; v "a"; v "j"; v "fa"]
             CBDANN5_COMP_ARCH_ACCEPTED)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dacc")] THEN
  USE_THEN "dacc"
   (LABEL_TAC "dalg" o MATCH_MP CBDANN5_ACCEPTED_IN_ALGEBRA) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "a"; v "j"; v "ul"; v "s"; v "s1"; v "f"; v "fa"; v "fq";
      v "fs"] CBDANN5_TERM_TWIN)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f2:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (X_CHOOSE_THEN
    `q2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "u2")))) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "a"; v "j"; v "alpha"; v "beta"; v "s0"; v "xc"; v "md";
      v "ul"; v "s"; v "nt"; v "ea"; v "eb"; v "chi"; v "cht"; v "s1";
      v "f"; v "fa"; v "fq"; v "fs"; v "f2"; v "q2"; v "v"]
     CBDANN5_CLASS_TWIN_PRIMES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "e2")] THEN
  USE_THEN "u2" (fun u2 ->
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL
       [v "k"; v "s0"; v "xc"; v "ul"; v "s";
        mk_pair(v "nt",mk_pair(v "ea",v "eb")); v "chi"; v "cht"; v "s1";
        rand(concl u2); v "v"] STF_CLASS_ARCH_FACTOR))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `tj:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
    (LABEL_TAC "tj")) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "s0"; v "xc"; v "ul"; v "s";
      mk_pair(v "nt",mk_pair(v "ea",v "eb")); v "chi"; v "cht"; v "s1";
      v "fs"; v "v"] STF_CLASS_ARCH_FACTOR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `t0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
    (LABEL_TAC "t0")) THEN
  X_GEN_TAC
   `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_THEN(LABEL_TAC "yin") THEN
  USE_THEN "tj" (fun th -> USE_THEN "h14" (fun u -> USE_THEN "dalg" (fun d ->
    USE_THEN "yin" (fun yth ->
      LABEL_TAC "e1" (MATCH_MP (MATCH_MP th (CONJ u d)) yth))))) THEN
  USE_THEN "tj" (fun th -> USE_THEN "u2" (fun u -> USE_THEN "alg" (fun d ->
    USE_THEN "yin" (fun yth -> USE_THEN "e2" (fun e2 ->
      LABEL_TAC "e2y"
       (CONV_RULE(LAND_CONV BETA_CONV)
         (GEN_REWRITE_RULE (LAND_CONV o RATOR_CONV) [e2]
           (MATCH_MP (MATCH_MP th (CONJ u d)) yth)))))))) THEN
  USE_THEN "t0" (fun th -> USE_THEN "h11" (fun u -> USE_THEN "alg" (fun d ->
    USE_THEN "yin" (fun yth ->
      LABEL_TAC "e3" (MATCH_MP (MATCH_MP th (CONJ u d)) yth))))) THEN
  ASM_CASES_TAC
   `?fb. fb IN cbd_arch_accepted (k:A ring) /\
         ~((cht:(((A->complex)->complex)^2^2->complex)->complex) fb =
           Cx(&0))`
  THENL
   [POP_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "sa") (LABEL_TAC "sn") o
      SELECT_RULE) THEN
    USE_THEN "sa" (fun sa ->
      W(fun gl -> let v = cbdann5_fv gl in
        MP_TAC(ISPECL
         [v "k"; v "a"; v "j"; v "s0"; v "xc"; v "ul"; v "s";
          mk_pair(v "nt",mk_pair(v "ea",v "eb")); v "chi"; v "cht";
          v "fa"; lhand(concl sa); v "v"; v "y0"] CBDANN5_CLASS_RATIO))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "ratio")] THEN
    USE_THEN "e1" SUBST1_TAC THEN
    MATCH_MP_TAC CBDANN5_RATIO_ALGEBRA THEN
    EXISTS_TAC
     `(cht:(((A->complex)->complex)^2^2->complex)->complex) fa` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "sn" ACCEPT_TAC;
      USE_THEN "ratio" ACCEPT_TAC;
      USE_THEN "e2y" ACCEPT_TAC];
    POP_ASSUM(LABEL_TAC "none" o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    USE_THEN "e1" SUBST1_TAC THEN USE_THEN "e3" SUBST1_TAC THEN
    USE_THEN "none" (fun th -> USE_THEN "h12" (fun a1 ->
      USE_THEN "dacc" (fun a2 ->
        REWRITE_TAC[MATCH_MP th a1; MATCH_MP th a2;
                    COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO])))]);;
(* ------------------------------------------------------------------------- *)
(* 3j. (C3) ANN_COMP_CLASS: on a class space the companion acts as f does,   *)
(* times cbd_comp_scalar of the table. The terms are pure test functions     *)
(* (3b), conv_op is additive over them (STF_CONV_OP_VSUM), and each term is  *)
(* 3i; off GL2 of the adeles conv_op is 0.                                   *)
(* ------------------------------------------------------------------------- *)

let ANN_COMP_CLASS = prove
 (`!(k:A ring) a.
       number_field k /\ real_infinite_places k = {} /\
       a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
       ==> (!ul s mi xc md s1 f f' alpha beta s0 tb v.
               cbd_level k s ul /\ cbd_annihilator_element k ul mi a /\
               (!p. p IN s ==> ~(a IN p)) /\
               hecke_character k xc /\ has_modulus k xc md /\
               cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
               cbd_companion k a s1 f f' /\
               is_slab_fundamental_domain k alpha beta s0 /\
               v IN cbd_class_space k s0 xc ul s (cbd_ktypes k) tb
               ==> conv_op k f' v =
                   (\y. (cbd_comp_scalar k a) tb * conv_op k f v y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  W(fun gl -> let v = cbdann5_fv gl in SPEC_TAC(v "tb",v "tb")) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`nt:A->bool`; `ea:(A->bool)->complex`; `eb:(A->bool)->complex`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(((A->complex)->complex)^2^2->complex)->complex`] THEN
  DISCH_THEN(cbdann5_label "h") THEN
  ASM_CASES_TAC
   `(v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) =
    (\x. Cx(&0))`
  THENL
   [ASM_REWRITE_TAC[CBDANN5_CONV_OP_ZERO; COMPLEX_MUL_RZERO]; ALL_TAC] THEN
  POP_ASSUM(X_CHOOSE_THEN
    `y0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
    (LABEL_TAC "y0") o REWRITE_RULE[FUN_EQ_THM; NOT_FORALL_THM]) THEN
  USE_THEN "h7" (X_CHOOSE_THEN `fa:((A->complex)->complex)^2^2->complex`
   (X_CHOOSE_THEN
     `fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
   (X_CHOOSE_THEN
     `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`
   (X_CHOOSE_THEN
     `fj:num->(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
         ->complex`
     (LABEL_TAC "tm")))) o
   REWRITE_RULE[cbd_companion; cbd_companion_from]) THEN
  USE_THEN "h1" (fun h1 -> USE_THEN "h2" (fun h2 -> USE_THEN "h3" (fun h3 ->
    USE_THEN "h6" (fun h6 -> USE_THEN "tm" (fun tm ->
      LABEL_TAC "pt" (MATCH_MP CBDANN5_TERMS_PURE
        (end_itlist CONJ
          (map ASSUME
             [`number_field (k:A ring)`;
              `real_infinite_places (k:A ring) = {}`;
              `(a:A) IN ring_carrier(ring_of_integers k)`;
              `~((a:A) = ring_0 k)`] @ [h1; h2; h3; h6; tm])))))))) THEN
  USE_THEN "tm" (cbdann5_label "c" o
    GEN_REWRITE_RULE I [cbd_companion_terms]) THEN
  USE_THEN "c5" SUBST1_TAC THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL [v "k"; `cbd_comp_card (k:A ring) a`; v "fj"; v "v"]
             STF_CONV_OP_VSUM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun jth -> USE_THEN "pt" (fun th ->
        ACCEPT_TAC(MATCH_MP CBDANN5_PURE_CC (MATCH_MP th jth))));
      USE_THEN "h9" (fun th ->
        ACCEPT_TAC(MATCH_MP CBDANN5_CLASS_MEMBER_CONTINUOUS th))];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; cbd_comp_scalar] THEN
  X_GEN_TAC
   `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `(y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  THENL [ALL_TAC; ASM_REWRITE_TAC[conv_op; COMPLEX_MUL_RZERO]] THEN
  FIRST_ASSUM(fun jth -> USE_THEN "c4" (fun th -> MP_TAC(MATCH_MP th jth)))
  THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN
     `qj:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
     (LABEL_TAC "uj"))) THEN
  USE_THEN "h8" (fun sl -> USE_THEN "h4" (fun hc -> USE_THEN "h5" (fun hm ->
   USE_THEN "h1" (fun lv -> USE_THEN "h3" (fun h3 -> USE_THEN "h6" (fun pf ->
    USE_THEN "c1" (fun c1 -> USE_THEN "c2" (fun c2 -> USE_THEN "c3" (fun c3 ->
     USE_THEN "uj" (fun uj -> USE_THEN "h9" (fun cl -> USE_THEN "y0" (fun y0 ->
      MP_TAC(MATCH_MP CBDANN5_CLASS_TERM
        (end_itlist CONJ
          (map ASSUME
             [`number_field (k:A ring)`;
              `real_infinite_places (k:A ring) = {}`;
              `(a:A) IN ring_carrier(ring_of_integers k)`;
              `~((a:A) = ring_0 k)`] @
           [sl; hc; hm; lv; h3; pf; c1; c2; c3; uj; cl; y0])))))))))))))))
  THEN
  DISCH_THEN(fun th ->
    FIRST_ASSUM(fun yth -> REWRITE_TAC[MATCH_MP th yth])));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_ann_companion_saved_interface;;
type_invention_error := cbd_ann_companion_saved_tie;;
