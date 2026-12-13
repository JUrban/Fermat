(* ========================================================================= *)
(* The horocycle kernel of the real partner of a wave piece at the place C   *)
(* over R (Langlands-Tunnell; supplement of the family                       *)
(* FLT/cbd_real_*.ml).                                                       *)
(*                                                                           *)
(* Setting: k a number field with one infinite place v, real; l an extension *)
(* of degree 2 without real place, w its infinite place; pa a bi-invariant   *)
(* element of the archimedean algebra of l. The real partner of pa           *)
(* (cbd_real_arch_partner, FLT/cbd_defs.ml) is the sum of the two            *)
(* summands of weight 0 and -1 of the base change of pa; the wave piece      *)
(* cbd_arch_wave l w c r pa is the wave operator W_c of cbd_real_wave.ml     *)
(* applied to pa at the complex place and read at r times the argument.      *)
(*                                                                           *)
(* CR_ARCH_PARTNER_WAVE_KERNEL (the adelic form of CR_BC_WAVE): for f, f'    *)
(*   with unit factorizations with the same finite components and the        *)
(*   archimedean factors cbd_real_arch_partner (k,l) h sg pa and             *)
(*   cbd_real_arch_partner (k,l) h sg (cbd_arch_wave l w c r pa), &0 < r,    *)
(*   and x, y in GL2 of the adeles of k, the horocycle integral              *)
(*     HOR q z = the integral over t in the adeles, for the chosen Haar      *)
(*               measure of their additive group, of q((x^-1 n(t)) z),       *)
(*               n(t) = [[1,t],[0,1]],                                       *)
(*   satisfies                                                               *)
(*     HOR f' y = Cx(exp(--c)) * HOR f (D1 y) + Cx(exp c) * HOR f (D2 y),    *)
(*   D1 = arch_gl_incl_at k v (diag(r^2 exp c,r^2 exp(--c))) and D2 the same *)
(*   with c and --c exchanged.                                               *)
(*                                                                           *)
(* Method. (1) On GL2(C) the function of the wave piece is ps_r = (\m. ps    *)
(* (r m)), ps = cbd_real_wave c ph, ph the function of pa: it is smooth with *)
(* compact support, bi-invariant under U(2), and its twisted split transform *)
(* at (a1,a2) is r^-2 times that of ps at (r^2 a1,r^2 a2) (part 1).          *)
(* (2) On GL2(R), for F smooth with compact support and of so2_bi_weight m,  *)
(* the integral over u of F(a n(u) y), a = rot s [[p1,p3],[0,p2]], y =       *)
(* [[y1,y3],[0,y2]] rot t, is a phase times split_transform F (p1 y1) (p2    *)
(* y2) / abs(p1 y2) (CRW_HOR_TRIANGULAR); every real 2 x 2 matrix has both   *)
(* decompositions; the split transforms of cbd_real_bc m ps_r and of         *)
(* cbd_real_bc m ph are related at ALL nonzero arguments (CR_BC_CLASS,       *)
(* CR_WAVE_CLASS, CR_ABEL_SPLIT_NEG, CR_ABEL_SPLIT_ZERO_DET_NEG), which      *)
(* gives the identity on GL2(R) (CRW_HOR_WAVE). (3) The infinite adeles of k *)
(* are the real line (CR_ARCH_RING_ISO_REAL): the image of the Lebesgue      *)
(* measure is a Haar measure of their additive group, and the integral over  *)
(* the infinite adeles of the archimedean factor along the horocycle is the  *)
(* integral of (2) (CRW_ARCH_SLICE). (4) The adeles are the product of the   *)
(* infinite and the finite adeles; the chosen Haar measure is a positive     *)
(* multiple, for the integrals of ALL functions, of the product of Haar      *)
(* measures of the factors (HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE,           *)
(* HAAR_MEASURE_PROD_GROUP); on the horocycle a factorizable function is a   *)
(* tensor a(infinite part) * b(finite part), and the integral of a tensor    *)
(* over a product measure is the product of the integrals as soon as the     *)
(* FIRST factor is integrable (MEASURE_INTEGRAL_PROD_TENSOR_GEN, MEASURE_    *)
(* INTEGRAL_PROD_GL2_HOROCYCLE: no integrability of the finite slice is      *)
(* needed).                                                                  *)
(*                                                                           *)
(* Needs FLT/cbd_defs.ml (the definitions of cyclic base change for          *)
(* GL2), FLT/cbd_real_adelic.ml, FLT/cbd_real_wave.ml and                    *)
(* FLT/cbd_real_partner.ml (the real partner: CRS_FIELD_FACTS,               *)
(* CRS_ALGEBRA_TEST_FACTOR and the data tactics). The loads run with         *)
(* type_invention_error off and the text of this file with                   *)
(* type_invention_error on; the interface is saved before the pins of the    *)
(* numeral priorities; both are put back at the end.                         *)
(* ========================================================================= *)

let cbd_real_wavekernel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_wave.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
type_invention_error := true;;

let cbd_real_wavekernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A. Restated from files outside the closure of this file.                  *)
(* The original is named at each.                                            *)
(* ------------------------------------------------------------------------- *)

(* MEASURE_REAL_INTEGRABLE_MEASURE_SCALE of FLT/cuspunfold.ml (also a        *)
(* local lemma of MEASURE_REAL_INTEGRAL_MEASURE_SCALE, FLT/                  *)
(* twistedorbital.ml, whose proof this is).                                  *)
let CRW_MEASURE_REAL_INTEGRABLE_SCALE = prove
 (`!(m:A measure_space) (c:real) (p:A->real).
     &0 < c
     ==> (measure_real_integrable (measure_scale c m) p <=>
          measure_real_integrable m p)`,
  let RIC = prove
   (`!(p:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * p t) real_integrable_on s <=> p real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
        MATCH_MP REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((c:real) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[measure_real_integrable; measure_measurable;
               MEASURE_SCALE_COMPONENTS; RIC]);;

(* MEASURE_INTEGRAL_MEASURE_SCALE of FLT/cuspunfold.ml (WARC_MEASURE_        *)
(* INTEGRABLE_SCALE, WARC_MEASURE_INTEGRAL_SCALE of FLT/weilarch.ml).        *)
let CRW_MEASURE_INTEGRAL_SCALE = prove
 (`!(m:A measure_space) (c:real) (f:A->real^N).
     &0 < c
     ==> (measure_integrable (measure_scale c m) f <=>
          measure_integrable m f) /\
         measure_integral (measure_scale c m) f = c % measure_integral m f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_integrable (measure_scale c m) (f:A->real^N) <=>
    measure_integrable m f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[measure_integrable; CRW_MEASURE_REAL_INTEGRABLE_SCALE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_integral] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT; VEC_COMPONENT;
               REAL_MUL_RZERO; MEASURE_REAL_INTEGRAL_MEASURE_SCALE]);;

(* MEASURE_INTEGRABLE_IMP_MEASURABLE of FLT/cuspunfold.ml (APSB_             *)
(* INTEGRABLE_IMP_MEASURABLE of FLT/adelicpoissonsb.ml).                     *)
let CRW_INTEGRABLE_IMP_MEASURABLE = prove
 (`!(m:A measure_space) (f:A->real^N).
     measure_integrable m f ==> measure_measurable m f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[measure_integrable; MEASURE_MEASURABLE_COMPONENTWISE] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
  DISCH_THEN(MP_TAC o SPECL [`1`; `t:real`]) THEN
  REWRITE_TAC[LE_REFL; LIFT_COMPONENT; o_THM]);;

(* APSB_MEASURABLE_COMPLEX_MUL of FLT/adelicpoissonsb.ml.                    *)
let CRW_MEASURABLE_COMPLEX_MUL = prove
 (`!(m:A measure_space) (a:A->complex) (b:A->complex).
     measure_measurable m a /\ measure_measurable m b
     ==> measure_measurable m (\z. a z * b z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:A. (a:A->complex) z * (b:A->complex) z) =
    (\w:real^(2,2)finite_sum. fstcart w * sndcart w) o
    (\z. pastecart (a z) (b z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[MEASURE_MEASURABLE_PASTECART]; ALL_TAC] THEN
  GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]);;

(* TWYL_HAAR_MEASURE_SETS_SUBSET, TWYL_HAAR_MEASURE_EQ_SCALE and TWYL_HAAR_  *)
(* INTEGRAL_MULTIPLE of FLT/thetaweyl.ml: two Haar measures of a second      *)
(* countable group have the same measurable sets (a measurable set is a      *)
(* Borel set up to a null set, a null set lies in a Borel null set, and      *)
(* measure spaces are complete), so one is a positive multiple of the other  *)
(* as a measure space, and the integrals of EVERY function are proportional. *)
let CRW_HAAR_MEASURE_SETS_SUBSET = prove
 (`!(G:A group) top m m' s.
     haar_measure G top m /\ haar_measure G top m' /\
     second_countable top /\ s IN measure_sets m
     ==> s IN measure_sets m'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `m':A measure_space`]
    HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U")))) THEN
  SUBGOAL_THEN
   `radon_measure top (m:A measure_space) /\
    radon_measure top (m':A measure_space)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    UNDISCH_TAC `haar_measure (G:A group) top m'` THEN
    REWRITE_TAC[haar_measure] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!b:A->bool. borel_in top b ==> b IN measure_sets m) /\
    (!b:A->bool. borel_in top b ==> b IN measure_sets m')`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `radon_measure top (m:A measure_space)` THEN
    UNDISCH_TAC `radon_measure top (m':A measure_space)` THEN
    REWRITE_TAC[radon_measure] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t:A->bool. borel_in top t /\
                measure_null m ((s DIFF t) UNION (t DIFF s))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `radon_measure top (m:A measure_space)` THEN
    REWRITE_TAC[radon_measure] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->bool` o el 2 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`;
                 `(s DIFF t) UNION (t DIFF s):A->bool`]
    RADON_MEASURE_NULL_BOREL_HULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `measure_null m' (b:A->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `measure_null m (b:A->bool)` THEN
    REWRITE_TAC[measure_null] THEN STRIP_TAC THEN
    REMOVE_THEN "U" (MP_TAC o SPEC `b:A->bool`) THEN
    ASM_SIMP_TAC[REAL_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `((s DIFF t) UNION (t DIFF s):A->bool) IN measure_sets m'`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_NULL_COMPLETE THEN EXISTS_TAC `b:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->bool) IN measure_sets m'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `s:A->bool =
    (t DIFF ((s DIFF t) UNION (t DIFF s))) UNION
    (((s DIFF t) UNION (t DIFF s)) DIFF t)`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_SETS_UNION; MEASURE_SETS_DIFF]);;

let CRW_HAAR_MEASURE_EQ_SCALE = prove
 (`!(G:A group) top m m'.
     haar_measure G top m /\ haar_measure G top m' /\ second_countable top
     ==> ?a. &0 < a /\ m' = measure_scale a m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `m':A measure_space`]
    HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `a:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U"))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `measure_sets (m':A measure_space) = measure_sets (m:A measure_space)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `s:A->bool` THEN EQ_TAC THEN
    DISCH_TAC THEN MATCH_MP_TAC CRW_HAAR_MEASURE_SETS_SUBSET THENL
     [MAP_EVERY EXISTS_TAC
       [`G:A group`; `top:A topology`; `m':A measure_space`];
      MAP_EVERY EXISTS_TAC
       [`G:A group`; `top:A topology`; `m:A measure_space`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:A->bool. (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A->bool` THEN
    ASM_CASES_TAC `(s:A->bool) IN measure_sets m` THENL
     [USE_THEN "U" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `~((s:A->bool) IN measure_finite m) /\ ~(s IN measure_finite m')`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN
        DISCH_THEN(MP_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE; REAL_MUL_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SPACE_EQ THEN
  ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION]; ASM_REWRITE_TAC[FUN_EQ_THM]]);;

let CRW_HAAR_INTEGRAL_MULTIPLE = prove
 (`!(G:A group) top m m'.
     haar_measure G top m /\ haar_measure G top m' /\ second_countable top
     ==> ?a. &0 < a /\
             !f:A->real^N.
                (measure_integrable m' f <=> measure_integrable m f) /\
                measure_integral m' f = a % measure_integral m f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CRW_HAAR_MEASURE_EQ_SCALE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[CRW_MEASURE_INTEGRAL_SCALE]);;

(* TWYL_INTEGRABLE_NORM of FLT/thetaweyl.ml: the norm of an integrable       *)
(* function is integrable.                                                   *)
let CRW_INTEGRABLE_NORM = prove
 (`!(m:A measure_space) (f:A->real^N).
     measure_integrable m f ==> measure_real_integrable m (\x. norm(f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_measurable m (f:A->real^N)` ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `t:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o REWRITE_RULE[measure_integrable])
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
    REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n <= dimindex(:N)
        ==> measure_real_integrable m
             (\x. sum(1..n) (\i. abs((f:A->real^N) x$i)))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_EQ; MEASURE_REAL_INTEGRAL_ZERO];
      DISCH_TAC THEN
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
      MP_TAC(ISPECL [`m:A measure_space`;
                     `\x:A. sum(1..n) (\i. abs((f:A->real^N) x$i))`;
                     `\x:A. abs((f:A->real^N) x$(SUC n))`]
                    MEASURE_REAL_INTEGRAL_ADD) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `SUC n` o REWRITE_RULE[measure_integrable])
        THEN
      ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC n`] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o
                 ONCE_REWRITE_RULE[MEASURE_REAL_INTEGRABLE_ABS_EQ]) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_measurable m (lift o (\x. norm((f:A->real^N) x)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `lift o (\x. norm((f:A->real^N) x)) = (lift o norm) o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. norm((f:A->real^N) x)`;
                 `\x:A. sum(1..dimindex(:N)) (\i. abs((f:A->real^N) x$i))`]
                MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ASM_SIMP_TAC[LE_REFL; NORM_POS_LE; NORM_LE_L1]);;

(* TWYL_PROD_MEASURABLE_FST and TWYL_PROD_MEASURABLE_SND of FLT/             *)
(* thetaweyl.ml: a function of one coordinate is measurable for the product  *)
(* of two sigma-finite measures if it is measurable for its factor.          *)
let CRW_PROD_MEASURABLE_FST = prove
 (`!(m1:A measure_space) (m2:B measure_space) (p:A->real^N).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_measurable m1 p
     ==> measure_measurable (prod_measure m1 m2) (\z. p(FST z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_measurable] THEN STRIP_TAC THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | z IN measure_carrier
              (prod_measure (m1:A measure_space) (m2:B measure_space)) /\
         (p:A->real^N) (FST z) IN u} =
    {x | x IN measure_carrier m1 /\ p x IN u} CROSS measure_carrier m2`
  SUBST1_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; EXTENSION; FORALL_PAIR_THM;
                IN_ELIM_THM; IN_CROSS; FST] THEN
    REPEAT GEN_TAC THEN CONV_TAC TAUT;
    MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
    ASM_SIMP_TAC[MEASURE_SETS_CARRIER]]);;

let CRW_PROD_MEASURABLE_SND = prove
 (`!(m1:A measure_space) (m2:B measure_space) (q:B->real^N).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_measurable m2 q
     ==> measure_measurable (prod_measure m1 m2) (\z. q(SND z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_measurable] THEN STRIP_TAC THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | z IN measure_carrier
              (prod_measure (m1:A measure_space) (m2:B measure_space)) /\
         (q:B->real^N) (SND z) IN u} =
    measure_carrier m1 CROSS {y | y IN measure_carrier m2 /\ q y IN u}`
  SUBST1_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; EXTENSION; FORALL_PAIR_THM;
                IN_ELIM_THM; IN_CROSS; SND] THEN
    REPEAT GEN_TAC THEN CONV_TAC TAUT;
    MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
    ASM_SIMP_TAC[MEASURE_SETS_CARRIER]]);;

(* TWYL_PROD_INTEGRAL_TENSOR of FLT/thetaweyl.ml: the integral of a          *)
(* pure tensor p(FST z) * q(SND z) over the product of two sigma-finite      *)
(* measures, for integrable p and q, is the product of the integrals         *)
(* (Tonelli for the norm, then Fubini).                                      *)
let CRW_PROD_INTEGRAL_TENSOR = prove
 (`!(m1:A measure_space) (m2:B measure_space) (p:A->complex) (q:B->complex).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_integrable m1 p /\ measure_integrable m2 q
     ==> measure_integrable (prod_measure m1 m2) (\z. p(FST z) * q(SND z)) /\
         measure_integral (prod_measure m1 m2) (\z. p(FST z) * q(SND z)) =
         measure_integral m1 p * measure_integral m2 q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_measurable
      (prod_measure (m1:A measure_space) (m2:B measure_space))
      (\z. (p:A->complex)(FST z) * (q:B->complex)(SND z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CRW_MEASURABLE_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CRW_PROD_MEASURABLE_FST;
      MATCH_MP_TAC CRW_PROD_MEASURABLE_SND] THEN
    ASM_SIMP_TAC[CRW_INTEGRABLE_IMP_MEASURABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable
      (prod_measure (m1:A measure_space) (m2:B measure_space))
      (\z. norm((p:A->complex)(FST z)) * norm((q:B->complex)(SND z)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI THEN ASM_REWRITE_TAC[FST; SND] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `lift o (\z. norm((p:A->complex)(FST z)) *
                    norm((q:B->complex)(SND z))) =
        (lift o norm) o (\z. p(FST z) * q(SND z))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; COMPLEX_NORM_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM] THEN
      REWRITE_TAC[o_DEF; CONTINUOUS_AT_LIFT_NORM];
      SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; CRW_INTEGRABLE_NORM];
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; CRW_INTEGRABLE_NORM] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; CRW_INTEGRABLE_NORM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable
      (prod_measure (m1:A measure_space) (m2:B measure_space))
      (\z. (p:A->complex)(FST z) * (q:B->complex)(SND z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    UNDISCH_TAC
     `measure_measurable
        (prod_measure (m1:A measure_space) (m2:B measure_space))
        (\z. (p:A->complex)(FST z) * (q:B->complex)(SND z))` THEN
    REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; MEASURE_MEASURABLE_REAL;
                o_THM] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[FST; SND; MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* B. New general lemmas.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The integral of a pure tensor over the product of two sigma-finite        *)
(* measures is the product of the integrals as soon as the FIRST factor is   *)
(* integrable: if the second factor is not integrable both sides are 0 (the  *)
(* tensor is then either not integrable, or integrable with all its slices   *)
(* y |-> p x * q y of integral 0, and Fubini applies).                       *)
let MEASURE_INTEGRAL_PROD_TENSOR_GEN = prove
 (`!(m1:A measure_space) (m2:B measure_space) (p:A->complex) (q:B->complex).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_integrable m1 p
     ==> measure_integral (prod_measure m1 m2) (\z. p(FST z) * q(SND z)) =
         measure_integral m1 p * measure_integral m2 q`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `measure_integrable m2 (q:B->complex)` THENL
   [ASM_SIMP_TAC[CRW_PROD_INTEGRAL_TENSOR]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_integral m2 (q:B->complex) = Cx(&0)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  ASM_CASES_TAC
   `measure_integrable
      (prod_measure (m1:A measure_space) (m2:B measure_space))
      (\z. (p:A->complex)(FST z) * (q:B->complex)(SND z))`
  THENL
   [ALL_TAC; ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[FST; SND; MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; ETA_AX] THEN
  SUBGOAL_THEN `measure_integral m2 (q:B->complex) = Cx(&0)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]);;

(* An affine substitution preserves absolute integrability over the whole    *)
(* space.                                                                    *)
let ABSOLUTELY_INTEGRABLE_AFFINITY_UNIV = prove
 (`!(f:real^M->real^N) (m:real) (c:real^M).
     f absolutely_integrable_on (:real^M) /\ ~(m = &0)
     ==> (\x. f(m % x + c)) absolutely_integrable_on (:real^M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `(:real^M)`; `m:real`; `c:real^M`]
    ABSOLUTELY_INTEGRABLE_AFFINITY) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (\x:real^M. inv m % x + --(inv m % c)) (:real^M) = (:real^M)`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC IMAGE_AFFINITY_UNIV THEN ASM_REWRITE_TAC[REAL_INV_EQ_0]);;

(* Polar coordinates of a pair of real numbers.                              *)
let REAL_POLAR_PAIR = prove
 (`!(x:real) (y:real).
     ?(rho:real) (t:real). x = rho * cos t /\ y = rho * sin t`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(x:real) = &0 /\ (y:real) = &0` THENL
   [MAP_EVERY EXISTS_TAC [`&0:real`; `&0:real`] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO];
    ALL_TAC] THEN
  ABBREV_TAC `rho = sqrt((x:real) pow 2 + (y:real) pow 2)` THEN
  SUBGOAL_THEN
   `&0 < rho /\ rho pow 2 = (x:real) pow 2 + (y:real) pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN
    SUBGOAL_THEN `&0 < (x:real) pow 2 + (y:real) pow 2` ASSUME_TAC THENL
     [MP_TAC(SPECL [`x:real`; `y:real`] REAL_SOS_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(x:real) / rho`; `(y:real) / rho`] CIRCLE_SINCOS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `rho pow 2 = (x:real) pow 2 + (y:real) pow 2` THEN
    UNDISCH_TAC `&0 < rho` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`rho:real`; `t:real`] THEN
  UNDISCH_TAC `(y:real) / rho = sin t` THEN
  UNDISCH_TAC `(x:real) / rho = cos t` THEN
  UNDISCH_TAC `&0 < rho` THEN CONV_TAC REAL_FIELD);;

(* Every real 2 x 2 matrix is an upper triangular matrix times a rotation,   *)
(* and a rotation times an upper triangular matrix (no condition on the      *)
(* determinant; the rotations are written as in so2_bi_weight).              *)
let REAL_MAT2_UPPER_ROTATION = prove
 (`!m:real^2^2.
     ?(a:real) (b:real) (d:real) (t:real).
        m = ring_mat2 a b (&0) d **
            ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`(m:real^2^2)$2$2`; `--((m:real^2^2)$2$1)`]
    REAL_POLAR_PAIR) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`rho:real`; `t:real`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(m:real^2^2)$1$1 * cos t + m$1$2 * sin t`;
    `(m:real^2^2)$1$2 * cos t - m$1$1 * sin t`; `rho:real`; `t:real`] THEN
  GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MAT2_MUL_REAL; RING_MAT2_EQ] THEN
  MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
  UNDISCH_TAC `--((m:real^2^2)$2$1) = rho * sin t` THEN
  UNDISCH_TAC `(m:real^2^2)$2$2 = rho * cos t` THEN
  CONV_TAC REAL_RING);;

let REAL_MAT2_ROTATION_UPPER = prove
 (`!m:real^2^2.
     ?(t:real) (a:real) (b:real) (d:real).
        m = ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) **
            ring_mat2 a b (&0) d`,
  GEN_TAC THEN
  MP_TAC(SPECL [`(m:real^2^2)$1$1`; `--((m:real^2^2)$2$1)`]
    REAL_POLAR_PAIR) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`rho:real`; `t:real`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`t:real`; `rho:real`;
    `(m:real^2^2)$1$2 * cos t - m$2$2 * sin t`;
    `(m:real^2^2)$1$2 * sin t + m$2$2 * cos t`] THEN
  GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MAT2_MUL_REAL; RING_MAT2_EQ] THEN
  MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
  UNDISCH_TAC `--((m:real^2^2)$2$1) = rho * sin t` THEN
  UNDISCH_TAC `(m:real^2^2)$1$1 = rho * cos t` THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* C. The horocycle element x^-1 n(t) y of GL2 of a ring, n(t) = [[1,t],     *)
(* [0,1]]: its image under a ring homomorphism, and the splitting of a       *)
(* horocycle integral over a product ring. (The second needs                 *)
(* MEASURE_INTEGRAL_PROD_TENSOR_GEN above.)                                  *)
(* ------------------------------------------------------------------------- *)

(* The element x^-1 n(t) y of GL2 and its image under a ring homomorphism.   *)
let GL2_HOROCYCLE_RING_MATRIX_MAP = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (x:A^2^2) (y:A^2^2) (t:A).
     ring_homomorphism (r,r') f /\
     x IN group_carrier(general_linear_group r) /\
     y IN group_carrier(general_linear_group r) /\
     t IN ring_carrier r
     ==> ring_matrix_mul r
           (ring_matrix_mul r (ring_matrix_inv r x)
              (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r))) y IN
         group_carrier(general_linear_group r) /\
         ring_matrix_map f
           (ring_matrix_mul r
              (ring_matrix_mul r (ring_matrix_inv r x)
                 (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r))) y) =
         ring_matrix_mul r'
           (ring_matrix_mul r' (ring_matrix_inv r' (ring_matrix_map f x))
              (ring_mat2 (ring_1 r') (f t) (ring_0 r') (ring_1 r')))
           (ring_matrix_map f y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `n:A^2^2 = ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r)` THEN
  SUBGOAL_THEN `(n:A^2^2) IN group_carrier(general_linear_group r)`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (f:A->B) (n:A^2^2) =
    ring_mat2 (ring_1 r') (f(t:A)) (ring_0 r') (ring_1 r')`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  MP_TAC(ISPEC `general_linear_group (r:A ring):(A^2^2)group` GROUP_INV) THEN
  MP_TAC(ISPEC `general_linear_group (r:A ring):(A^2^2)group` GROUP_MUL) THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_inv r (x:A^2^2) IN group_carrier(general_linear_group r)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul r (ring_matrix_inv r (x:A^2^2)) n IN
    group_carrier(general_linear_group r)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* The integral over a product measure of f = fa (first parts) * fb (second  *)
(* parts) along the horocycle: the product of the integrals over the two     *)
(* factors, as soon as the slice of the first factor is integrable.          *)
let MEASURE_INTEGRAL_PROD_GL2_HOROCYCLE = prove
 (`!(r1:A ring) (r2:B ring) (m1:A measure_space) (m2:B measure_space)
    (fa:A^2^2->complex) (fb:B^2^2->complex) (f:(A#B)^2^2->complex)
    (x:(A#B)^2^2) (y:(A#B)^2^2).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_carrier m1 = ring_carrier r1 /\
     measure_carrier m2 = ring_carrier r2 /\
     (!z. z IN group_carrier(general_linear_group(prod_ring r1 r2))
          ==> f z = fa(ring_matrix_map FST z) * fb(ring_matrix_map SND z)) /\
     x IN group_carrier(general_linear_group(prod_ring r1 r2)) /\
     y IN group_carrier(general_linear_group(prod_ring r1 r2)) /\
     measure_integrable m1
       (\s. fa(ring_matrix_mul r1
                 (ring_matrix_mul r1
                    (ring_matrix_inv r1 (ring_matrix_map FST x))
                    (ring_mat2 (ring_1 r1) s (ring_0 r1) (ring_1 r1)))
                 (ring_matrix_map FST y)))
     ==> measure_integral (prod_measure m1 m2)
           (\t. f(ring_matrix_mul (prod_ring r1 r2)
                    (ring_matrix_mul (prod_ring r1 r2)
                       (ring_matrix_inv (prod_ring r1 r2) x)
                       (ring_mat2 (ring_1(prod_ring r1 r2)) t
                                  (ring_0(prod_ring r1 r2))
                                  (ring_1(prod_ring r1 r2))))
                    y)) =
         measure_integral m1
           (\s. fa(ring_matrix_mul r1
                     (ring_matrix_mul r1
                        (ring_matrix_inv r1 (ring_matrix_map FST x))
                        (ring_mat2 (ring_1 r1) s (ring_0 r1) (ring_1 r1)))
                     (ring_matrix_map FST y))) *
         measure_integral m2
           (\u. fb(ring_matrix_mul r2
                     (ring_matrix_mul r2
                        (ring_matrix_inv r2 (ring_matrix_map SND x))
                        (ring_mat2 (ring_1 r2) u (ring_0 r2) (ring_1 r2)))
                     (ring_matrix_map SND y)))`,
  let lemma = prove
   (`!(m:(A#B)measure_space) (p:A#B->complex) (q:A#B->complex).
       (!z. z IN measure_carrier m ==> p z = q z)
       ==> measure_integral m p = measure_integral m q`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP MEASURE_INTEGRAL_EQ_ON) THEN SIMP_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m1:A measure_space`; `m2:B measure_space`;
    `\s:A. (fa:A^2^2->complex)
            (ring_matrix_mul r1
               (ring_matrix_mul r1
                  (ring_matrix_inv r1 (ring_matrix_map FST (x:(A#B)^2^2)))
                  (ring_mat2 (ring_1 r1) s (ring_0 r1) (ring_1 r1)))
               (ring_matrix_map FST (y:(A#B)^2^2)))`;
    `\u:B. (fb:B^2^2->complex)
            (ring_matrix_mul r2
               (ring_matrix_mul r2
                  (ring_matrix_inv r2 (ring_matrix_map SND (x:(A#B)^2^2)))
                  (ring_mat2 (ring_1 r2) u (ring_0 r2) (ring_1 r2)))
               (ring_matrix_map SND (y:(A#B)^2^2)))`]
   MEASURE_INTEGRAL_PROD_TENSOR_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC lemma THEN
  ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST;
                  SND] THEN
  MAP_EVERY X_GEN_TAC [`s:A`; `u:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`prod_ring (r1:A ring) (r2:B ring)`; `r1:A ring`; `FST:A#B->A`;
    `x:(A#B)^2^2`; `y:(A#B)^2^2`; `(s,u):A#B`]
   GL2_HOROCYCLE_RING_MATRIX_MAP) THEN
  MP_TAC(ISPECL
   [`prod_ring (r1:A ring) (r2:B ring)`; `r2:B ring`; `SND:A#B->B`;
    `x:(A#B)^2^2`; `y:(A#B)^2^2`; `(s,u):A#B`]
   GL2_HOROCYCLE_RING_MATRIX_MAP) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND; PROD_RING;
                  IN_CROSS; FST; SND] THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Part 1. The dilation x |-> ps(r x) of a function on GL2(C): it keeps the  *)
(* class (smooth with compact support, bi-invariant under U(2)), and the     *)
(* twisted split transform at (a1,a2) becomes r^-2 times that at             *)
(* (r^2 a1,r^2 a2). The matrix r x is ring_matrix_map (\z. Cx r * z) x.      *)
(* ========================================================================= *)

(* The dilation in the eight real coordinates, and its determinant.          *)
let CRW_SCALE_COORDS = prove
 (`!(s:real) (x:real^8).
     ring_matrix_map (\z. Cx s * z)
       (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                  (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2) =
     ring_mat2 (complex((s % x)$1,(s % x)$2)) (complex((s % x)$3,(s % x)$4))
               (complex((s % x)$5,(s % x)$6)) (complex((s % x)$7,(s % x)$8))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ; VECTOR_MUL_COMPONENT;
              COMPLEX_EQ; RE_MUL_CX; IM_MUL_CX; RE; IM]);;

let CRW_SCALE_DET = prove
 (`!(s:complex) (m:complex^2^2).
     ring_matrix_det complex_ring (ring_matrix_map (\z. s * z) m) =
     s pow 2 * ring_matrix_det complex_ring m`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2;
              COMPLEX_RING_MATRIX_DET_MAT2] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* Invariance under U(2): scalars are central.                               *)
let CRW_SCALE_U2 = prove
 (`!(r:real) (ps:complex^2^2->complex).
     cbd_real_u2_bi_invariant ps
     ==> cbd_real_u2_bi_invariant
           (\x. ps(ring_matrix_map (\z. Cx r * z) x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_real_u2_bi_invariant] THEN
  DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`k1:complex^2^2`; `k2:complex^2^2`; `x:complex^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (\z. Cx r * z)
      (ring_matrix_mul complex_ring
         (ring_matrix_mul complex_ring (k1:complex^2^2) x)
         (k2:complex^2^2)) =
    ring_matrix_mul complex_ring
      (ring_matrix_mul complex_ring k1 (ring_matrix_map (\z. Cx r * z) x))
      k2`
  SUBST1_TAC THENL
   [SPEC_TAC(`k2:complex^2^2`,`k2:complex^2^2`) THEN
    SPEC_TAC(`x:complex^2^2`,`x:complex^2^2`) THEN
    SPEC_TAC(`k1:complex^2^2`,`k1:complex^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
                RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN
    REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Smoothness and compact support.                                           *)
let CRW_SCALE_SMOOTH_COMPACT = prove
 (`!(r:real) (ps:complex^2^2->complex).
     smooth_compact_gl2c ps /\ ~(r = &0)
     ==> smooth_compact_gl2c (\x. ps(ring_matrix_map (\z. Cx r * z) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o
    CONV_RULE(TOP_DEPTH_CONV BETA_CONV) o
    CONV_RULE(TOP_DEPTH_CONV let_CONV) o
    GEN_REWRITE_RULE I [smooth_compact_gl2c]) THEN
  DISCH_THEN(X_CHOOSE_THEN `k0:real^8->bool` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[smooth_compact_gl2c] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[CRW_SCALE_COORDS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    MP_TAC(ISPECL
     [`\y:real^8. (ps:complex^2^2->complex)
          (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6)) (complex(y$7,y$8)))`;
      `\x:real^8. r % x`; `vec 0:real^8`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
    ASM_REWRITE_TAC[VECTOR_ADD_LID; LINEAR_SCALING];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\y:real^8. inv r % y) k0` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_LINEAR_IMAGE THEN
    ASM_REWRITE_TAC[LINEAR_SCALING];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `y:real^8` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM CRW_SCALE_COORDS; CRW_SCALE_DET; COMPLEX_ENTIRE;
                COMPLEX_POW_EQ_0; CX_INJ; REAL_INV_EQ_0] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:real^8` THEN REWRITE_TAC[IN_IMAGE] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    EXISTS_TAC `r % x:real^8` THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV; VECTOR_MUL_LID]]);;

(* The twisted split transform of the dilation: the substitution v |-> r v   *)
(* in the integral over the upper right entry.                               *)
let CRW_SCALE_TWISTED_SPLIT = prove
 (`!(r:real) (ps:complex^2^2->complex) (a1:real) (a2:real).
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps /\
     &0 < r /\ &0 < a1 /\ &0 < a2
     ==> twisted_split_transform
           (\x. ps(ring_matrix_map (\z. Cx r * z) x)) a1 a2 =
         Cx(inv(r pow 2)) *
         twisted_split_transform ps (r pow 2 * a1) (r pow 2 * a2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `ps:complex^2^2->complex`] CRW_SCALE_U2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < r pow 2 * a1 /\ &0 < r pow 2 * a2 /\
    sqrt(r pow 2 * a1) = r * sqrt a1 /\ sqrt(r pow 2 * a2) = r * sqrt a2 /\
    &0 < r * sqrt a1 /\ &0 < r * sqrt a2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT; SQRT_POS_LT; SQRT_MUL;
                 POW_2_SQRT; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CR_CONV_TWISTED_SPLIT_U2] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM CX_MUL] THEN
  MP_TAC(ISPECL [`ps:complex^2^2->complex`; `r * sqrt a1`; `r * sqrt a2`]
    CR_CONV_TWISTED_SLICE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
  DISCH_THEN(MP_TAC o MATCH_MP INTEGRABLE_INTEGRAL) THEN
  DISCH_THEN(MP_TAC o SPECL [`r:real`; `vec 0:complex`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_AFFINITY_UNIV)) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  REWRITE_TAC[DIMINDEX_2; VECTOR_ADD_RID; COMPLEX_CMUL; REAL_POW2_ABS] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN REFL_TAC);;

(* ========================================================================= *)
(* Part 2. The horocycle integral on GL2(R): for F smooth with compact       *)
(* support and of so2_bi_weight m the integral over u of F((a n(u)) y),      *)
(* n(u) = [[1,u],[0,1]], is a phase times a split transform of F; the        *)
(* identity for the base change of the dilated wave function.                *)
(* ========================================================================= *)

(* The slice of F along an affine line of the upper right entry.             *)
let CRW_HOR_SLICE = prove
 (`!(f:real^2^2->complex) (a1:real) (a2:real) (la:real) (mm:real).
     smooth_compact_gl2r f /\ ~(la = &0)
     ==> (\u:real^1. f(ring_mat2 a1 (la * drop u + mm) (&0) a2))
         absolutely_integrable_on (:real^1) /\
         integral (:real^1)
           (\u:real^1. f(ring_mat2 a1 (la * drop u + mm) (&0) a2)) =
         Cx(inv(abs la)) *
         integral (:real^1) (\u:real^1. f(ring_mat2 a1 (drop u) (&0) a2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\u:real^1. (f:real^2^2->complex)(ring_mat2 a1 (drop u) (&0) a2))
    absolutely_integrable_on (:real^1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS_BOUNDED_SUPPORT THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\u:real^1. vector[a1; drop u; &0; a2]:real^4`;
        `\w:real^4. (f:real^2^2->complex)
                      (ring_mat2 (w$1) (w$2) (w$3) (w$4))`]
       CONTINUOUS_ON_COMPOSE_UNIV) THEN
      REWRITE_TAC[VECTOR_4] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
                    CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_4; FORALL_4;
                    VECTOR_4; drop] THEN
        CR_CONV_CONT_TAC;
        ASM_SIMP_TAC[CR_CONV_GL2R_UNIV_CONTINUOUS]];
      FIRST_ASSUM(X_CHOOSE_THEN `bd:real` STRIP_ASSUME_TAC o
        MATCH_MP CR_CONV_GL2R_ENTRY_BOUNDS) THEN
      REWRITE_TAC[BOUNDED_POS; IN_ELIM_THM; COMPLEX_VEC_0] THEN
      EXISTS_TAC `bd:real` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `u:real^1` THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      REWRITE_TAC[RING_MAT2_COMPONENT; NORM_1] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\u:real^1. (f:real^2^2->complex)
                  (ring_mat2 a1 (la * drop u + mm) (&0) a2)) =
    (\u:real^1. (\w:real^1. f(ring_mat2 a1 (drop w) (&0) a2))
                  (la % u + lift mm))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; DROP_ADD; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_AFFINITY_UNIV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
  DISCH_THEN(MP_TAC o MATCH_MP INTEGRABLE_INTEGRAL) THEN
  DISCH_THEN(MP_TAC o SPECL [`la:real`; `lift mm`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_AFFINITY_UNIV)) THEN
  ASM_REWRITE_TAC[DIMINDEX_1; REAL_POW_1; COMPLEX_CMUL] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN REFL_TAC);;

(* The horocycle integral in triangular coordinates: a = rot s [[p1,p3],     *)
(* [0,p2]], y = [[y1,y3],[0,y2]] rot t.                                      *)
let CRW_HOR_TRIANGULAR = prove
 (`!(m:num) (f:real^2^2->complex) (s:real) (p1:real) (p3:real) (p2:real)
    (y1:real) (y3:real) (y2:real) (t:real).
     smooth_compact_gl2r f /\ so2_bi_weight m f /\
     ~(p1 = &0) /\ ~(p2 = &0) /\ ~(y1 = &0) /\ ~(y2 = &0)
     ==> (\u:real^1.
            f(((ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) **
                ring_mat2 p1 p3 (&0) p2) **
               ring_mat2 (&1) (drop u) (&0) (&1)) **
              ring_mat2 y1 y3 (&0) y2 **
              ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)))
         absolutely_integrable_on (:real^1) /\
         integral (:real^1)
           (\u:real^1.
              f(((ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) **
                  ring_mat2 p1 p3 (&0) p2) **
                 ring_mat2 (&1) (drop u) (&0) (&1)) **
                ring_mat2 y1 y3 (&0) y2 **
                ring_mat2 (cos t) (sin t) (--(sin t)) (cos t))) =
         cexp(ii * Cx(&m * (s + t))) * Cx(inv(abs(p1 * y2))) *
         split_transform f (p1 * y1) (p2 * y2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u:real^1.
      (f:real^2^2->complex)
       (((ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) **
          ring_mat2 p1 p3 (&0) p2) **
         ring_mat2 (&1) (drop u) (&0) (&1)) **
        ring_mat2 y1 y3 (&0) y2 **
        ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)) =
      cexp(ii * Cx(&m * (s + t))) *
      f(ring_mat2 (p1 * y1) ((p1 * y2) * drop u + (p1 * y3 + p3 * y2)) (&0)
                  (p2 * y2))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `((ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) **
        ring_mat2 p1 p3 (&0) p2) **
       ring_mat2 (&1) (drop u) (&0) (&1)) **
      ring_mat2 y1 y3 (&0) y2 **
      ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) =
      ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) **
      ring_mat2 (p1 * y1) ((p1 * y2) * drop u + (p1 * y3 + p3 * y2)) (&0)
                (p2 * y2) **
      (ring_mat2 (cos t) (sin t) (--(sin t)) (cos t):real^2^2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM MATRIX_MUL_ASSOC] THEN AP_TERM_TAC THEN
      REWRITE_TAC[MATRIX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RING_MAT2_MUL_REAL; RING_MAT2_EQ] THEN REAL_ARITH_TAC;
      FIRST_ASSUM(MATCH_ACCEPT_TAC o GEN_REWRITE_RULE I [so2_bi_weight])];
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:real^2^2->complex`; `p1 * y1:real`; `p2 * y2:real`;
                `p1 * y2:real`; `p1 * y3 + p3 * y2:real`] CRW_HOR_SLICE) THEN
  ASM_REWRITE_TAC[REAL_ENTIRE] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `cexp(ii * Cx(&m * (s + t)))` o
    MATCH_MP INTEGRAL_COMPLEX_LMUL o
    MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SPLIT_TRANSFORM_SO2_CONJ_INVARIANT THEN CONJ_TAC THENL
   [MATCH_MP_TAC SO2_BI_WEIGHT_CONJ_INVARIANT THEN EXISTS_TAC `m:num` THEN
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[REAL_ENTIRE]]);;

(* A relation between the split transforms of two functions of bi-weight m   *)
(* that vanish where det <= 0 extends from the positive quadrant to all      *)
(* nonzero arguments (the parity on the negative quadrant, zero on the       *)
(* mixed ones).                                                              *)
let CRW_SPLIT_EXTEND = prove
 (`!(m:num) (f:real^2^2->complex) (f':real^2^2->complex) (kap:complex)
    (p1:real) (p2:real) (q1:real) (q2:real).
     smooth_compact_gl2r f /\ so2_bi_weight m f /\
     (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
     smooth_compact_gl2r f' /\ so2_bi_weight m f' /\
     (!x:real^2^2. det x <= &0 ==> f' x = Cx(&0)) /\
     &0 < p1 /\ &0 < p2 /\ &0 < q1 /\ &0 < q2 /\
     (!a1 a2:real.
        &0 < a1 /\ &0 < a2
        ==> split_transform f' a1 a2 =
            kap * (split_transform f (p1 * a1) (p2 * a2) +
                   split_transform f (q1 * a1) (q2 * a2)))
     ==> !a1 a2:real.
           ~(a1 * a2 = &0)
           ==> split_transform f' a1 a2 =
               kap * (split_transform f (p1 * a1) (p2 * a2) +
                      split_transform f (q1 * a1) (q2 * a2))`,
  let lemma = prove
   (`!(p:real) (q:real) (a:real) (b:real).
       &0 < p /\ &0 < q /\ a * b < &0 ==> (p * a) * (q * b) < &0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(p * a) * (q * b) = --((p * q) * --(a * b)):real`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `--x < &0 <=> &0 < x`] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
    ASM_REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `so2_conj_invariant (f:real^2^2->complex) /\
    so2_conj_invariant (f':real^2^2->complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SO2_BI_WEIGHT_CONJ_INVARIANT THEN
    EXISTS_TAC `m:num` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(&0 < a1 /\ &0 < a2) \/ (&0 < --a1 /\ &0 < --a2) \/ a1 * a2 < &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a1:real`; `a2:real`] REAL_LT_MUL) THEN
    MP_TAC(SPECL [`a1:real`; `--a2:real`] REAL_LT_MUL) THEN
    MP_TAC(SPECL [`--a1:real`; `a2:real`] REAL_LT_MUL) THEN
    MP_TAC(SPECL [`--a1:real`; `--a2:real`] REAL_LT_MUL) THEN
    UNDISCH_TAC `~(a1 * a2 = &0)` THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG] THEN
    REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`--a1:real`; `--a2:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `split_transform (f':real^2^2->complex) (--(--a1)) (--(--a2)) =
        Cx(-- &1 pow m) * split_transform f' (--a1) (--a2) /\
      split_transform (f:real^2^2->complex)
        (--(p1 * --a1)) (--(p2 * --a2)) =
        Cx(-- &1 pow m) * split_transform f (p1 * --a1) (p2 * --a2) /\
      split_transform f (--(q1 * --a1)) (--(q2 * --a2)) =
        Cx(-- &1 pow m) * split_transform f (q1 * --a1) (q2 * --a2)`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC CR_ABEL_SPLIT_NEG THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_LT_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_NEG_NEG; REAL_MUL_RNEG] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    MP_TAC(SPECL [`p1:real`; `p2:real`; `a1:real`; `a2:real`] lemma) THEN
    MP_TAC(SPECL [`q1:real`; `q2:real`; `a1:real`; `a2:real`] lemma) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[CR_ABEL_SPLIT_ZERO_DET_NEG] THEN CONV_TAC COMPLEX_RING]);;

(* The base change of the dilated wave function: it is in the class, and its *)
(* split transform at ALL nonzero arguments is r^-2 times the sum of the two *)
(* translates of the split transform of the base change of ph (CR_WAVE_CLASS *)
(* and CR_BC_CLASS on the positive quadrant, CRW_SPLIT_EXTEND elsewhere).    *)
let CRW_BC_WAVE_SPLIT = prove
 (`!(m:num) (c:real) (r:real) (ph:complex^2^2->complex).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2c ph /\
     cbd_real_u2_bi_invariant ph /\ &0 < r
     ==> smooth_compact_gl2r
           (cbd_real_bc m
              (\x. cbd_real_wave c ph (ring_matrix_map (\z. Cx r * z) x))) /\
         so2_bi_weight m
           (cbd_real_bc m
              (\x. cbd_real_wave c ph (ring_matrix_map (\z. Cx r * z) x))) /\
         (!a1 a2:real.
            ~(a1 * a2 = &0)
            ==> split_transform
                  (cbd_real_bc m
                     (\x. cbd_real_wave c ph
                            (ring_matrix_map (\z. Cx r * z) x)))
                  a1 a2 =
                Cx(inv(r pow 2)) *
                (split_transform (cbd_real_bc m ph)
                   ((r pow 2 * exp c) * a1) ((r pow 2 * exp(--c)) * a2) +
                 split_transform (cbd_real_bc m ph)
                   ((r pow 2 * exp(--c)) * a1) ((r pow 2 * exp c) * a2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:real`; `ph:complex^2^2->complex`] CR_WAVE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ps = cbd_real_wave c (ph:complex^2^2->complex)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wave"))) THEN
  MP_TAC(SPECL [`r:real`; `ps:complex^2^2->complex`] CRW_SCALE_U2) THEN
  MP_TAC(SPECL [`r:real`; `ps:complex^2^2->complex`]
    CRW_SCALE_SMOOTH_COMPACT) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`m:num`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  MP_TAC(SPECL
   [`m:num`;
    `\x:complex^2^2. (ps:complex^2^2->complex)
                       (ring_matrix_map (\z. Cx r * z) x)`] CR_BC_CLASS) THEN
  ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC CRW_SPLIT_EXTEND THEN EXISTS_TAC `m:num` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_SIMP_TAC[REAL_POW_LT; REAL_EXP_POS_LT] THEN NO_TAC) THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < (r pow 2 * exp c) * a1 /\ &0 < (r pow 2 * exp(--c)) * a2 /\
    &0 < (r pow 2 * exp(--c)) * a1 /\ &0 < (r pow 2 * exp c) * a2 /\
    &0 < r pow 2 * a1 /\ &0 < r pow 2 * a2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT; REAL_EXP_POS_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`r:real`; `ps:complex^2^2->complex`; `a1:real`; `a2:real`]
    CRW_SCALE_TWISTED_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "wave" (MP_TAC o SPECL [`r pow 2 * a1`; `r pow 2 * a2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(r pow 2 * a1) * exp c = (r pow 2 * exp c) * a1 /\
    (r pow 2 * a2) * exp(--c) = (r pow 2 * exp(--c)) * a2 /\
    (r pow 2 * a1) * exp(--c) = (r pow 2 * exp(--c)) * a1 /\
    (r pow 2 * a2) * exp c = (r pow 2 * exp c) * a2`
   (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

(* A diagonal matrix times an upper triangular one, and the absolute value   *)
(* in the horocycle formula after a positive dilation of the last entry.     *)
let CRW_DIAG_UPPER = prove
 (`!(d1:real) (d2:real) (y1:real) (y3:real) (y2:real) (k:real^2^2).
     ring_mat2 d1 (&0) (&0) d2 ** ring_mat2 y1 y3 (&0) y2 ** k =
     ring_mat2 (d1 * y1) (d1 * y3) (&0) (d2 * y2) ** k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MATRIX_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RING_MAT2_MUL_REAL; RING_MAT2_EQ] THEN REAL_ARITH_TAC);;

let CRW_ABS_SCALE = prove
 (`!(d:real) (p:real) (y0:real).
     &0 < d ==> inv(abs(p * (d * y0))) = inv d * inv(abs(p * y0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p * (d * y0) = d * (p * y0):real` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_INV_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < d ==> abs d = d`]);;

(* The kernel identity on GL2(R): for invertible a, y the horocycle integral *)
(* of the base change of the dilated wave function at y is exp(--c) times    *)
(* that of the base change of ph at diag(r^2 exp c,r^2 exp(--c)) y plus      *)
(* exp c times that at diag(r^2 exp(--c),r^2 exp c) y; the three integrands  *)
(* are absolutely integrable.                                                *)
let CRW_HOR_WAVE = prove
 (`!(m:num) (c:real) (r:real) (ph:complex^2^2->complex)
    (a:real^2^2) (y:real^2^2).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2c ph /\
     cbd_real_u2_bi_invariant ph /\ &0 < r /\
     invertible a /\ invertible y
     ==> (\u:real^1.
            cbd_real_bc m
              (\x. cbd_real_wave c ph (ring_matrix_map (\z. Cx r * z) x))
              ((a ** ring_mat2 (&1) (drop u) (&0) (&1)) ** y))
         absolutely_integrable_on (:real^1) /\
         (\u:real^1.
            cbd_real_bc m ph
              ((a ** ring_mat2 (&1) (drop u) (&0) (&1)) **
               ring_mat2 (r pow 2 * exp c) (&0) (&0) (r pow 2 * exp(--c)) **
               y))
         absolutely_integrable_on (:real^1) /\
         (\u:real^1.
            cbd_real_bc m ph
              ((a ** ring_mat2 (&1) (drop u) (&0) (&1)) **
               ring_mat2 (r pow 2 * exp(--c)) (&0) (&0) (r pow 2 * exp c) **
               y))
         absolutely_integrable_on (:real^1) /\
         integral (:real^1)
           (\u:real^1.
              cbd_real_bc m
                (\x. cbd_real_wave c ph (ring_matrix_map (\z. Cx r * z) x))
                ((a ** ring_mat2 (&1) (drop u) (&0) (&1)) ** y)) =
         Cx(exp(--c)) *
         integral (:real^1)
           (\u:real^1.
              cbd_real_bc m ph
                ((a ** ring_mat2 (&1) (drop u) (&0) (&1)) **
                 ring_mat2 (r pow 2 * exp c) (&0) (&0)
                           (r pow 2 * exp(--c)) ** y)) +
         Cx(exp c) *
         integral (:real^1)
           (\u:real^1.
              cbd_real_bc m ph
                ((a ** ring_mat2 (&1) (drop u) (&0) (&1)) **
                 ring_mat2 (r pow 2 * exp(--c)) (&0) (&0)
                           (r pow 2 * exp c) ** y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `p1:real` (X_CHOOSE_THEN `p3:real`
    (X_CHOOSE_THEN `p2:real` SUBST1_TAC)))
    (SPEC `a:real^2^2` REAL_MAT2_ROTATION_UPPER) THEN
  X_CHOOSE_THEN `y1:real` (X_CHOOSE_THEN `y3:real` (X_CHOOSE_THEN `y2:real`
    (X_CHOOSE_THEN `t:real` SUBST1_TAC)))
    (SPEC `y:real^2^2` REAL_MAT2_UPPER_ROTATION) THEN
  REWRITE_TAC[INVERTIBLE_DET_NZ; DET_MUL; DET_2; RING_MAT2_COMPONENT;
              REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_ENTIRE; DE_MORGAN_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[CRW_DIAG_UPPER] THEN
  MP_TAC(SPECL [`m:num`; `c:real`; `r:real`; `ph:complex^2^2->complex`]
    CRW_BC_WAVE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f' = cbd_real_bc m
           (\x:complex^2^2. cbd_real_wave c (ph:complex^2^2->complex)
                              (ring_matrix_map (\z. Cx r * z) x))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPECL [`p1 * y1:real`; `p2 * y2:real`]))) THEN
  ASM_REWRITE_TAC[REAL_ENTIRE] THEN
  MP_TAC(SPECL [`m:num`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT] THEN
  ABBREV_TAC `f = cbd_real_bc m (ph:complex^2^2->complex)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < r pow 2 * exp c /\ &0 < r pow 2 * exp(--c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT; REAL_EXP_POS_LT]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`m:num`; `f':real^2^2->complex`; `s:real`; `p1:real`; `p3:real`;
    `p2:real`; `y1:real`; `y3:real`; `y2:real`; `t:real`]
   CRW_HOR_TRIANGULAR) THEN
  MP_TAC(SPECL
   [`m:num`; `f:real^2^2->complex`; `s:real`; `p1:real`; `p3:real`;
    `p2:real`; `(r pow 2 * exp c) * y1`; `(r pow 2 * exp c) * y3`;
    `(r pow 2 * exp(--c)) * y2`; `t:real`] CRW_HOR_TRIANGULAR) THEN
  MP_TAC(SPECL
   [`m:num`; `f:real^2^2->complex`; `s:real`; `p1:real`; `p3:real`;
    `p2:real`; `(r pow 2 * exp(--c)) * y1`; `(r pow 2 * exp(--c)) * y3`;
    `(r pow 2 * exp c) * y2`; `t:real`] CRW_HOR_TRIANGULAR) THEN
  ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ; REAL_POW_LT;
               REAL_EXP_POS_LT] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CRW_ABS_SCALE] THEN
  SUBGOAL_THEN
   `p1 * ((r pow 2 * exp c) * y1) = (r pow 2 * exp c) * (p1 * y1) /\
    p2 * ((r pow 2 * exp(--c)) * y2) = (r pow 2 * exp(--c)) * (p2 * y2) /\
    p1 * ((r pow 2 * exp(--c)) * y1) = (r pow 2 * exp(--c)) * (p1 * y1) /\
    p2 * ((r pow 2 * exp c) * y2) = (r pow 2 * exp c) * (p2 * y2)`
   (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(exp(--c)) * Cx(inv(r pow 2 * exp(--c))) = Cx(inv(r pow 2)) /\
    Cx(exp c) * Cx(inv(r pow 2 * exp c)) = Cx(inv(r pow 2))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ; REAL_INV_MUL] THEN
    MP_TAC(SPEC `c:real` REAL_EXP_NZ) THEN
    MP_TAC(SPEC `--c:real` REAL_EXP_NZ) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* Part 3. The wave piece at the one complex place of l: its function on     *)
(* GL2(C) is the dilated wave function, and the real partners of pa and of   *)
(* the wave piece are Cx kap times the sums of the two base changes, read in *)
(* the coordinates of GL2 of the infinite adeles of k.                       *)
(* ========================================================================= *)

(* A smooth compactly supported function on GL2(C) vanishes at the singular  *)
(* matrices.                                                                 *)
let CRW_GL2C_SINGULAR = prove
 (`!(f:complex^2^2->complex) (x:complex^2^2).
     smooth_compact_gl2c f /\ ring_matrix_det complex_ring x = Cx(&0)
     ==> f x = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP CR_CONV_GL2C_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `kc:complex^2^2->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `x:complex^2^2`) THEN
  ASM_REWRITE_TAC[CR_CONV_GL2C_IN_CARRIER]);;

(* The matrix that cbd_arch_wave puts into the factor: at a field with one   *)
(* complex place it is the inclusion of the complex matrix (the other        *)
(* components do not occur).                                                 *)
let CRW_WAVE_SPLICE = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
     ==> !(m:complex^2^2) (y:((B->complex)->complex)^2^2).
           (lambda i j.
              RESTRICTION (complex_embeddings l)
                (\em. if em = infinite_place_embedding l w then m$i$j
                      else if em = RESTRICTION (ring_carrier l)
                                     (cnj o infinite_place_embedding l w)
                      then cnj(m$i$j)
                      else (y$i$j) em)):((B->complex)->complex)^2^2 =
           arch_inf_gl_incl_at l w m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_INF_GL_INCL_AT_COMPLEX) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_EMBEDDINGS_COMPLEX) THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[ring_matrix_map] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY]);;

(* The function on GL2(C) of the wave piece of a bi-invariant test factor.   *)
let CRW_WAVE_CUT = prove
 (`!(l:B ring) (w:B->real) (c:real) (r:real)
    (pa:((B->complex)->complex)^2^2->complex).
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {} /\
     is_arch_test_factor l pa /\ arch_bi_invariant l pa
     ==> (\x:complex^2^2.
            if ring_matrix_det complex_ring x = Cx(&0) then Cx(&0)
            else cbd_arch_wave l w c r pa (arch_inf_gl_incl_at l w x)) =
         (\x. cbd_real_wave c
                (\m:complex^2^2.
                    if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
                    else pa(arch_inf_gl_incl_at l w m))
                (ring_matrix_map (\z. Cx r * z) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:complex^2^2` THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`;
                 `pa:((B->complex)->complex)^2^2->complex`]
    CR_ARCH_LOCAL_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:complex^2^2->complex` (CONJUNCTS_THEN2
    (fun th -> SUBST_ALL_TAC(SYM th) THEN ASSUME_TAC(SYM th))
    STRIP_ASSUME_TAC)) THEN
  COND_CASES_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CRW_GL2C_SINGULAR THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CR_WAVE_CLASS];
      ASM_REWRITE_TAC[CRW_SCALE_DET; COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_COORD_COMPLEX_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:complex^2^2` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[cbd_arch_wave] THEN
  ASM_SIMP_TAC[CRW_WAVE_SPLICE] THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[ring_matrix_map] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

(* The real partners of pa and of its wave pieces on GL2 of the infinite     *)
(* adeles of k: one constant kap and one function ph on GL2(C).              *)
let CRW_PARTNER_FORMS = prove
 (`!(k:A ring) (l:B ring) h sg (w:B->real) pa.
     cbd_cyclic_extension (k,l) h sg /\
     (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
     real_infinite_places l = {} /\ w IN infinite_places l /\
     pa IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pa
     ==> ?(kap:real) (ph:complex^2^2->complex).
            smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
            (!x. x IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
                 ==> cbd_real_arch_partner (k,l) h sg pa x =
                     Cx kap *
                     (cbd_real_bc 0 ph
                        (ring_matrix_map
                           (\z. Re(z(infinite_place_embedding k
                                       (@v. v IN infinite_places k)))) x) +
                      cbd_real_bc 1 ph
                        (ring_matrix_map
                           (\z. Re(z(infinite_place_embedding k
                                       (@v. v IN infinite_places k)))) x))) /\
            (!(c:real) (r:real) x.
                 x IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
                 ==> cbd_real_arch_partner (k,l) h sg
                       (cbd_arch_wave l w c r pa) x =
                     Cx kap *
                     (cbd_real_bc 0
                        (\y. cbd_real_wave c ph
                               (ring_matrix_map (\z. Cx r * z) y))
                        (ring_matrix_map
                           (\z. Re(z(infinite_place_embedding k
                                       (@v. v IN infinite_places k)))) x) +
                      cbd_real_bc 1
                        (\y. cbd_real_wave c ph
                               (ring_matrix_map (\z. Cx r * z) y))
                        (ring_matrix_map
                           (\z. Re(z(infinite_place_embedding k
                                       (@v. v IN infinite_places k)))) x)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CRS_PARTNER_DATA_TAC THEN
  SUBGOAL_THEN `w:B->real = w0` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `(w:B->real) IN infinite_places l` THEN
    USE_THEN "onel" (fun th -> REWRITE_TAC[th; IN_SING]);
    ALL_TAC] THEN
  SUBGOAL_THEN `is_arch_test_factor (l:B ring) pa` ASSUME_TAC THENL
   [MATCH_MP_TAC CRS_ALGEBRA_TEST_FACTOR THEN EXISTS_TAC `w0:B->real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CRS_LOCAL_DATA_TAC `pa:((B->complex)->complex)^2^2->complex`
    `ph:complex^2^2->complex` THEN
  MAP_EVERY EXISTS_TAC [`kap:real`; `ph:complex^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "partner" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[CR_ARCH_BC] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LDISTRIB];
    MAP_EVERY X_GEN_TAC
     [`c:real`; `r:real`; `x:((A->complex)->complex)^2^2`] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `w0:B->real`; `c:real`; `r:real`;
                   `pa:((B->complex)->complex)^2^2->complex`]
      CRW_WAVE_CUT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_ADD_LDISTRIB]]);;

(* ========================================================================= *)
(* Part 4. The infinite adeles of a field with one infinite place, real, as  *)
(* the real line with the Lebesgue measure; the integral of an archimedean   *)
(* factor along the horocycle.                                               *)
(* ========================================================================= *)

(* The Lebesgue measure of the real line, carried to the infinite adeles of  *)
(* a field with one infinite place, real, is a Haar measure of their         *)
(* additive group.                                                           *)
let CRW_INFINITE_ADELE_LEBESGUE = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k
     ==> haar_measure (ring_additive_group(infinite_adele_ring k))
           (infinite_adele_topology k)
           (pushforward_measure
              (\t:real^1. RESTRICTION (complex_embeddings k)
                            (\e:A->complex. Cx(drop t)))
              (group_carrier(ring_additive_group(infinite_adele_ring k)))
              lebesgue_measure)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_RING_ISO_REAL) THEN
  SUBGOAL_THEN
   `(\t:real^1. RESTRICTION (complex_embeddings (k:A ring))
                  (\e:A->complex. Cx(drop t))) =
    (\t:real. RESTRICTION (complex_embeddings k) (\e:A->complex. Cx t)) o
    drop`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`group((:real^1),vec 0,(\x:real^1. --x),(\x y:real^1. x + y))`;
    `euclidean:(real^1)topology`] THEN
  REWRITE_TAC[LEBESGUE_MEASURE_HAAR] THEN
  ABBREV_TAC
   `G1 = group((:real^1),vec 0,(\x:real^1. --x),(\x y:real^1. x + y))` THEN
  SUBGOAL_THEN
   `group_carrier G1 = (:real^1) /\ group_id G1 = vec 0 /\
    group_inv G1 = (\x:real^1. --x) /\
    group_mul G1 = (\x y:real^1. x + y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(fst(EQ_IMP_RULE(ISPEC
     `((:real^1),(vec 0:real^1),(\x:real^1. --x),(\x y:real^1. x + y))`
     (CONJUNCT2 group_tybij)))) THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN
    ANTS_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[group_carrier; group_id; group_inv; group_mul];
    ALL_TAC] THEN
  REWRITE_TAC[group_isomorphism; HOMEOMORPHIC_MAP_MAPS] THEN CONJ_TAC THEN
  EXISTS_TAC
   `lift o (\z:(A->complex)->complex.
               Re(z(infinite_place_embedding (k:A ring) v)))`
  THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISMS_COMPOSE THEN
    EXISTS_TAC `ring_additive_group real_ring` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[group_isomorphisms; group_homomorphism;
                      RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; SUBSET_UNIV;
                      IN_UNIV; LIFT_DROP; DROP_VEC; DROP_NEG; DROP_ADD;
                      LIFT_NUM; LIFT_NEG; LIFT_ADD];
      REWRITE_TAC[group_isomorphisms] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
                   RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; IN_UNIV]];
    MATCH_MP_TAC HOMEOMORPHIC_MAPS_COMPOSE THEN
    EXISTS_TAC `euclideanreal` THEN CONJ_TAC THENL
     [REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP];
      ASM_REWRITE_TAC[homeomorphic_maps; TOPSPACE_EUCLIDEANREAL; IN_UNIV;
                      TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
      ASM_SIMP_TAC[]]]);;

(* An integral over the infinite adeles for this measure is a Lebesgue       *)
(* integral over the real line.                                              *)
let CRW_INFINITE_ADELE_INTEGRAL = prove
 (`!(k:A ring) (v:A->real) (q:((A->complex)->complex)->complex).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k /\
     (\t:real^1. q(RESTRICTION (complex_embeddings k)
                     (\e:A->complex. Cx(drop t))))
     absolutely_integrable_on (:real^1)
     ==> measure_integrable
           (pushforward_measure
              (\t:real^1. RESTRICTION (complex_embeddings k)
                            (\e:A->complex. Cx(drop t)))
              (group_carrier(ring_additive_group(infinite_adele_ring k)))
              lebesgue_measure) q /\
         measure_integral
           (pushforward_measure
              (\t:real^1. RESTRICTION (complex_embeddings k)
                            (\e:A->complex. Cx(drop t)))
              (group_carrier(ring_additive_group(infinite_adele_ring k)))
              lebesgue_measure) q =
         integral (:real^1)
           (\t:real^1. q(RESTRICTION (complex_embeddings k)
                           (\e:A->complex. Cx(drop t))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. RESTRICTION (complex_embeddings (k:A ring))
                  (\e:A->complex. Cx(drop t))`;
    `group_carrier(ring_additive_group(infinite_adele_ring (k:A ring)))`;
    `lebesgue_measure:(real^1)measure_space`;
    `q:((A->complex)->complex)->complex`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_ADDITIVE_GROUP; RESTRICTION_IN_INFINITE_ADELES; CNJ_CX];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  REWRITE_TAC[o_DEF; MEASURE_INTEGRABLE_LEBESGUE] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_LEBESGUE THEN
  ASM_REWRITE_TAC[MEASURE_INTEGRABLE_LEBESGUE]);;

(* The integral over the infinite adeles of an archimedean factor fa along   *)
(* the horocycle, for fa = qr o (real coordinates) on GL2: it is the         *)
(* integral over the real line of qr((x^-1 n(u)) y) in the coordinates.      *)
let CRW_ARCH_SLICE = prove
 (`!(k:A ring) (v:A->real) (fa:((A->complex)->complex)^2^2->complex)
    (qr:real^2^2->complex) (x:((A->complex)->complex)^2^2)
    (y:((A->complex)->complex)^2^2).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k /\
     (!m. m IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa m =
              qr(ring_matrix_map
                   (\z. Re(z(infinite_place_embedding k v))) m)) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (\u:real^1.
        qr((matrix_inv
             (ring_matrix_map (\z. Re(z(infinite_place_embedding k v))) x) **
            ring_mat2 (&1) (drop u) (&0) (&1)) **
           ring_matrix_map (\z. Re(z(infinite_place_embedding k v))) y))
     absolutely_integrable_on (:real^1)
     ==> measure_integrable
           (pushforward_measure
              (\t:real^1. RESTRICTION (complex_embeddings k)
                            (\e:A->complex. Cx(drop t)))
              (group_carrier(ring_additive_group(infinite_adele_ring k)))
              lebesgue_measure)
           (\s. fa(ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_mul (infinite_adele_ring k)
                        (ring_matrix_inv (infinite_adele_ring k) x)
                        (ring_mat2 (ring_1(infinite_adele_ring k)) s
                                   (ring_0(infinite_adele_ring k))
                                   (ring_1(infinite_adele_ring k))))
                     y)) /\
         measure_integral
           (pushforward_measure
              (\t:real^1. RESTRICTION (complex_embeddings k)
                            (\e:A->complex. Cx(drop t)))
              (group_carrier(ring_additive_group(infinite_adele_ring k)))
              lebesgue_measure)
           (\s. fa(ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_mul (infinite_adele_ring k)
                        (ring_matrix_inv (infinite_adele_ring k) x)
                        (ring_mat2 (ring_1(infinite_adele_ring k)) s
                                   (ring_0(infinite_adele_ring k))
                                   (ring_1(infinite_adele_ring k))))
                     y)) =
         integral (:real^1)
           (\u:real^1.
              qr((matrix_inv
                   (ring_matrix_map
                      (\z. Re(z(infinite_place_embedding k v))) x) **
                  ring_mat2 (&1) (drop u) (&0) (&1)) **
                 ring_matrix_map
                   (\z. Re(z(infinite_place_embedding k v))) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_RING_ISO_REAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_COORD_REAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((A->complex)->complex)^2^2` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1.
       (fa:((A->complex)->complex)^2^2->complex)
        (ring_matrix_mul (infinite_adele_ring k)
           (ring_matrix_mul (infinite_adele_ring k)
              (ring_matrix_inv (infinite_adele_ring k) x)
              (ring_mat2 (ring_1(infinite_adele_ring k))
                 (RESTRICTION (complex_embeddings (k:A ring))
                    (\e:A->complex. Cx(drop t)))
                 (ring_0(infinite_adele_ring k))
                 (ring_1(infinite_adele_ring k))))
           y)) =
    (\u:real^1.
       (qr:real^2^2->complex)
        ((matrix_inv
           (ring_matrix_map (\z. Re(z(infinite_place_embedding k v))) x) **
          ring_mat2 (&1) (drop u) (&0) (&1)) **
         ring_matrix_map (\z. Re(z(infinite_place_embedding k v))) y))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `real_ring`;
      `\z:(A->complex)->complex.
          Re(z(infinite_place_embedding (k:A ring) v))`;
      `x:((A->complex)->complex)^2^2`; `y:((A->complex)->complex)^2^2`;
      `RESTRICTION (complex_embeddings (k:A ring))
         (\e:A->complex. Cx(drop t))`]
     GL2_HOROCYCLE_RING_MATRIX_MAP) THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES; CNJ_CX] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_REAL_RING; RING_MATRIX_INV_REAL_RING;
                 REAL_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `\s:(A->complex)->complex.
       (fa:((A->complex)->complex)^2^2->complex)
        (ring_matrix_mul (infinite_adele_ring k)
           (ring_matrix_mul (infinite_adele_ring k)
              (ring_matrix_inv (infinite_adele_ring k) x)
              (ring_mat2 (ring_1(infinite_adele_ring k)) s
                 (ring_0(infinite_adele_ring k))
                 (ring_1(infinite_adele_ring k))))
           y)`] CRW_INFINITE_ADELE_INTEGRAL) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 5. The diagonal element of the real place in GL2 of the adeles, and  *)
(* the archimedean slice for a sum of two functions of the real coordinates. *)
(* ========================================================================= *)

(* The element arch_gl_incl_at k v (diag(d1,d2)) of GL2 of the adeles of a   *)
(* field with one infinite place, real: its finite part is 1 and its         *)
(* infinite part is diag(d1,d2) in the real coordinates.                     *)
let CRW_ARCH_DIAG = prove
 (`!(k:A ring) (v:A->real) (d1:real) (d2:real).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k /\ ~(d1 = &0) /\ ~(d2 = &0)
     ==> arch_gl_incl_at k v
           (ring_mat2 (Cx d1) (Cx(&0)) (Cx(&0)) (Cx d2)) IN
         group_carrier(general_linear_group(adele_ring k)) /\
         ring_matrix_map (\z. Re(z(infinite_place_embedding k v)))
           (ring_matrix_map FST
              (arch_gl_incl_at k v
                 (ring_mat2 (Cx d1) (Cx(&0)) (Cx(&0)) (Cx d2)))) =
         ring_mat2 d1 (&0) (&0) d2 /\
         ring_matrix_map SND
           (arch_gl_incl_at k v
              (ring_mat2 (Cx d1) (Cx(&0)) (Cx(&0)) (Cx d2))) =
         ring_matrix_1 (finite_adele_ring(ring_of_integers k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map FST
      (arch_gl_incl_at (k:A ring) v
         (ring_mat2 (Cx d1) (Cx(&0)) (Cx(&0)) (Cx d2))) =
    arch_inf_gl_incl_at k v
      (ring_matrix_map Cx (ring_mat2 d1 (&0) (&0) d2:real^2^2)) /\
    ring_matrix_map SND
      (arch_gl_incl_at (k:A ring) v
         (ring_mat2 (Cx d1) (Cx(&0)) (Cx(&0)) (Cx d2))) =
    ring_matrix_1 (finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
    REWRITE_TAC[arch_inf_gl_incl_at; ring_matrix_map] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; arch_gl_incl_at; ring_matrix_1; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `invertible(ring_mat2 d1 (&0) (&0) d2:real^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; RING_MAT2_COMPONENT;
                REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_ENTIRE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_INCL_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP_REAL_RING;
              IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `ring_mat2 d1 (&0) (&0) d2:real^2^2` o CONJUNCT1)
   (MP_TAC o SPEC `ring_mat2 d1 (&0) (&0) d2:real^2^2` o CONJUNCT1 o
    CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP));
                GROUP_ID];
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[ring_matrix_map]]);;

(* The product of that element with y in GL2 of the adeles: the finite part  *)
(* is that of y, the real coordinates of the infinite part are diag(d1,d2)   *)
(* times those of y.                                                         *)
let CRW_ARCH_DIAG_MUL = prove
 (`!(k:A ring) (v:A->real) (d1:real) (d2:real)
    (y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k /\ ~(d1 = &0) /\ ~(d2 = &0) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> ring_matrix_mul (adele_ring k)
           (arch_gl_incl_at k v
              (ring_mat2 (Cx d1) (Cx(&0)) (Cx(&0)) (Cx d2))) y IN
         group_carrier(general_linear_group(adele_ring k)) /\
         ring_matrix_map SND
           (ring_matrix_mul (adele_ring k)
              (arch_gl_incl_at k v
                 (ring_mat2 (Cx d1) (Cx(&0)) (Cx(&0)) (Cx d2))) y) =
         ring_matrix_map SND y /\
         ring_matrix_map (\z. Re(z(infinite_place_embedding k v)))
           (ring_matrix_map FST
              (ring_matrix_mul (adele_ring k)
                 (arch_gl_incl_at k v
                    (ring_mat2 (Cx d1) (Cx(&0)) (Cx(&0)) (Cx d2))) y)) =
         ring_mat2 d1 (&0) (&0) d2 **
         ring_matrix_map (\z. Re(z(infinite_place_embedding k v)))
           (ring_matrix_map FST y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `d1:real`; `d2:real`]
    CRW_ARCH_DIAG) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `dg = arch_gl_incl_at (k:A ring) v
           (ring_mat2 (Cx d1) (Cx(&0)) (Cx(&0)) (Cx d2))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_COORD_REAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map FST
      (y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring))) /\
    ring_matrix_map SND y IN
    group_carrier
      (general_linear_group(finite_adele_ring(ring_of_integers k))) /\
    ring_matrix_map FST
      (dg:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring k)) /\
    ring_matrix (adele_ring k) dg /\ ring_matrix (adele_ring k) y`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    UNDISCH_TAC
     `(dg:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      MP_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP] th1) THEN
      MP_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP] th2) THEN
      MP_TAC(REWRITE_RULE[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] th1) THEN
      MP_TAC(REWRITE_RULE[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING]
               th2))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
      GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    MATCH_MP_TAC GROUP_MUL_LID THEN ASM_REWRITE_TAC[]]);;

(* The carrier of a Haar measure of the additive group of a ring.            *)
let CRW_HAAR_RING_CARRIER = prove
 (`!(r:A ring) (top:A topology) (m:A measure_space).
     haar_measure (ring_additive_group r) top m
     ==> measure_carrier m = ring_carrier r`,
  SIMP_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP]);;

(* Integrals of kap * (p0 + p1) over the real line.                          *)
let CRW_INTEGRAL_KAP_SUM = prove
 (`!(kap:complex) (p0:real^1->complex) (p1:real^1->complex).
     p0 absolutely_integrable_on (:real^1) /\
     p1 absolutely_integrable_on (:real^1)
     ==> (\u. kap * (p0 u + p1 u)) absolutely_integrable_on (:real^1) /\
         integral (:real^1) (\u. kap * (p0 u + p1 u)) =
         kap * (integral (:real^1) p0 + integral (:real^1) p1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\u:real^1. (p0:real^1->complex) u + p1 u)
    absolutely_integrable_on (:real^1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `kap:complex` o
    MATCH_MP INTEGRAL_COMPLEX_LMUL o
    MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC INTEGRAL_ADD THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]);;

(* The archimedean slice for a factor that is Cx kap * (f0 + f1) in the real *)
(* coordinates.                                                              *)
let CRW_ARCH_SLICE_SUM = prove
 (`!(k:A ring) (v:A->real) (fa:((A->complex)->complex)^2^2->complex)
    (kap:real) (f0:real^2^2->complex) (f1:real^2^2->complex)
    (x:((A->complex)->complex)^2^2) (y:((A->complex)->complex)^2^2).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k /\
     (!m. m IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa m =
              Cx kap *
              (f0(ring_matrix_map
                    (\z. Re(z(infinite_place_embedding k v))) m) +
               f1(ring_matrix_map
                    (\z. Re(z(infinite_place_embedding k v))) m))) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (\u:real^1.
        f0((matrix_inv
             (ring_matrix_map (\z. Re(z(infinite_place_embedding k v))) x) **
            ring_mat2 (&1) (drop u) (&0) (&1)) **
           ring_matrix_map (\z. Re(z(infinite_place_embedding k v))) y))
     absolutely_integrable_on (:real^1) /\
     (\u:real^1.
        f1((matrix_inv
             (ring_matrix_map (\z. Re(z(infinite_place_embedding k v))) x) **
            ring_mat2 (&1) (drop u) (&0) (&1)) **
           ring_matrix_map (\z. Re(z(infinite_place_embedding k v))) y))
     absolutely_integrable_on (:real^1)
     ==> measure_integrable
           (pushforward_measure
              (\t:real^1. RESTRICTION (complex_embeddings k)
                            (\e:A->complex. Cx(drop t)))
              (group_carrier(ring_additive_group(infinite_adele_ring k)))
              lebesgue_measure)
           (\s. fa(ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_mul (infinite_adele_ring k)
                        (ring_matrix_inv (infinite_adele_ring k) x)
                        (ring_mat2 (ring_1(infinite_adele_ring k)) s
                                   (ring_0(infinite_adele_ring k))
                                   (ring_1(infinite_adele_ring k))))
                     y)) /\
         measure_integral
           (pushforward_measure
              (\t:real^1. RESTRICTION (complex_embeddings k)
                            (\e:A->complex. Cx(drop t)))
              (group_carrier(ring_additive_group(infinite_adele_ring k)))
              lebesgue_measure)
           (\s. fa(ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_mul (infinite_adele_ring k)
                        (ring_matrix_inv (infinite_adele_ring k) x)
                        (ring_mat2 (ring_1(infinite_adele_ring k)) s
                                   (ring_0(infinite_adele_ring k))
                                   (ring_1(infinite_adele_ring k))))
                     y)) =
         Cx kap *
         (integral (:real^1)
            (\u:real^1.
               f0((matrix_inv
                    (ring_matrix_map
                       (\z. Re(z(infinite_place_embedding k v))) x) **
                   ring_mat2 (&1) (drop u) (&0) (&1)) **
                  ring_matrix_map
                    (\z. Re(z(infinite_place_embedding k v))) y)) +
          integral (:real^1)
            (\u:real^1.
               f1((matrix_inv
                    (ring_matrix_map
                       (\z. Re(z(infinite_place_embedding k v))) x) **
                   ring_mat2 (&1) (drop u) (&0) (&1)) **
                  ring_matrix_map
                    (\z. Re(z(infinite_place_embedding k v))) y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`Cx kap`;
    `\u:real^1.
       (f0:real^2^2->complex)
        ((matrix_inv
           (ring_matrix_map
              (\z. Re(z(infinite_place_embedding (k:A ring) v)))
              (x:((A->complex)->complex)^2^2)) **
          ring_mat2 (&1) (drop u) (&0) (&1)) **
         ring_matrix_map (\z. Re(z(infinite_place_embedding k v)))
           (y:((A->complex)->complex)^2^2))`;
    `\u:real^1.
       (f1:real^2^2->complex)
        ((matrix_inv
           (ring_matrix_map
              (\z. Re(z(infinite_place_embedding (k:A ring) v)))
              (x:((A->complex)->complex)^2^2)) **
          ring_mat2 (&1) (drop u) (&0) (&1)) **
         ring_matrix_map (\z. Re(z(infinite_place_embedding k v)))
           (y:((A->complex)->complex)^2^2))`]
   CRW_INTEGRAL_KAP_SUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `\m:real^2^2. Cx kap * ((f0:real^2^2->complex) m +
                            (f1:real^2^2->complex) m)`;
    `x:((A->complex)->complex)^2^2`; `y:((A->complex)->complex)^2^2`]
   CRW_ARCH_SLICE) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 6. The theorem.                                                      *)
(* ========================================================================= *)

let CR_ARCH_PARTNER_WAVE_KERNEL = prove
 (`!(k:A ring) (l:B ring) h sg (v:A->real) (w:B->real) (c:real) (r:real)
   s f fq fs f' pa x y.
     cbd_cyclic_extension (k,l) h sg /\
     infinite_places k = {v} /\ v IN real_infinite_places k /\
     extension_degree (k,l) h = 2 /\ real_infinite_places l = {} /\
     w IN infinite_places l /\ &0 < r /\
     pa IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pa /\
     is_unit_factorization k s f
       (cbd_real_arch_partner (k,l) h sg pa) fq fs /\
     is_unit_factorization k s f'
       (cbd_real_arch_partner (k,l) h sg (cbd_arch_wave l w c r pa)) fq fs /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> measure_integral
           (@m. haar_measure (ring_additive_group(adele_ring k))
                  (adele_topology k) m)
           (\t. f'(ring_matrix_mul (adele_ring k)
                    (ring_matrix_mul (adele_ring k)
                       (group_inv (general_linear_group(adele_ring k)) x)
                       (ring_mat2 (ring_1(adele_ring k)) t
                          (ring_0(adele_ring k))
                          (ring_1(adele_ring k))))
                    y)) =
         Cx(exp(--c)) *
         measure_integral
           (@m. haar_measure (ring_additive_group(adele_ring k))
                  (adele_topology k) m)
           (\t. f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_mul (adele_ring k)
                      (group_inv (general_linear_group(adele_ring k)) x)
                      (ring_mat2 (ring_1(adele_ring k)) t
                         (ring_0(adele_ring k))
                         (ring_1(adele_ring k))))
                   (ring_matrix_mul (adele_ring k)
                      (arch_gl_incl_at k v
                         (ring_mat2 (Cx(r pow 2 * exp c)) (Cx(&0)) (Cx(&0))
                                    (Cx(r pow 2 * exp(--c)))))
                      y))) +
         Cx(exp c) *
         measure_integral
           (@m. haar_measure (ring_additive_group(adele_ring k))
                  (adele_topology k) m)
           (\t. f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_mul (adele_ring k)
                      (group_inv (general_linear_group(adele_ring k)) x)
                      (ring_mat2 (ring_1(adele_ring k)) t
                         (ring_0(adele_ring k))
                         (ring_1(adele_ring k))))
                   (ring_matrix_mul (adele_ring k)
                      (arch_gl_incl_at k v
                         (ring_mat2 (Cx(r pow 2 * exp(--c))) (Cx(&0))
                                    (Cx(&0)) (Cx(r pow 2 * exp c))))
                      y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  (* The two archimedean factors in the real coordinates.                    *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `w:B->real`;
    `pa:((B->complex)->complex)^2^2->complex`] CRW_PARTNER_FORMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `v:A->real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(@v':A->real. v' IN infinite_places (k:A ring)) = v`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[IN_SING; SELECT_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap:real`
   (X_CHOOSE_THEN `ph:complex^2^2->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "fa")
          (LABEL_TAC "fw" o SPECL [`c:real`; `r:real`])))))) THEN
  (* The factorizations on GL2 of the adeles.                                *)
  SUBGOAL_THEN
   `(!z. z IN group_carrier(general_linear_group(adele_ring (k:A ring)))
         ==> f z =
             cbd_real_arch_partner (k,l:B ring) h sg pa
               (ring_matrix_map FST z) * fq(ring_matrix_map SND z)) /\
    (!z. z IN group_carrier(general_linear_group(adele_ring k))
         ==> f' z =
             cbd_real_arch_partner (k,l) h sg (cbd_arch_wave l w c r pa)
               (ring_matrix_map FST z) * fq(ring_matrix_map SND z))`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [is_unit_factorization])) THEN
    REWRITE_TAC[ring_matrix_map] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* Haar measures of the infinite and of the finite adeles.                 *)
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CRW_INFINITE_ADELE_LEBESGUE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `m1 = pushforward_measure
           (\t:real^1. RESTRICTION (complex_embeddings (k:A ring))
                         (\e:A->complex. Cx(drop t)))
           (group_carrier(ring_additive_group(infinite_adele_ring k)))
           lebesgue_measure` THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` FINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`
   (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `sigma_finite_measure (m1:((A->complex)->complex)measure_space) /\
    sigma_finite_measure
      (m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space) /\
    measure_carrier m1 = ring_carrier(infinite_adele_ring (k:A ring)) /\
    measure_carrier m2 =
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
      MAP_EVERY EXISTS_TAC
       [`ring_additive_group(infinite_adele_ring (k:A ring))`;
        `infinite_adele_topology (k:A ring)`] THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
      MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
      MAP_EVERY EXISTS_TAC
       [`ring_additive_group
           (finite_adele_ring(ring_of_integers (k:A ring)))`;
        `finite_adele_topology(ring_of_integers (k:A ring))`] THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
                   DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS];
      MATCH_MP_TAC CRW_HAAR_RING_CARRIER THEN
      EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CRW_HAAR_RING_CARRIER THEN
      EXISTS_TAC `finite_adele_topology(ring_of_integers (k:A ring))` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The chosen Haar measure of the adeles is a multiple of the product.     *)
  SUBGOAL_THEN
   `haar_measure (ring_additive_group(adele_ring (k:A ring)))
      (adele_topology k) (prod_measure m1 m2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; adele_topology;
                RING_ADDITIVE_GROUP_PROD_RING] THEN
    MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
                 DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` ADELE_RING_HAAR_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ABBREV_TAC
   `ma = @m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
               (adele_topology k) m` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_additive_group(adele_ring (k:A ring))`;
    `adele_topology (k:A ring)`;
    `prod_measure
       (m1:((A->complex)->complex)measure_space)
       (m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)`;
    `ma:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`]
   (INST_TYPE [`:2`,`:N`] CRW_HAAR_INTEGRAL_MULTIPLE)) THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> REWRITE_TAC[th]))) THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  (* The translates of y by the two diagonal elements of the real place.     *)
  SUBGOAL_THEN `&0 < r pow 2 * exp c /\ &0 < r pow 2 * exp(--c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT; REAL_EXP_POS_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `r pow 2 * exp c`; `r pow 2 * exp(--c)`;
    `y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   CRW_ARCH_DIAG_MUL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `r pow 2 * exp(--c)`; `r pow 2 * exp c`;
    `y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   CRW_ARCH_DIAG_MUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  ABBREV_TAC
   `yd1 = ring_matrix_mul (adele_ring (k:A ring))
            (arch_gl_incl_at k v
               (ring_mat2 (Cx(r pow 2 * exp c)) (Cx(&0)) (Cx(&0))
                          (Cx(r pow 2 * exp(--c)))))
            (y:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
  ABBREV_TAC
   `yd2 = ring_matrix_mul (adele_ring (k:A ring))
            (arch_gl_incl_at k v
               (ring_mat2 (Cx(r pow 2 * exp(--c))) (Cx(&0)) (Cx(&0))
                          (Cx(r pow 2 * exp c))))
            (y:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  (* The infinite parts.                                                     *)
  SUBGOAL_THEN
   `!z:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
       z IN group_carrier(general_linear_group(adele_ring (k:A ring)))
       ==> ring_matrix_map FST z IN
           group_carrier(general_linear_group(infinite_adele_ring k))`
  (LABEL_TAC "fst") THENL
   [REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `xa = ring_matrix_map FST
          (x:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
  ABBREV_TAC
   `ya = ring_matrix_map FST
          (y:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
  ABBREV_TAC
   `ya1 = ring_matrix_map FST
           (yd1:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
  ABBREV_TAC
   `ya2 = ring_matrix_map FST
           (yd2:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
  SUBGOAL_THEN
   `(xa:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring))) /\
    (ya:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring k)) /\
    (ya1:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring k)) /\
    (ya2:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xa"; "ya"; "ya1"; "ya2"] THEN
    REPEAT CONJ_TAC THEN USE_THEN "fst" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The kernel identity on GL2(R) in the coordinates, for m = 0 and m = 1.  *)
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_COORD_REAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `xa:((A->complex)->complex)^2^2` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `ya:((A->complex)->complex)^2^2` (CONJUNCT1 th))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `yc = ring_matrix_map
           (\z. Re(z(infinite_place_embedding (k:A ring) v)))
           (ya:((A->complex)->complex)^2^2)` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`0`; `c:real`; `r:real`; `ph:complex^2^2->complex`;
    `matrix_inv
      (ring_matrix_map (\z. Re(z(infinite_place_embedding (k:A ring) v)))
         (xa:((A->complex)->complex)^2^2))`;
    `yc:real^2^2`] CRW_HOR_WAVE) THEN
  MP_TAC(ISPECL
   [`1`; `c:real`; `r:real`; `ph:complex^2^2->complex`;
    `matrix_inv
      (ring_matrix_map (\z. Re(z(infinite_place_embedding (k:A ring) v)))
         (xa:((A->complex)->complex)^2^2))`;
    `yc:real^2^2`] CRW_HOR_WAVE) THEN
  ASM_REWRITE_TAC[INVERTIBLE_MATRIX_INV; ARITH_EQ] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  (* The three integrals over the infinite adeles.                           *)
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `cbd_real_arch_partner (k:A ring,l:B ring) h sg
       (cbd_arch_wave l w c r pa)`;
    `kap:real`;
    `cbd_real_bc 0
       (\y:complex^2^2. cbd_real_wave c (ph:complex^2^2->complex)
                          (ring_matrix_map (\z. Cx r * z) y))`;
    `cbd_real_bc 1
       (\y:complex^2^2. cbd_real_wave c (ph:complex^2^2->complex)
                          (ring_matrix_map (\z. Cx r * z) y))`;
    `xa:((A->complex)->complex)^2^2`; `ya:((A->complex)->complex)^2^2`]
   CRW_ARCH_SLICE_SUM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `cbd_real_arch_partner (k:A ring,l:B ring) h sg pa`;
    `kap:real`;
    `cbd_real_bc 0 (ph:complex^2^2->complex)`;
    `cbd_real_bc 1 (ph:complex^2^2->complex)`;
    `xa:((A->complex)->complex)^2^2`; `ya1:((A->complex)->complex)^2^2`]
   CRW_ARCH_SLICE_SUM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `cbd_real_arch_partner (k:A ring,l:B ring) h sg pa`;
    `kap:real`;
    `cbd_real_bc 0 (ph:complex^2^2->complex)`;
    `cbd_real_bc 1 (ph:complex^2^2->complex)`;
    `xa:((A->complex)->complex)^2^2`; `ya2:((A->complex)->complex)^2^2`]
   CRW_ARCH_SLICE_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  (* The three integrals over the product.                                   *)
  MP_TAC(REWRITE_RULE[GSYM adele_ring] (ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `m1:((A->complex)->complex)measure_space`;
    `m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `cbd_real_arch_partner (k:A ring,l:B ring) h sg
       (cbd_arch_wave l w c r pa)`;
    `fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `f':(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   MEASURE_INTEGRAL_PROD_GL2_HOROCYCLE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM adele_ring] (ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `m1:((A->complex)->complex)measure_space`;
    `m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `cbd_real_arch_partner (k:A ring,l:B ring) h sg pa`;
    `fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `yd1:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   MEASURE_INTEGRAL_PROD_GL2_HOROCYCLE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM adele_ring] (ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `m1:((A->complex)->complex)measure_space`;
    `m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `cbd_real_arch_partner (k:A ring,l:B ring) h sg pa`;
    `fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `yd2:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   MEASURE_INTEGRAL_PROD_GL2_HOROCYCLE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING);;

the_interface := cbd_real_wavekernel_saved_interface;;
type_invention_error := cbd_real_wavekernel_saved_tie;;
