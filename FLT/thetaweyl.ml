(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the concrete *)
(* theta kernel datum of FLT/thetakernel.ml, part 8: the Weyl element w      *)
(* = [0 1; -1 0] acts on the evaluations of the vectors as a Fourier         *)
(* transform on the adeles of m, for the pairing psi(Nm(x + y) - Nm x - Nm   *)
(* y) (psi = standard_adelic_character k, Nm = idelic_norm (k,m) I).         *)
(*                                                                           *)
(* Setting: k and m number fields on one type, m of degree 2 over k (the     *)
(* inclusion is I), k without real embedding. An adele has the infinite      *)
(* part FST (a function on the complex embeddings) and the finite part SND.  *)
(* For a place v of k: infinite_place_embedding k v is the embedding of k    *)
(* chosen at v, and theta_weil_emb1 (k,m) v, theta_weil_emb2 (k,m) v are     *)
(* the two embeddings of m above it.                                         *)
(*                                                                           *)
(* Interface theorems:                                                       *)
(* THETA_WEIL_PAR_WEYL_TRANSFORM                                             *)
(*     For a Haar measure mi of the infinite adeles of m there is c > 0      *)
(*     such that for all parameters par with al, be > 0 at every place and   *)
(*     every infinite adele z of m the function u |-> theta_weil_par_ev      *)
(*     (k,m) par u * psi(B(z,u),0) (B the infinite part of the polar form)   *)
(*     is integrable for mi and theta_weil_par_ev (k,m) (theta_weil_par_act  *)
(*     (k,m) (w,1) par) z is c times its integral.                           *)
(* THETA_WEIL_WEYL_TRANSFORM                                                 *)
(*     For a Haar measure mu of the adeles of m there is c, not 0, such      *)
(*     that for every vector v of theta_weil_space (k,m) and every adele x   *)
(*     of m the function y |-> theta_weil_ev (k,m) v y * psi(Nm(x + y) -     *)
(*     Nm x - Nm y) is integrable for mu and theta_weil_ev (k,m)             *)
(*     (theta_weil_act (k,m) (w,1) v) x is c times its integral.             *)
(*                                                                           *)
(* Route. No continuity is used beyond the complex place.                    *)
(* Measures: two Haar measures m, m' of a second countable group have the    *)
(* same measurable sets (a measurable set of a Radon measure is a Borel set  *)
(* up to a null set, a null set lies in a Borel null set by outer            *)
(* regularity, and measure spaces are complete), so m' = measure_scale a m   *)
(* (TWYL_HAAR_MEASURE_EQ_SCALE, from HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE   *)
(* of FLT/haarquotient.ml) and the integrals of EVERY function are           *)
(* proportional (TWYL_HAAR_INTEGRAL_MULTIPLE). The integral of a pure        *)
(* tensor g(FST z) * h(SND z) over a product of sigma-finite measures is     *)
(* the product of the integrals, for integrable g and h                      *)
(* (TWYL_PROD_INTEGRAL_TENSOR: the local lemma afp_tensor of                 *)
(* FLT/adelicinversion.ml, with the measurability on the product             *)
(* proved from that of the factors). A finite product of second countable    *)
(* groups with Haar measures has a Haar measure for which the integral of    *)
(* a product of integrable functions of the coordinates is the product of    *)
(* the integrals (TWYL_HAAR_PRODUCT_INTEGRAL: the induction of               *)
(* HAAR_MEASURE_PRODUCT_GROUP of FLT/haarconstruct.ml).                      *)
(* The infinite adeles: if two families e1, e2 of embeddings of m indexed by *)
(* a set t list, with their conjugates, every embedding exactly once, then z *)
(* |-> (v |-> (z(e1 v),z(e2 v))) is an isomorphism of topological groups     *)
(* from the infinite adeles of m onto the product over t of copies of C x C  *)
(* (TWYL_INFINITE_ADELE_PAIRS; in the same way with one embedding from each  *)
(* pair of conjugates and copies of C: TWYL_INFINITE_ADELE_REPRESENTATIVES,  *)
(* not used below); the embeddings of m above the places of a field k        *)
(* without real embedding are such families (TWYL_EMBEDDINGS_OVER_PLACES).   *)
(* Statement a: the image of mi under this isomorphism is a Haar measure of  *)
(* the product, hence a multiple of the product of the measures prod_measure *)
(* (2 Lebesgue) (2 Lebesgue) on C x C, so that the integral for mi of a      *)
(* product over t of integrable functions of the pairs (z(e1 v),z(e2 v)) is  *)
(* the product of their integrals up to one positive constant                *)
(* (TWYL_INFINITE_ADELE_PRODUCT_INTEGRAL); the integrand is the product over *)
(* the places v of the kernel of weil_arch_w (&1) on the Gaussian of par v,  *)
(* evaluated at (z(e1 v),z(e2 v)) (the infinite part of the polar form at    *)
(* the embedding of v is z1 u2 + z2 u1, and the character at infinity is the *)
(* product over the places: THETA_WEIL_COMPONENTS_INFINITE,                  *)
(* THETA_WEIL_EMBEDDINGS of thetainfinite.ml); the kernel is integrable      *)
(* (WEIL_ARCH_BOUND of weilarch.ml and the Gaussian integral) and its        *)
(* integral is the Gaussian of the parameter moved by the Weyl element       *)
(* (WEIL_ARCH_FAMILY of weilarch.ml).                                        *)
(* Statement b: for ALL adeles x, y the integrand is g(FST y) * h(SND y)     *)
(* with g the integrand of a at z = FST x and h the integrand of             *)
(* THETA_WEIL_FAM_WEYL_TRANSFORM at x: theta_weil_fam_ev depends on the      *)
(* finite part only, the polar form is componentwise, and the standard       *)
(* character of a pair (a,b) is the product of its values at (a,0) and (0,b) *)
(* for all a, b by its definition (TWYL_STANDARD_CHARACTER_SPLIT; no         *)
(* membership of the finite norm in the finite adeles of k is needed). Haar  *)
(* measures of the two parts exist (FLT/adelichaar.ml), their product        *)
(* is a Haar measure of the adeles, mu is a multiple of it, and the tensor   *)
(* lemma gives the integral (TWYL_WEYL_TENSOR: this step for any two number  *)
(* fields, with the two transforms as hypotheses).                           *)
(*                                                                           *)
(* The first three sections are general lemmas (no theta notion): measures   *)
(* and integrals; Haar measures; number fields and the standard character.   *)
(* Two come from local lemmas of FLT/adelicinversion.ml, which are not       *)
(* top-level theorems (the source is named at each).                         *)
(*                                                                           *)
(* Ingredients of the tree. Measures: FLT/measurespace.ml (the               *)
(* definitions, MEASURE_SPACE_EQ, MEASURE_SCALE_COMPONENTS, MEASURE_NULL_    *)
(* COMPLETE, MEASURE_INTEGRAL_PUSHFORWARD), measureintegral.ml,              *)
(* measureproduct.ml (PROD_RECTANGLE_SETS_SIGMA, PROD_TONELLI, PROD_FUBINI_  *)
(* VECTOR), haarmeasure.ml (MEASURE_INTEGRAL_EQ_ON, MEASURE_INTEGRAL_        *)
(* INDICATOR_CONST, RADON_MEASURE_NULL_BOREL_HULL), adelicpoisson.ml         *)
(* (HAAR_MEASURE_SCALE), adelicpoissonsb.ml (APSB_INTEGRABLE_IMP_MEASURABLE, *)
(* APSB_MEASURABLE_COMPLEX_MUL), haarquotient.ml                             *)
(* (HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE,                                   *)
(* HAAR_MEASURE_SIGMA_FINITE), haarconstruct.ml (LEBESGUE_MEASURE_HAAR,      *)
(* HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM, HAAR_MEASURE_PROD_GROUP,            *)
(* product_group_insert_lemma, HAAR_MEASURE_PRODUCT_GROUP), adelichaar.ml    *)
(* (INFINITE_ADELE_RING_HAAR, FINITE_ADELE_RING_HAAR). Number fields:        *)
(* ANT/infinite_places.ml (COMPLEX_EMBEDDINGS_CNJ, _CNJ_CNJ, _NORM_EQ,       *)
(* _NORM_FUN_EQ, REAL_EMBEDDINGS_CNJ), ANT/complex_embeddings.ml             *)
(* (COMPLEX_EMBEDDINGS_COMPOSE), FLT/adele_ring.ml (INFINITE_ADELE_          *)
(* RING), infinite_adele_mixed.ml (INFINITE_ADELE_EQ, INFINITE_ADELE_CNJ,    *)
(* CONTINUOUS_MAP_INFINITE_ADELE_EVAL), adele_basechange.ml (idelic_norm,    *)
(* INFINITE_IDELIC_NORM), adelicfourier.ml (ADELIC_ADDITIVE_CHARACTER_       *)
(* STANDARD).                                                                *)
(*                                                                           *)
(* Theorems of the other files that are used: of FLT/thetainfinite.ml        *)
(* THETA_WEIL_COMPONENTS_INFINITE, THETA_WEIL_EMBEDDINGS; of                 *)
(* FLT/thetaweylfinite.ml THETA_WEIL_FAM_WEYL_TRANSFORM; of                  *)
(* FLT/weilarch.ml WEIL_ARCH_FAMILY, WEIL_ARCH_BOUND, and of its             *)
(* general lemmas (scaled measures, Fubini on C x C, the Gaussian)           *)
(* WARC_MEASURE_INTEGRABLE_SCALE, WARC_MEASURE_INTEGRAL_SCALE,               *)
(* WARC_FUBINI_SCALED_LEBESGUE, WARC_GAUSS_REAL_INTEGRABLE, WARC_PSI_NORM    *)
(* and the tactic WARC_CONT_TAC.                                             *)
(*                                                                           *)
(* Loading: the nine needs lines below in this order (thetasum.ml, which     *)
(* thetaweylfinite.ml needs, comes first); the file sets its numeral         *)
(* priorities and restores the interface at its end.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back. thetasum.ml comes       *)
(* first (100/fourier.ml in its chain loads only early).                     *)
(* ------------------------------------------------------------------------- *)

let thetaweyl_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/adelicschwartz.ml";;
type_invention_error := false;;
needs "FLT/haarconstruct.ml";;
type_invention_error := false;;
needs "FLT/archseedc1.ml";;
type_invention_error := false;;
needs "FLT/adelichaar.ml";;
type_invention_error := false;;
needs "FLT/weilarch.ml";;
type_invention_error := false;;
needs "FLT/thetainfinite.ml";;
type_invention_error := false;;
needs "FLT/thetaweylfinite.ml";;
type_invention_error := thetaweyl_saved_tie;;

let thetaweyl_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas 1: integrals, products of measures (where a lemma comes    *)
(* from a local lemma of another file, the source is named at it).           *)
(* ------------------------------------------------------------------------- *)

(* The norm of an integrable function is integrable (copy of the local       *)
(* lemma afp_nrm of ADELIC_FOURIER_PURE_TENSOR,                              *)
(* FLT/adelicinversion.ml).                                                  *)

let TWYL_INTEGRABLE_NORM = prove
 (`!m (f:A->real^N).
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
      DISCH_TAC THEN REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC
        n`] THEN
      MP_TAC(ISPECL [`m:A measure_space`;
                     `\x:A. sum(1..n) (\i. abs((f:A->real^N) x$i))`;
                     `\x:A. abs((f:A->real^N) x$(SUC n))`]
                    MEASURE_REAL_INTEGRAL_ADD) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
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

(* A function of one coordinate is measurable for the product of two         *)
(* sigma-finite measures if it is measurable for its factor (rectangles      *)
(* of measurable sets are measurable: PROD_RECTANGLE_SETS_SIGMA).            *)

let TWYL_PROD_MEASURABLE_FST = prove
 (`!(m1:A measure_space) (m2:B measure_space) (g:A->real^N).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_measurable m1 g
     ==> measure_measurable (prod_measure m1 m2) (\z. g(FST z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_measurable] THEN STRIP_TAC THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | z IN measure_carrier
              (prod_measure (m1:A measure_space) (m2:B measure_space)) /\
         (g:A->real^N) (FST z) IN u} =
    {x | x IN measure_carrier m1 /\ g x IN u} CROSS measure_carrier m2`
  SUBST1_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; EXTENSION; FORALL_PAIR_THM;
                IN_ELIM_THM; IN_CROSS; FST] THEN
    REPEAT GEN_TAC THEN CONV_TAC TAUT;
    MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
    ASM_SIMP_TAC[MEASURE_SETS_CARRIER]]);;

let TWYL_PROD_MEASURABLE_SND = prove
 (`!(m1:A measure_space) (m2:B measure_space) (h:B->real^N).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_measurable m2 h
     ==> measure_measurable (prod_measure m1 m2) (\z. h(SND z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_measurable] THEN STRIP_TAC THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | z IN measure_carrier
              (prod_measure (m1:A measure_space) (m2:B measure_space)) /\
         (h:B->real^N) (SND z) IN u} =
    measure_carrier m1 CROSS {y | y IN measure_carrier m2 /\ h y IN u}`
  SUBST1_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; EXTENSION; FORALL_PAIR_THM;
                IN_ELIM_THM; IN_CROSS; SND] THEN
    REPEAT GEN_TAC THEN CONV_TAC TAUT;
    MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
    ASM_SIMP_TAC[MEASURE_SETS_CARRIER]]);;

(* The integral of a pure tensor g(FST z) * h(SND z) over the product of     *)
(* two sigma-finite measures, for integrable g and h, is the product of      *)
(* the integrals (the local lemma afp_tensor of FLT/                         *)
(* adelicinversion.ml, without its hypothesis of measurability on the        *)
(* product: Tonelli for the norm, then Fubini).                              *)

let TWYL_PROD_INTEGRAL_TENSOR = prove
 (`!(m1:A measure_space) (m2:B measure_space) (g:A->complex) (h:B->complex).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_integrable m1 g /\ measure_integrable m2 h
     ==> measure_integrable (prod_measure m1 m2) (\z. g(FST z) * h(SND z)) /\
         measure_integral (prod_measure m1 m2) (\z. g(FST z) * h(SND z)) =
         measure_integral m1 g * measure_integral m2 h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_measurable
      (prod_measure (m1:A measure_space) (m2:B measure_space))
      (\z. (g:A->complex)(FST z) * (h:B->complex)(SND z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC APSB_MEASURABLE_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC TWYL_PROD_MEASURABLE_FST;
      MATCH_MP_TAC TWYL_PROD_MEASURABLE_SND] THEN
    ASM_SIMP_TAC[APSB_INTEGRABLE_IMP_MEASURABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable
      (prod_measure (m1:A measure_space) (m2:B measure_space))
      (\z. norm((g:A->complex)(FST z)) * norm((h:B->complex)(SND z)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI THEN ASM_REWRITE_TAC[FST; SND] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `lift o (\z. norm((g:A->complex)(FST z)) *
                    norm((h:B->complex)(SND z))) =
        (lift o norm) o (\z. g(FST z) * h(SND z))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; COMPLEX_NORM_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM] THEN
      REWRITE_TAC[o_DEF; CONTINUOUS_AT_LIFT_NORM];
      SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; TWYL_INTEGRABLE_NORM];
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; TWYL_INTEGRABLE_NORM] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; TWYL_INTEGRABLE_NORM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable
      (prod_measure (m1:A measure_space) (m2:B measure_space))
      (\z. (g:A->complex)(FST z) * (h:B->complex)(SND z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    UNDISCH_TAC
     `measure_measurable
        (prod_measure (m1:A measure_space) (m2:B measure_space))
        (\z. (g:A->complex)(FST z) * (h:B->complex)(SND z))` THEN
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
(* General lemmas 2: Haar measures: two Haar measures of a second countable  *)
(* group are proportional as measure spaces; the integral of a product       *)
(* function for a Haar measure of a finite product; C and C x C.             *)
(* ------------------------------------------------------------------------- *)

(* The carrier of a Haar measure is the group.                               *)

let TWYL_HAAR_MEASURE_CARRIER = prove
 (`!(G:A group) top m.
     haar_measure G top m ==> measure_carrier m = group_carrier G`,
  REWRITE_TAC[haar_measure; left_invariant_measure] THEN SIMP_TAC[]);;

(* Two Haar measures m, m' of a second countable group have the same         *)
(* measurable sets (a measurable set is a Borel set up to a null set, a      *)
(* null set of m lies in a Borel null set of m, which is null for m' by      *)
(* HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE, and measure spaces are             *)
(* complete); so m' = measure_scale a m for some a > 0, and the              *)
(* integrals of every function are proportional.                             *)

let TWYL_HAAR_MEASURE_SETS_SUBSET = prove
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

let TWYL_HAAR_MEASURE_EQ_SCALE = prove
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
    DISCH_TAC THEN MATCH_MP_TAC TWYL_HAAR_MEASURE_SETS_SUBSET THENL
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

let TWYL_HAAR_INTEGRAL_MULTIPLE = prove
 (`!(G:A group) top m m'.
     haar_measure G top m /\ haar_measure G top m' /\ second_countable top
     ==> ?a. &0 < a /\
             !f:A->real^N.
                (measure_integrable m' f <=> measure_integrable m f) /\
                measure_integral m' f = a % measure_integral m f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TWYL_HAAR_MEASURE_EQ_SCALE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[WARC_MEASURE_INTEGRABLE_SCALE; WARC_MEASURE_INTEGRAL_SCALE]);;

(* A finite product of second countable groups with Haar measures m i        *)
(* has a Haar measure for which the integral of a product of integrable      *)
(* functions f i of the coordinates is the product of the integrals          *)
(* (induction on the index set as in HAAR_MEASURE_PRODUCT_GROUP, which       *)
(* gives the measure of the boxes only: the measure for c INSERT k is        *)
(* the image of prod_measure (m c) mm under product_group_insert_lemma;      *)
(* the empty product is a point of measure 1).                               *)

let TWYL_HAAR_PRODUCT_INTEGRAL = prove
 (`!(k:K->bool) (G:K->A group) (top:K->A topology) (m:K->A measure_space).
      FINITE k /\
      (!i. i IN k
           ==> haar_measure (G i) (top i) (m i) /\ second_countable (top i))
      ==> ?mm. haar_measure (product_group k G) (product_topology k top) mm /\
               !f:K->A->complex.
                  (!i. i IN k ==> measure_integrable (m i) (f i))
                  ==> measure_integrable mm
                        (\x. cproduct k (\i. f i (x i))) /\
                      measure_integral mm (\x. cproduct k (\i. f i (x i))) =
                      cproduct k (\i. measure_integral (m i) (f i))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`{}:K->bool`; `G:K->A group`; `top:K->A topology`;
                   `m:K->A measure_space`] HAAR_MEASURE_PRODUCT_GROUP) THEN
    REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; PRODUCT_CLAUSES;
                CPRODUCT_CLAUSES] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `mm:(K->A)measure_space` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC `\i:K. topspace((top:K->A topology) i)`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier (mm:(K->A)measure_space) =
      cartesian_product {} (\i:K. topspace((top:K->A topology) i))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `haar_measure (product_group {} (G:K->A group))
                     (product_topology {} (top:K->A topology)) mm` THEN
      REWRITE_TAC[haar_measure; radon_measure; TOPSPACE_PRODUCT_TOPOLOGY;
                  o_DEF] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`mm:(K->A)measure_space`; `\x:K->A. Cx(&1)`;
      `\x:K->A. if x IN cartesian_product {}
                           (\i:K. topspace((top:K->A topology) i))
                then Cx(&1) else vec 0`] MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`mm:(K->A)measure_space`;
      `cartesian_product {} (\i:K. topspace((top:K->A topology) i))`;
      `Cx(&1)`] MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[VECTOR_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:K`; `k:K->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mk:(K->A)measure_space`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "I"))) THEN
  SUBGOAL_THEN `second_countable (product_topology k (top:K->A topology))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(G:K->A group) c`; `product_group k (G:K->A group)`;
    `(top:K->A topology) c`; `product_topology k (top:K->A topology)`;
    `(m:K->A measure_space) c`; `mk:(K->A)measure_space`]
    HAAR_MEASURE_PROD_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`; `c:K`; `k:K->bool`]
    product_group_insert_lemma) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier
      (prod_measure ((m:K->A measure_space) c) (mk:(K->A)measure_space)) =
    group_carrier (prod_group ((G:K->A group) c) (product_group k G))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TWYL_HAAR_MEASURE_CARRIER THEN
    EXISTS_TAC
     `prod_topology ((top:K->A topology) c) (product_topology k top)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN group_carrier
              (prod_group ((G:K->A group) c) (product_group k G))
        ==> RESTRICTION (c INSERT k)
              (\i:K. if i = c then FST p else SND p i) IN
            group_carrier (product_group (c INSERT k) G)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_isomorphisms]) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `pushforward_measure
     (\p:A#(K->A). RESTRICTION (c INSERT k)
        (\i:K. if i = c then FST p else SND p i))
     (group_carrier (product_group (c INSERT k) (G:K->A group)))
     (prod_measure ((m:K->A measure_space) c) (mk:(K->A)measure_space))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`prod_group ((G:K->A group) c) (product_group k G)`;
      `prod_topology ((top:K->A topology) c) (product_topology k top)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM;
      MATCH_MP_TAC HOMEOMORPHIC_MAPS_IMP_MAP] THEN
    EXISTS_TAC `\x:K->A. (x (c:K),RESTRICTION k x)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `f:K->A->complex` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:K->A. cproduct (c INSERT k) (\i. (f:K->A->complex) i (x i))) o
    (\p:A#(K->A). RESTRICTION (c INSERT k)
        (\i:K. if i = c then FST p else SND p i)) =
    (\z. f c (FST z) * (\x:K->A. cproduct k (\i. f i (x i))) (SND z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `p:A#(K->A)` THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    REWRITE_TAC[RESTRICTION; IN_INSERT] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i:K = c)` ASSUME_TAC THENL
     [UNDISCH_TAC `(i:K) IN k` THEN UNDISCH_TAC `~((c:K) IN k)` THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\p:A#(K->A). RESTRICTION (c INSERT k)
        (\i:K. if i = c then FST p else SND p i)`;
    `group_carrier (product_group (c INSERT k) (G:K->A group))`;
    `prod_measure ((m:K->A measure_space) c) (mk:(K->A)measure_space)`;
    `\x:K->A. cproduct (c INSERT k) (\i. (f:K->A->complex) i (x i))`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`(m:K->A measure_space) c`; `mk:(K->A)measure_space`;
    `(f:K->A->complex) c`;
    `\x:K->A. cproduct k (\i. (f:K->A->complex) i (x i))`]
   TWYL_PROD_INTEGRAL_TENSOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THENL
     [MAP_EVERY EXISTS_TAC [`(G:K->A group) c`; `(top:K->A topology) c`];
      MAP_EVERY EXISTS_TAC
       [`product_group k (G:K->A group)`;
        `product_topology k (top:K->A topology)`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES]);;

(* Twice the Lebesgue measure is a Haar measure of the additive group of     *)
(* C, and its square one of C x C.                                           *)

let TWYL_COMPLEX_HAAR = prove
 (`haar_measure (ring_additive_group complex_ring)
                (euclidean:complex topology)
                (measure_scale (&2) (lebesgue_measure:complex measure_space))`,
  MATCH_MP_TAC HAAR_MEASURE_SCALE THEN
  REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
  SUBGOAL_THEN
   `ring_additive_group complex_ring =
    group((:real^2),vec 0,(\x:real^2. --x),(\x y:real^2. x + y))`
  SUBST1_TAC THENL
   [MP_TAC(fst(EQ_IMP_RULE(ISPEC
       `((:real^2),(vec 0:real^2),(\x:real^2. --x),(\x y:real^2. x + y))`
       (CONJUNCT2 group_tybij)))) THEN
    REWRITE_TAC[IN_UNIV] THEN
    ANTS_TAC THENL [VECTOR_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                    group_carrier; group_id; group_inv; group_mul] THEN
    REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0];
    REWRITE_TAC[LEBESGUE_MEASURE_HAAR]]);;

let TWYL_COMPLEX_PAIR_HAAR = prove
 (`haar_measure
     (prod_group (ring_additive_group complex_ring)
                 (ring_additive_group complex_ring))
     (prod_topology (euclidean:complex topology)
                    (euclidean:complex topology))
     (prod_measure
        (measure_scale (&2) (lebesgue_measure:complex measure_space))
        (measure_scale (&2) (lebesgue_measure:complex measure_space))) /\
   second_countable
     (prod_topology (euclidean:complex topology)
                    (euclidean:complex topology))`,
  SIMP_TAC[HAAR_MEASURE_PROD_GROUP; TWYL_COMPLEX_HAAR;
           SECOND_COUNTABLE_EUCLIDEAN; SECOND_COUNTABLE_PROD_TOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas 3: number fields: the infinite adeles as a product of      *)
(* copies of C x C, the embeddings over the places of a subfield, the        *)
(* standard character and the polar form on pairs.                           *)
(* ------------------------------------------------------------------------- *)

(* The infinite adele ring of m (the families z on the complex               *)
(* embeddings with z(cnj o g) = cnj(z g)) as a product of copies of C: if    *)
(* the set s contains exactly one of each pair g, cnj o g of embeddings      *)
(* (so m has no real embedding), restriction to s is an isomorphism of       *)
(* topological groups onto the product over s of copies of C. The            *)
(* inverse extends a family on s by conjugation.                             *)

let TWYL_INFINITE_ADELE_REPRESENTATIVES = prove
 (`!(m:A ring) (s:(A->complex)->bool).
     s SUBSET complex_embeddings m /\
     (!g. g IN s ==> ~(RESTRICTION (ring_carrier m) (cnj o g) IN s)) /\
     (!g. g IN complex_embeddings m
          ==> g IN s \/ RESTRICTION (ring_carrier m) (cnj o g) IN s)
     ==> group_isomorphism
           (ring_additive_group (infinite_adele_ring m),
            product_group s (\g. ring_additive_group complex_ring))
           (\z. RESTRICTION s z) /\
         homeomorphic_map
           (infinite_adele_topology m,
            product_topology s (\g. (euclidean:complex topology)))
           (\z. RESTRICTION s z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "E")
   (CONJUNCTS_THEN2 (LABEL_TAC "D") (LABEL_TAC "C"))) THEN
  SUBGOAL_THEN
   `(!g:A->complex. g IN complex_embeddings m
         ==> RESTRICTION (ring_carrier m) (cnj o g) IN
             complex_embeddings m) /\
    (!g:A->complex. g IN complex_embeddings m
         ==> RESTRICTION (ring_carrier m)
               (cnj o RESTRICTION (ring_carrier m) (cnj o g)) = g)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:A->complex. g IN s ==> g IN complex_embeddings m`
  (LABEL_TAC "M") THENL
   [USE_THEN "E" MP_TAC THEN REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `psi = \(a:(A->complex)->complex).
             RESTRICTION (complex_embeddings (m:A ring))
              (\g. if g IN s then a g
                   else cnj(a(RESTRICTION (ring_carrier m) (cnj o g))))` THEN
  (* the values of the inverse *)
  SUBGOAL_THEN
   `(!a:(A->complex)->complex.
        (psi a:(A->complex)->complex) IN
        EXTENSIONAL (complex_embeddings m)) /\
    (!a g. g IN s ==> (psi:((A->complex)->complex)->(A->complex)->complex)
                        a g = a g) /\
    (!a g. g IN complex_embeddings m /\ ~(g IN s)
           ==> (psi:((A->complex)->complex)->(A->complex)->complex) a g =
               cnj(a(RESTRICTION (ring_carrier m) (cnj o g))))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "psi" THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  (* psi a is an infinite adele *)
  SUBGOAL_THEN
   `!a:(A->complex)->complex.
      (psi a:(A->complex)->complex) IN ring_carrier(infinite_adele_ring m)`
  (LABEL_TAC "S1") THENL
   [X_GEN_TAC `a:(A->complex)->complex` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                IN_UNIV] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `a:(A->complex)->complex` o check
       (fun th -> can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
      REWRITE_TAC[IN];
      ALL_TAC] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(g:A->complex) IN s` THENL
     [SUBGOAL_THEN
       `~(RESTRICTION (ring_carrier m) (cnj o (g:A->complex)) IN s)`
      ASSUME_TAC THENL
       [USE_THEN "D" (ACCEPT_TAC o C MATCH_MP
          (ASSUME `(g:A->complex) IN s`));
        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `RESTRICTION (ring_carrier m) (cnj o (g:A->complex)) IN s`
      ASSUME_TAC THENL
       [USE_THEN "C" (MP_TAC o C MATCH_MP
          (ASSUME `(g:A->complex) IN complex_embeddings m`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[CNJ_CNJ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:(A->complex)->complex.
      a IN EXTENSIONAL s
      ==> RESTRICTION s (psi a:(A->complex)->complex) = a`
  (LABEL_TAC "S2") THENL
   [X_GEN_TAC `a:(A->complex)->complex` THEN REWRITE_TAC[IN_EXTENSIONAL] THEN
    DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `g:A->complex` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:(A->complex)->complex.
      z IN ring_carrier(infinite_adele_ring m)
      ==> (psi:((A->complex)->complex)->(A->complex)->complex)
            (RESTRICTION s z) = z`
  (LABEL_TAC "S3") THENL
   [X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC INFINITE_ADELE_EQ THEN EXISTS_TAC `m:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(g:A->complex) IN s` THENL
     [ASM_SIMP_TAC[RESTRICTION];
      SUBGOAL_THEN
       `RESTRICTION (ring_carrier m) (cnj o (g:A->complex)) IN s`
      ASSUME_TAC THENL
       [USE_THEN "C" (MP_TAC o C MATCH_MP
          (ASSUME `(g:A->complex) IN complex_embeddings m`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MP_TAC(ISPECL [`m:A ring`; `z:(A->complex)->complex`;
                     `g:A->complex`] INFINITE_ADELE_CNJ) THEN
      ASM_SIMP_TAC[CNJ_CNJ]];
    ALL_TAC] THEN
  (* the carriers and the topological spaces *)
  SUBGOAL_THEN
   `group_carrier
      (product_group s (\g:A->complex. ring_additive_group complex_ring)) =
    cartesian_product s (\g:A->complex. (:complex)) /\
    topspace
      (product_topology s (\g:A->complex. (euclidean:complex topology))) =
    cartesian_product s (\g:A->complex. (:complex)) /\
    topspace(infinite_adele_topology m) =
    ring_carrier(infinite_adele_ring (m:A ring)) /\
    (!a:(A->complex)->complex.
        a IN cartesian_product s (\g:A->complex. (:complex)) <=>
        a IN EXTENSIONAL s)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
                TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REWRITE_TAC[IN];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                      RESTRICTION_IN_EXTENSIONAL] THEN
      REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP;
                  CONJUNCT2 INFINITE_ADELE_RING; COMPLEX_RING_CLAUSES] THEN
      MAP_EVERY X_GEN_TAC
       [`x:(A->complex)->complex`; `y:(A->complex)->complex`] THEN
      DISCH_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION];
      DISCH_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
        SIMP_TAC[];
        ASM_REWRITE_TAC[SUBSET; IN_IMAGE; RING_ADDITIVE_GROUP] THEN
        X_GEN_TAC `a:(A->complex)->complex` THEN DISCH_TAC THEN
        EXISTS_TAC
         `(psi:((A->complex)->complex)->(A->complex)->complex) a` THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      MAP_EVERY X_GEN_TAC
       [`x:(A->complex)->complex`; `y:(A->complex)->complex`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM
       `psi:((A->complex)->complex)->(A->complex)->complex`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  EXISTS_TAC `psi:((A->complex)->complex)->(A->complex)->complex` THEN
  REWRITE_TAC[homeomorphic_maps] THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_INFINITE_ADELE_EVAL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[infinite_adele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(g:A->complex) IN s` THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`\g:A->complex. (euclidean:complex topology)`;
      `s:(A->complex)->bool`; `g:A->complex`]
     CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier m) (cnj o (g:A->complex)) IN s`
    ASSUME_TAC THENL
     [USE_THEN "C" (MP_TAC o C MATCH_MP
        (ASSUME `(g:A->complex) IN complex_embeddings m`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN
    MP_TAC(ISPECL
     [`\g:A->complex. (euclidean:complex topology)`;
      `s:(A->complex)->bool`;
      `RESTRICTION (ring_carrier m) (cnj o (g:A->complex))`]
     CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[]]);;

(* The same for two families e1, e2 of embeddings indexed by a set t         *)
(* that with their conjugates list every embedding exactly once: z |->       *)
(* (v |-> (z(e1 v),z(e2 v))) is an isomorphism of topological groups onto    *)
(* the product over t of copies of C x C. (The form used below; it is        *)
(* proved directly: the place of an embedding by a choice function pl,       *)
(* the inverse psi through its four values.)                                 *)

let TWYL_INFINITE_ADELE_PAIRS = prove
 (`!(m:A ring) (t:V->bool) (e1:V->A->complex) (e2:V->A->complex).
     (!v. v IN t ==> e1 v IN complex_embeddings m /\
                     e2 v IN complex_embeddings m) /\
     (!g. g IN complex_embeddings m
          ==> ?v. v IN t /\
                  (g = e1 v \/ g = e2 v \/
                   g = RESTRICTION (ring_carrier m) (cnj o e1 v) \/
                   g = RESTRICTION (ring_carrier m) (cnj o e2 v))) /\
     (!v v'. v IN t /\ v' IN t
             ==> (e1 v = e1 v' ==> v = v') /\
                 (e2 v = e2 v' ==> v = v') /\
                 ~(e1 v = e2 v') /\
                 ~(e1 v = RESTRICTION (ring_carrier m) (cnj o e1 v')) /\
                 ~(e1 v = RESTRICTION (ring_carrier m) (cnj o e2 v')) /\
                 ~(e2 v = RESTRICTION (ring_carrier m) (cnj o e1 v')) /\
                 ~(e2 v = RESTRICTION (ring_carrier m) (cnj o e2 v')))
     ==> group_isomorphism
           (ring_additive_group (infinite_adele_ring m),
            product_group t
              (\v. prod_group (ring_additive_group complex_ring)
                              (ring_additive_group complex_ring)))
           (\z. RESTRICTION t (\v. (z(e1 v),z(e2 v)))) /\
         homeomorphic_map
           (infinite_adele_topology m,
            product_topology t
              (\v. prod_topology (euclidean:complex topology)
                                 (euclidean:complex topology)))
           (\z. RESTRICTION t (\v. (z(e1 v),z(e2 v))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "E")
   (CONJUNCTS_THEN2 (LABEL_TAC "C") (LABEL_TAC "D"))) THEN
  (* conjugation: closed, an involution *)
  SUBGOAL_THEN
   `(!g:A->complex. g IN complex_embeddings m
         ==> RESTRICTION (ring_carrier m) (cnj o g) IN
             complex_embeddings m) /\
    (!g:A->complex. g IN complex_embeddings m
         ==> RESTRICTION (ring_carrier m)
               (cnj o RESTRICTION (ring_carrier m) (cnj o g)) = g)`
  (CONJUNCTS_THEN2 (LABEL_TAC "CL") (LABEL_TAC "IV")) THENL
   [REWRITE_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:V. v IN t
        ==> (e1 v:A->complex) IN complex_embeddings m /\
            (e2 v:A->complex) IN complex_embeddings m /\
            RESTRICTION (ring_carrier m) (cnj o e1 v) IN
            complex_embeddings m /\
            RESTRICTION (ring_carrier m) (cnj o e2 v) IN
            complex_embeddings m`
  (LABEL_TAC "M") THENL
   [X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    USE_THEN "E" (MP_TAC o C MATCH_MP (ASSUME `(v:V) IN t`)) THEN
    USE_THEN "CL" MP_TAC THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN MESON_TAC[];
    ALL_TAC] THEN
  (* the place of an embedding *)
  SUBGOAL_THEN
   `?pl:(A->complex)->V.
      !v. v IN t
          ==> pl(e1 v) = v /\ pl(e2 v) = v /\
              pl(RESTRICTION (ring_carrier m) (cnj o e1 v)) = v /\
              pl(RESTRICTION (ring_carrier m) (cnj o e2 v)) = v`
  (X_CHOOSE_THEN `pl:(A->complex)->V` (LABEL_TAC "P")) THENL
   [EXISTS_TAC
     `\g:A->complex.
        @v:V. v IN t /\
              (g = e1 v \/ g = e2 v \/
               g = RESTRICTION (ring_carrier m) (cnj o e1 v) \/
               g = RESTRICTION (ring_carrier m) (cnj o e2 v))` THEN
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `u:V` THEN REWRITE_TAC[] THEN
    (EQ_TAC THENL
      [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    USE_THEN "D" (MP_TAC o C MATCH_MP
      (CONJ (ASSUME `(v:V) IN t`) (ASSUME `(u:V) IN t`))) THEN
    USE_THEN "D" (MP_TAC o C MATCH_MP
      (CONJ (ASSUME `(u:V) IN t`) (ASSUME `(v:V) IN t`))) THEN
    USE_THEN "M" (MP_TAC o C MATCH_MP (ASSUME `(v:V) IN t`)) THEN
    USE_THEN "M" (MP_TAC o C MATCH_MP (ASSUME `(u:V) IN t`)) THEN
    USE_THEN "IV" MP_TAC THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN SMT_TAC[];
    ALL_TAC] THEN
  (* the diagonal facts, oriented for rewriting *)
  SUBGOAL_THEN
   `!v:V. v IN t
        ==> ~(e2 v:A->complex = e1 v) /\
            ~(RESTRICTION (ring_carrier m) (cnj o e1 v) = e1 v) /\
            ~(RESTRICTION (ring_carrier m) (cnj o e1 v) = e2 v) /\
            ~(RESTRICTION (ring_carrier m) (cnj o e2 v) = e1 v) /\
            ~(RESTRICTION (ring_carrier m) (cnj o e2 v) = e2 v) /\
            ~(RESTRICTION (ring_carrier m) (cnj o e2 v) =
              RESTRICTION (ring_carrier m) (cnj o e1 v))`
  (LABEL_TAC "Q") THENL
   [X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    USE_THEN "D" (MP_TAC o C MATCH_MP
      (CONJ (ASSUME `(v:V) IN t`) (ASSUME `(v:V) IN t`))) THEN
    USE_THEN "M" (MP_TAC o C MATCH_MP (ASSUME `(v:V) IN t`)) THEN
    USE_THEN "IV" MP_TAC THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN SMT_TAC[];
    ALL_TAC] THEN
  (* the inverse map, through its values *)
  SUBGOAL_THEN
   `?psi:(V->complex#complex)->(A->complex)->complex.
      (!w. psi w IN EXTENSIONAL (complex_embeddings m)) /\
      (!w v. v IN t
             ==> psi w (e1 v) = FST(w v) /\
                 psi w (e2 v) = SND(w v) /\
                 psi w (RESTRICTION (ring_carrier m) (cnj o e1 v)) =
                 cnj(FST(w v)) /\
                 psi w (RESTRICTION (ring_carrier m) (cnj o e2 v)) =
                 cnj(SND(w v)))`
  (X_CHOOSE_THEN `psi:(V->complex#complex)->(A->complex)->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "X") (LABEL_TAC "V"))) THENL
   [EXISTS_TAC
     `\(w:V->complex#complex).
        RESTRICTION (complex_embeddings m)
         (\g:A->complex.
            if g = e1 ((pl:(A->complex)->V) g) then FST(w(pl g))
            else if g = e2 (pl g) then SND(w(pl g))
            else if g = RESTRICTION (ring_carrier m) (cnj o e1 (pl g))
                 then cnj(FST(w(pl g)))
            else cnj(SND(w(pl g))))` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MAP_EVERY X_GEN_TAC [`w:V->complex#complex`; `v:V`] THEN DISCH_TAC THEN
    USE_THEN "M" (MP_TAC o C MATCH_MP (ASSUME `(v:V) IN t`)) THEN
    USE_THEN "P" (MP_TAC o C MATCH_MP (ASSUME `(v:V) IN t`)) THEN
    USE_THEN "Q" (MP_TAC o C MATCH_MP (ASSUME `(v:V) IN t`)) THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  (* psi w is an infinite adele *)
  SUBGOAL_THEN
   `!w:V->complex#complex.
      (psi w:(A->complex)->complex) IN ring_carrier(infinite_adele_ring m)`
  (LABEL_TAC "S1") THENL
   [X_GEN_TAC `w:V->complex#complex` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                IN_UNIV] THEN
    CONJ_TAC THENL
     [USE_THEN "X" (MP_TAC o SPEC `w:V->complex#complex`) THEN
      REWRITE_TAC[IN];
      ALL_TAC] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    USE_THEN "C" (MP_TAC o C MATCH_MP
      (ASSUME `(g:A->complex) IN complex_embeddings m`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `v:V` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    USE_THEN "M" (MP_TAC o C MATCH_MP (ASSUME `(v:V) IN t`)) THEN
    USE_THEN "V" (MP_TAC o C MATCH_MP (ASSUME `(v:V) IN t`) o
                  SPEC `w:V->complex#complex`) THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CNJ_CNJ];
    ALL_TAC] THEN
  (* the two composites *)
  SUBGOAL_THEN
   `!w:V->complex#complex.
      w IN EXTENSIONAL t
      ==> RESTRICTION t
            (\v. ((psi w:(A->complex)->complex) (e1 v),psi w (e2 v))) = w`
  (LABEL_TAC "S2") THENL
   [X_GEN_TAC `w:V->complex#complex` THEN REWRITE_TAC[IN_EXTENSIONAL] THEN
    DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `v:V` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:(A->complex)->complex.
      z IN ring_carrier(infinite_adele_ring m)
      ==> psi (RESTRICTION t (\v:V. (z(e1 v:A->complex),z(e2 v)))) = z`
  (LABEL_TAC "S3") THENL
   [X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC INFINITE_ADELE_EQ THEN EXISTS_TAC `m:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    USE_THEN "C" (MP_TAC o C MATCH_MP
      (ASSUME `(g:A->complex) IN complex_embeddings m`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `v:V` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    USE_THEN "E" (MP_TAC o C MATCH_MP (ASSUME `(v:V) IN t`)) THEN
    USE_THEN "V" (MP_TAC o C MATCH_MP (ASSUME `(v:V) IN t`) o SPEC
     `RESTRICTION t (\v:V. ((z:(A->complex)->complex) (e1 v),z(e2 v)))`) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INFINITE_ADELE_CNJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the carriers and the topological spaces *)
  SUBGOAL_THEN
   `group_carrier
      (product_group t
        (\v:V. prod_group (ring_additive_group complex_ring)
                          (ring_additive_group complex_ring))) =
    cartesian_product t (\v:V. (:complex) CROSS (:complex)) /\
    topspace
      (product_topology t
        (\v:V. prod_topology (euclidean:complex topology)
                             (euclidean:complex topology))) =
    cartesian_product t (\v:V. (:complex) CROSS (:complex)) /\
    topspace(infinite_adele_topology m) =
    ring_carrier(infinite_adele_ring (m:A ring)) /\
    (!w:V->complex#complex.
        w IN cartesian_product t (\v:V. (:complex) CROSS (:complex)) <=>
        w IN EXTENSIONAL t)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; PROD_GROUP; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                TOPSPACE_PROD_TOPOLOGY; TOPSPACE_EUCLIDEAN;
                TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; CROSS_UNIV; IN_UNIV] THEN
    REWRITE_TAC[IN];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                      RESTRICTION_IN_EXTENSIONAL] THEN
      REWRITE_TAC[PRODUCT_GROUP; PROD_GROUP; RING_ADDITIVE_GROUP;
                  INFINITE_ADELE_RING; COMPLEX_RING_CLAUSES] THEN
      MAP_EVERY X_GEN_TAC
       [`x:(A->complex)->complex`; `y:(A->complex)->complex`] THEN
      DISCH_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `v:V` THEN DISCH_TAC THEN
      USE_THEN "E" (MP_TAC o C MATCH_MP (ASSUME `(v:V) IN t`)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
      DISCH_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
        SIMP_TAC[];
        ASM_REWRITE_TAC[SUBSET; IN_IMAGE; RING_ADDITIVE_GROUP] THEN
        X_GEN_TAC `w:V->complex#complex` THEN DISCH_TAC THEN
        EXISTS_TAC `(psi:(V->complex#complex)->(A->complex)->complex) w` THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      MAP_EVERY X_GEN_TAC
       [`x:(A->complex)->complex`; `y:(A->complex)->complex`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM
       `psi:(V->complex#complex)->(A->complex)->complex`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  EXISTS_TAC `psi:(V->complex#complex)->(A->complex)->complex` THEN
  REWRITE_TAC[homeomorphic_maps] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; CONTINUOUS_MAP_PAIRED] THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_INFINITE_ADELE_EVAL THEN
    USE_THEN "E" (MP_TAC o C MATCH_MP (ASSUME `(v:V) IN t`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[infinite_adele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  USE_THEN "C" (MP_TAC o C MATCH_MP
    (ASSUME `(g:A->complex) IN complex_embeddings m`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:V` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL
   [`\v:V. prod_topology (euclidean:complex topology)
                         (euclidean:complex topology)`;
    `t:V->bool`; `v:V`] CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o BETA_RULE o MATCH_MP CONTINUOUS_MAP_FST_OF) THEN
  FIRST_ASSUM(ASSUME_TAC o BETA_RULE o MATCH_MP CONTINUOUS_MAP_SND_OF) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  TRY(MATCH_MP_TAC CONTINUOUS_MAP_CNJ) THEN ASM_REWRITE_TAC[]);;

(* For such families and a Haar measure mi of the infinite adeles there      *)
(* is a > 0 such that for all integrable f v on C x C (twice Lebesgue on     *)
(* each factor) the product of the integrals of the f v is a times the       *)
(* integral over mi of the product of the f v (z(e1 v),z(e2 v)): the         *)
(* image of mi under the isomorphism is a Haar measure of the product,       *)
(* hence a multiple of the one of TWYL_HAAR_PRODUCT_INTEGRAL.                *)

let TWYL_INFINITE_ADELE_PRODUCT_INTEGRAL = prove
 (`!(m:A ring) (t:V->bool) (e1:V->A->complex) (e2:V->A->complex) mi.
     FINITE t /\
     (!v. v IN t ==> e1 v IN complex_embeddings m /\
                     e2 v IN complex_embeddings m) /\
     (!g. g IN complex_embeddings m
          ==> ?v. v IN t /\
                  (g = e1 v \/ g = e2 v \/
                   g = RESTRICTION (ring_carrier m) (cnj o e1 v) \/
                   g = RESTRICTION (ring_carrier m) (cnj o e2 v))) /\
     (!v v'. v IN t /\ v' IN t
             ==> (e1 v = e1 v' ==> v = v') /\
                 (e2 v = e2 v' ==> v = v') /\
                 ~(e1 v = e2 v') /\
                 ~(e1 v = RESTRICTION (ring_carrier m) (cnj o e1 v')) /\
                 ~(e1 v = RESTRICTION (ring_carrier m) (cnj o e2 v')) /\
                 ~(e2 v = RESTRICTION (ring_carrier m) (cnj o e1 v')) /\
                 ~(e2 v = RESTRICTION (ring_carrier m) (cnj o e2 v'))) /\
     haar_measure (ring_additive_group (infinite_adele_ring m))
                  (infinite_adele_topology m) mi
     ==> ?a. &0 < a /\
             !f:V->complex#complex->complex.
                (!v. v IN t
                     ==> measure_integrable
                           (prod_measure
                   (measure_scale (&2) (lebesgue_measure:complex
                     measure_space))
                   (measure_scale (&2)
                      (lebesgue_measure:complex measure_space)))
                           (f v))
                ==> measure_integrable mi
                      (\z. cproduct t (\v. f v (z(e1 v),z(e2 v)))) /\
                    cproduct t
                      (\v. measure_integral
                             (prod_measure
                   (measure_scale (&2) (lebesgue_measure:complex
                     measure_space))
                   (measure_scale (&2)
                      (lebesgue_measure:complex measure_space)))
                             (f v)) =
                    Cx a *
                    measure_integral mi
                      (\z. cproduct t (\v. f v (z(e1 v),z(e2 v))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    ASSUME_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))) THEN
    MP_TAC(MATCH_MP TWYL_INFINITE_ADELE_PAIRS
      (CONJ (CONJUNCT1 th)
            (CONJ (CONJUNCT1(CONJUNCT2 th))
                  (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))))))) THEN
  MP_TAC(ISPECL
   [`t:V->bool`;
    `\v:V. prod_group (ring_additive_group complex_ring)
                      (ring_additive_group complex_ring)`;
    `\v:V. prod_topology (euclidean:complex topology)
                         (euclidean:complex topology)`;
    `\v:V.
        prod_measure
         (measure_scale (&2) (lebesgue_measure:complex measure_space))
         (measure_scale (&2) (lebesgue_measure:complex measure_space))`]
   TWYL_HAAR_PRODUCT_INTEGRAL) THEN
  ASM_REWRITE_TAC[TWYL_COMPLEX_PAIR_HAAR] THEN
  ABBREV_TAC
   `pm = \z:(A->complex)->complex.
            RESTRICTION (t:V->bool)
              (\v. (z((e1:V->A->complex) v),z((e2:V->A->complex) v)))` THEN
  ABBREV_TAC
   `pg = product_group (t:V->bool)
           (\v:V. prod_group (ring_additive_group complex_ring)
                             (ring_additive_group complex_ring))` THEN
  ABBREV_TAC
   `pt = product_topology (t:V->bool)
           (\v:V. prod_topology (euclidean:complex topology)
                                (euclidean:complex topology))` THEN
  ABBREV_TAC
   `mc = prod_measure
          (measure_scale (&2) (lebesgue_measure:complex measure_space))
          (measure_scale (&2) (lebesgue_measure:complex measure_space))` THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:(V->complex#complex)measure_space`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P"))) THEN
  STRIP_TAC THEN
  (* the image of mi is a Haar measure, hence a multiple *)
  MP_TAC(ISPECL
   [`ring_additive_group (infinite_adele_ring (m:A ring))`;
    `pg:(V->complex#complex)group`;
    `infinite_adele_topology (m:A ring)`;
    `pt:(V->complex#complex)topology`;
    `pm:((A->complex)->complex)->V->complex#complex`;
    `mi:((A->complex)->complex)measure_space`]
   HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `second_countable (pt:(V->complex#complex)topology)`
  ASSUME_TAC THENL
   [EXPAND_TAC "pt" THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; TWYL_COMPLEX_PAIR_HAAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`pg:(V->complex#complex)group`;
    `pt:(V->complex#complex)topology`;
    `pushforward_measure
       (pm:((A->complex)->complex)->V->complex#complex)
       (group_carrier (pg:(V->complex#complex)group))
       (mi:((A->complex)->complex)measure_space)`;
    `mm:(V->complex#complex)measure_space`]
   (INST_TYPE [`:2`,`:N`] TWYL_HAAR_INTEGRAL_MULTIPLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A"))) THEN
  EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:V->complex#complex->complex` THEN DISCH_TAC THEN
  (* the carrier of mi is mapped into the product *)
  SUBGOAL_THEN
   `!u. u IN measure_carrier (mi:((A->complex)->complex)measure_space)
        ==> (pm:((A->complex)->complex)->V->complex#complex) u IN
            group_carrier (pg:(V->complex#complex)group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ring_additive_group (infinite_adele_ring (m:A ring))`;
      `infinite_adele_topology (m:A ring)`;
      `mi:((A->complex)->complex)measure_space`]
     TWYL_HAAR_MEASURE_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `group_isomorphism
       (ring_additive_group (infinite_adele_ring (m:A ring)),
        pg:(V->complex#complex)group)
       (pm:((A->complex)->complex)->V->complex#complex)` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "P" (MP_TAC o SPEC `f:V->complex#complex->complex`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  REMOVE_THEN "A" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`pm:((A->complex)->complex)->V->complex#complex`;
    `group_carrier (pg:(V->complex#complex)group)`;
    `mi:((A->complex)->complex)measure_space`;
    `\x:V->complex#complex.
        cproduct (t:V->bool)
          (\i. (f:V->complex#complex->complex) i (x i))`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `(\x:V->complex#complex.
        cproduct (t:V->bool)
          (\i. (f:V->complex#complex->complex) i (x i))) o
    (pm:((A->complex)->complex)->V->complex#complex) =
    (\z. cproduct t
          (\v. (f:V->complex#complex->complex) v
                 (z((e1:V->A->complex) v),z((e2:V->A->complex) v))))`
  SUBST1_TAC THENL
   [EXPAND_TAC "pm" THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    X_GEN_TAC `z:(A->complex)->complex` THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SIMP_TAC[COMPLEX_CMUL]);;

(* k inside m (inclusion I), k without real embedding, hv v an               *)
(* embedding of k with absolute value v for every infinite place v of k,     *)
(* and {e1 v,e2 v} the extensions of hv v to m, e1 v <> e2 v: then e1,       *)
(* e2 on infinite_places k are families as above (an embedding of m          *)
(* restricts to hv v or to its conjugate for the place v of its              *)
(* restriction: COMPLEX_EMBEDDINGS_NORM_FUN_EQ; two extensions over          *)
(* different places differ; an extension is not the conjugate of an          *)
(* extension since hv v would be real).                                      *)

let TWYL_EMBEDDINGS_OVER_PLACES = prove
 (`!(k:A ring) (m:A ring) (hv:(A->real)->A->complex)
    (e1:(A->real)->A->complex) (e2:(A->real)->A->complex).
     ring_homomorphism (k,m) I /\ real_embeddings k = {} /\
     (!v. v IN infinite_places k
          ==> hv v IN complex_embeddings k /\
              (\x. norm(hv v x)) = v /\
              ~(e1 v = e2 v) /\
              ring_homomorphism_extensions (k,m,complex_ring) (I,hv v) =
              {e1 v,e2 v})
     ==> (!v. v IN infinite_places k
              ==> e1 v IN complex_embeddings m /\
                  e2 v IN complex_embeddings m) /\
         (!g. g IN complex_embeddings m
              ==> ?v. v IN infinite_places k /\
                      (g = e1 v \/ g = e2 v \/
                       g = RESTRICTION (ring_carrier m) (cnj o e1 v) \/
                       g = RESTRICTION (ring_carrier m) (cnj o e2 v))) /\
         (!v v'. v IN infinite_places k /\ v' IN infinite_places k
                 ==> (e1 v = e1 v' ==> v = v') /\
                     (e2 v = e2 v' ==> v = v') /\
                     ~(e1 v = e2 v') /\
                     ~(e1 v = RESTRICTION (ring_carrier m) (cnj o e1 v')) /\
                     ~(e1 v = RESTRICTION (ring_carrier m) (cnj o e2 v')) /\
                     ~(e2 v = RESTRICTION (ring_carrier m) (cnj o e1 v')) /\
                     ~(e2 v = RESTRICTION (ring_carrier m) (cnj o e2 v')))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H"))) THEN
  (* k inside m *)
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> x IN ring_carrier m`
  (LABEL_TAC "X") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; I_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* embeddings of k that agree on k are equal *)
  SUBGOAL_THEN
   `!g h:A->complex.
        g IN complex_embeddings k /\ h IN complex_embeddings k /\
        (!x. x IN ring_carrier k ==> g x = h x)
        ==> g = h`
  (LABEL_TAC "Q") THENL
   [REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the two extensions at a place *)
  SUBGOAL_THEN
   `!v e:A->complex.
        v IN infinite_places k /\ (e = e1 v \/ e = e2 v)
        ==> e IN complex_embeddings m /\
            (!x. x IN ring_carrier k
                 ==> e x = (hv:(A->real)->A->complex) v x)`
  (LABEL_TAC "A") THENL
   [MAP_EVERY X_GEN_TAC [`v:A->real`; `e:A->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    USE_THEN "H" (MP_TAC o C MATCH_MP
      (ASSUME `(v:A->real) IN infinite_places (k:A ring)`)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC `e:A->complex`) THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM; I_THM;
                complex_embeddings] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places k
        ==> (hv:(A->real)->A->complex) v IN complex_embeddings k /\
            (\x. norm(hv v x)) = v`
  (LABEL_TAC "N") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "H" (MP_TAC o C MATCH_MP
      (ASSUME `(v:A->real) IN infinite_places (k:A ring)`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* equal extensions lie over the same place *)
  SUBGOAL_THEN
   `!v v' (e:A->complex) e'.
        v IN infinite_places (k:A ring) /\ v' IN infinite_places k /\
        (e = e1 v \/ e = e2 v) /\ (e' = e1 v' \/ e' = e2 v') /\ e = e'
        ==> v = v'`
  (LABEL_TAC "K1") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `(hv:(A->real)->A->complex) v = hv (v':A->real)`
    ASSUME_TAC THENL
     [USE_THEN "Q" MATCH_MP_TAC THEN
      USE_THEN "N" (MP_TAC o C MATCH_MP
        (ASSUME `(v:A->real) IN infinite_places (k:A ring)`)) THEN
      USE_THEN "N" (MP_TAC o C MATCH_MP
        (ASSUME `(v':A->real) IN infinite_places (k:A ring)`)) THEN
      USE_THEN "A" (MP_TAC o C MATCH_MP
        (CONJ (ASSUME `(v:A->real) IN infinite_places (k:A ring)`)
              (ASSUME `(e:A->complex) =
                       (e1:(A->real)->A->complex) v \/ e = e2 v`)) o
        SPECL [`v:A->real`; `e:A->complex`]) THEN
      USE_THEN "A" (MP_TAC o C MATCH_MP
        (CONJ (ASSUME `(v':A->real) IN infinite_places (k:A ring)`)
              (ASSUME `(e':A->complex) =
                       (e1:(A->real)->A->complex) v' \/ e' = e2 v'`)) o
        SPECL [`v':A->real`; `e':A->complex`]) THEN
      UNDISCH_TAC `(e:A->complex) = e'` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "N" (MP_TAC o C MATCH_MP
      (ASSUME `(v:A->real) IN infinite_places (k:A ring)`)) THEN
    USE_THEN "N" (MP_TAC o C MATCH_MP
      (ASSUME `(v':A->real) IN infinite_places (k:A ring)`)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* an extension is not the conjugate of an extension *)
  SUBGOAL_THEN
   `!v v' (e:A->complex) e'.
        v IN infinite_places (k:A ring) /\ v' IN infinite_places k /\
        (e = e1 v \/ e = e2 v) /\ (e' = e1 v' \/ e' = e2 v')
        ==> ~(e = RESTRICTION (ring_carrier m) (cnj o e'))`
  (LABEL_TAC "K2") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    USE_THEN "A" (MP_TAC o SPECL [`v:A->real`; `e:A->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "A" (MP_TAC o SPECL [`v':A->real`; `e':A->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "N" (MP_TAC o C MATCH_MP
      (ASSUME `(v:A->real) IN infinite_places (k:A ring)`)) THEN
    STRIP_TAC THEN
    USE_THEN "N" (MP_TAC o C MATCH_MP
      (ASSUME `(v':A->real) IN infinite_places (k:A ring)`)) THEN
    STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier k
            ==> (hv:(A->real)->A->complex) v x = cnj(hv (v':A->real) x)`
    (LABEL_TAC "F") THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN ring_carrier m` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A` o check
       (fun th -> is_eq(concl th) && lhand(concl th) = `e:A->complex`)) THEN
      ASM_SIMP_TAC[RESTRICTION; o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x:A. norm((hv:(A->real)->A->complex) v x)) =
      (\x. norm(hv (v':A->real) x))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(hv:(A->real)->A->complex) v'`;
                     `(hv:(A->real)->A->complex) v`]
        COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
      MP_TAC(ISPECL [`k:A ring`; `(hv:(A->real)->A->complex) v'`;
                     `(hv:(A->real)->A->complex) v`]
        COMPLEX_EMBEDDINGS_NORM_EQ) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
      ASM_SIMP_TAC[COMPLEX_NORM_CNJ];
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC] THEN
    SUBGOAL_THEN
     `(hv:(A->real)->A->complex) v' IN real_embeddings k`
    MP_TAC THENL
     [REWRITE_TAC[real_embeddings; IN_ELIM_THM; REAL_CNJ] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "F" MP_TAC THEN MESON_TAC[];
      ASM_REWRITE_TAC[NOT_IN_EMPTY]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "A" (MP_TAC o SPECL
       [`v:A->real`; `(e1:(A->real)->A->complex) v`]);
      USE_THEN "A" (MP_TAC o SPECL
       [`v:A->real`; `(e2:(A->real)->A->complex) v`])] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ABBREV_TAC `g0 = RESTRICTION (ring_carrier k) ((g:A->complex) o I)` THEN
    SUBGOAL_THEN `(g0:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
     [EXPAND_TAC "g0" THEN MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN
      EXISTS_TAC `m:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier k ==> (g0:A->complex) x = g x`
    ASSUME_TAC THENL
     [EXPAND_TAC "g0" THEN SIMP_TAC[RESTRICTION; o_THM; I_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(\x:A. norm((g0:A->complex) x)) IN infinite_places k`
    ASSUME_TAC THENL
     [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
      EXISTS_TAC `g0:A->complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `v0 = \x:A. norm((g0:A->complex) x)` THEN
    EXISTS_TAC `v0:A->real` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "H" (MP_TAC o C MATCH_MP
      (ASSUME `(v0:A->real) IN infinite_places (k:A ring)`)) THEN
    ABBREV_TAC `h0 = (hv:(A->real)->A->complex) v0` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!f:A->complex.
          f IN complex_embeddings m /\
          (!x. x IN ring_carrier k ==> f x = (h0:A->complex) x)
          ==> f = e1 (v0:A->real) \/ f = e2 v0`
    (LABEL_TAC "M") THENL
     [X_GEN_TAC `f:A->complex` THEN STRIP_TAC THEN
      UNDISCH_TAC
       `ring_homomorphism_extensions (k:A ring,m:A ring,complex_ring)
          (I,(h0:A->complex)) =
        {(e1:(A->real)->A->complex) v0,e2 v0}` THEN
      REWRITE_TAC[EXTENSION; IN_INSERT; NOT_IN_EMPTY] THEN
      DISCH_THEN(MP_TAC o SPEC `f:A->complex`) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM; I_THM] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(f:A->complex) IN complex_embeddings m` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h0:A->complex) = g0 \/
      h0 = RESTRICTION (ring_carrier k) (cnj o g0)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`; `h0:A->complex`]
        COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
      (ANTS_TAC THENL
        [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [USE_THEN "M" (MP_TAC o SPEC `g:A->complex`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; MESON_TAC[]];
      USE_THEN "M" (MP_TAC o SPEC
       `RESTRICTION (ring_carrier m) (cnj o (g:A->complex))`) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ; RESTRICTION; o_THM];
        MP_TAC(ISPECL [`m:A ring`; `g:A->complex`]
          COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "H" (MP_TAC o C MATCH_MP
      (ASSUME `(v:A->real) IN infinite_places (k:A ring)`)) THEN
    STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN USE_THEN "K1" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`(e1:(A->real)->A->complex) v`; `(e1:(A->real)->A->complex) v'`] THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN USE_THEN "K1" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`(e2:(A->real)->A->complex) v`; `(e2:(A->real)->A->complex) v'`] THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `v:A->real = v'` SUBST_ALL_TAC THENL
       [USE_THEN "K1" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`(e1:(A->real)->A->complex) v`;
          `(e2:(A->real)->A->complex) v'`] THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `~((e1:(A->real)->A->complex) v' = e2 v')` THEN
        ASM_REWRITE_TAC[]];
      USE_THEN "K2" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`v:A->real`; `v':A->real`] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "K2" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`v:A->real`; `v':A->real`] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "K2" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`v:A->real`; `v':A->real`] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "K2" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`v:A->real`; `v':A->real`] THEN
      ASM_REWRITE_TAC[]]]);;

(* The standard character of a pair (a,b) is the product of its values       *)
(* at (a,0) and (0,b), for ALL a and b (no carrier condition: the adelic     *)
(* trace and the rational character are componentwise by definition,         *)
(* and the character is 1 at 0); the same for the polar form of the          *)
(* idelic norm, whose infinite part depends on the infinite parts and        *)
(* whose finite part on the finite parts only.                               *)

let TWYL_STANDARD_CHARACTER_SPLIT = prove
 (`!(k:A ring) a b.
     number_field k
     ==> standard_adelic_character k (a,b) =
         standard_adelic_character k
           (a,ring_0(finite_adele_ring(ring_of_integers k))) *
         standard_adelic_character k (ring_0(infinite_adele_ring k),b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[adelic_additive_character] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT1) THEN
  REWRITE_TAC[adele_ring; PROD_RING; standard_adelic_character;
              adelic_trace; rational_adelic_character] THEN
  CONV_TAC COMPLEX_RING);;

let TWYL_POLAR_SPLIT = prove
 (`!(k:A ring) (m:A ring) x1 x2 y1 y2.
     number_field k
     ==> standard_adelic_character k
           (ring_sub (adele_ring k)
              (ring_sub (adele_ring k)
                 (idelic_norm (k,m) I (ring_add (adele_ring m) (x1,x2)
                   (y1,y2)))
                 (idelic_norm (k,m) I (x1,x2)))
              (idelic_norm (k,m) I (y1,y2))) =
         standard_adelic_character k
           (FST(ring_sub (adele_ring k)
              (ring_sub (adele_ring k)
                 (idelic_norm (k,m) I
                    (ring_add (adele_ring m)
                       (x1,ring_0(finite_adele_ring(ring_of_integers m)))
                       (y1,ring_0(finite_adele_ring(ring_of_integers m)))))
                 (idelic_norm (k,m) I
                    (x1,ring_0(finite_adele_ring(ring_of_integers m)))))
              (idelic_norm (k,m) I
                 (y1,ring_0(finite_adele_ring(ring_of_integers m))))),
            ring_0(finite_adele_ring(ring_of_integers k))) *
         standard_adelic_character k
           (ring_0(infinite_adele_ring k),
            SND(ring_sub (adele_ring k)
              (ring_sub (adele_ring k)
                 (idelic_norm (k,m) I
                    (ring_add (adele_ring m) (x1,x2)
                       (ring_0(infinite_adele_ring m),y2)))
                 (idelic_norm (k,m) I (x1,x2)))
              (idelic_norm (k,m) I (ring_0(infinite_adele_ring m),y2))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[adele_ring; ring_sub; PROD_RING; idelic_norm] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[FST; SND; idelic_norm] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[FST; SND] THEN
  MATCH_MP_TAC TWYL_STANDARD_CHARACTER_SPLIT THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tensor step: from the transforms on the infinite and the finite       *)
(* adeles (as hypotheses) to the transform on the adeles.                    *)
(* ------------------------------------------------------------------------- *)

(* If the Weyl element acts on the parameters as c1 times the transform      *)
(* for a Haar measure mi of the infinite adeles of m and on the families     *)
(* as c2 times the transform for a Haar measure nu of the finite adeles      *)
(* (the two hypotheses have the form of THETA_WEIL_PAR_WEYL_TRANSFORM and    *)
(* of THETA_WEIL_FAM_WEYL_TRANSFORM), then for every Haar measure mu of      *)
(* the adeles it acts on the vectors as a constant, not 0, times the         *)
(* transform: the integrand is a pure tensor for ALL adeles (TWYL_POLAR_     *)
(* SPLIT; theta_weil_fam_ev depends on the finite part only), prod_          *)
(* measure mi nu is a Haar measure of the adeles and mu a multiple of        *)
(* it. Here k and m are any two number fields.                               *)

let TWYL_WEYL_TENSOR = prove
 (`!(k:A ring) (m:A ring) mi nu mu c1 c2.
   number_field k /\ number_field m /\
   haar_measure (ring_additive_group (infinite_adele_ring m))
                (infinite_adele_topology m) mi /\
   haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers m)))
                (finite_adele_topology (ring_of_integers m)) nu /\
   haar_measure (ring_additive_group (adele_ring m)) (adele_topology m) mu /\
   ~(c1 = Cx(&0)) /\ ~(c2 = Cx(&0)) /\
   (!par z.
       (!v. v IN infinite_places k
            ==> &0 < FST(SND(par v)) /\ &0 < SND(SND(par v))) /\
       z IN ring_carrier (infinite_adele_ring m)
       ==> measure_integrable mi
             (\u. theta_weil_par_ev (k,m) par u * standard_adelic_character k
               (FST(ring_sub (adele_ring k) (ring_sub (adele_ring k)
               (idelic_norm (k,m) I (ring_add (adele_ring m) (z,ring_0
               (finite_adele_ring (ring_of_integers m))) (u,ring_0
               (finite_adele_ring (ring_of_integers m))))) (idelic_norm (k,m) I
               (z,ring_0 (finite_adele_ring (ring_of_integers m)))))
               (idelic_norm (k,m) I (u,ring_0 (finite_adele_ring
               (ring_of_integers m))))),ring_0 (finite_adele_ring
               (ring_of_integers k)))) /\
           theta_weil_par_ev (k,m)
             (theta_weil_par_act (k,m) (ring_mat2 (ring_0 (adele_ring k))
               (ring_1 (adele_ring k)) (ring_neg (adele_ring k) (ring_1
               (adele_ring k))) (ring_0 (adele_ring k)),ring_1 (adele_ring m))
               par) z =
           c1 * measure_integral mi
             (\u. theta_weil_par_ev (k,m) par u * standard_adelic_character k
               (FST(ring_sub (adele_ring k) (ring_sub (adele_ring k)
               (idelic_norm (k,m) I (ring_add (adele_ring m) (z,ring_0
               (finite_adele_ring (ring_of_integers m))) (u,ring_0
               (finite_adele_ring (ring_of_integers m))))) (idelic_norm (k,m) I
               (z,ring_0 (finite_adele_ring (ring_of_integers m)))))
               (idelic_norm (k,m) I (u,ring_0 (finite_adele_ring
               (ring_of_integers m))))),ring_0 (finite_adele_ring
               (ring_of_integers k))))) /\
   (!par fam x.
       (par,fam) IN theta_weil_space (k,m) /\
       x IN ring_carrier (adele_ring m)
       ==> measure_integrable nu
             (\y. theta_weil_fam_ev (k,m) fam (ring_0 (infinite_adele_ring
               m),y) * standard_adelic_character k (ring_0 (infinite_adele_ring
               k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
               (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
               (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
               (idelic_norm (k,m) I (ring_0 (infinite_adele_ring m),y))))) /\
           theta_weil_fam_ev (k,m)
             (theta_weil_fam_act (k,m) (ring_mat2 (ring_0 (adele_ring k))
               (ring_1 (adele_ring k)) (ring_neg (adele_ring k) (ring_1
               (adele_ring k))) (ring_0 (adele_ring k)),ring_1 (adele_ring m))
               fam) x =
           c2 * measure_integral nu
             (\y. theta_weil_fam_ev (k,m) fam (ring_0 (infinite_adele_ring
               m),y) * standard_adelic_character k (ring_0 (infinite_adele_ring
               k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
               (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
               (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
               (idelic_norm (k,m) I (ring_0 (infinite_adele_ring m),y))))))
   ==> ?c. ~(c = Cx(&0)) /\
           !v x. v IN theta_weil_space (k,m) /\
                 x IN ring_carrier (adele_ring m)
                 ==> measure_integrable mu
                       (\y. theta_weil_ev (k,m) v y * standard_adelic_character
                         k (ring_sub (adele_ring k) (ring_sub (adele_ring k)
                         (idelic_norm (k,m) I (ring_add (adele_ring m) x y))
                         (idelic_norm (k,m) I x)) (idelic_norm (k,m) I y))) /\
                     theta_weil_ev (k,m) (theta_weil_act (k,m) (ring_mat2
                       (ring_0 (adele_ring k)) (ring_1 (adele_ring k))
                       (ring_neg (adele_ring k) (ring_1 (adele_ring k)))
                       (ring_0 (adele_ring k)),ring_1 (adele_ring m)) v) x =
                     c * measure_integral mu
                           (\y. theta_weil_ev (k,m) v y *
                             standard_adelic_character k (ring_sub (adele_ring
                             k) (ring_sub (adele_ring k) (idelic_norm (k,m) I
                             (ring_add (adele_ring m) x y)) (idelic_norm (k,m)
                             I x)) (idelic_norm (k,m) I y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "F" o check
   (fun th -> can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "theta_weil_fam_act")) (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "I" o check
   (fun th -> can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "theta_weil_par_act")) (concl th))) THEN
  (* second countability, sigma-finiteness *)
  SUBGOAL_THEN
   `second_countable (infinite_adele_topology (m:A ring)) /\
    second_countable (finite_adele_topology (ring_of_integers m))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY] THEN
    MATCH_MP_TAC SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_finite_measure (mi:((A->complex)->complex)measure_space) /\
    sigma_finite_measure
     (nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_additive_group (infinite_adele_ring (m:A ring))`;
        `infinite_adele_topology (m:A ring)`];
      MAP_EVERY EXISTS_TAC
       [`ring_additive_group
          (finite_adele_ring (ring_of_integers (m:A ring)))`;
        `finite_adele_topology (ring_of_integers (m:A ring))`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the product of the two is a Haar measure of the adeles *)
  SUBGOAL_THEN
   `haar_measure (ring_additive_group (adele_ring (m:A ring)))
                 (adele_topology m)
                 (prod_measure
                   (mi:((A->complex)->complex)measure_space)
                   (nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                       measure_space))`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; adele_topology;
                RING_ADDITIVE_GROUP_PROD_RING] THEN
    MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_additive_group (adele_ring (m:A ring))`;
    `adele_topology (m:A ring)`;
    `prod_measure
       (mi:((A->complex)->complex)measure_space)
       (nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
           measure_space)`;
    `mu:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`]
   (INST_TYPE [`:2`,`:N`] TWYL_HAAR_INTEGRAL_MULTIPLE)) THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A"))) THEN
  EXISTS_TAC `c1 * c2 * Cx(inv a)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_INV_EQ_0] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`par:(A->real)->complex#real#real`;
    `fam:(A->bool)->
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `x1:(A->complex)->complex`;
    `x2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!v. v IN infinite_places (k:A ring)
         ==> &0 < FST(SND((par:(A->real)->complex#real#real) v)) /\
             &0 < SND(SND(par v))) /\
    (x1:(A->complex)->complex) IN
    ring_carrier(infinite_adele_ring (m:A ring))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(par:(A->real)->complex#real#real,
       fam:(A->bool)->
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) IN
      theta_weil_space (k:A ring,m:A ring)` THEN
    UNDISCH_TAC
     `(x1:(A->complex)->complex,
       x2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier(adele_ring (m:A ring))` THEN
    REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM; adele_ring; PROD_RING;
                IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* the two halves at this vector and this adele *)
  REMOVE_THEN "I" (MP_TAC o SPECL
   [`par:(A->real)->complex#real#real`; `x1:(A->complex)->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "F" (MP_TAC o SPECL
   [`par:(A->real)->complex#real#real`;
    `fam:(A->bool)->
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `(x1:(A->complex)->complex,
      x2:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `g1 = \u. theta_weil_par_ev (k:A ring,m:A ring) par u *
     standard_adelic_character k (FST(ring_sub (adele_ring k) (ring_sub
     (adele_ring k) (idelic_norm (k,m) I (ring_add (adele_ring m) (x1,ring_0
     (finite_adele_ring (ring_of_integers m))) (u,ring_0 (finite_adele_ring
     (ring_of_integers m))))) (idelic_norm (k,m) I (x1,ring_0
     (finite_adele_ring (ring_of_integers m))))) (idelic_norm (k,m) I (u,ring_0
     (finite_adele_ring (ring_of_integers m))))),ring_0 (finite_adele_ring
     (ring_of_integers k)))` THEN
  ABBREV_TAC
   `h1 = \y. theta_weil_fam_ev (k:A ring,m:A ring) fam (ring_0
     (infinite_adele_ring m),y) * standard_adelic_character k (ring_0
     (infinite_adele_ring k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring
     k) (idelic_norm (k,m) I (ring_add (adele_ring m) (x1,x2) (ring_0
     (infinite_adele_ring m),y))) (idelic_norm (k,m) I (x1,x2))) (idelic_norm
     (k,m) I (ring_0 (infinite_adele_ring m),y))))` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  (* the integrand is a pure tensor *)
  SUBGOAL_THEN
   `(\y. theta_weil_ev (k:A ring,m:A ring) (par,fam) y *
     standard_adelic_character k (ring_sub (adele_ring k) (ring_sub (adele_ring
     k) (idelic_norm (k,m) I (ring_add (adele_ring m) (x1,x2) y)) (idelic_norm
     (k,m) I (x1,x2))) (idelic_norm (k,m) I y))) =
    (\y. (g1:((A->complex)->complex)->complex) (FST y) *
         (h1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
           (SND y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`y1:(A->complex)->complex`;
      `y2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    MAP_EVERY EXPAND_TAC ["g1"; "h1"] THEN REWRITE_TAC[FST; SND] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `x1:(A->complex)->complex`;
      `x2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `y1:(A->complex)->complex`;
      `y2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
     TWYL_POLAR_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[theta_weil_ev; theta_weil_fam_ev; semilocal_idele; FST;
                SND] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mi:((A->complex)->complex)measure_space`;
    `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `g1:((A->complex)->complex)->complex`;
    `h1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
   TWYL_PROD_INTEGRAL_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "A" (MP_TAC o SPEC
   `\y. (g1:((A->complex)->complex)->complex) (FST y) *
        (h1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
          (SND y)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[theta_weil_ev; theta_weil_act; FST; COMPLEX_CMUL] THEN
  SUBGOAL_THEN `Cx(inv a) * Cx a = Cx(&1)` MP_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN MATCH_MP_TAC REAL_MUL_LINV THEN
    ASM_REAL_ARITH_TAC;
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The complex place: the kernel of weil_arch_w on the Gaussian family.      *)
(* ------------------------------------------------------------------------- *)

(* The kernel of weil_arch_w (&1) on the Gaussian family is integrable       *)
(* (continuous, of absolute value a product of two Gaussians: WEIL_ARCH_     *)
(* BOUND), and its integral is the Gaussian of the parameter moved by        *)
(* the Weyl element (the third part of WEIL_ARCH_FAMILY).                    *)

let TWYL_ARCH_KERNEL = prove
 (`!b al be x1 x2.
     &0 < al /\ &0 < be
     ==> measure_integrable
           (prod_measure
              (measure_scale (&2) (lebesgue_measure:complex measure_space))
              (measure_scale (&2) (lebesgue_measure:complex measure_space)))
           (\y. weil_arch_gauss (&1) (b,al,be) y *
                weil_arch_psi (&1) (x1 * SND y + x2 * FST y)) /\
         measure_integral
           (prod_measure
              (measure_scale (&2) (lebesgue_measure:complex measure_space))
              (measure_scale (&2) (lebesgue_measure:complex measure_space)))
           (\y. weil_arch_gauss (&1) (b,al,be) y *
                weil_arch_psi (&1) (x1 * SND y + x2 * FST y)) =
         weil_arch_gauss (&1)
           (weil_arch_act
              (ring_mat2 (Cx(&0)) (Cx(&1)) (--Cx(&1)) (Cx(&0)),
               (Cx(&1),Cx(&1))) (b,al,be))
           (x1,x2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\y:complex#complex.
         weil_arch_gauss (&1) (b,al,be) y *
         weil_arch_psi (&1) (x1 * SND y + x2 * FST y)`;
      `\y1:complex. sqrt(al * be) * exp(--((&2 * pi * al) * norm y1 pow 2))`;
      `\y2:complex. exp(--((&2 * pi * be) * norm y2 pow 2))`]
     WARC_FUBINI_SCALED_LEBESGUE) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    SUBGOAL_THEN `&0 < &2 * pi * al /\ &0 < &2 * pi * be` STRIP_ASSUME_TAC
    THENL
     [ASM_SIMP_TAC[REAL_LT_MUL; PI_POS; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `continuous_map (prod_topology euclidean euclidean,euclidean)
          (FST:complex#complex->complex) /\
        continuous_map (prod_topology euclidean euclidean,euclidean)
          (SND:complex#complex->complex)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND]; ALL_TAC] THEN
      REWRITE_TAC[weil_arch_gauss; weil_arch_psi] THEN WARC_CONT_TAC;
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; WARC_GAUSS_REAL_INTEGRABLE];
      ASM_SIMP_TAC[WARC_GAUSS_REAL_INTEGRABLE];
      REPEAT GEN_TAC THEN
      ASM_SIMP_TAC[COMPLEX_NORM_MUL; WARC_PSI_NORM; WEIL_ARCH_BOUND;
                   FST; SND; REAL_MUL_RID] THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
    MP_TAC(SPECL [`&1`; `b:complex`; `al:real`; `be:real`; `Cx(&0)`;
                  `(Cx(&1),Cx(&1))`] WEIL_ARCH_FAMILY) THEN
    ASM_REWRITE_TAC[FST; SND; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o C AP_THM `(x1:complex,x2:complex)`) THEN
    REWRITE_TAC[weil_arch_w; FST; SND]]);;

(* ------------------------------------------------------------------------- *)
(* The infinite places of k and the embeddings of m (statements of           *)
(* thetainfinite.ml).                                                        *)
(* ------------------------------------------------------------------------- *)

(* The clauses of THETA_WEIL_COMPONENTS_INFINITE that are used;              *)
(* theta_weil_emb1 (k,m), theta_weil_emb2 (k,m) on infinite_places k are     *)
(* families as in TWYL_INFINITE_ADELE_PAIRS.                                 *)

let TWYL_COMPONENTS = prove
 (`!(k:A ring) (m:A ring) v.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     v IN infinite_places k
     ==> infinite_place_embedding k v IN complex_embeddings k /\
         (\x. norm(infinite_place_embedding k v x)) = v /\
         theta_weil_emb1 (k,m) v IN complex_embeddings m /\
         theta_weil_emb2 (k,m) v IN complex_embeddings m /\
         ~(theta_weil_emb1 (k,m) v = theta_weil_emb2 (k,m) v) /\
         ring_homomorphism_extensions (k,m,complex_ring)
           (I,infinite_place_embedding k v) =
         {theta_weil_emb1 (k,m) v,theta_weil_emb2 (k,m) v} /\
         (!x. x IN ring_carrier (adele_ring m)
              ==> FST(idelic_norm (k,m) I x) (infinite_place_embedding k v) =
                  FST x (theta_weil_emb1 (k,m) v) *
                  FST x (theta_weil_emb2 (k,m) v))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP THETA_WEIL_COMPONENTS_INFINITE) THEN
  SIMP_TAC[]);;

let TWYL_EMBEDDING_PAIRS = prove
 (`!(k:A ring) (m:A ring).
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ real_embeddings k = {}
     ==> (!v. v IN infinite_places k
              ==> theta_weil_emb1 (k,m) v IN complex_embeddings m /\
                  theta_weil_emb2 (k,m) v IN complex_embeddings m) /\
         (!g. g IN complex_embeddings m
              ==> ?v. v IN infinite_places k /\
                      (g = theta_weil_emb1 (k,m) v \/
                       g = theta_weil_emb2 (k,m) v \/
                       g = RESTRICTION (ring_carrier m)
                             (cnj o theta_weil_emb1 (k,m) v) \/
                       g = RESTRICTION (ring_carrier m)
                             (cnj o theta_weil_emb2 (k,m) v))) /\
         (!v v'. v IN infinite_places k /\ v' IN infinite_places k
                 ==> (theta_weil_emb1 (k,m) v = theta_weil_emb1 (k,m) v'
                      ==> v = v') /\
                     (theta_weil_emb2 (k,m) v = theta_weil_emb2 (k,m) v'
                      ==> v = v') /\
                     ~(theta_weil_emb1 (k,m) v = theta_weil_emb2 (k,m) v') /\
                     ~(theta_weil_emb1 (k,m) v =
                       RESTRICTION (ring_carrier m)
                         (cnj o theta_weil_emb1 (k,m) v')) /\
                     ~(theta_weil_emb1 (k,m) v =
                       RESTRICTION (ring_carrier m)
                         (cnj o theta_weil_emb2 (k,m) v')) /\
                     ~(theta_weil_emb2 (k,m) v =
                       RESTRICTION (ring_carrier m)
                         (cnj o theta_weil_emb1 (k,m) v')) /\
                     ~(theta_weil_emb2 (k,m) v =
                       RESTRICTION (ring_carrier m)
                         (cnj o theta_weil_emb2 (k,m) v')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `infinite_place_embedding (k:A ring)`;
    `theta_weil_emb1 (k:A ring,m:A ring)`;
    `theta_weil_emb2 (k:A ring,m:A ring)`]
   TWYL_EMBEDDINGS_OVER_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`] TWYL_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The infinite part of the polar form of the idelic norm is an infinite     *)
(* adele of k, with the value z1 u2 + z2 u1 at the embedding of a place      *)
(* (z1 = z(e1 v), ...): the norm at that embedding is the product of the     *)
(* values at the two embeddings above it.                                    *)

let TWYL_POLAR_INFINITE = prove
 (`!(k:A ring) (m:A ring) z u.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     z IN ring_carrier(infinite_adele_ring m) /\
     u IN ring_carrier(infinite_adele_ring m)
     ==> FST(ring_sub (adele_ring k)
              (ring_sub (adele_ring k)
                 (idelic_norm (k,m) I
                    (ring_add (adele_ring m)
                       (z,ring_0(finite_adele_ring(ring_of_integers m)))
                       (u,ring_0(finite_adele_ring(ring_of_integers m)))))
                 (idelic_norm (k,m) I
                    (z,ring_0(finite_adele_ring(ring_of_integers m)))))
              (idelic_norm (k,m) I
                 (u,ring_0(finite_adele_ring(ring_of_integers m))))) IN
         ring_carrier(infinite_adele_ring k) /\
         !v. v IN infinite_places k
             ==> FST(ring_sub (adele_ring k)
                  (ring_sub (adele_ring k)
                     (idelic_norm (k,m) I
                        (ring_add (adele_ring m)
                           (z,ring_0(finite_adele_ring(ring_of_integers m)))
                           (u,ring_0(finite_adele_ring(ring_of_integers m)))))
                     (idelic_norm (k,m) I
                        (z,ring_0(finite_adele_ring(ring_of_integers m)))))
                  (idelic_norm (k,m) I
                     (u,ring_0(finite_adele_ring(ring_of_integers m)))))
                 (infinite_place_embedding k v) =
                 z(theta_weil_emb1 (k,m) v) * u(theta_weil_emb2 (k,m) v) +
                 z(theta_weil_emb2 (k,m) v) * u(theta_weil_emb1 (k,m) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[adele_ring; ring_sub; PROD_RING; idelic_norm] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[FST; SND; idelic_norm] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[FST; SND] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] INFINITE_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_add (infinite_adele_ring m) z u IN
    ring_carrier(infinite_adele_ring (m:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `infinite_idelic_norm (k:A ring,m:A ring) I
      (ring_add (infinite_adele_ring m) z u) IN
    ring_carrier(infinite_adele_ring k) /\
    infinite_idelic_norm (k,m) I z IN ring_carrier(infinite_adele_ring k) /\
    infinite_idelic_norm (k,m) I u IN ring_carrier(infinite_adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_NEG]; ALL_TAC] THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`] TWYL_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(infinite_adele_ring m)
        ==> infinite_idelic_norm (k:A ring,m:A ring) I x
              (infinite_place_embedding k v) =
            x(theta_weil_emb1 (k,m) v) * x(theta_weil_emb2 (k,m) v)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:(A->complex)->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(x:(A->complex)->complex,
       ring_0(finite_adele_ring(ring_of_integers (m:A ring))))`) THEN
    ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; idelic_norm; FST;
                 SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (infinite_adele_ring m) z u (theta_weil_emb1 (k:A ring,m) v) =
    z (theta_weil_emb1 (k,m) v) + u (theta_weil_emb1 (k,m) v) /\
    ring_add (infinite_adele_ring m) z u (theta_weil_emb2 (k,m) v) =
    z (theta_weil_emb2 (k,m) v) + u (theta_weil_emb2 (k,m) v)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING] THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  ABBREV_TAC `w = ring_add (infinite_adele_ring (m:A ring)) z u` THEN
  REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  CONV_TAC COMPLEX_RING);;

(* At a place the Weyl element acts on the parameter through the complex     *)
(* matrix [0 1; -1 0] and the pair (1,1).                                    *)

let TWYL_PAR_ACT_WEYL = prove
 (`!(k:A ring) (m:A ring) par v.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     v IN infinite_places k
     ==> theta_weil_par_act (k,m)
           (ring_mat2 (ring_0 (adele_ring k)) (ring_1 (adele_ring k))
                      (ring_neg (adele_ring k) (ring_1 (adele_ring k)))
                      (ring_0 (adele_ring k)),
            ring_1 (adele_ring m)) par v =
         weil_arch_act
           (ring_mat2 (Cx(&0)) (Cx(&1)) (--Cx(&1)) (Cx(&0)),
            (Cx(&1),Cx(&1))) (par v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`] TWYL_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[theta_weil_par_act; RING_MATRIX_MAP_MAT2] THEN
  REWRITE_TAC[adele_ring; PROD_RING] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[FST; SND; CONJUNCT2 INFINITE_ADELE_RING] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The Weyl element on the parameters: a Fourier transform on the            *)
(* infinite adeles of m.                                                     *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_PAR_WEYL_TRANSFORM = prove
 (`!(k:A ring) (m:A ring) mi.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
   haar_measure (ring_additive_group (infinite_adele_ring m))
                (infinite_adele_topology m) mi
   ==> ?c. &0 < c /\
           !par z.
              (!v. v IN infinite_places k
                   ==> &0 < FST(SND(par v)) /\ &0 < SND(SND(par v))) /\
              z IN ring_carrier (infinite_adele_ring m)
              ==> measure_integrable mi
                    (\u. theta_weil_par_ev (k,m) par u *
                         standard_adelic_character k
                           (FST(ring_sub (adele_ring k) (ring_sub (adele_ring
                             k) (idelic_norm (k,m) I (ring_add (adele_ring m)
                             (z,ring_0 (finite_adele_ring (ring_of_integers
                             m))) (u,ring_0 (finite_adele_ring
                             (ring_of_integers m))))) (idelic_norm (k,m) I
                             (z,ring_0 (finite_adele_ring (ring_of_integers
                             m))))) (idelic_norm (k,m) I (u,ring_0
                             (finite_adele_ring (ring_of_integers m))))),ring_0
                             (finite_adele_ring (ring_of_integers k)))) /\
                  theta_weil_par_ev (k,m)
                    (theta_weil_par_act (k,m) (ring_mat2 (ring_0 (adele_ring
                      k)) (ring_1 (adele_ring k)) (ring_neg (adele_ring k)
                      (ring_1 (adele_ring k))) (ring_0 (adele_ring k)),ring_1
                      (adele_ring m)) par) z =
                  Cx c * measure_integral mi
                           (\u. theta_weil_par_ev (k,m) par u *
                                standard_adelic_character k
                                  (FST(ring_sub (adele_ring k) (ring_sub
                                    (adele_ring k) (idelic_norm (k,m) I
                                    (ring_add (adele_ring m) (z,ring_0
                                    (finite_adele_ring (ring_of_integers m)))
                                    (u,ring_0 (finite_adele_ring
                                    (ring_of_integers m))))) (idelic_norm (k,m)
                                    I (z,ring_0 (finite_adele_ring
                                    (ring_of_integers m))))) (idelic_norm (k,m)
                                    I (u,ring_0 (finite_adele_ring
                                    (ring_of_integers m))))),ring_0
                                    (finite_adele_ring (ring_of_integers
                                    k))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(infinite_places (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A ring`; `infinite_places (k:A ring)`;
    `theta_weil_emb1 (k:A ring,m:A ring)`;
    `theta_weil_emb2 (k:A ring,m:A ring)`;
    `mi:((A->complex)->complex)measure_space`]
   TWYL_INFINITE_ADELE_PRODUCT_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TWYL_EMBEDDING_PAIRS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P"))) THEN
  EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`par:(A->real)->complex#real#real`; `z:(A->complex)->complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier (mi:((A->complex)->complex)measure_space) =
    ring_carrier(infinite_adele_ring (m:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ring_additive_group (infinite_adele_ring (m:A ring))`;
      `infinite_adele_topology (m:A ring)`;
      `mi:((A->complex)->complex)measure_space`]
     TWYL_HAAR_MEASURE_CARRIER) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  (* the integrals at the places *)
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> measure_integrable
              (prod_measure
                (measure_scale (&2) (lebesgue_measure:complex measure_space))
                (measure_scale (&2)
                   (lebesgue_measure:complex measure_space)))
              (\y. weil_arch_gauss (&1)
                     ((par:(A->real)->complex#real#real) v) y *
                   weil_arch_psi (&1)
                    ((z:(A->complex)->complex)
                       (theta_weil_emb1 (k,m:A ring) v) * SND y +
                     z (theta_weil_emb2 (k,m) v) * FST y)) /\
            measure_integral
              (prod_measure
                (measure_scale (&2) (lebesgue_measure:complex measure_space))
                (measure_scale (&2)
                   (lebesgue_measure:complex measure_space)))
              (\y. weil_arch_gauss (&1) (par v) y *
                   weil_arch_psi (&1)
                    (z (theta_weil_emb1 (k,m) v) * SND y +
                     z (theta_weil_emb2 (k,m) v) * FST y)) =
            weil_arch_gauss (&1)
              (theta_weil_par_act (k,m)
                 (ring_mat2 (ring_0 (adele_ring k)) (ring_1 (adele_ring k))
                    (ring_neg (adele_ring k) (ring_1 (adele_ring k)))
                    (ring_0 (adele_ring k)),ring_1 (adele_ring m)) par v)
              (z (theta_weil_emb1 (k,m) v),z (theta_weil_emb2 (k,m) v))`
  (LABEL_TAC "L") THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`;
                  `par:(A->real)->complex#real#real`; `v:A->real`]
      TWYL_PAR_ACT_WEYL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`FST((par:(A->real)->complex#real#real) v)`;
      `FST(SND((par:(A->real)->complex#real#real) v))`;
      `SND(SND((par:(A->real)->complex#real#real) v))`;
      `(z:(A->complex)->complex) (theta_weil_emb1 (k:A ring,m:A ring) v)`;
      `(z:(A->complex)->complex) (theta_weil_emb2 (k:A ring,m:A ring) v)`]
     TWYL_ARCH_KERNEL) THEN
    ASM_SIMP_TAC[PAIR];
    ALL_TAC] THEN
  (* the product over the places *)
  REMOVE_THEN "P" (MP_TAC o SPEC
   `\(v:A->real) (y:complex#complex).
       weil_arch_gauss (&1) ((par:(A->real)->complex#real#real) v) y *
       weil_arch_psi (&1)
        ((z:(A->complex)->complex) (theta_weil_emb1 (k:A ring,m:A ring) v) *
         SND y +
         z (theta_weil_emb2 (k,m) v) * FST y)`) THEN
  REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct (infinite_places (k:A ring))
      (\v. measure_integral
            (prod_measure
                (measure_scale (&2) (lebesgue_measure:complex measure_space))
                (measure_scale (&2)
                   (lebesgue_measure:complex measure_space)))
            (\y. weil_arch_gauss (&1)
                   ((par:(A->real)->complex#real#real) v) y *
                 weil_arch_psi (&1)
                  ((z:(A->complex)->complex)
                     (theta_weil_emb1 (k,m:A ring) v) * SND y +
                   z (theta_weil_emb2 (k,m) v) * FST y))) =
    theta_weil_par_ev (k,m)
      (theta_weil_par_act (k,m)
         (ring_mat2 (ring_0 (adele_ring k)) (ring_1 (adele_ring k))
            (ring_neg (adele_ring k) (ring_1 (adele_ring k)))
            (ring_0 (adele_ring k)),ring_1 (adele_ring m)) par) z`
  SUBST1_TAC THENL
   [REWRITE_TAC[theta_weil_par_ev] THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the integrand *)
  MP_TAC(ISPECL
   [`mi:((A->complex)->complex)measure_space`;
    `\u. theta_weil_par_ev (k:A ring,m:A ring) par u *
         standard_adelic_character k
           (FST(ring_sub (adele_ring k) (ring_sub (adele_ring k) (idelic_norm
             (k,m) I (ring_add (adele_ring m) (z,ring_0 (finite_adele_ring
             (ring_of_integers m))) (u,ring_0 (finite_adele_ring
             (ring_of_integers m))))) (idelic_norm (k,m) I (z,ring_0
             (finite_adele_ring (ring_of_integers m))))) (idelic_norm (k,m) I
             (u,ring_0 (finite_adele_ring (ring_of_integers m))))),ring_0
             (finite_adele_ring (ring_of_integers k)))`;
    `\u:(A->complex)->complex.
        cproduct (infinite_places (k:A ring))
         (\v. weil_arch_gauss (&1)
                ((par:(A->real)->complex#real#real) v)
                (u (theta_weil_emb1 (k,m:A ring) v),
                 u (theta_weil_emb2 (k,m) v)) *
              weil_arch_psi (&1)
               ((z:(A->complex)->complex) (theta_weil_emb1 (k,m) v) *
                u (theta_weil_emb2 (k,m) v) +
                z (theta_weil_emb2 (k,m) v) *
                u (theta_weil_emb1 (k,m) v)))`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:(A->complex)->complex` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REWRITE_TAC[theta_weil_par_ev] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `z:(A->complex)->complex`;
                  `u:(A->complex)->complex`] TWYL_POLAR_INFINITE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_EMBEDDINGS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    ASM_SIMP_TAC[GSYM CPRODUCT_MUL] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Weyl element on the vectors: a Fourier transform on the adeles of     *)
(* m.                                                                        *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_WEYL_TRANSFORM = prove
 (`!(k:A ring) (m:A ring) mu.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
   haar_measure (ring_additive_group (adele_ring m)) (adele_topology m) mu
   ==> ?c. ~(c = Cx(&0)) /\
           !v x. v IN theta_weil_space (k,m) /\ x IN ring_carrier (adele_ring
             m)
                 ==> measure_integrable mu
                       (\y. theta_weil_ev (k,m) v y *
                            standard_adelic_character k (ring_sub (adele_ring
                              k) (ring_sub (adele_ring k) (idelic_norm (k,m) I
                              (ring_add (adele_ring m) x y)) (idelic_norm (k,m)
                              I x)) (idelic_norm (k,m) I y))) /\
                     theta_weil_ev (k,m) (theta_weil_act (k,m) (ring_mat2
                       (ring_0 (adele_ring k)) (ring_1 (adele_ring k))
                       (ring_neg (adele_ring k) (ring_1 (adele_ring k)))
                       (ring_0 (adele_ring k)),ring_1 (adele_ring m)) v) x =
                     c * measure_integral mu
                           (\y. theta_weil_ev (k,m) v y *
                                standard_adelic_character k
                                  (ring_sub (adele_ring k) (ring_sub
                                    (adele_ring k) (idelic_norm (k,m) I
                                    (ring_add (adele_ring m) x y)) (idelic_norm
                                    (k,m) I x)) (idelic_norm (k,m) I y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPEC `m:A ring` INFINITE_ADELE_RING_HAAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mi:((A->complex)->complex)measure_space`) THEN
  MP_TAC(ISPEC `m:A ring` FINITE_ADELE_RING_HAAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`
   (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
                `mi:((A->complex)->complex)measure_space`]
    THETA_WEIL_PAR_WEYL_TRANSFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`]
    THETA_WEIL_FAM_WEYL_TRANSFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC TWYL_WEYL_TENSOR THEN
  MAP_EVERY EXISTS_TAC
   [`mi:((A->complex)->complex)measure_space`;
    `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `Cx c1`; `c2:complex`] THEN
  ASM_REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC);;

the_interface := thetaweyl_saved_interface;;
