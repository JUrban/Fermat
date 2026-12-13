(* ========================================================================= *)
(* The Atkin-Lehner slash at a prime p of a modular form on Gamma_1(M p):    *)
(* its q-expansion has coefficients in Q(zeta_p), in every weight.           *)
(*                                                                           *)
(* Let p be a prime not dividing M, f a modular form of weight k on          *)
(* Gamma_1(M p) with an integral q-expansion and gm in Gamma_0(M) with p     *)
(* dividing its lower right entry. Then z |-> (f|_k gm)(p z) is a modular    *)
(* form on Gamma_1(M p), and for even k its q-coefficients lie in Q(zeta_p)  *)
(* (FLT/modcurve_alslashp.ml). Here the same is proved for odd k and         *)
(* the statement is put into the form of a linear combination:               *)
(*                                                                           *)
(*   QCOEFF_ATKINLEHNERSLASH_MEM_ADJOIN_EXP_GAMMA1_ODD   odd weights         *)
(*   QCOEFF_ATKINLEHNERSLASH_MEM_ADJOIN_EXP_GAMMA1       all weights         *)
(*   EXISTS_SUM_SMUL_EQ_SMUL_ATKIN_LEHNER_SLASH                              *)
(*       (f|_k gm)(p z) is a Q(zeta_p)-linear combination of forms on        *)
(*       Gamma_1(M p) with integral q-expansions                             *)
(*   EXISTS_ODD_INTEGRAL_QEXP_ATKINLEHNERSLASH_MEM_ADJOIN_EXP and its three  *)
(*       special cases: for 3 <= M p a form of odd weight on Gamma_1(M p)    *)
(*       with an integral q-expansion, not zero, whose slash has its         *)
(*       coefficients in Q(zeta_p).                                          *)
(*                                                                           *)
(* The odd weights, by one argument for all M and p: take a prime L larger   *)
(* than M p + 2 and the form ew of weight one on Gamma_1(L) with integer     *)
(* coefficients and constant term L - 2 (FLT/mg_ig_w1form.ml). Since L       *)
(* is prime to M p there is cm in Gamma_1(M p) with am = cm gm in Gamma_1(L) *)
(* (GAMMA1_COPRIME_LEVEL_SHIFT, from the surjectivity of SL_2(Z) onto        *)
(* SL_2(Z/n)); am lies in Gamma_0(L M), p divides its lower right entry,     *)
(* f|am = f|gm and ew|am = ew. The product f ew has the even weight k + 1    *)
(* on Gamma_1((L M) p) and an integral q-expansion, so the coefficients of   *)
(* (f ew|am)(p z) = (f|gm)(p z) ew(p z) lie in Q(zeta_p); those of ew(p z)   *)
(* are integers and the constant one is L - 2, not zero; a division of       *)
(* power series (CAUCHY_PRODUCT_QUOTIENT_IN) gives the coefficients of       *)
(* (f|gm)(p z). The forms of odd weight with rational slash are then the     *)
(* forms of weight one of FLT/mg_ig_w1form.ml themselves.                    *)
(*                                                                           *)
(* The first section holds general lemmas.                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 12 theorems of this file are kept.   *)

let mg_ig_alslash_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_w1form.ml";;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
type_invention_error := false;;
needs "FLT/modcurve_starbank.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_qcoeffwidth.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_zetaeven.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_sigmatransport.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_wptorspkg.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_cyclorational.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_cyclofixed.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_hauptmodul.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_levelfraction.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_frickeorbit.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/holomorphic_monicrel.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/uhp_monicrel.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_levelfracstable.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_qcoeffadjoin.ml";;
type_invention_error := false;;
needs "FLT/modcurve_alslashp.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_frickedenom.ml";;
type_invention_error := false;;
needs "FLT/mf_dazlevel.ml";;
needs "FLT/mf_qexp_small_lemmas.ml";;

let mg_ig_alslash_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Subfields of the complex numbers, division of power series with           *)
(* coefficients in a subfield.                                               *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_SUBFIELD_GENERATED_CLOSED = prove
 (`!s x y. x IN ring_carrier(subfield_generated complex_ring s) /\
           y IN ring_carrier(subfield_generated complex_ring s)
           ==> x + y IN ring_carrier(subfield_generated complex_ring s) /\
               x - y IN ring_carrier(subfield_generated complex_ring s) /\
               x * y IN ring_carrier(subfield_generated complex_ring s) /\
               x / y IN ring_carrier(subfield_generated complex_ring s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `s:complex->bool`]
    SUBFIELD_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`;
    `ring_carrier(subfield_generated complex_ring s)`; `y:complex`]
    IN_SUBFIELD_INV) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_INV] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`;
    `ring_carrier(subfield_generated complex_ring s)`;
    `x:complex`; `inv y:complex`] IN_SUBFIELD_MUL) THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`complex_ring`;
      `ring_carrier(subfield_generated complex_ring s)`;
      `x:complex`; `y:complex`] th))
   [IN_SUBFIELD_ADD; IN_SUBFIELD_SUB; IN_SUBFIELD_MUL] THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; ring_sub; GSYM complex_sub;
                  GSYM complex_div] THEN
  SIMP_TAC[]);;

(* If the Cauchy product of a and b and the sequence b have their terms in   *)
(* a set closed under subtraction, multiplication and division, and b 0 is   *)
(* not zero, then a has its terms there.                                     *)

let CAUCHY_PRODUCT_QUOTIENT_IN = prove
 (`!(ks:complex->bool) a b.
        (!x y. x IN ks /\ y IN ks
               ==> x - y IN ks /\ x * y IN ks /\ x / y IN ks) /\
        (!n. b n IN ks) /\ ~(b 0 = Cx(&0)) /\
        (!n. vsum(0..n) (\i. a i * b(n - i)) IN ks)
        ==> !n. a n IN ks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Cx(&0) IN ks` ASSUME_TAC THENL
   [SUBGOAL_THEN `Cx(&0) = b 0 - b 0` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN (ks:complex->bool) /\ y IN ks ==> x + y IN ks`
   (LABEL_TAC "add") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x + y = x - (Cx(&0) - y)` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:num->complex) m. (!i. i <= m ==> f i IN ks) ==> vsum(0..m) f IN ks`
   (LABEL_TAC "vs") THENL
   [GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THENL
     [DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
    DISCH_TAC THEN USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC(ARITH_RULE `i <= m ==> i <= SUC m`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN INDUCT_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `(a:num->complex) 0 = vsum(0..0) (\i. a i * b(0 - i)) / b 0`
    SUBST1_TAC THENL
     [REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL] THEN
      UNDISCH_TAC `~(b 0 = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:num->complex)(SUC n) =
    (vsum(0..SUC n) (\i. a i * b(SUC n - i)) -
     vsum(0..n) (\i. a i * b(SUC n - i))) / b 0`
  SUBST1_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; SUB_REFL] THEN
    UNDISCH_TAC `~(b 0 = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum(0..n) (\i. (a:num->complex) i * b(SUC n - i)) IN ks`
  ASSUME_TAC THENL
   [USE_THEN "vs" MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[LT_SUC_LE];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For coprime levels N and L every matrix of SL_2(Z) is carried into        *)
(* Gamma_1(L) by a left factor in Gamma_1(N).                                *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_COPRIME_LEVEL_SHIFT =
  let crt = INTEGER_RULE
   `!a b u v:int. coprime(a,b)
                  ==> ?x. (x == u) (mod a) /\ (x == v) (mod b)`
  and lem1 = INTEGER_RULE
   `!n l x y u v:int.
        (x == y * u + v) (mod (n * l)) /\ (u == &1) (mod n) /\
        (v == &0) (mod n) ==> (x == y) (mod n)`
  and lem2 = INTEGER_RULE
   `!n l x y u:int.
        (x == y * u) (mod (n * l)) /\ (u == &1) (mod n) ==> (x == y) (mod n)`
  and lem3 = INTEGER_RULE
   `!n l x y u v:int.
        (x == y * u + v) (mod (n * l)) /\ (u == &0) (mod l) /\
        (v == &1) (mod l) ==> (x == &1) (mod l)`
  and lem4 = INTEGER_RULE
   `!n l x y u:int.
        (x == y * u) (mod (n * l)) /\ (u == &0) (mod l) ==> l divides x`
  and lem5 = INTEGER_RULE
   `!n l x:int. coprime(n,l) /\ (x == &1) (mod n) /\ (x == &1) (mod l)
                ==> (x == &1) (mod (n * l))`
  and lem6 = INTEGER_RULE
   `!n a b c d u v:int.
        a * d - b * c = &1 /\ (u == &1) (mod n) /\ (v == &0) (mod n)
        ==> ((a * u + v) * (d * u + v) - (b * u) * (c * u) == &1) (mod n)`
  and lem6' = INTEGER_RULE
   `!n a b c d u v:int.
        (u == &0) (mod n) /\ (v == &1) (mod n)
        ==> ((a * u + v) * (d * u + v) - (b * u) * (c * u) == &1) (mod n)` in
  let lem7 = prove
   (`!n a b c d a' b' c' d':int.
        a * d - b * c = &1 /\ a' * d' - b' * c' = &1 /\
        (a' == a) (mod n) /\ (b' == b) (mod n) /\
        (c' == c) (mod n) /\ (d' == d) (mod n)
        ==> (a' * d + b' * --c) * (c' * --b + d' * a) -
            (a' * --b + b' * a) * (c' * d + d' * --c) = &1 /\
            n divides (c' * d + d' * --c) /\
            (a' * d + b' * --c == &1) (mod n) /\
            (c' * --b + d' * a == &1) (mod n)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`a' * d' - b' * c':int = &1`; `a * d - b * c:int = &1`] THEN
      CONV_TAC INT_RING;
      MAP_EVERY UNDISCH_TAC
       [`((c':int) == c) (mod n)`; `((d':int) == d) (mod n)`] THEN
      CONV_TAC INTEGER_RULE;
      MAP_EVERY UNDISCH_TAC
       [`((a':int) == a) (mod n)`; `((b':int) == b) (mod n)`;
        `a * d - b * c:int = &1`] THEN
      CONV_TAC INTEGER_RULE;
      MAP_EVERY UNDISCH_TAC
       [`((c':int) == c) (mod n)`; `((d':int) == d) (mod n)`;
        `a * d - b * c:int = &1`] THEN
      CONV_TAC INTEGER_RULE]) in
  prove
 (`!N L bm. coprime(N,L) /\ bm IN group_carrier modular_group
            ==> ?cm. cm IN congruence_subgroup_1 N /\
                ring_matrix_mul integer_ring cm bm IN congruence_subgroup_1 L`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[num_coprime] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&N:int`; `&L:int`; `&1:int`; `&0:int`] crt) THEN
  MP_TAC(ISPECL [`&N:int`; `&L:int`; `&0:int`; `&1:int`] crt) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`N * L`; `a * u + v:int`; `b * u:int`; `c * u:int`;
                `d * u + v:int`] SL2Z_MOD_SURJECTIVE) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN ANTS_TAC THENL
   [MATCH_MP_TAC lem5 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC lem6; MATCH_MP_TAC lem6'] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `am:mat2` MP_TAC) THEN
  SPEC_TAC(`am:mat2`,`am:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
  STRIP_TAC THEN
  EXISTS_TAC `ring_matrix_mul integer_ring (ring_mat2 a' b' c' d')
      (mat2_adj (ring_mat2 a b c d))` THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring
       (ring_matrix_mul integer_ring (ring_mat2 a' b' c' d')
        (mat2_adj (ring_mat2 a b c d)))
             (ring_mat2 a b c d) = ring_mat2 a' b' c' d'`
  SUBST1_TAC THENL
   [REWRITE_TAC[mat2_adj; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN
    UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[mat2_adj; INTEGER_MATRIX_MUL_MAT2; IN_GAMMA1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC lem7 THEN ASM_SMT_TAC[lem1; lem2];
    ASM_SMT_TAC[lem3; lem4]]);;

(* ------------------------------------------------------------------------- *)
(* A left factor in Gamma_1(N) does not change the slash of a form on        *)
(* Gamma_1(N); an integral form of weight one is not zero.                   *)
(* ------------------------------------------------------------------------- *)

let SLASH_GAMMA1_LMUL = prove
 (`!N k hm bm (f:complex->complex) z.
        (!am w. am IN congruence_subgroup_1 N /\ w IN upper_halfplane
         ==> modular_slash (&k) am f w = f w) /\
        hm IN congruence_subgroup_1 N /\
            &0 < ring_matrix_det integer_ring bm /\ z IN upper_halfplane
        ==> modular_slash (&k) (ring_matrix_mul integer_ring hm bm) f z =
            modular_slash (&k) bm f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(hm:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA1_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[SLASH_MUL; SL2Z_DET_POS] THEN
  MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[]);;

let INTEGRAL_WEIGHT_ONE_FORM_NONZERO = prove
 (`!(kf:C ring) M f pf.
        field kf /\ integral_weight_one_form kf M (f,pf)
        ==> ~(!z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REWRITE_TAC[integral_weight_one_form; IS_INTEGRAL_QEXP] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `~(int_series_c (kf:C ring) pf = ring_0 (laurent_field kf))` THEN
  ASM_SIMP_TAC[INT_SERIES_C_EQ_0] THEN X_GEN_TAC `m:1->num` THEN
  SUBGOAL_THEN `(pf:(1->num)->int) m = &0`
   (fun th -> REWRITE_TAC[th; RING_OF_INT_0]) THEN
  MP_TAC(ISPECL [`&1:real`; `f:complex->complex`; `\z:complex. Cx(&0)`]
    QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[QCOEFF_ZERO_FUNCTION; REAL_LT_01] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; CX_INJ] THEN
  DISCH_THEN(MP_TAC o SPEC `(m:1->num) one`) THEN
  SUBGOAL_THEN `(\i:1. (m:1->num) one) = m` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ALL_TAC] THEN
  REWRITE_TAC[int_eq; int_of_num_th]);;

(* ------------------------------------------------------------------------- *)
(* The odd weights.                                                          *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_ATKINLEHNERSLASH_MEM_ADJOIN_EXP_GAMMA1_ODD =
  let lemma = prove
   (`!M p L cm gm.
        coprime(L,M) /\ cm IN congruence_subgroup_1 (M * p) /\
            gm IN congruence_subgroup_0 M /\
        (&p:int) divides gm$2$2 /\
            ring_matrix_mul integer_ring cm gm IN congruence_subgroup_1 L
        ==> ring_matrix_mul integer_ring cm gm IN
            congruence_subgroup_0 (L * M) /\
            (&p:int) divides (ring_matrix_mul integer_ring cm gm)$2$2`,
    REWRITE_TAC[FORALL_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`M:num`; `p:num`; `L:num`; `x:int`; `y:int`; `u:int`; `v:int`;
      `a:int`; `b:int`; `c:int`; `d:int`] THEN
    REWRITE_TAC[IN_GAMMA1; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT; num_coprime;
                GSYM INT_OF_NUM_MUL] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`coprime(&L:int,&M)`; `(&L:int) divides (u * a + v * c)`;
        `(&M:int) divides c`; `(&M * &p:int) divides u`] THEN
      CONV_TAC INTEGER_RULE;
      MAP_EVERY UNDISCH_TAC
       [`(&p:int) divides d`; `(&M * &p:int) divides u`] THEN
      CONV_TAC INTEGER_RULE]) in
  prove
 (`!p M k (f:complex->complex) gm (p0:(1->num)->int) n.
     prime p /\ ~(M = 0) /\ ~(p divides M) /\ ODD k /\
     modular_form k (congruence_subgroup_1 (M * p)) f /\
         is_integral_qexp f p0 /\
     gm IN congruence_subgroup_0 M /\ (&p:int) divides gm$2$2
     ==> qcoefficient (&1)
         (\z. modular_slash (&k) gm f
          (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)) n IN
         ring_carrier(subfield_generated complex_ring
                        {cexp(Cx(&2) * Cx pi * ii / Cx(&p))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  ABBREV_TAC
   `ks = ring_carrier(subfield_generated complex_ring
                        {cexp(Cx(&2) * Cx pi * ii / Cx(&p))})` THEN
  SUBGOAL_THEN
   `(!x y. x IN ks /\ y IN ks
           ==> x - y IN ks /\ x * y IN ks /\ x / y IN ks) /\
    (!r. rational r ==> Cx r IN ks)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ks" THEN
    SIMP_TAC[COMPLEX_SUBFIELD_GENERATED_CLOSED; G0R_RATIONAL_IN_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(gm:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `p <= M * p /\ M <= M * p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`1`; `M:num`; `p:num`] LE_MULT_RCANCEL);
      MP_TAC(SPECL [`M:num`; `1`; `p:num`] LE_MULT_LCANCEL)] THEN
    REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY UNDISCH_TAC [`~(M = 0)`; `2 <= p`] THEN ARITH_TAC;
    ALL_TAC] THEN
  X_CHOOSE_THEN `L:num` STRIP_ASSUME_TAC (SPEC `M * p + 2` EUCLID) THEN
  SUBGOAL_THEN
   `3 <= L /\ ~(L = 0) /\ ~(L - 2 = 0) /\ M * p < L /\ p < L`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`L > M * p + 2`; `p <= M * p`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides L * M)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `L:num`; `M:num`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `prime L` THEN REWRITE_TAC[prime] THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`2 <= p`; `p < L`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(L:num,M) /\ coprime(M * p,L)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ONCE_REWRITE_TAC[COPRIME_SYM]] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    MAP_EVERY UNDISCH_TAC [`M * p < L`; `M <= M * p`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `2 * L`; `L - 2`]
    WEIGHT_ONE_ODD_EISENSTEIN_SUM_INT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC PROPER_DIVISORS_DIVIDE_SUB_TWO THEN ASM_REWRITE_TAC[];
      MATCH_ACCEPT_TAC MULT_SYM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ew:complex->complex`
   (X_CHOOSE_THEN `b:num->int` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `qexp1 (f:complex->complex) /\ qexp1 (ew:complex->complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THENL
     [MAP_EVERY EXISTS_TAC [`k:num`; `congruence_subgroup_1 (M * p)`];
      MAP_EVERY EXISTS_TAC [`1`; `congruence_subgroup_1 L`]] THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M * p`; `L:num`; `gm:mat2`] GAMMA1_COPRIME_LEVEL_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cm:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`M:num`; `p:num`; `L:num`; `cm:mat2`; `gm:mat2`] lemma) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `(am:mat2) = ring_matrix_mul integer_ring (cm:mat2) gm` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_form (k + 1) (congruence_subgroup_1 ((L * M) * p))
                 (\z. (f:complex->complex) z * ew z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_GAMMA1_OF_DVD THENL
     [EXISTS_TAC `M * p`; EXISTS_TAC `L:num`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_integral_qexp (\z. (f:complex->complex) z * ew z)
      (ring_mul (powser_ring integer_ring (:1)) p0
                (\m:1->num. (b:num->int) (m one)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IS_INTEGRAL_QEXP_MUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN upper_halfplane
      ==> fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) w IN
          upper_halfplane`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID;
                    INT_MUL_RZERO; INT_SUB_RZERO; INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> modular_slash (&(k + 1)) am (\z. (f:complex->complex) z * ew z)
                  (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z) =
            modular_slash (&k) gm f
                (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z) *
            ew (Cx(&p) * z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[SLASH_PRODUCT] THEN BINOP_TAC THENL
     [EXPAND_TAC "am" THEN MATCH_MP_TAC SLASH_GAMMA1_LMUL THEN
      EXISTS_TAC `M * p` THEN ASM_SIMP_TAC[SL2Z_DET_POS] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA1_INVARIANT THEN
      EXISTS_TAC `M * p` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM MOEBIUS_HECKE_DIAG_MATRIX] THEN
      MATCH_MP_TAC GAMMA1_INVARIANT THEN EXISTS_TAC `L:num` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (\z. modular_slash (&k) gm (f:complex->complex)
                     (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2)
                      z)) /\
    qexp1 (\z. (ew:complex->complex) (Cx(&p) * z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `congruence_subgroup_1 (M * p)`] THEN
      REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
      MATCH_MP_TAC EXISTS_MODULARFORM_COE_EQ_ATKINLEHNERSLASH_GAMMA1_MUL THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC QEXP1_DILATE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. qcoefficient (&1) (\z. (ew:complex->complex) (Cx(&p) * z)) n IN ks) /\
    ~(qcoefficient (&1) (\z. (ew:complex->complex) (Cx(&p) * z)) 0 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QCOEFF_DILATE_QEXP1] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN
      UNDISCH_TAC `!r. rational r ==> Cx r IN ks` THEN
      DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[RATIONAL_INTEGER; INTEGER_REAL_OF_INT; RATIONAL_NUM];
      REWRITE_TAC[DIVIDES_0; DIV_0] THEN
      ASM_REWRITE_TAC[int_of_num_th; CX_INJ; REAL_OF_NUM_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. modular_slash (&k) gm (f:complex->complex)
    (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)`;
    `\z. (ew:complex->complex) (Cx(&p) * z)`] QEXP1_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`&1:real`;
    `\z. modular_slash (&(k + 1)) am (\z. (f:complex->complex) z * ew z)
               (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)`;
    `\z. modular_slash (&k) gm (f:complex->complex)
        (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z) *
         ew (Cx(&p) * z)`] QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `L * M`; `k + 1`; `\z. (f:complex->complex) z * ew z`;
    `am:mat2`;
    `ring_mul (powser_ring integer_ring (:1)) p0
              (\m:1->num. (b:num->int) (m one))`]
   QCOEFF_ATKINLEHNERSLASH_MEM_ADJOIN_EXP_GAMMA1_EVEN) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EVEN_ADD; ODD_ADD; ARITH; GSYM NOT_ODD] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ks:complex->bool`;
    `qcoefficient (&1) (\z. modular_slash (&k) gm (f:complex->complex)
                           (fractional_linear
                            (ring_mat2 (&p) (&0) (&0) (&1):mat2)
                            z))`;
    `qcoefficient (&1) (\z. (ew:complex->complex) (Cx(&p) * z))`]
   CAUCHY_PRODUCT_QUOTIENT_IN) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* All weights, and the linear combination.                                  *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_ATKINLEHNERSLASH_MEM_ADJOIN_EXP_GAMMA1 = prove
 (`!p M k (f:complex->complex) gm (p0:(1->num)->int) n.
     prime p /\ ~(M = 0) /\ ~(p divides M) /\
     modular_form k (congruence_subgroup_1 (M * p)) f /\
         is_integral_qexp f p0 /\
     gm IN congruence_subgroup_0 M /\ (&p:int) divides gm$2$2
     ==> qcoefficient (&1)
         (\z. modular_slash (&k) gm f
          (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1)) z)) n IN
         ring_carrier(subfield_generated complex_ring
                        {cexp(Cx(&2) * Cx pi * ii / Cx(&p))})`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `EVEN k` THENL
   [MP_TAC(SPECL
     [`p:num`; `M:num`; `k:num`; `f:complex->complex`; `gm:mat2`;
      `p0:(1->num)->int`; `n:num`]
     QCOEFF_ATKINLEHNERSLASH_MEM_ADJOIN_EXP_GAMMA1_EVEN);
    MP_TAC(SPECL
     [`p:num`; `M:num`; `k:num`; `f:complex->complex`; `gm:mat2`;
      `p0:(1->num)->int`; `n:num`]
     QCOEFF_ATKINLEHNERSLASH_MEM_ADJOIN_EXP_GAMMA1_ODD)] THEN
  ASM_REWRITE_TAC[GSYM NOT_EVEN]);;

let EXISTS_SUM_SMUL_EQ_SMUL_ATKIN_LEHNER_SLASH = prove
 (`!p M wt (f:complex->complex) (p0:(1->num)->int) gm.
     prime p /\ ~(M = 0) /\ ~(p divides M) /\
     modular_form wt (congruence_subgroup_1 (M * p)) f /\
         is_integral_qexp f p0 /\
     gm IN congruence_subgroup_0 M /\ &p divides gm$2$2
     ==> ?dz n (cf:num->complex) (fs:num->complex->complex)
              (rs:num->(1->num)->int).
           ~(dz = &0) /\
           (!i. i < n
                ==> cf i IN
                    ring_carrier
                     (subfield_generated complex_ring
                       {cexp(Cx(&2) * Cx pi * ii / Cx(&p))})) /\
           (!i. i < n
                ==> modular_form wt (congruence_subgroup_1 (M * p)) (fs i) /\
                    is_integral_qexp (fs i) (rs i)) /\
           (!z. z IN upper_halfplane
                ==> Cx(real_of_int dz) *
                    modular_slash (&wt) gm f
                        (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1)) z) =
                    vsum {i | i < n} (\i. cf i * fs i z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M * p`; `wt:num`;
    `ring_carrier(subfield_generated complex_ring
                   {cexp(Cx(&2) * Cx pi * ii / Cx(&p))})`;
    `\z. modular_slash (&wt) gm (f:complex->complex)
               (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)`]
   EXISTS_SUM_SMUL_EQ_OF_QEXPANSION_COEFF_MEM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ];
      SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; FIELD_COMPLEX_RING];
      MATCH_MP_TAC EXISTS_MODULARFORM_COE_EQ_ATKINLEHNERSLASH_GAMMA1_MUL THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num` THEN
      MP_TAC(SPECL
       [`p:num`; `M:num`; `wt:num`; `f:complex->complex`; `gm:mat2`;
        `p0:(1->num)->int`; `j:num`]
       QCOEFF_ATKINLEHNERSLASH_MEM_ADJOIN_EXP_GAMMA1) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `cf:num->complex`; `fs:num->complex->complex`;
    `rs:num->(1->num)->int`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`&1:int`; `n:num`; `cf:num->complex`; `fs:num->complex->complex`;
    `rs:num->(1->num)->int`] THEN
  ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LID; INT_OF_NUM_EQ; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Forms of odd weight whose slash has its coefficients in Q(zeta_p): the    *)
(* integral forms of weight one.                                             *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ig_alslash_saved_interface;;
type_invention_error := mg_ig_alslash_saved_tie;;
