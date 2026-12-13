(* ========================================================================= *)
(* Tate's global zeta integral for the standard function of a Hecke          *)
(* character of finite order: the Euler product.                             *)
(*                                                                           *)
(* k is a number field without real embeddings, om a Hecke character of      *)
(* finite order (a continuous character of the ideles that is 1 on the       *)
(* principal ideles), O^ the integral finite adeles, d a finite idele whose  *)
(* valuation at every prime P is the conductor exponent of om at P, and      *)
(*                                                                           *)
(*   f0 x = exp(-pi sum_e |x_e|^2) * [x_fin IN 1 + d O^]                     *)
(*                                                                           *)
(* the standard function (the sum over the complex embeddings e of k). For   *)
(* a Haar measure of the ideles and Re s > 1 the zeta integral               *)
(*                                                                           *)
(*   INT f0 x * om x * |x|^s  =  c * ((2 pi)^-s Gamma(s))^r * L(s)           *)
(*                                                                           *)
(* with a constant c <> 0 that does not depend on s, r the number of         *)
(* infinite places and L(s) the product over the primes P where om is        *)
(* unramified of 1 / (1 - om(pi_P) N(P)^-s), pi_P a uniformizer idele        *)
(* (TATE_ZETA_STANDARD_EULER_PRODUCT). When the values om(pi_P) are the      *)
(* local values of an abelian Artin character psi, L(s) is the Artin         *)
(* L-series of psi (TATE_ZETA_STANDARD_EQ_LSERIES); the integrand is         *)
(* integrable (TATE_ZETA_STANDARD_INTEGRABLE).                               *)
(*                                                                           *)
(* PART 1: the Euler product of a multiplicative weight on the ideals of a   *)
(* number field. If norm(w j) <= 1 and w is multiplicative on products of    *)
(* prime powers, the finite products of the factors                          *)
(* 1 / (1 - w P N(P)^-s) differ from the Dirichlet series of w by at most a  *)
(* tail of the Dedekind zeta series (NUMBER_FIELD_IDEAL_WEIGHT_EULER_        *)
(* PRODUCT_BOUND), so the unordered product over all nonzero primes is the   *)
(* Dirichlet series (NUMBER_FIELD_IDEAL_WEIGHT_EULER_PRODUCT). An unordered  *)
(* product is not changed by more factors equal to 1                         *)
(* (FAMILY_PRODUCTS_SUPERSET).                                               *)
(*                                                                           *)
(* PART 2: the integral of exp(-pi sum_e |z_e|^2) * |z|^(s-1) for an         *)
(* additive Haar measure of the infinite adeles of a field without real      *)
(* embeddings is a positive constant times ((2 pi)^-s Gamma(s))^r, for       *)
(* Re s > 0 (INFINITE_ADELE_GAUSSIAN_NORM_INTEGRAL): the infinite adeles are *)
(* a product of copies of C over one embedding of each conjugate pair, a     *)
(* Haar measure of a finite product is a multiple of the product measure,    *)
(* and on each factor the integral is a Gamma integral in polar coordinates. *)
(* With the density of the idelic Haar measure on the infinite ideles this   *)
(* gives the integral of exp(-pi sum_e |z_e|^2) * |z|^s over the ideles with *)
(* unit finite part (S_PART_MEASURE_EMPTY_GAUSSIAN_NORM_INTEGRAL).           *)
(*                                                                           *)
(* PART 3: a Hecke character of finite order over a field without real       *)
(* embeddings is 1 on the ideles with finite part 1 (the infinite ideles are *)
(* divisible), and a Hecke character is 1 on the unit ideles with infinite   *)
(* part 1 that are congruent to 1 modulo its conductor                       *)
(* (FINITE_ORDER_HECKE_CHARACTER_INFINITE_TRIVIAL,                           *)
(* HECKE_CHARACTER_CONDUCTOR_TRIVIAL).                                       *)
(*                                                                           *)
(* PART 4: the zeta integral. The integrand is a function of the part of     *)
(* the idele at the primes of d times a product over the other primes of     *)
(* functions of the valuation, so the integral is an integral over the       *)
(* ideles that are units outside d times an unordered product of geometric   *)
(* series (S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT of                     *)
(* FLT/cbd_rs_euler.ml); the first factor is PART 2. For the L-series        *)
(* the product is extended by factors 1 to all nonzero primes and compared   *)
(* with PART 1 at the ideal values of the Artin character (unordered         *)
(* products are unique).                                                     *)
(*                                                                           *)
(* PART 5: a Hecke character of finite order that is not 1 is not 1 at some  *)
(* idele of norm 1, for every number field                                   *)
(* (FINITE_ORDER_HECKE_CHARACTER_NONTRIVIAL_NORM_ONE): the norm has a        *)
(* section that is a homomorphism of the positive reals, a divisible group.  *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is           *)
(* restored at the end; type_invention_error is on for the text.             *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

let tateglobal_euler_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_rs_torusintegrals.ml";;
(* Files of the needs closure of FLT/thetaweyl.ml use eta as a               *)
(* variable, and eta is a constant once the line above is loaded: it is      *)
(* hidden for the next two loads, unless it is hidden already.               *)
let tateglobal_euler_eta_hidden = is_hidden "eta";;
hide_constant "eta";;
type_invention_error := false;;
needs "FLT/thetaweyl.ml";;
type_invention_error := false;;
needs "FLT/thetalevel.ml";;
if not tateglobal_euler_eta_hidden then unhide_constant "eta";;
type_invention_error := true;;

let tateglobal_euler_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The types of the adeles and of the finite adeles of a field of type A.    *)

new_type_abbrev("tge_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("tge_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;

(* ========================================================================= *)
(* PART 1. The Euler product of a multiplicative weight on the ideals of a   *)
(* number field.                                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The finite product over a set t of nonzero primes of the truncated        *)
(* geometric series of w P * N(P)^-s is the sum of w j * N(j)^-s over the    *)
(* ideals j that are products of powers P^e, P in t, e <= E.                 *)
(* ------------------------------------------------------------------------- *)

let IDEAL_WEIGHT_FINITE_EULER_PRODUCT = prove
 (`!r t E s (w:(A->bool)->complex).
        dedekind_domain r /\ FINITE t /\
        (!P. P IN t ==> prime_ideal r P /\ ~(P = {ring_0 r}) /\
                        FINITE(ring_carrier(quotient_ring r P))) /\
        (!e. w(ideal_product r t (\P. ideal_pow r P (e P))) =
             cproduct t (\P. w P pow e P))
        ==> cproduct t (\P. vsum(0..E)
                 (\i. (w P * inv(Cx(&(ideal_norm r P)) cpow s)) pow i)) =
            vsum (IMAGE (\e. ideal_product r t (\P. ideal_pow r P (e P)))
                        {e | (!P. P IN t ==> e P <= E) /\
                             (!P. ~(P IN t) ==> e P = 0)})
                 (\j:A->bool. w j * inv(Cx(&(ideal_norm r j)) cpow s))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_VSUM_POW] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{e:(A->bool)->num | (!P. P IN t ==> e P IN 0..E) /\
                                      (!P. ~(P IN t) ==> e P = 0)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN MESON_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`e:(A->bool)->num`; `f:(A->bool)->num`] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `(P:A->bool) IN t` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:(A->bool)->bool`; `e:(A->bool)->num`]
      DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
    MP_TAC(ISPECL [`r:A ring`; `t:(A->bool)->bool`; `f:(A->bool)->num`]
      DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN ASM_SIMP_TAC[] THEN
    ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:(A->bool)->num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:(A->bool)->bool`; `e:(A->bool)->num`]
    DEDEKIND_IDEAL_NORM_PRIME_POWERS) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[CPOW_NPRODUCT; CPOW_NUM_EXP; GSYM CPRODUCT_INV;
               GSYM CPRODUCT_MUL] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[COMPLEX_POW_INV;
    COMPLEX_POW_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The finite Euler product over a set t of primes that holds every prime of *)
(* norm <= n differs from the Dirichlet series of w by at most the tail from *)
(* n + 1 of the series of the numbers of ideals of norm m over m^(Re s).     *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_IDEAL_WEIGHT_EULER_PRODUCT_BOUND = prove
 (`!k:A ring (w:(A->bool)->complex) s n t.
        number_field k /\ &1 < Re s /\
        (!j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k})
             ==> norm(w j) <= &1) /\
        (!e. w(ideal_product (ring_of_integers k) t
                 (\P. ideal_pow (ring_of_integers k) P (e P))) =
             cproduct t (\P. w P pow e P)) /\
        FINITE t /\
        (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) P <= n ==> P IN t)
        ==> norm(cproduct t
                   (\P. inv(Cx(&1) -
                            w P * inv(Cx(&(ideal_norm (ring_of_integers k) P))
                                      cpow s))) -
                 infsum (from 1)
                   (\m. vsum {j | ring_ideal (ring_of_integers k) j /\
                                  ~(j = {ring_0 k}) /\
                                  ideal_norm (ring_of_integers k) j = m} w /
                        Cx(&m) cpow s))
            <= real_infsum (from (n + 1))
                 (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                                  ~(j = {ring_0 k}) /\
                                  ideal_norm (ring_of_integers k) j = m}) /
                      &m rpow Re s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC
   `g = \m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                        ~(j = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) (j:A->bool) = m}) /
            &m rpow Re s` THEN
  ABBREV_TAC
   `a = \m. CARD {j | ring_ideal (ring_of_integers k) j /\
                      ~(j = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) (j:A->bool) = m}` THEN
  ABBREV_TAC
   `c = \m. vsum {j | ring_ideal (ring_of_integers k) j /\
                      ~(j = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) (j:A->bool) = m}
                 (w:(A->bool)->complex)` THEN
  SUBGOAL_THEN
   `!m. vsum {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) (j:A->bool) = m}
             (w:(A->bool)->complex) = (c:num->complex) m`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN t
        ==> FINITE(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
            2 <= ideal_norm (ring_of_integers k) (P:A->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k})`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT; PRIME_IMP_RING_IDEAL];
      DISCH_TAC THEN REWRITE_TAC[ARITH_RULE `2 <= n <=> 1 < (n:num)`] THEN
      MATCH_MP_TAC IDEAL_NORM_GT_1 THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
      ASM_SMT_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL_ALT; prime_ideal;
                    proper_ideal]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN t
        ==> norm((w:(A->bool)->complex) P *
                 inv(Cx(&(ideal_norm (ring_of_integers k) (P:A->bool)))
                     cpow s)) < &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL]
     THEN
    TRANS_TAC REAL_LET_TRANS
     `norm(inv(Cx(&(ideal_norm (ring_of_integers k) (P:A->bool))) cpow s))`
       THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x * y <= &1 * y ==> x * y <= y:real`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_INV] THEN MATCH_MP_TAC REAL_INV_LT_1 THEN
    SUBGOAL_THEN `2 <= ideal_norm (ring_of_integers k) (P:A->bool)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; REAL_OF_NUM_LT;
                 ARITH_RULE `2 <= n ==> 0 < (n:num)`] THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    MATCH_MP_TAC RPOW_LT_1 THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_summable (from 1) g /\ !m. &0 <= (g:num->real) m`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IDEAL_DIRICHLET_SUMMABLE] THEN
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
    SIMP_TAC[REAL_POS; RPOW_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `summable (from 1) (\m. (c:num->complex) m / Cx(&m) cpow s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUMMABLE_COMPARISON THEN EXISTS_TAC `g:num->real` THEN
    ASM_REWRITE_TAC[GSYM REAL_SUMMABLE] THEN EXISTS_TAC `1:num` THEN
    REWRITE_TAC[IN_FROM; GE] THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["c"; "g"] THEN REWRITE_TAC[COMPLEX_NORM_DIV] THEN
    ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; REAL_OF_NUM_LT; LE_1] THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; real_div] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y * &1 ==> x <= y:real`) THEN
    MATCH_MP_TAC VSUM_NORM_BOUND THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[LE_REFL];
      ASM_SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!E. n <= E
        ==> norm(cproduct t (\P. vsum(0..E)
                   (\i. ((w:(A->bool)->complex) P *
                         inv(Cx(&(ideal_norm (ring_of_integers k)
                                   (P:A->bool))) cpow s)) pow i)) -
                 infsum (from 1) (\m. (c:num->complex) m / Cx(&m) cpow s))
            <= real_infsum (from (n + 1)) g`
  ASSUME_TAC THENL
   [X_GEN_TAC `E:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `t:(A->bool)->bool`;
                   `E:num`; `s:complex`; `w:(A->bool)->complex`]
      IDEAL_WEIGHT_FINITE_EULER_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INTEGERS]; DISCH_THEN SUBST1_TAC] THEN
    ABBREV_TAC
     `EF = {e | (!P. P IN t ==> e P <= E) /\
               (!P:A->bool. ~(P IN t) ==> e P = 0)}` THEN
    ABBREV_TAC
     `IM = IMAGE (\e. ideal_product (ring_of_integers k) t
                       (\P:A->bool. ideal_pow (ring_of_integers k) P (e P)))
                 EF` THEN
    SUBGOAL_THEN `FINITE(EF:((A->bool)->num)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{e:(A->bool)->num | (!P. P IN t ==> e P IN 0..E) /\
                                      (!P. ~(P IN t) ==> e P = 0)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
        EXPAND_TAC "EF" THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(IM:(A->bool)->bool) /\
      !j. j IN IM
          ==> ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
              FINITE(ring_carrier(quotient_ring (ring_of_integers k) j)) /\
              1 <= ideal_norm (ring_of_integers k) j`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "IM" THEN ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `e:(A->bool)->num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `t:(A->bool)->bool`;
                     `e:(A->bool)->num`]
        DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_OF_INTEGERS];
        REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT];
        REWRITE_TAC[IDEAL_NORM_POS]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o
      ISPEC `ideal_norm (ring_of_integers k):(A->bool)->num` o
      MATCH_MP UPPER_BOUND_FINITE_SET) THEN
    DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
    ABBREV_TAC
     `b = \m. CARD {j | j IN IM /\
                        ideal_norm (ring_of_integers k) (j:A->bool) = m}` THEN
    SUBGOAL_THEN
     `!m. m <= n
          ==> {j | j IN IM /\ ideal_norm (ring_of_integers k) j = m} =
              {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                   ideal_norm (ring_of_integers k) (j:A->bool) = m}`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `n:num`; `E:num`; `j:A->bool`]
          NUMBER_FIELD_IDEAL_PRIME_POWER_PRODUCT) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `e:(A->bool)->num` STRIP_ASSUME_TAC) THEN
        EXPAND_TAC "IM" THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `e:(A->bool)->num` THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC IDEAL_PRODUCT_SUPERSET THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THENL
           [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
            ASM_SMT_TAC[RING_IDEAL_IDEAL_POW; PRIME_IMP_RING_IDEAL];
            REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
            SUBGOAL_THEN `(e:(A->bool)->num) i = 0` SUBST1_TAC THENL
             [ASM_SMT_TAC[]; REWRITE_TAC[IDEAL_POW_0]]];
          EXPAND_TAC "EF" THEN REWRITE_TAC[IN_ELIM_THM] THEN
          CONJ_TAC THEN X_GEN_TAC `P:A->bool` THEN
          ASM_CASES_TAC
           `prime_ideal (ring_of_integers k) (P:A->bool) /\
            ~(P = {ring_0 k}) /\ ideal_norm (ring_of_integers k) P <= n` THEN
          ASM_SIMP_TAC[LE_0]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m. (b:num->num) m <= (a:num->num) m` ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
               ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
        ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[LE_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m. m <= n ==> (b:num->num) m = (a:num->num) m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. 1 <= m
          ==> norm(vsum {j | j IN IM /\
                             ideal_norm (ring_of_integers k) (j:A->bool) = m}
                     (\j. (w:(A->bool)->complex) j * inv(Cx(&m) cpow s)) -
                   (c:num->complex) m / Cx(&m) cpow s)
              <= (&((a:num->num) m) - &((b:num->num) m)) / &m rpow Re s`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `FINITE {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                    ideal_norm (ring_of_integers k) (j:A->bool) = m}`
      ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
               ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
        ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[LE_REFL];
        ALL_TAC] THEN
      ABBREV_TAC
       `F1 = {j | j IN IM /\
                  ideal_norm (ring_of_integers k) (j:A->bool) = m}` THEN
      ABBREV_TAC
       `F0 = {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) (j:A->bool) = m}` THEN
      SUBGOAL_THEN `FINITE(F0:(A->bool)->bool) /\ F1 SUBSET F0`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_SMT_TAC[];
          MAP_EVERY EXPAND_TAC ["F0"; "F1"] THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `FINITE(F1:(A->bool)->bool)` ASSUME_TAC THENL
       [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(c:num->complex) m = vsum F0 (w:(A->bool)->complex) /\
        (a:num->num) m = CARD(F0:(A->bool)->bool) /\
        (b:num->num) m = CARD(F1:(A->bool)->bool)`
      (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
       [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"; "F0"; "F1"] THEN REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_COMPLEX_RMUL] THEN
      REWRITE_TAC[complex_div; GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL;
                  COMPLEX_NORM_INV] THEN
      ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; REAL_OF_NUM_LT; LE_1] THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; real_div] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS] THEN
      ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_SIMP_TAC[GSYM VSUM_DIFF] THEN
      ASM_SIMP_TAC[REAL_OF_NUM_SUB; CARD_SUBSET] THEN
      ASM_SIMP_TAC[GSYM CARD_DIFF] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y * &1 ==> x <= y:real`) THEN
      MATCH_MP_TAC VSUM_NORM_BOUND THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
      EXPAND_TAC "F0" THEN REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
    EXISTS_TAC
     `\N. vsum (IM:(A->bool)->bool)
            (\j. (w:(A->bool)->complex) j *
                 inv(Cx(&(ideal_norm (ring_of_integers k) j)) cpow s)) -
          vsum(1..N) (\m. (c:num->complex) m / Cx(&m) cpow s)` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
      UNDISCH_TAC
       `summable (from 1) (\m. (c:num->complex) m / Cx(&m) cpow s)` THEN
      REWRITE_TAC[GSYM SUMS_INFSUM; sums; FROM_INTER_NUMSEG];
      ALL_TAC] THEN
    EXISTS_TAC `M + n:num` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ideal_norm (ring_of_integers k):(A->bool)->num`;
                   `\j. (w:(A->bool)->complex) j *
                        inv(Cx(&(ideal_norm (ring_of_integers k) j)) cpow s)`;
                   `IM:(A->bool)->bool`; `1..N`] VSUM_GROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
      X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      TRANS_TAC LE_TRANS `M:num` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[]; ASM_ARITH_TAC];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_NORM o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z:real`) THEN
    TRANS_TAC REAL_LE_TRANS
     `sum(1..N) (\m. (&((a:num->num) m) - &((b:num->num) m)) /
                     &m rpow Re s)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `N:num = n + (N - n)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[SUM_ADD_SPLIT; ARITH_RULE `1 <= (n:num) + 1`] THEN
    SUBGOAL_THEN
     `sum(1..n) (\m. (&((a:num->num) m) - &((b:num->num) m)) /
                     &m rpow Re s) = &0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
      ASM_SIMP_TAC[REAL_SUB_REFL; real_div; REAL_MUL_LZERO];
      REWRITE_TAC[REAL_ADD_LID]] THEN
    TRANS_TAC REAL_LE_TRANS `sum(n + 1..n + (N - n)) (g:num->real)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      EXPAND_TAC "g" THEN REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS] THEN
      EXPAND_TAC "a" THEN REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `(x:real) - y <= x <=> &0 <= y`; REAL_POS];
      MP_TAC(ISPECL [`g:num->real`; `from (n + 1)`; `n + (N - n):num`]
        REAL_PARTIAL_SUMS_LE_INFSUM) THEN
      REWRITE_TAC[FROM_INTER_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[REAL_SUMMABLE_FROM_ELSEWHERE_EQ]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
  EXISTS_TAC
   `\E. cproduct t (\P. vsum(0..E)
          (\i. ((w:(A->bool)->complex) P *
                inv(Cx(&(ideal_norm (ring_of_integers k) (P:A->bool)))
                    cpow s)) pow i)) -
        infsum (from 1) (\m. (c:num->complex) m / Cx(&m) cpow s)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
  CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
  MATCH_MP_TAC LIM_CPRODUCT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `0:num` o MATCH_MP SUMS_GP) THEN
  REWRITE_TAC[sums; FROM_0; INTER_UNIV; complex_pow] THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A product over the primes containing an ideal of powers c Q to the        *)
(* valuations of the ideal, for the product of the P^(e P) over a finite set *)
(* t of nonzero primes: the product over t of the c P^(e P).                 *)
(* ------------------------------------------------------------------------- *)

let IDEAL_VALUATION_WEIGHT_PRIME_POWERS = prove
 (`!r t (e:(A->bool)->num) (c:(A->bool)->complex).
        dedekind_domain r /\ FINITE t /\
        (!P. P IN t ==> prime_ideal r P /\ ~(P = {ring_0 r}))
        ==> cproduct {Q | prime_ideal r Q /\ ~(Q = {ring_0 r}) /\
                          ideal_product r t (\P. ideal_pow r P (e P))
                          SUBSET Q}
              (\Q. c Q pow ideal_valuation r Q
                             (ideal_product r t (\P. ideal_pow r P (e P)))) =
            cproduct t (\P. c P pow e P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:(A->bool)->bool`; `e:(A->bool)->num`]
    DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = ideal_product r t (\P:A->bool. ideal_pow r P (e P))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `{Q | prime_ideal r Q /\ ~(Q = {ring_0 r}) /\ J SUBSET Q} =
    {P:A->bool | P IN t /\ ~(e P = 0)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `Q:A->bool` THEN
    ASM_CASES_TAC `prime_ideal r (Q:A->bool) /\ ~(Q = {ring_0 r})` THENL
     [MP_TAC(ISPECL [`r:A ring`; `Q:A->bool`; `J:A->bool`]
        IDEAL_VALUATION_EQ_0) THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cproduct {P:A->bool | P IN t /\ ~(e P = 0)} (\P. c P pow e P)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `prime_ideal r (P:A->bool) /\ ~(P = {ring_0 r})`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[]];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CPRODUCT_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(e:(A->bool)->num) P = 0` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[complex_pow]]]);;

(* ------------------------------------------------------------------------- *)
(* The Euler product: the unordered product over the nonzero primes of the   *)
(* factors 1 / (1 - w P * N(P)^-s) is the Dirichlet series of w.             *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_IDEAL_WEIGHT_EULER_PRODUCT =
  let tail = prove
   (`!g:num->real.
          real_summable (from 1) g
          ==> ((\n. real_infsum (from (n + 1)) g) ---> &0) sequentially`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM REAL_SUMS_INFSUM]) THEN
    ABBREV_TAC `L = real_infsum (from 1) (g:num->real)` THEN DISCH_TAC THEN
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\n. L - sum(1..n) (g:num->real)` THEN CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
      MP_TAC(ISPECL [`g:num->real`; `L:real`; `1`; `n + 1`]
        REAL_SUMS_OFFSET) THEN
      ASM_REWRITE_TAC[ARITH_RULE `(n + 1) - 1 = n`] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
      SUBST1_TAC(REAL_ARITH `&0 = (L:real) - L`) THEN
      MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THEN
      ASM_REWRITE_TAC[GSYM REAL_SERIES_FROM]]) in
  prove
   (`!(k:A ring) (w:(A->bool)->complex) s.
          number_field k /\ &1 < Re s /\
          (!j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k})
               ==> norm(w j) <= &1) /\
          (!t e. FINITE t /\
                 (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 k}))
                 ==> w(ideal_product (ring_of_integers k) t
                        (\P. ideal_pow (ring_of_integers k) P (e P))) =
                     cproduct t (\P. w P pow e P))
          ==> ((\P. inv(Cx(&1) -
                        w P * inv(Cx(&(ideal_norm (ring_of_integers k) P))
                                  cpow s)))
               family_products
               infsum (from 1)
                 (\m. vsum {j | ring_ideal (ring_of_integers k) j /\
                                ~(j = {ring_0 k}) /\
                                ideal_norm (ring_of_integers k) j = m} w /
                      Cx(&m) cpow s))
              {P | prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k})}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[family_products; dist] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPEC
     `\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                      ~(j = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) (j:A->bool) = m}) /
          &m rpow Re s` tail) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IDEAL_DIRICHLET_SUMMABLE] THEN
    REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ideal_norm (ring_of_integers k) (P:A->bool) <= N}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
       `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) (j:A->bool) <= N}` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[PRIME_IMP_RING_IDEAL];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:(A->bool)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!P:A->bool. P IN t ==> prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k})`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `t SUBSET {P:A->bool | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k})}` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC
     `real_infsum (from (N + 1))
       (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                        ~(j = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) (j:A->bool) = m}) /
            &m rpow Re s)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NUMBER_FIELD_IDEAL_WEIGHT_EULER_PRODUCT_BOUND THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        UNDISCH_TAC
         `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ideal_norm (ring_of_integers k) (P:A->bool) <= N}
          SUBSET t` THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC(REAL_ARITH `abs(b:real) < e ==> b < e`) THEN
      FIRST_X_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* An unordered product over a set s is also the product over every larger   *)
(* set on which the new factors are 1.                                       *)
(* ------------------------------------------------------------------------- *)

let FAMILY_PRODUCTS_SUPERSET = prove
 (`!s t (f:A->complex) z.
        (f family_products z) s /\ s SUBSET t /\
        (!x. x IN t /\ ~(x IN s) ==> f x = Cx(&1))
        ==> (f family_products z) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_products] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t0:A->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `cproduct u (f:A->complex) = cproduct (u INTER s) f`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_SUPERSET THEN ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_INTER] THEN
  ASM SET_TAC[]);;

(* ========================================================================= *)
(* PART 2. The Gaussian integral over the infinite adeles.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Over a field without real embeddings the chosen embeddings of the         *)
(* infinite places are a set of representatives of the complex embeddings    *)
(* modulo conjugation.                                                       *)
(* ------------------------------------------------------------------------- *)

let INFINITE_PLACE_EMBEDDING_REPRESENTATIVES = prove
 (`!k:A ring.
        number_field k /\ real_embeddings k = {}
        ==> FINITE(IMAGE (infinite_place_embedding k) (infinite_places k)) /\
            CARD(IMAGE (infinite_place_embedding k) (infinite_places k)) =
            CARD(infinite_places k) /\
            IMAGE (infinite_place_embedding k) (infinite_places k) SUBSET
            complex_embeddings k /\
            (!g. g IN IMAGE (infinite_place_embedding k) (infinite_places k)
                 ==> ~(RESTRICTION (ring_carrier k) (cnj o g) IN
                       IMAGE (infinite_place_embedding k)
                             (infinite_places k))) /\
            (!g. g IN complex_embeddings k
                 ==> g IN IMAGE (infinite_place_embedding k)
                                (infinite_places k) \/
                     RESTRICTION (ring_carrier k) (cnj o g) IN
                     IMAGE (infinite_place_embedding k) (infinite_places k))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> infinite_place_embedding k v IN complex_embeddings k /\
            (\x. norm(infinite_place_embedding k v x)) = v`
  ASSUME_TAC THENL [REWRITE_TAC[INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INFINITE_PLACES] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
    MAP_EVERY X_GEN_TAC [`v:A->real`; `v':A->real`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `v:A->real`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v':A->real`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `v':A->real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `v':A->real = v` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) v`;
                     `infinite_place_embedding (k:A ring) v'`]
        COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier k
          ==> real(infinite_place_embedding (k:A ring) v x)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_CNJ] THEN
      UNDISCH_TAC
       `RESTRICTION (ring_carrier k)
          (cnj o infinite_place_embedding (k:A ring) v) =
        infinite_place_embedding k v` THEN
      DISCH_THEN(MP_TAC o C AP_THM `x:A`) THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM];
      ALL_TAC] THEN
    UNDISCH_TAC `real_embeddings (k:A ring) = {}` THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; real_embeddings; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `infinite_place_embedding (k:A ring) v`) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`]
      INFINITE_PLACE_EMBEDDING_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\x. norm((g:A->complex) x)) IN infinite_places k`
    MP_TAC THENL
     [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
      EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Complex powers of a finite product of nonnegative reals.                  *)
(* ------------------------------------------------------------------------- *)

let CPOW_PRODUCT_NONNEG = prove
 (`!(s:K->bool) (f:K->real) z.
        FINITE s /\ (!i. i IN s ==> &0 <= f i)
        ==> Cx(product s f) cpow z = cproduct s (\i. Cx(f i) cpow z)`,
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[PRODUCT_CLAUSES; CPRODUCT_CLAUSES; CPOW_1; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[CX_MUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CPOW_MUL_REAL o lhand o snd) THEN
  REWRITE_TAC[REAL_CX; RE_CX] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_POS_LE]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integral over C of exp(-2 pi |z|^2) |z|^(2 s - 2), in polar           *)
(* coordinates a Gamma integral.                                             *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_GAUSSIAN_NORM_POWER_INTEGRAL = prove
 (`!s. &0 < Re s
       ==> (\z:complex. cexp(--Cx(&2 * pi * norm z pow 2)) *
                        Cx(norm z) cpow (Cx(&2) * s - Cx(&2)))
           absolutely_integrable_on (:complex) /\
           integral (:complex)
            (\z. cexp(--Cx(&2 * pi * norm z pow 2)) *
                 Cx(norm z) cpow (Cx(&2) * s - Cx(&2))) =
           Cx pi * Cx(&2 * pi) cpow (--s) * cgamma s`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&2 * pi`; `s:complex`] COMPLEX_GAUSS_MELLIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[GSYM REAL_MUL_ASSOC]) THEN
  SUBGOAL_THEN
   `!t:real^1. t IN {t:real^1 | &0 < drop t}
      ==> drop t % (cexp(--Cx(&2 * pi * drop t pow 2)) *
                    Cx(drop t) cpow (Cx(&2) * s - Cx(&2))) =
          Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
          cexp(--Cx(&2 * pi * drop t pow 2))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`0`; `s:complex`; `cexp(--Cx(&2 * pi * drop t pow 2))`;
                   `drop(t:real^1)`] COMPLEX_TEST_RADIAL_POINT) THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID;
                    REAL_ARITH `&0 / &2 = &0`; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\t:real^1. cexp(--Cx(&2 * pi * drop t pow 2)) *
               Cx(drop t) cpow (Cx(&2) * s - Cx(&2))` COMPLEX_RADIAL_INTEGRAL)
  THEN REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
      EXISTS_TAC `\t:real^1. Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
                             cexp(--Cx(&2 * pi * drop t pow 2))` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      REWRITE_TAC[CPOW_DROP_CONTINUOUS_ON_POS] THEN
      ONCE_REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN REWRITE_TAC[o_DEF; CX_MUL; CX_POW]
      THEN MATCH_MP_TAC CONTINUOUS_ON_NEG THEN
      REPEAT(MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
             REWRITE_TAC[CONTINUOUS_ON_CONST]) THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
      EXISTS_TAC `\t:real^1. Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
                             cexp(--Cx(&2 * pi * drop t pow 2))` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `integral {t:real^1 | &0 < drop t}
     (\t. drop t % (cexp(--Cx(&2 * pi * drop t pow 2)) *
                    Cx(drop t) cpow (Cx(&2) * s - Cx(&2)))) =
    integral {t:real^1 | &0 < drop t}
     (\t. Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
          cexp(--Cx(&2 * pi * drop t pow 2)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL; CPOW_NEG; CX_MUL] THEN
  SUBGOAL_THEN `~((Cx(&2) * Cx pi) cpow s = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CPOW_EQ_0; GSYM CX_MUL; CX_INJ] THEN
    MP_TAC PI_POS THEN REAL_ARITH_TAC;
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* For a set R of representatives of the complex embeddings modulo           *)
(* conjugation and an infinite adele z, the sum of the |z_e|^2 and the       *)
(* product of the |z_e| over all embeddings in terms of R.                   *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_REPRESENTATIVES_SUM_PRODUCT = prove
 (`!(k:A ring) R z.
        FINITE R /\ R SUBSET complex_embeddings k /\
        (!g. g IN R ==> ~(RESTRICTION (ring_carrier k) (cnj o g) IN R)) /\
        (!g. g IN complex_embeddings k
             ==> g IN R \/ RESTRICTION (ring_carrier k) (cnj o g) IN R) /\
        z IN ring_carrier(infinite_adele_ring k)
        ==> sum (complex_embeddings k) (\e. norm(z e) pow 2) =
            sum R (\g. &2 * norm(z g) pow 2) /\
            infinite_idele_norm k z = product R (\g. norm(z g) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `c = \g:A->complex. RESTRICTION (ring_carrier (k:A ring)) (cnj o g)` THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> (c:(A->complex)->(A->complex)) g IN complex_embeddings k /\
            c(c g) = g /\
            (z:(A->complex)->complex)(c g) = cnj(z g)`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ;
                 INFINITE_ADELE_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g. g IN R ==> ~((c:(A->complex)->(A->complex)) g IN R)) /\
    (!g. g IN complex_embeddings k ==> g IN R \/ c g IN R)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_embeddings (k:A ring) = R UNION IMAGE c R /\
    DISJOINT R (IMAGE (c:(A->complex)->(A->complex)) R) /\
    (!x y. x IN R /\ y IN R /\ c x = c y ==> x = y)`
  (CONJUNCTS_THEN2 (LABEL_TAC "eq")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj"))) THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; DISJOINT; IN_INTER;
                NOT_IN_EMPTY] THEN
    REPEAT CONJ_TAC THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[infinite_idele_norm] THEN REMOVE_THEN "eq" SUBST1_TAC THEN
  REMOVE_THEN "inj" (fun inj ->
    ASM_SIMP_TAC[SUM_UNION; PRODUCT_UNION; FINITE_IMAGE] THEN
    REWRITE_TAC[MATCH_MP SUM_IMAGE inj; MATCH_MP PRODUCT_IMAGE inj]) THEN
  REWRITE_TAC[o_DEF] THEN ASM_SIMP_TAC[GSYM SUM_ADD; GSYM PRODUCT_MUL] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SUM_EQ; MATCH_MP_TAC PRODUCT_EQ] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  (SUBGOAL_THEN `(g:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
    [ASM_SMT_TAC[SUBSET]; ALL_TAC]) THEN
  ASM_SIMP_TAC[COMPLEX_NORM_CNJ] THEN REWRITE_TAC[REAL_POW_2] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral of exp(-pi sum_e |z_e|^2) * |z|^(s-1) for an additive Haar   *)
(* measure of the infinite adeles of a field without real embeddings.        *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_GAUSSIAN_NORM_INTEGRAL = prove
 (`!(k:A ring) (ma:((A->complex)->complex)measure_space).
        number_field k /\ real_embeddings k = {} /\
        haar_measure (ring_additive_group(infinite_adele_ring k))
                     (infinite_adele_topology k) ma
        ==> ?a. &0 < a /\
                !s. &0 < Re s
                    ==> measure_integrable ma
                         (\z. Cx(exp(--pi * sum (complex_embeddings k)
                                               (\e. norm(z e) pow 2))) *
                              Cx(infinite_idele_norm k z) cpow
                              (s - Cx(&1))) /\
                        measure_integral ma
                         (\z. Cx(exp(--pi * sum (complex_embeddings k)
                                               (\e. norm(z e) pow 2))) *
                              Cx(infinite_idele_norm k z) cpow
                              (s - Cx(&1))) =
                        Cx a * (Cx(&2 * pi) cpow (--s) * cgamma s) pow
                               CARD(infinite_places k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` INFINITE_PLACE_EMBEDDING_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `R = IMAGE (infinite_place_embedding (k:A ring)) (infinite_places k)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `R:(A->complex)->bool`]
    TWYL_INFINITE_ADELE_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:(A->complex)->bool`;
    `\g:A->complex. ring_additive_group complex_ring`;
    `\g:A->complex. (euclidean:complex topology)`;
    `\g:A->complex.
        measure_scale (&2) (lebesgue_measure:complex measure_space)`]
   TWYL_HAAR_PRODUCT_INTEGRAL) THEN
  ASM_REWRITE_TAC[TWYL_COMPLEX_HAAR; SECOND_COUNTABLE_EUCLIDEAN] THEN
  ABBREV_TAC
   `pg = product_group (R:(A->complex)->bool)
           (\g. ring_additive_group complex_ring)` THEN
  ABBREV_TAC
   `pt = product_topology (R:(A->complex)->bool)
           (\g. (euclidean:complex topology))` THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:((A->complex)->complex)measure_space`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P"))) THEN
  MP_TAC(ISPECL
   [`ring_additive_group (infinite_adele_ring (k:A ring))`;
    `pg:((A->complex)->complex)group`;
    `infinite_adele_topology (k:A ring)`;
    `pt:((A->complex)->complex)topology`;
    `\z:(A->complex)->complex. RESTRICTION (R:(A->complex)->bool) z`;
    `ma:((A->complex)->complex)measure_space`]
   HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `second_countable (pt:((A->complex)->complex)topology)`
  ASSUME_TAC THENL
   [EXPAND_TAC "pt" THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; SECOND_COUNTABLE_EUCLIDEAN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`pg:((A->complex)->complex)group`;
    `pt:((A->complex)->complex)topology`;
    `mm:((A->complex)->complex)measure_space`;
    `pushforward_measure
       (\z:(A->complex)->complex. RESTRICTION (R:(A->complex)->bool) z)
       (group_carrier (pg:((A->complex)->complex)group))
       (ma:((A->complex)->complex)measure_space)`]
   (INST_TYPE [`:2`,`:N`] TWYL_HAAR_INTEGRAL_MULTIPLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A"))) THEN
  EXISTS_TAC `a * (&2 * pi) pow CARD(infinite_places (k:A ring))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LT THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `s:complex` COMPLEX_GAUSSIAN_NORM_POWER_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fl = \w:complex. cexp(--Cx(&2 * pi * norm w pow 2)) *
                     Cx(norm w) cpow (Cx(&2) * s - Cx(&2))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_integrable
      (measure_scale (&2) (lebesgue_measure:complex measure_space))
      (fl:complex->complex) /\
    measure_integral
      (measure_scale (&2) (lebesgue_measure:complex measure_space)) fl =
    Cx(&2 * pi) * Cx(&2 * pi) cpow (--s) * cgamma s`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[MEASURE_INTEGRAL_MEASURE_SCALE; REAL_ARITH `&0 < &2`] THEN
    ASM_SIMP_TAC[MEASURE_INTEGRABLE_LEBESGUE; MEASURE_INTEGRAL_LEBESGUE] THEN
    REWRITE_TAC[COMPLEX_CMUL; CX_MUL; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ma:((A->complex)->complex)measure_space`;
    `\z:(A->complex)->complex.
        Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e. norm(z e) pow 2))) *
        Cx(infinite_idele_norm k z) cpow (s - Cx(&1))`;
    `(\x:(A->complex)->complex.
        cproduct R (\i. (fl:complex->complex) (x i))) o
     (\z:(A->complex)->complex. RESTRICTION (R:(A->complex)->bool) z)`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`ring_additive_group (infinite_adele_ring (k:A ring))`;
      `infinite_adele_topology (k:A ring)`;
      `ma:((A->complex)->complex)measure_space`]
     TWYL_HAAR_MEASURE_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; o_THM] THEN
    X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `R:(A->complex)->bool`;
                   `z:(A->complex)->complex`]
      INFINITE_ADELE_REPRESENTATIVES_SUM_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    TRANS_TAC EQ_TRANS
     `cproduct R
       (\g:A->complex.
          cexp(--Cx(&2 * pi * norm((z:(A->complex)->complex) g) pow 2)) *
          Cx(norm(z g)) cpow (Cx(&2) * s - Cx(&2)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CPRODUCT_MUL] THEN BINOP_TAC THENL
       [REWRITE_TAC[CX_EXP; GSYM SUM_LMUL] THEN
        ASM_SIMP_TAC[GSYM VSUM_CX; CEXP_VSUM] THEN
        MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `g:A->complex` THEN
        DISCH_TAC THEN REWRITE_TAC[GSYM CX_NEG] THEN
        AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        MP_TAC(ISPECL
         [`R:(A->complex)->bool`;
          `\g:A->complex. norm((z:(A->complex)->complex) g) pow 2`;
          `s - Cx(&1)`] CPOW_PRODUCT_NONNEG) THEN
        ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
        DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `g:A->complex` THEN
        DISCH_TAC THEN REWRITE_TAC[CX_POW; COMPLEX_POW_2] THEN
        SIMP_TAC[CPOW_MUL_REAL; REAL_CX; RE_CX; NORM_POS_LE;
                 GSYM CPOW_ADD] THEN
        AP_TERM_TAC THEN CONV_TAC COMPLEX_RING];
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `g:A->complex` THEN
      DISCH_TAC THEN EXPAND_TAC "fl" THEN ASM_REWRITE_TAC[RESTRICTION]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL
   [`\z:(A->complex)->complex. RESTRICTION (R:(A->complex)->bool) z`;
    `group_carrier (pg:((A->complex)->complex)group)`;
    `ma:((A->complex)->complex)measure_space`;
    `\x:(A->complex)->complex.
        cproduct R (\i. (fl:complex->complex) (x i))`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`ring_additive_group (infinite_adele_ring (k:A ring))`;
      `infinite_adele_topology (k:A ring)`;
      `ma:((A->complex)->complex)measure_space`]
     TWYL_HAAR_MEASURE_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `group_isomorphism
       (ring_additive_group (infinite_adele_ring (k:A ring)),
        pg:((A->complex)->complex)group)
       (\z. RESTRICTION R z)` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
  REMOVE_THEN "A" (fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "P" (MP_TAC o SPEC `\g:A->complex. (fl:complex->complex)`) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CPRODUCT_CONST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL; COMPLEX_POW_MUL; CX_MUL; CX_POW;
                  COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The function exp(-pi sum_e |z_e|^2) * |z|^s is continuous on the infinite *)
(* ideles.                                                                   *)
(* ------------------------------------------------------------------------- *)

let INFINITE_IDELE_GAUSSIAN_NORM_CPOW_CONTINUOUS = prove
 (`!(k:A ring) s.
        number_field k
        ==> continuous_map (infinite_idele_topology k,euclidean)
             (\z. Cx(exp(--pi * sum (complex_embeddings k)
                                   (\e. norm(z e) pow 2))) *
                  Cx(infinite_idele_norm k z) cpow s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\z:(A->complex)->complex.
        cexp(Cx(--pi * sum (complex_embeddings (k:A ring))
                           (\e. norm(z e) pow 2))) *
        cexp(s * Cx(log(infinite_idele_norm k z)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:(A->complex)->complex`]
      INFINITE_IDELE_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG; CX_EXP];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_CEXP THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
    MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
    REWRITE_TAC[infinite_idele_topology] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_ADELE_EVAL];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
    MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_LOG THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_IDELE_NORM; ETA_AX] THEN
    REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[INFINITE_IDELE_NORM_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The integral of exp(-pi sum_e |z_e|^2) * |z|^s over the ideles with unit  *)
(* finite part, as a function of the infinite part.                          *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_EMPTY_GAUSSIAN_NORM_INTEGRAL = prove
 (`!(k:A ring) (mi:(tge_ad)measure_space).
        number_field k /\ real_embeddings k = {} /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi
        ==> ?c. &0 < c /\
                !s. &0 < Re s
                    ==> measure_integrable (s_part_measure k {} mi)
                         (\a. Cx(exp(--pi * sum (complex_embeddings k)
                                               (\e. norm(FST a e) pow 2))) *
                              Cx(infinite_idele_norm k (FST a)) cpow s) /\
                        measure_integral (s_part_measure k {} mi)
                         (\a. Cx(exp(--pi * sum (complex_embeddings k)
                                               (\e. norm(FST a e) pow 2))) *
                              Cx(infinite_idele_norm k (FST a)) cpow s) =
                        Cx c * (Cx(&2 * pi) cpow (--s) * cgamma s) pow
                               CARD(infinite_places k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` INFINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `ma:((A->complex)->complex)measure_space`) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:(tge_ad)measure_space`;
                 `ma:((A->complex)->complex)measure_space`]
    S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "D"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `ma:((A->complex)->complex)measure_space`]
    INFINITE_ADELE_GAUSSIAN_NORM_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "I"))) THEN
  EXISTS_TAC `C * a:real` THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  REMOVE_THEN "I" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `G = \z:(A->complex)->complex.
          Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                            (\e. norm(z e) pow 2))) *
          Cx(infinite_idele_norm k z) cpow s` THEN
  ABBREV_TAC
   `H = \z:(A->complex)->complex.
          Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                            (\e. norm(z e) pow 2))) *
          Cx(infinite_idele_norm k z) cpow (s - Cx(&1))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\a:tge_ad.
        Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e. norm(FST a e) pow 2))) *
        Cx(infinite_idele_norm k (FST a)) cpow s) =
    (\a. (G:((A->complex)->complex)->complex) (FST a))`
  SUBST1_TAC THENL [EXPAND_TAC "G" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. (H:((A->complex)->complex)->complex) z =
        Cx(inv(infinite_idele_norm (k:A ring) z)) * G z`
  (LABEL_TAC "hg") THENL
   [X_GEN_TAC `z:(A->complex)->complex` THEN
    MAP_EVERY EXPAND_TAC ["G"; "H"] THEN REWRITE_TAC[cpow; CX_INJ] THEN
    ASM_CASES_TAC `infinite_idele_norm (k:A ring) z = &0` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB; CEXP_SUB; COMPLEX_MUL_LID; CX_INV] THEN
    ASM_SIMP_TAC[CEXP_CLOG; CX_INJ] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (infinite_idele_topology (k:A ring),euclidean)
      (G:((A->complex)->complex)->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    MATCH_MP_TAC INFINITE_IDELE_GAUSSIAN_NORM_CPOW_CONTINUOUS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `borel_measurable_map (infinite_idele_topology (k:A ring),euclidean)
      (lift o (\z. Re((G:((A->complex)->complex)->complex) z))) /\
    borel_measurable_map (infinite_idele_topology k,euclidean)
      (lift o (\z. Im(G z)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RE_DEF; IM_DEF] THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `euclideanreal` THEN
    REWRITE_TAC[CONTINUOUS_MAP_LIFT] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. Re((G:((A->complex)->complex)->complex) z) *
         inv(infinite_idele_norm (k:A ring) z)) =
    (\z. Re((H:((A->complex)->complex)->complex) z)) /\
    (\z. Im(G z) * inv(infinite_idele_norm k z)) = (\z. Im(H z))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; RE_MUL_CX; IM_MUL_CX] THEN
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "hg" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`ma:((A->complex)->complex)measure_space`;
                 `H:((A->complex)->complex)->complex`]
    MEASURE_INTEGRAL_RE_IM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o SYM)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MEASURE_INTEGRABLE_COMPLEX]) THEN
  REMOVE_THEN "D" (fun d ->
    MP_TAC(SPEC `\z. Re((G:((A->complex)->complex)->complex) z)` d) THEN
    MP_TAC(SPEC `\z. Im((G:((A->complex)->complex)->complex) z)` d)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[MEASURE_INTEGRABLE_COMPLEX] THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`s_part_measure (k:A ring) {} mi`;
                 `\a:tge_ad. (G:((A->complex)->complex)->complex) (FST a)`]
    MEASURE_INTEGRAL_RE_IM) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[COMPLEX_EQ] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[RE_MUL_CX; IM_MUL_CX; REAL_MUL_ASSOC]);;

(* ========================================================================= *)
(* PART 3. Hecke characters on the infinite ideles and on the congruence     *)
(* units of the conductor.                                                   *)
(* ========================================================================= *)

let TGE_RING_1 = prove
 (`!r (y:A). y IN ring_carrier r
             ==> ring_sub r (ring_add r (ring_1 r) y) (ring_1 r) = y`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A Hecke character of finite order over a field without real embeddings    *)
(* is 1 on the ideles with finite part 1: these are n-th powers.             *)
(* ------------------------------------------------------------------------- *)

let FINITE_ORDER_HECKE_CHARACTER_INFINITE_TRIVIAL = prove
 (`!(k:A ring) (om:tge_ad->complex) z.
        number_field k /\ real_embeddings k = {} /\
        finite_order_hecke_character k om /\
        ring_unit (infinite_adele_ring k) z
        ==> om(z,ring_1(finite_adele_ring(ring_of_integers k))) = Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_order_hecke_character] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:(A->complex)->complex`]
    TLVL_INFINITE_IDELE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `fa1:tge_fa = ring_1(finite_adele_ring(ring_of_integers (k:A ring)))` THEN
  SUBGOAL_THEN
   `!m. group_pow (unit_group(adele_ring (k:A ring))) (w,fa1:tge_fa) m =
        (RESTRICTION (complex_embeddings k) (\g. w g pow m),fa1)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; UNIT_GROUP] THEN
    EXPAND_TAC "fa1" THEN
    REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING; complex_pow] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[PAIR_EQ; INFINITE_ADELE_RING] THEN
    SIMP_TAC[RING_MUL_LID; RING_1] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (complex_embeddings (k:A ring))
      (\g. (w:(A->complex)->complex) g pow n) = z`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `g:A->complex` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:(A->complex)->complex`]
      INFINITE_ADELE_EXTENSIONAL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:(A->complex)->complex,fa1:tge_fa) IN
    group_carrier(unit_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING] THEN
    EXPAND_TAC "fa1" THEN ASM_REWRITE_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`;
                 `unit_group complex_ring`; `om:tge_ad->complex`]
    GROUP_HOMOMORPHISM_POW) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[hecke_character]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(w:(A->complex)->complex),(fa1:tge_fa)`; `n:num`]) THEN
  ASM_REWRITE_TAC[GROUP_POW_UNIT_GROUP_COMPLEX_RING] THEN
  DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A unit finite adele 1 + d z with z integral and valuation 0 at P has its  *)
(* component at P in U_P^(n) for every n up to the valuation of d at P.      *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_CONGRUENCE_HIGHER_UNITS = prove
 (`!(r:A ring) P n (d:tge_fa) z.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_unit (finite_adele_ring r) d /\
        z IN integral_finite_adeles r /\
        ring_unit (finite_adele_ring r)
          (ring_add (finite_adele_ring r) (ring_1(finite_adele_ring r))
                    (ring_mul (finite_adele_ring r) d z)) /\
        finite_adele_valuation r P
          (ring_add (finite_adele_ring r) (ring_1(finite_adele_ring r))
                    (ring_mul (finite_adele_ring r) d z)) = &0 /\
        &n <= finite_adele_valuation r P d
        ==> ring_add (finite_adele_ring r) (ring_1(finite_adele_ring r))
                     (ring_mul (finite_adele_ring r) d z) P IN
            higher_units_at r P n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:tge_fa) IN ring_carrier(finite_adele_ring r) /\
    (d:tge_fa) IN ring_carrier(finite_adele_ring r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`finite_adele_ring (r:A ring)`;
                 `ring_mul (finite_adele_ring r) (d:tge_fa) z`]
    TGE_RING_1) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  ABBREV_TAC
   `x:tge_fa =
    ring_add (finite_adele_ring r) (ring_1(finite_adele_ring r))
             (ring_mul (finite_adele_ring r) d z)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `n:num`; `x:tge_fa`]
    HIGHER_UNITS_AT_FINITE_ADELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_CASES_TAC
   `(z:tge_fa) P = ring_0(fraction_ring(adic_completion_ring r P))`
  THENL
   [DISJ1_TAC THEN EXPAND_TAC "x" THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL] THEN
    SUBGOAL_THEN
     `(d:tge_fa) P IN ring_carrier(fraction_ring(adic_completion_ring r P))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ADELICGL2_FINITE_ADELE_EVAL THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_1]];
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `d:tge_fa`; `z:tge_fa`]
      FINITE_ADELE_VALUATION_MUL) THEN
    ASM_SIMP_TAC[FINITE_IDELE_COMPONENT_NONZERO] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `z:tge_fa`]
      FINITE_ADELE_VALUATION_INTEGRAL_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&n <= finite_adele_valuation r P (d:tge_fa)` THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A character of the ideles is 1 at an idele with infinite part 1 whose     *)
(* components outside a finite set of primes are 1 and whose components at   *)
(* these primes are killed by the local characters.                          *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_TRIVIAL_LOCAL_FINITE_SUPPORT = prove
 (`!(k:A ring) (chi:tge_ad->complex) fs w.
        number_field k /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        FINITE fs /\
        (!P. P IN fs
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 hecke_local_character k chi P (SND w P) = Cx(&1)) /\
        ring_unit (adele_ring k) w /\
        FST w = ring_1(infinite_adele_ring k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN fs)
             ==> SND w P =
                 ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)))
        ==> chi w = Cx(&1)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `chi:tge_ad->complex`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] o
    REWRITE_RULE[group_homomorphism; UNIT_GROUP_COMPLEX_RING]) THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`a:(A->complex)->complex`; `b:tge_fa`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; adele_ring;
                    RING_UNIT_PROD_RING; RING_UNIT_FINITE_ADELE_RING;
                    IN_CARTESIAN_PRODUCT; EXTENSIONAL; SND] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:(A->complex)->complex,b:tge_fa) = ring_1(adele_ring k)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING; PAIR_EQ] THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Q:A->bool`; `s:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`a:(A->complex)->complex`; `b:tge_fa`] THEN
  REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT; DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "bs")) THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  DISCH_THEN(LABEL_TAC "out") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(ring_1(infinite_adele_ring(k:A ring)),b:tge_fa)`;
    `{Q:A->bool}`] UNIT_IDELE_SPLIT_AT_PLACES) THEN
  ASM_SIMP_TAC[FST; SND; IN_SING] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM hecke_local_character] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
  USE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THENL
   [USE_THEN "bs" (MP_TAC o SPEC `P:A->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(P:A->bool = Q)` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[];
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "out" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A Hecke character is 1 on the unit ideles with infinite part 1 that are   *)
(* congruent to 1 modulo a finite idele d whose valuations are the conductor *)
(* exponents of the character.                                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_CONDUCTOR_TRIVIAL = prove
 (`!(k:A ring) (om:tge_ad->complex) (d:tge_fa) w.
        number_field k /\ hecke_character k om /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> finite_adele_valuation (ring_of_integers k) P d =
                 &(local_character_conductor (ring_of_integers k) P
                     (hecke_local_character k om P))) /\
        w IN {u | u IN unit_ideles_outside k {} /\
                  ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      SND u =
                      ring_add (finite_adele_ring(ring_of_integers k))
                       (ring_1(finite_adele_ring(ring_of_integers k)))
                       (ring_mul (finite_adele_ring(ring_of_integers k))
                          d z)} /\
        FST w = ring_1(infinite_adele_ring k)
        ==> om w = Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:tge_ad`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:tge_ad`] ADELE_RING_UNIT_SND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `ring_add (finite_adele_ring(ring_of_integers (k:A ring)))
      (ring_1(finite_adele_ring(ring_of_integers k)))
      (ring_mul (finite_adele_ring(ring_of_integers k)) (d:tge_fa) z)`]
    FINITE_ADELE_VALUATION_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `om:tge_ad->complex`]
    HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `om:tge_ad->complex`]
    HECKE_CHARACTER_FINITELY_RAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:tge_ad`;
    `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
          ~(P = {ring_0 k}) /\ ~hecke_unramified_at k om P}`]
   UNIT_IDELES_OUTSIDE_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `w1:tge_ad =
    (FST(w:tge_ad),
     RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})}
      (\P. if P IN {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\ ~hecke_unramified_at k om P}
           then ring_1(fraction_ring(adic_completion_ring
                                      (ring_of_integers k) P))
           else SND (w:tge_ad) P))` THEN
  ABBREV_TAC
   `w2:tge_ad =
    (ring_1(infinite_adele_ring (k:A ring)),
     RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})}
      (\P. if P IN {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\ ~hecke_unramified_at k om P}
           then SND (w:tge_ad) P
           else ring_1(fraction_ring(adic_completion_ring
                                      (ring_of_integers k) P))))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (w1:tge_ad) /\
    ring_unit (adele_ring k) (w2:tge_ad)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `(om:tge_ad->complex) w = om(w1:tge_ad) * om(w2:tge_ad)`
  SUBST1_TAC THENL
   [UNDISCH_THEN `ring_mul (adele_ring (k:A ring)) (w1:tge_ad) w2 = w`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `om:tge_ad->complex`] RSZT_HECKE_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(om:tge_ad->complex) (w1:tge_ad) = Cx(&1) /\ om(w2:tge_ad) = Cx(&1)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
            ~(P = {ring_0 k}) /\ ~hecke_unramified_at k om P}`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MESON_TAC[];
      EXPAND_TAC "w1" THEN ASM_REWRITE_TAC[FST];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN EXPAND_TAC "w1" THEN
      ASM_REWRITE_TAC[SND; RESTRICTION; IN_ELIM_THM]];
    MATCH_MP_TAC HECKE_CHARACTER_TRIVIAL_LOCAL_FINITE_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
            ~(P = {ring_0 k}) /\ ~hecke_unramified_at k om P}`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "w2" THEN
      ASM_REWRITE_TAC[SND; RESTRICTION; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`k:A ring`; `om:tge_ad->complex`; `m:A->bool`;
                     `P:A->bool`] HECKE_ADMITS_MODULUS_CONDUCTOR) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      MATCH_MP_TAC FINITE_ADELE_CONGRUENCE_HIGHER_UNITS THEN
      ASM_SIMP_TAC[INT_LE_REFL];
      EXPAND_TAC "w2" THEN REWRITE_TAC[FST];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN EXPAND_TAC "w2" THEN
      ASM_REWRITE_TAC[SND; RESTRICTION; IN_ELIM_THM]]]);;

(* ========================================================================= *)
(* PART 4. The zeta integral of the standard function.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A finite idele d whose valuations are the conductor exponents of a Hecke  *)
(* character: d is integral, the primes of d are finitely many, and they are *)
(* the primes where the character is ramified.                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_CONDUCTOR_IDELE_PRIMES = prove
 (`!(k:A ring) (om:tge_ad->complex) (d:tge_fa).
        number_field k /\ hecke_character k om /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> finite_adele_valuation (ring_of_integers k) P d =
                 &(local_character_conductor (ring_of_integers k) P
                     (hecke_local_character k om P)))
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        &0 < finite_adele_valuation (ring_of_integers k)
                               P d} /\
            d IN integral_finite_adeles(ring_of_integers k) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> (&0 < finite_adele_valuation (ring_of_integers k) P d <=>
                      ~hecke_unramified_at k om P)) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(&0 < finite_adele_valuation (ring_of_integers k) P d)
                 ==> finite_adele_valuation (ring_of_integers k) P d = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `{}:(A->bool)->bool`;
      `(ring_1(infinite_adele_ring (k:A ring)),(d:tge_fa))`]
     RSZT_OUTP_FINITE) THEN
    ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1;
                    NOT_IN_EMPTY; SND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    MATCH_MP_TAC INTEGRAL_FINITE_ADELES_NONNEG_VALUATION THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; INT_POS];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INT_OF_NUM_LT] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      DISCH_THEN(MP_TAC o MATCH_MP
        LOCAL_CHARACTER_CONDUCTOR_EQ_ZERO_OF_HECKE_UNRAMIFIED) THEN
      ASM_ARITH_TAC;
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[ARITH_RULE `~(0 < n) <=> n = 0`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `om:tge_ad->complex`]
        HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `om:tge_ad->complex`; `m:A->bool`;
                     `P:A->bool`] HECKE_ADMITS_MODULUS_CONDUCTOR) THEN
      ASM_REWRITE_TAC[hecke_unramified_at] THEN SIMP_TAC[]];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC
     `local_character_conductor (ring_of_integers (k:A ring)) P
        (hecke_local_character k om P)` INT_POS) THEN
    UNDISCH_TAC
     `~(&0 < finite_adele_valuation (ring_of_integers (k:A ring)) P
              (d:tge_fa))` THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The zeta integral of the standard function against a Hecke character of   *)
(* finite order: integrable for Re s > 1, and a constant times Gamma factors *)
(* times the Euler product over the unramified primes.                       *)
(* ------------------------------------------------------------------------- *)

let TATE_ZETA_STANDARD_EULER_PRODUCT = prove
 (`!(k:A ring) mi (om:tge_ad->complex) (d:tge_fa).
        number_field k /\ real_embeddings k = {} /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        finite_order_hecke_character k om /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> finite_adele_valuation (ring_of_integers k) P d =
                 &(local_character_conductor (ring_of_integers k) P
                     (hecke_local_character k om P)))
        ==> ?c. &0 < c /\
                !s. &1 < Re s
                    ==> measure_integrable mi
                         (\x. (Cx(exp(--pi * sum (complex_embeddings k)
                                                 (\e. norm(FST x e) pow 2))) *
                               (if ?z. z IN integral_finite_adeles
                                             (ring_of_integers k) /\
                                       SND x =
                                       ring_add
                                        (finite_adele_ring(ring_of_integers k))
                                        (ring_1
                                          (finite_adele_ring
                                            (ring_of_integers k)))
                                        (ring_mul
                                          (finite_adele_ring
                                            (ring_of_integers k)) d z)
                                then Cx(&1) else Cx(&0))) *
                              om x * Cx(idele_norm k x) cpow s) /\
                        ?z. ((\P. inv(Cx(&1) -
                                      om(uniformizer_idele k P) *
                                      inv(Cx(&(ideal_norm (ring_of_integers k)
                                                          P)) cpow s)))
                             family_products z)
                            {P | prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 k}) /\
                                 hecke_unramified_at k om P} /\
                            measure_integral mi
                             (\x. (Cx(exp(--pi *
                                          sum (complex_embeddings k)
                                              (\e. norm(FST x e) pow 2))) *
                                   (if ?z. z IN integral_finite_adeles
                                                 (ring_of_integers k) /\
                                           SND x =
                                           ring_add
                                            (finite_adele_ring
                                              (ring_of_integers k))
                                            (ring_1
                                              (finite_adele_ring
                                                (ring_of_integers k)))
                                            (ring_mul
                                              (finite_adele_ring
                                                (ring_of_integers k)) d z)
                                    then Cx(&1) else Cx(&0))) *
                                  om x * Cx(idele_norm k x) cpow s) =
                            Cx c * (Cx(&2 * pi) cpow (--s) * cgamma s) pow
                                   CARD(infinite_places k) * z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_ORDER_HECKE_CHARACTER_UNITARY) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unitary_hecke_character]) THEN
  MP_TAC(ISPECL [`k:A ring`; `om:tge_ad->complex`; `d:tge_fa`]
    HECKE_CONDUCTOR_IDELE_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `sb = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
              ~(P = {ring_0 k}) /\
              &0 < finite_adele_valuation (ring_of_integers k) P
                     (d:tge_fa)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!P. P IN sb ==> prime_ideal (ring_of_integers (k:A ring)) P /\
                     ~(P = {ring_0 k})) /\
    (!P. P IN sb
         ==> &0 < finite_adele_valuation (ring_of_integers k) P (d:tge_fa)) /\
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(P IN sb)
         ==> finite_adele_valuation (ring_of_integers k) P d = &0) /\
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
         ==> (P IN sb <=> ~hecke_unramified_at k (om:tge_ad->complex) P))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sb" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:(tge_ad)measure_space`]
    S_PART_MEASURE_EMPTY_GAUSSIAN_NORM_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gam"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:(tge_ad)measure_space`;
                 `sb:(A->bool)->bool`; `d:tge_fa`] RSZT_SPART_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `cd = {u:tge_ad |
          u IN unit_ideles_outside k {} /\
          ?z. z IN integral_finite_adeles(ring_of_integers k) /\
              SND u =
              ring_add (finite_adele_ring(ring_of_integers k))
               (ring_1(finite_adele_ring(ring_of_integers k)))
               (ring_mul (finite_adele_ring(ring_of_integers k)) d z)}` THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cong"))) THEN
  EXISTS_TAC `inv(&n) * c0:real` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT];
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Re s` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "gam" (MP_TAC o SPEC `s:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `gm = (Cx(&2 * pi) cpow (--s) * cgamma s) pow
         CARD(infinite_places (k:A ring))` THEN
  ABBREV_TAC
   `h = \a:tge_ad.
          Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                            (\e. norm(FST a e) pow 2))) *
          Cx(infinite_idele_norm k (FST a)) cpow s` THEN
  STRIP_TAC THEN
  REMOVE_THEN "cong" (MP_TAC o SPEC `h:tge_ad->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = \a:tge_ad. if a IN cd then (h:tge_ad->complex)(idele_part_at k {} a)
                   else Cx(&0)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nint"))) THEN
  ABBREV_TAC
   `chi = \x:tge_ad. (om:tge_ad->complex) x *
                     Cx(idele_norm (k:A ring) x) cpow s` THEN
  SUBGOAL_THEN
   `(!x y. ring_unit (adele_ring (k:A ring)) x /\ ring_unit (adele_ring k) y
           ==> (chi:tge_ad->complex)(ring_mul (adele_ring k) x y) =
               chi x * chi y) /\
    (!w. w IN cd /\ FST w = ring_1(infinite_adele_ring k)
         ==> chi w = Cx(&1)) /\
    (!x. ring_unit (adele_ring k) x
         ==> chi(idele_part_at k {} x) =
             Cx(infinite_idele_norm k (FST x)) cpow s)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "chi" THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `om:tge_ad->complex`] RSZT_HECKE_FACTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_SIMP_TAC[IDELE_NORM_MUL; CX_MUL] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) CPOW_MUL_REAL o
        rand o lhand o snd) THEN
      ASM_SIMP_TAC[REAL_CX; RE_CX; IDELE_NORM_POS; REAL_LT_IMP_LE] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
      X_GEN_TAC `w:tge_ad` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `om:tge_ad->complex`; `d:tge_fa`;
                     `w:tge_ad`] HECKE_CHARACTER_CONDUCTOR_TRIVIAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `d:tge_fa`; `w:tge_ad`] RSZT_CD_NORM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CPOW_1; COMPLEX_MUL_LID];
      X_GEN_TAC `x:tge_ad` THEN DISCH_TAC THEN
      REWRITE_TAC[IDELE_PART_AT_EMPTY] THEN
      SUBGOAL_THEN
       `ring_unit (infinite_adele_ring (k:A ring)) (FST(x:tge_ad))`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_unit (adele_ring (k:A ring)) (x:tge_ad)` THEN
        SPEC_TAC(`x:tge_ad`,`x:tge_ad`) THEN
        REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING; FST] THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `om:tge_ad->complex`; `FST(x:tge_ad)`]
        FINITE_ORDER_HECKE_CHARACTER_INFINITE_TRIVIAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[idele_norm; COMPLEX_MUL_LID; FST; SND] THEN
      SUBGOAL_THEN
       `finite_idele_norm (ring_of_integers (k:A ring))
          (ring_1(finite_adele_ring(ring_of_integers k))) = &1`
      SUBST1_TAC THENL
       [MATCH_MP_TAC FINITE_IDELE_NORM_INTEGRAL_UNITS THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
        MP_TAC(ISPEC
         `subring_generated (finite_adele_ring(ring_of_integers (k:A ring)))
            (integral_finite_adeles(ring_of_integers k))` RING_UNIT_1) THEN
        REWRITE_TAC[SUBRING_GENERATED];
        REWRITE_TAC[REAL_MUL_RID]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `wq = \q:A->bool. (chi:tge_ad->complex)(uniformizer_idele k q)` THEN
  ABBREV_TAC
   `phv = \(q:A->bool) (j:int).
            if &0 <= j then (wq q:complex) pow (num_of_int j)
            else Cx(&0)` THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
        ~(q IN sb)
        ==> (wq:(A->bool)->complex) q =
            om(uniformizer_idele k q) *
            inv(Cx(&(ideal_norm (ring_of_integers k) q)) cpow s) /\
            norm(wq q) =
            inv(&(ideal_norm (ring_of_integers k) q) rpow Re s) /\
            inv(&(ideal_norm (ring_of_integers k) q) rpow Re s) < &1`
  (LABEL_TAC "wq") THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["wq"; "chi"] THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IDELE_NORM_UNIFORMIZER_IDELE] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A->bool`; `Re s`]
      NUMBER_FIELD_PRIME_NORM_RPOW_NEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < &(ideal_norm (ring_of_integers (k:A ring)) q)`
    ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(inv(&(ideal_norm (ring_of_integers (k:A ring)) q))) cpow s =
      inv(Cx(&(ideal_norm (ring_of_integers k) q)) cpow s)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[cpow; CX_INJ; REAL_INV_EQ_0; REAL_LT_IMP_NZ; GSYM CX_LOG;
                   REAL_LT_INV_EQ; LOG_INV; CX_NEG; COMPLEX_MUL_RNEG;
                   CEXP_NEG];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
    SUBGOAL_THEN
     `norm((om:tge_ad->complex)(uniformizer_idele k q)) = &1`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[UNIFORMIZER_IDELE_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(Cx(&(ideal_norm (ring_of_integers (k:A ring)) q)) cpow s) =
      &(ideal_norm (ring_of_integers k) q) rpow Re s`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; rpow]; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
        ~(q IN sb)
        ==> (phv:(A->bool)->int->complex) q (&0) = Cx(&1) /\
            real_summable (from 0) (\n. norm(phv q (&n))) /\
            real_summable (from 1) (\n. norm(phv q (--(&n)))) /\
            &0 <= (real_infsum (from 0) (\n. norm(phv q (&n))) +
                   real_infsum (from 1) (\n. norm(phv q (--(&n))))) /\
            (real_infsum (from 0) (\n. norm(phv q (&n))) +
             real_infsum (from 1) (\n. norm(phv q (--(&n))))) <=
            inv(&1 - inv(&(ideal_norm (ring_of_integers k) q) rpow Re s))
            pow 1 /\
            (infsum (from 0) (\n. phv q (&n)) +
             infsum (from 1) (\n. phv q (--(&n)))) =
            inv(Cx(&1) - wq q)`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    USE_THEN "wq" (MP_TAC o SPEC `q:A->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`(wq:(A->bool)->complex) q`;
                   `(phv:(A->bool)->int->complex) q`]
      RSZT_GEOMETRIC_SIDED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "phv" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[REAL_POW_1; REAL_LE_REFL] THEN
    REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`; `Re s`; `1`;
                 `phv:(A->bool)->int->complex`] RSZT_FAMILY_HYPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `q:A->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fh1") (LABEL_TAC "fh2"))] THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:(tge_ad)measure_space`;
                 `sb:(A->bool)->bool`; `f:tge_ad->complex`;
                 `phv:(A->bool)->int->complex`]
    S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `F1 = \a:tge_ad.
           (f:tge_ad->complex)(idele_part_at k sb a) *
           cproduct
            {q | prime_ideal (ring_of_integers (k:A ring)) q /\
                 ~(q = {ring_0 k}) /\ ~(q IN sb) /\
                 ~(finite_adele_valuation (ring_of_integers k) q
                     (SND a) = &0)}
            (\q. (phv:(A->bool)->int->complex) q
                   (finite_adele_valuation (ring_of_integers k) q
                      (SND a)))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:complex` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  ABBREV_TAC
   `F2 = \x:tge_ad.
           (Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                              (\e. norm(FST x e) pow 2))) *
            (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                    SND x =
                    ring_add (finite_adele_ring(ring_of_integers k))
                     (ring_1(finite_adele_ring(ring_of_integers k)))
                     (ring_mul (finite_adele_ring(ring_of_integers k))
                        (d:tge_fa) z)
             then Cx(&1) else Cx(&0))) *
           (om:tge_ad->complex) x * Cx(idele_norm k x) cpow s` THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier (mi:(tge_ad)measure_space)
        ==> (F1:tge_ad->complex) x = F2 x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`;
                   `idele_topology (k:A ring)`; `mi:(tge_ad)measure_space`]
      TWYL_HAAR_MEASURE_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `x:tge_ad` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["F1"; "F2"] THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
          ~(P IN sb)
          ==> &0 <= finite_adele_valuation (ring_of_integers k) P
                      (SND(x:tge_ad))`
    THENL
     [MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`; `d:tge_fa`;
                     `x:tge_ad`] RSZT_INDICATOR_CD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_MUL_RID] THEN
      SUBGOAL_THEN
       `(om:tge_ad->complex) x * Cx(idele_norm (k:A ring) x) cpow s =
        (chi:tge_ad->complex) x`
      SUBST1_TAC THENL [EXPAND_TAC "chi" THEN REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`; `d:tge_fa`;
                     `chi:tge_ad->complex`; `x:tge_ad`] RSZT_MULT_FACTOR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`; `x:tge_ad`]
        RSZT_PART_AT_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      EXPAND_TAC "h" THEN REWRITE_TAC[IDELE_PART_AT_EMPTY; FST] THEN
      SUBGOAL_THEN
       `cproduct
         {q | prime_ideal (ring_of_integers (k:A ring)) q /\
              ~(q = {ring_0 k}) /\ ~(q IN sb) /\
              ~(finite_adele_valuation (ring_of_integers k) q
                  (SND(x:tge_ad)) = &0)}
         (\q. (phv:(A->bool)->int->complex) q
                (finite_adele_valuation (ring_of_integers k) q (SND x))) =
        cproduct
         {q | prime_ideal (ring_of_integers k) q /\
              ~(q = {ring_0 k}) /\ ~(q IN sb) /\
              ~(finite_adele_valuation (ring_of_integers k) q
                  (SND x) = &0)}
         (\P. (chi:tge_ad->complex)(uniformizer_idele k P) pow
              num_of_int(finite_adele_valuation (ring_of_integers k) P
                           (SND x)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:A->bool` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        MAP_EVERY EXPAND_TAC ["phv"; "wq"] THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[COMPLEX_MUL_ASSOC]];
      EXPAND_TAC "phv" THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `sb:(A->bool)->bool`; `x:tge_ad`;
        `\q:A->bool.
           (wq q:complex) pow
           num_of_int(finite_adele_valuation (ring_of_integers (k:A ring)) q
                        (SND(x:tge_ad)))`] RSZT_PRODUCT_ZERO) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
      SUBGOAL_THEN
       `~(?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
              SND(x:tge_ad) =
              ring_add (finite_adele_ring(ring_of_integers k))
               (ring_1(finite_adele_ring(ring_of_integers k)))
               (ring_mul (finite_adele_ring(ring_of_integers k))
                  (d:tge_fa) z))`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO]) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `d:tge_fa`; `x:tge_ad`]
        RSZT_INDICATOR_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mi:(tge_ad)measure_space`; `F1:tge_ad->complex`;
                 `F2:tge_ad->complex`] MEASURE_INTEGRAL_EQ_ON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:complex` THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
           ~(P = {ring_0 k}) /\
           hecke_unramified_at k (om:tge_ad->complex) P} =
      {q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
           ~(q IN sb)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FAMILY_PRODUCTS_EQ THEN
    EXISTS_TAC
     `\q:A->bool.
        infsum (from 0) (\n. (phv:(A->bool)->int->complex) q (&n)) +
        infsum (from 1) (\n. phv q (--(&n)))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `q:A->bool` THEN
    STRIP_TAC THEN
    USE_THEN "wq" (MP_TAC o SPEC `q:A->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
    USE_THEN "loc" (MP_TAC o SPEC `q:A->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "nint" MP_TAC THEN
    SUBGOAL_THEN `~(Cx(&n) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CX_MUL; CX_INV] THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The ideal value of an Artin character on a product of prime powers and on *)
(* a prime.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ARTIN_IDEAL_VALUE_PRIME_POWERS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) t
    (e:(A->bool)->num).
        number_field k /\ FINITE t /\
        (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}))
        ==> artin_ideal_value (k,l) h psi
              (ideal_product (ring_of_integers k) t
                 (\P. ideal_pow (ring_of_integers k) P (e P))) =
            cproduct t (\P. artin_local_value (k,l) h psi P pow e P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[artin_ideal_value] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `t:(A->bool)->bool`;
                 `e:(A->bool)->num`;
                 `artin_local_value (k,l) (h:A->B) psi`]
    IDEAL_VALUATION_WEIGHT_PRIME_POWERS) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

let ARTIN_IDEAL_VALUE_PRIME = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> artin_ideal_value (k,l) h psi P =
            artin_local_value (k,l) h psi P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `psi:(B->B)->complex`;
                 `{P:A->bool}`; `\Q:A->bool. 1`]
    ARTIN_IDEAL_VALUE_PRIME_POWERS) THEN
  ASM_SIMP_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY; CPRODUCT_SING;
               IDEAL_PRODUCT_SING; IDEAL_POW_1; PRIME_IMP_RING_IDEAL;
               COMPLEX_POW_1]);;

(* ------------------------------------------------------------------------- *)
(* The zeta integral of the standard function and the Artin L-series: when   *)
(* om is unramified exactly where an Artin character psi is, with the local  *)
(* values of psi at the uniformizer ideles, the integral is a nonzero        *)
(* constant times Gamma factors times the L-series of psi.                   *)
(* ------------------------------------------------------------------------- *)

let TATE_ZETA_STANDARD_EQ_LSERIES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) mi
    (om:tge_ad->complex) (d:tge_fa).
        number_field k /\ real_embeddings k = {} /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        finite_order_hecke_character k om /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> (hecke_unramified_at k om P <=>
                  artin_unramified_at (k,l) h psi P) /\
                 (artin_unramified_at (k,l) h psi P
                  ==> om(uniformizer_idele k P) =
                      artin_local_value (k,l) h psi P) /\
                 finite_adele_valuation (ring_of_integers k) P d =
                 &(local_character_conductor (ring_of_integers k) P
                     (hecke_local_character k om P)))
        ==> ?c. ~(c = Cx(&0)) /\
                !s. &1 < Re s
                    ==> measure_integral mi
                         (\x. (Cx(exp(--pi * sum (complex_embeddings k)
                                                 (\e. norm(FST x e) pow 2))) *
                               (if ?z. z IN integral_finite_adeles
                                             (ring_of_integers k) /\
                                       SND x =
                                       ring_add
                                        (finite_adele_ring(ring_of_integers k))
                                        (ring_1
                                          (finite_adele_ring
                                            (ring_of_integers k)))
                                        (ring_mul
                                          (finite_adele_ring
                                            (ring_of_integers k)) d z)
                                then Cx(&1) else Cx(&0))) *
                              om x * Cx(idele_norm k x) cpow s) =
                        c * (Cx(&2 * pi) cpow (--s) * cgamma s) pow
                            CARD(infinite_places k) *
                        artin_abelian_lseries (k,l) h psi s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cl")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_ORDER_HECKE_CHARACTER_UNITARY) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unitary_hecke_character]) THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) P (d:tge_fa) =
            &(local_character_conductor (ring_of_integers k) P
                (hecke_local_character k (om:tge_ad->complex) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    USE_THEN "cl" (MP_TAC o SPEC `P:A->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> artin_local_value (k,l) (h:A->B) psi P =
            if hecke_unramified_at k (om:tge_ad->complex) P
            then om(uniformizer_idele k P) else Cx(&0)`
  (LABEL_TAC "lv") THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    USE_THEN "cl" (MP_TAC o SPEC `P:A->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (MP_TAC o CONJUNCT1)) THEN
    REWRITE_TAC[artin_local_value] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  REMOVE_THEN "cl" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:(tge_ad)measure_space`;
                 `om:tge_ad->complex`; `d:tge_fa`]
    TATE_ZETA_STANDARD_EULER_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E"))) THEN
  EXISTS_TAC `Cx c` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  REMOVE_THEN "E" (MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o CONJUNCT2) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`{P | prime_ideal (ring_of_integers (k:A ring)) P /\
          ~(P = {ring_0 k})}`;
    `\P:A->bool.
        inv(Cx(&1) -
            artin_local_value (k,l) (h:A->B) psi P *
            inv(Cx(&(ideal_norm (ring_of_integers k) P)) cpow s))`]
   FAMILY_PRODUCTS_UNIQUE) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_PRODUCTS_SUPERSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
           ~(P = {ring_0 k}) /\
           hecke_unramified_at k (om:tge_ad->complex) P}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_PRODUCTS_EQ THEN
      EXISTS_TAC
       `\P:A->bool.
          inv(Cx(&1) -
              (om:tge_ad->complex)(uniformizer_idele k P) *
              inv(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P))
                  cpow s))` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
      STRIP_TAC THEN
      USE_THEN "lv" (MP_TAC o SPEC `P:A->bool`) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      USE_THEN "lv" (MP_TAC o SPEC `P:A->bool`) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; COMPLEX_INV_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `artin_ideal_value (k,l) (h:A->B) psi`;
                 `s:complex`] NUMBER_FIELD_IDEAL_WEIGHT_EULER_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `J:A->bool` THEN STRIP_TAC THEN
      REWRITE_TAC[artin_ideal_value] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `J:A->bool`]
        DEDEKIND_IDEAL_FACTORIZATION) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[NORM_CPRODUCT] THEN MATCH_MP_TAC PRODUCT_LE_1 THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      REWRITE_TAC[NORM_POS_LE; COMPLEX_NORM_POW] THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC[NORM_POS_LE] THEN
      USE_THEN "lv" (MP_TAC o SPEC `P:A->bool`) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      DISCH_THEN SUBST1_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_NORM_0; REAL_POS] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[UNIFORMIZER_IDELE_UNIT];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `psi:(B->B)->complex`; `t:(A->bool)->bool`;
                     `e:(A->bool)->num`] ARTIN_IDEAL_VALUE_PRIME_POWERS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC ARTIN_IDEAL_VALUE_PRIME THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `infsum (from 1)
     (\m. vsum {j | ring_ideal (ring_of_integers (k:A ring)) j /\
                    ~(j = {ring_0 k}) /\
                    ideal_norm (ring_of_integers k) j = m}
               (artin_ideal_value (k,l) (h:A->B) psi) /
          Cx(&m) cpow s) =
    artin_abelian_lseries (k,l) h psi s`
  SUBST1_TAC THENL
   [REWRITE_TAC[artin_abelian_lseries; artin_abelian_coeff] THEN
    AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[CPOW_0; complex_div; COMPLEX_INV_0; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_PRODUCTS_EQ) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC ARTIN_IDEAL_VALUE_PRIME THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 5. A nontrivial Hecke character of finite order is nontrivial on the *)
(* ideles of norm 1.                                                         *)
(* ========================================================================= *)

let FINITE_ORDER_HECKE_CHARACTER_NONTRIVIAL_NORM_ONE = prove
 (`!(k:A ring) (om:tge_ad->complex).
        number_field k /\ finite_order_hecke_character k om /\
        ~(!x. ring_unit (adele_ring k) x ==> om x = Cx(&1))
        ==> ?u. ring_unit (adele_ring k) u /\ idele_norm k u = &1 /\
                ~(om u = Cx(&1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_order_hecke_character; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `x:tge_ad` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPEC `k:A ring` IDELE_NORM_CONTINUOUS_SECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sec:real->tge_ad` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (unit_group real_ring) {x | &0 < x}) =
    {x | &0 < x}`
  ASSUME_TAC THENL
   [SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_POSITIVE_REALS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t ==> ring_unit (adele_ring (k:A ring)) ((sec:real->tge_ad) t)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated (unit_group real_ring) {x | &0 < x},
        unit_group (adele_ring (k:A ring))) (sec:real->tge_ad)` THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                    IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t ==> (om:tge_ad->complex)((sec:real->tge_ad) t) = Cx(&1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < root n t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ROOT_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(sec:real->tge_ad) t =
      group_pow (unit_group(adele_ring (k:A ring))) (sec(root n t)) n`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`subgroup_generated (unit_group real_ring) {x | &0 < x}`;
        `unit_group(adele_ring (k:A ring))`; `sec:real->tge_ad`]
       GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`root n t`; `n:num`]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED] THEN
      SUBGOAL_THEN
       `!m y. group_pow (unit_group real_ring) y m = y pow m`
       (fun th -> REWRITE_TAC[th]) THENL
       [INDUCT_TAC THEN
        ASM_REWRITE_TAC[group_pow; UNIT_GROUP; REAL_RING_CLAUSES; real_pow];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_POW_ROOT THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`;
                   `unit_group complex_ring`; `om:tge_ad->complex`]
      GROUP_HOMOMORPHISM_POW) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[hecke_character]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`(sec:real->tge_ad)(root n t)`; `n:num`]) THEN
    ASM_SIMP_TAC[GROUP_POW_UNIT_GROUP_COMPLEX_RING; UNIT_GROUP;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `r = idele_norm (k:A ring) (x:tge_ad)` THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul (adele_ring (k:A ring)) (x:tge_ad) (sec(inv r))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_MUL THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[IDELE_NORM_MUL] THEN MATCH_MP_TAC REAL_MUL_RINV THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`k:A ring`; `om:tge_ad->complex`] RSZT_HECKE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations; restore the interface and the type         *)
(* invention flag.                                                           *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "tge_ad";;
remove_type_abbrev "tge_fa";;
the_interface := tateglobal_euler_saved_interface;;
type_invention_error := tateglobal_euler_saved_tie;;
