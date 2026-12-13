(* ========================================================================= *)
(* The genus formula of Gamma0(N) bounds its parabolic homomorphisms.        *)
(*                                                                           *)
(*   gamma0_genus_formula N = 1 + [SL2(Z) : Gamma0(N)]/12 - gamma0_nu2 N/4   *)
(*                            - gamma0_nu3 N/3 - gamma0_cusp_count N/2       *)
(*                                                                           *)
(* where [SL2(Z) : Gamma0(N)] = N prod_(p | N) (1 + 1/p) (GAMMA0_INDEX),     *)
(* gamma0_nu2 N and gamma0_nu3 N count the x < N with N | x^2 + 1 and N |    *)
(* x^2 + x + 1, and gamma0_cusp_count N = sum_(d | N) phi(gcd(d,N/d)).       *)
(*                                                                           *)
(*   GAMMA0_PARABOLIC_HOMS_BOUND: a family of homomorphisms                  *)
(*   Gamma0(N) -> C that vanish on parabolic elements and are                *)
(*   linearly independent has at most                                        *)
(*   2 gamma0_genus_formula N members.                                       *)
(*                                                                           *)
(* It follows from SL2Z_PARABOLIC_HOMS_BOUND (mf_parhoms.ml) and three lower *)
(* bounds for the coset space of Gamma0(N) (SL2Z_GENUS_GAMMA0_LE). The       *)
(* cosets of (1 0; x 1) with N | x^2 + 1 are fixed by S (GAMMA0_NU2_LE), and *)
(* those of (1 0; -x 1) with N | x^2 + x + 1 by S T (GAMMA0_NU3_LE);         *)
(* distinct x < N give distinct cosets (GAMMA0_LOWER_COSET_EQ). For t | N    *)
(* and e coprime to m = gcd(t,N/t) there is a matrix with bottom row (t, b), *)
(* b == e mod m (GAMMA0_CUSP_REP_EXISTS, from CHARACTER_LIFT_COPRIME), and   *)
(* the T-orbit of its coset determines t and e mod m (GAMMA0_CUSP_REP_INJ),  *)
(* so there are at least gamma0_cusp_count N cusps (GAMMA0_CUSP_COUNT_LE,    *)
(* counted by CARD_DEPENDENT_PAIRS). The three bounds are equalities; only   *)
(* the inequalities are needed.                                              *)
(* ========================================================================= *)

needs "FLT/mf_parhoms.ml";;
needs "FLT/mf_gamma0idx.ml";;
let mf_gamma0genus_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The genus formula of Gamma0(N) and its terms.                             *)
(* ------------------------------------------------------------------------- *)

let gamma0_nu2 = new_definition
 `gamma0_nu2 N = CARD {x | x < N /\ N divides (x EXP 2 + 1)}`;;

let gamma0_nu3 = new_definition
 `gamma0_nu3 N = CARD {x | x < N /\ N divides (x EXP 2 + x + 1)}`;;

let gamma0_cusp_count = new_definition
 `gamma0_cusp_count N =
    nsum {d | d divides N} (\d. phi(gcd(d,N DIV d)))`;;

let gamma0_genus_formula = new_definition
 `gamma0_genus_formula N =
    &1 +
        &(CARD (group_cosets modular_group (congruence_subgroup_0 N))) / &12 -
            &(gamma0_nu2 N) / &4 -
    &(gamma0_nu3 N) / &3 - &(gamma0_cusp_count N) / &2:real`;;

let GAMMA0_COSET_LOWER = prove
 (`!x:int. ring_mat2 (&1) (&0) x (&1) IN group_carrier modular_group`,
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN INT_ARITH_TAC);;

let GAMMA0_LOWER_COSET_EQ = prove
 (`!N u v. right_coset modular_group (congruence_subgroup_0 N)
  (ring_mat2 (&1) (&0) u (&1)) =
           right_coset modular_group (congruence_subgroup_0 N)
               (ring_mat2 (&1) (&0) v (&1)) <=>
           (&N:int) divides (u - v)`,
  SIMP_TAC[GAMMA0_COSET_EQ_ROWS; GAMMA0_COSET_LOWER; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let FINITE_GAMMA0_SOLUTIONS = prove
 (`!N P. FINITE {x:num | x < N /\ P x}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{x:num | x < N}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  SET_TAC[]);;

let GAMMA0_LOWER_FIXED = prove
 (`!N u A. A IN group_carrier modular_group
           ==> (right_coset modular_group
                  (right_coset modular_group (congruence_subgroup_0 N)
                   (ring_mat2 (&1) (&0) u (&1)))
                  A =
                right_coset modular_group (congruence_subgroup_0 N)
                    (ring_mat2 (&1) (&0) u (&1)) <=>
                (&N:int) divides
                  ((ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) u (&1))
                    A)$2$1 -
                   (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) u (&1))
                    A)$2$2 * u))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[SL2Z_COSET_RIGHT_COSET; GAMMA0_SUBSET_SL2Z; GAMMA0_COSET_LOWER;
           ASSUME `(A:mat2) IN group_carrier modular_group`] THEN
  ASM_SIMP_TAC[GAMMA0_COSET_EQ_ROWS; MAT2_MUL_IN_SL2Z; GAMMA0_COSET_LOWER] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; INT_MUL_RID]);;

let GAMMA0_NU2_LE = prove
 (`!N. ~(N = 0)
  ==> gamma0_nu2 N <= CARD(sl2z_elliptic2_cosets (congruence_subgroup_0 N))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gamma0_nu2] THEN
  TRANS_TAC LE_TRANS
   `CARD(IMAGE (\x. right_coset modular_group (congruence_subgroup_0 N)
                      (ring_mat2 (&1) (&0) (&x) (&1):mat2))
               {x | x < N /\ N divides (x EXP 2 + 1)})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN
    REWRITE_TAC[FINITE_GAMMA0_SOLUTIONS; IN_ELIM_THM;
                GAMMA0_LOWER_COSET_EQ] THEN
    MESON_TAC[NUM_LT_INT_CONG_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[sl2z_elliptic2_cosets] THEN
    MATCH_MP_TAC FINITE_RESTRICT THEN
    ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0]] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; sl2z_elliptic2_cosets] THEN
  X_GEN_TAC `x:num` THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[group_cosets; IN_ELIM_THM] THEN
    MESON_TAC[GAMMA0_COSET_LOWER];
    ALL_TAC] THEN
  SIMP_TAC[GAMMA0_LOWER_FIXED; MAT2_S_IN_SL2Z] THEN
  REWRITE_TAC[sl2_s; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  UNDISCH_TAC `N divides (x EXP 2 + 1)` THEN
  REWRITE_TAC[num_divides; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_POW] THEN
  MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`) THEN AP_TERM_TAC THEN
  INT_ARITH_TAC);;

let GAMMA0_NU3_LE = prove
 (`!N. ~(N = 0)
  ==> gamma0_nu3 N <= CARD(sl2z_elliptic3_cosets (congruence_subgroup_0 N))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gamma0_nu3] THEN
  TRANS_TAC LE_TRANS
   `CARD(IMAGE (\x. right_coset modular_group (congruence_subgroup_0 N)
                      (ring_mat2 (&1) (&0) (-- &x) (&1):mat2))
               {x | x < N /\ N divides (x EXP 2 + x + 1)})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN
    REWRITE_TAC[FINITE_GAMMA0_SOLUTIONS; IN_ELIM_THM;
                GAMMA0_LOWER_COSET_EQ] THEN
    MESON_TAC[NUM_LT_INT_CONG_EQ; INTEGER_RULE
     `!n x y:int. n divides (--x - --y) <=> n divides (y - x)`;
     INTEGER_RULE `!n x y:int. n divides (x - y) <=> n divides (y - x)`];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[sl2z_elliptic3_cosets] THEN
    MATCH_MP_TAC FINITE_RESTRICT THEN
    ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0]] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; sl2z_elliptic3_cosets] THEN
  X_GEN_TAC `x:num` THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[group_cosets; IN_ELIM_THM] THEN
    MESON_TAC[GAMMA0_COSET_LOWER];
    ALL_TAC] THEN
  SIMP_TAC[GAMMA0_LOWER_FIXED; MAT2_ST_IN_SL2Z] THEN
  REWRITE_TAC[sl2_s; sl2_t; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  UNDISCH_TAC `N divides (x EXP 2 + x + 1)` THEN
  REWRITE_TAC[num_divides; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_POW] THEN
  MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`) THEN AP_TERM_TAC THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The cusps: at least sum_(d | N) phi(gcd(d,N/d)) orbits of T.              *)
(* ------------------------------------------------------------------------- *)

let CARD_DEPENDENT_PAIRS = prove
 (`!(D:A->bool) (E:A->B->bool).
        FINITE D /\ (!t. t IN D ==> FINITE(E t))
        ==> CARD {t,e | t IN D /\ e IN E t} = nsum D (\t. CARD(E t))`,
  (* FLT/mf_albasis.ml *)
  ACCEPT_TAC CARD_DEPENDENT_PRODUCT);;

let GAMMA0_CUSP_REP_EXISTS = prove
 (`!N t e. ~(N = 0) /\ t divides N /\ coprime(e,gcd(t,N DIV t))
           ==> ?g. g IN group_carrier modular_group /\ g$2$1 = &t /\
                   (g$2$2 == &e) (mod &(gcd(t,N DIV t)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(t = 0) /\ ~(gcd(t,N DIV t) = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO; GCD_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`t:num`; `gcd(t,N DIV t)`; `e:num`]
    CHARACTER_LIFT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?x y:int. &b * x + &t * y = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(b:num,t)` THEN REWRITE_TAC[num_coprime] THEN
    INTEGER_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `(ring_mat2 x (--y) (&t) (&b):mat2)` THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN CONJ_TAC THENL
   [UNDISCH_TAC `&b * x + &t * y = &1:int` THEN INT_ARITH_TAC;
    UNDISCH_TAC `(b == e) (mod gcd(t,N DIV t))` THEN
    REWRITE_TAC[num_congruent]]);;

let MAT2_MUL_TPOW_ROW = prove
 (`!(g:mat2) k.
  (ring_matrix_mul integer_ring g (ring_mat2 (&1) k (&0) (&1)))$2$1 = g$2$1 /\
         (ring_matrix_mul integer_ring g (ring_mat2 (&1) k (&0) (&1)))$2$2 =
             g$2$1 * k + g$2$2`,
  REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  INT_ARITH_TAC);;

let SL2Z_ROW_COPRIME = prove
 (`!g. g IN group_carrier modular_group ==> coprime(g$2$2,g$2$1)`,
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  INTEGER_TAC);;

let CUSP_INVARIANT_DIVIDES = prove
 (`!N t t' d d' k:int.
        t divides N /\ t' divides N /\ coprime(d,t) /\ coprime(d',t') /\
        N divides (t * d' - (t * k + d) * t')
        ==> t divides t' /\ t' divides t`,
  INTEGER_TAC);;

let CUSP_INVARIANT_CONG = prove
 (`!N t u m d d' e e' k:int.
        N = u * t /\ m divides t /\ m divides u /\ ~(t = &0) /\
        N divides (t * d' - (t * k + d) * t) /\
        (d == e) (mod m) /\ (d' == e') (mod m)
        ==> (e == e') (mod m)`,
  INTEGER_TAC);;

let GAMMA0_CUSP_REP_INJ = prove
 (`!N g g' t t' e e' k.
        ~(N = 0) /\ t divides N /\ t' divides N /\
        g IN group_carrier modular_group /\
            g' IN group_carrier modular_group /\ g$2$1 = &t /\ g'$2$1 = &t' /\
        (g$2$2 == &e) (mod &(gcd(t,N DIV t))) /\
        (g'$2$2 == &e') (mod &(gcd(t',N DIV t'))) /\
        0 < e /\ e <= gcd(t,N DIV t) /\ 0 < e' /\ e' <= gcd(t',N DIV t') /\
        right_coset modular_group (congruence_subgroup_0 N)
            (ring_matrix_mul integer_ring g (ring_mat2 (&1) k (&0) (&1))) =
        right_coset modular_group (congruence_subgroup_0 N) g'
        ==> t = t' /\ e = e'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
         [`N:num`; `ring_matrix_mul integer_ring (g:mat2)
          (ring_mat2 (&1) k (&0) (&1):mat2)`; `g':mat2`]
    GAMMA0_COSET_EQ_ROWS) THEN
  ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MODULAR_GROUP_TRANSLATION; MAT2_MUL_TPOW_ROW]
  THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `g:mat2` SL2Z_ROW_COPRIME) THEN
  MP_TAC(SPEC `g':mat2` SL2Z_ROW_COPRIME) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `t':num = t` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM DIVIDES_ANTISYM; num_divides] THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> q /\ p`) THEN
    MATCH_MP_TAC CUSP_INVARIANT_DIVIDES THEN
    MAP_EVERY EXISTS_TAC [`&N:int`; `(g:mat2)$2$2`; `(g':mat2)$2$2`; `k:int`]
    THEN
    ASM_REWRITE_TAC[GSYM num_divides];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(t = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `(&e:int == &e') (mod &(gcd(t,N DIV t)))` MP_TAC THENL
   [MATCH_MP_TAC CUSP_INVARIANT_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`&N:int`; `&t:int`; `&(N DIV t):int`; `(g:mat2)$2$2`; `(g':mat2)$2$2`;
      `k:int`] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_MUL; GSYM num_divides; GCD] THEN
    ASM_MESON_TAC[DIVIDES_DIV_MULT];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN
  EXISTS_TAC `&(gcd(t,N DIV t)):int` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`0 < e`; `e <= gcd(t,N DIV t)`; `0 < e'`; `e' <= gcd(t,N DIV t)`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC);;

let GAMMA0_CUSP_COUNT_LE = prove
 (`!N. ~(N = 0)
       ==> gamma0_cusp_count N <=
           CARD(sl2z_cusp_classes (congruence_subgroup_0 N))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `P = {t,e | t IN {d | d divides N} /\
               e IN {e | 0 < e /\ e <= gcd(t,N DIV t) /\
                         coprime(e,gcd(t,N DIV t))}}` THEN
  SUBGOAL_THEN `gamma0_cusp_count N = CARD(P:num#num->bool)` SUBST1_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[gamma0_cusp_count] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_DEPENDENT_PAIRS o
      rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..gcd(t,N DIV t)` THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM] THEN
      ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[phi; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `rep = \p:num#num. @g. g IN group_carrier modular_group /\
       g$2$1 = &(FST p) /\
                         (g$2$2 == &(SND p))
                           (mod &(gcd(FST p,N DIV FST p)))` THEN
  SUBGOAL_THEN
   `!t e. (t,e) IN P
          ==> t divides N /\ 0 < e /\ e <= gcd(t,N DIV t) /\
              rep(t,e) IN group_carrier modular_group /\ (rep(t,e))$2$1 = &t /\
              ((rep(t,e))$2$2 == &e) (mod &(gcd(t,N DIV t)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "rep" THEN REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC GAMMA0_CUSP_REP_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD(IMAGE (\p. sl2z_torbit
                      (right_coset modular_group (congruence_subgroup_0 N)
                         ((rep:num#num->mat2) p))) P)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`t:num`; `e:num`; `t':num`; `e':num`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `right_coset modular_group (congruence_subgroup_0 N)
           ((rep:num#num->mat2)(t',e')) IN
        sl2z_torbit
         (right_coset modular_group (congruence_subgroup_0 N)
          ((rep:num#num->mat2)(t,e)))`
      MP_TAC THENL [ASM_REWRITE_TAC[SL2Z_TORBIT_REFL]; ALL_TAC] THEN
      REWRITE_TAC[sl2z_torbit; IN_ELIM_THM; IN_UNIV] THEN
      DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
      MATCH_MP_TAC GAMMA0_CUSP_REP_INJ THEN
      MAP_EVERY EXISTS_TAC
       [`N:num`; `(rep:num#num->mat2)(t,e)`; `(rep:num#num->mat2)(t',e')`;
        `&j:int`] THEN
      ASM_SIMP_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SL2Z_COSET_RIGHT_COSET THEN
      REWRITE_TAC[GAMMA0_SUBSET_SL2Z; MODULAR_GROUP_TRANSLATION] THEN
      ASM_SMT_TAC[];
      EXPAND_TAC "P" THEN
      MP_TAC(ISPECL [`\(t:num) (e:num). t,e`; `{d | d divides N}`;
                     `\t. {e | 0 < e /\ e <= gcd(t,N DIV t) /\
                               coprime(e,gcd(t,N DIV t))}`]
        FINITE_PRODUCT_DEPENDENT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..gcd(t,N DIV t)` THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET THEN
  ASM_SIMP_TAC[FINITE_SL2Z_CUSP_CLASSES; 
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:num`; `e:num`] THEN DISCH_TAC THEN
  REWRITE_TAC[sl2z_cusp_classes; IN_ELIM_THM; 
              group_cosets] THEN
  EXISTS_TAC
   `right_coset modular_group (congruence_subgroup_0 N)
       ((rep:num#num->mat2)(t,e))` THEN
  REWRITE_TAC[] THEN EXISTS_TAC `(rep:num#num->mat2)(t,e)` THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bound for Gamma0(N) in terms of the genus formula.                    *)
(* ------------------------------------------------------------------------- *)

let SL2Z_GENUS_GAMMA0_LE = prove
 (`!N. ~(N = 0)
  ==> sl2z_genus (congruence_subgroup_0 N) <= gamma0_genus_formula N`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[sl2z_genus; gamma0_genus_formula; ] THEN
  MP_TAC(SPEC `N:num` GAMMA0_NU2_LE) THEN
  MP_TAC(SPEC `N:num` GAMMA0_NU3_LE) THEN
  MP_TAC(SPEC `N:num` GAMMA0_CUSP_COUNT_LE) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC);;

let GAMMA0_PARABOLIC_HOMS_BOUND = prove
 (`!N (J:B->bool) (fhom:B->mat2->complex).
        ~(N = 0) /\ FINITE J /\
        (!j. j IN J ==> sl2z_parabolic_hom (congruence_subgroup_0 N) (fhom j))
            /\
        (!c.
         (!A. A IN congruence_subgroup_0 N
          ==> vsum J (\j. c j * fhom j A) = Cx(&0))
             ==> !j. j IN J ==> c j = Cx(&0))
        ==> &(CARD J) <= &2 * gamma0_genus_formula N`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&2 * sl2z_genus (congruence_subgroup_0 N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SL2Z_PARABOLIC_HOMS_BOUND THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; MAT2_NEG_ID_IN_GAMMA0; 
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN
    EXISTS_TAC `fhom:B->mat2->complex` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[SL2Z_GENUS_GAMMA0_LE] THEN
    REAL_ARITH_TAC]);;
the_interface := mf_gamma0genus_saved_interface;;
