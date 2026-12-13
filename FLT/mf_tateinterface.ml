(* ========================================================================= *)
(* The Tate-curve identities as identities of integer power series.          *)
(*                                                                           *)
(*   TATE_SERIES_CURVE (I1): in powser_ring integer_ring (:num), with        *)
(*   XH = u + (1-u)^2 X1 and YH = u^2 + (1-u)^3 Y1,                          *)
(*     YH^2 + (1-u) XH YH = XH^3 + a4 (1-u)^4 XH + a6 (1-u)^6.               *)
(*                                                                           *)
(*   TATE_SERIES_ADDITION (I2): with q = u v s, the points u, v and u v,     *)
(*   D_u = 1-u, D_v = 1-v, D_uv = 1-uv, the chord rule for a1 = 1 with the   *)
(*   denominators cleared (two identities).                                  *)
(*                                                                           *)
(*   TATE_SERIES_INVERSION (I3): u |-> q/u is the swap u <-> t, and          *)
(*   XH(t,u) (1-u)^2 = XH(u,t) (1-t)^2,                                      *)
(*   YH(t,u) (1-u)^3 = -(1-t)^3 ((1-u) XH(u,t) + YH(u,t)).                   *)
(*                                                                           *)
(*   TATE_SERIES_SUPPORT and TATE_SUBSTITUTION_SUPPORT: the support bounds,  *)
(*   m 0 <= 2 m 1 in two variables, and against m 2 in three.                *)
(*                                                                           *)
(* Proofs. At a point of the punctured polydisc the series evaluate to       *)
(* Tate's complex q-series (TEVAL_TATE_SERIES): X1 and Y1 are combinations   *)
(* of Lambert families, regrouped by n = k j into the q-expansions of        *)
(* mf_wpdqexp.ml. A point (u, t) gives z and the lattice parameter by qlog,  *)
(* with nome z = u and nome = u t. Both sides of each identity then          *)
(* evaluate to the two sides of TATE_CURVE_EQ, TATE_ADDITION or              *)
(* TATE_INVERSION times powers of the D_w, and TEVAL_IDENTITY (uniqueness on *)
(* the punctured polydisc with distinct coordinates) gives the identity of   *)
(* series.                                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 48 of the 49 theorems of this file are kept.  *)

needs "FLT/mf_tatetransfer.ml";;
needs "FLT/tateseries.ml";;
let mf_tateinterface_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Tate's series as combinations of Lambert families: X1 from the shapes     *)
(* u^(kj+j) t^(kj), u^(kj-j) t^(kj) and twice u^(kj) t^(kj) with coefficient *)
(* j; Y1 with the coefficients j(j-1)/2, j(j+1)/2 and j; a4 and a6 on the    *)
(* diagonal u^(kj) t^(kj).                                                   *)
(* ------------------------------------------------------------------------- *)

let TATE_X1_SERIES_FAMILIES = prove
 (`tate_x1_series =
   poly_sub integer_ring
    (poly_add integer_ring
      (\m. isum {y | y IN from 1 CROSS from 1 /\
                     tmono2 (FST y * SND y + SND y) (FST y * SND y) = m}
                (\y. &(SND y)))
      (\m. isum {y | y IN from 1 CROSS from 1 /\
                     tmono2 (FST y * SND y - SND y) (FST y * SND y) = m}
                (\y. &(SND y))))
    (poly_add integer_ring
      (\m. isum {y | y IN from 1 CROSS from 1 /\
                     tmono2 (FST y * SND y) (FST y * SND y) = m}
                (\y. &(SND y)))
      (\m. isum {y | y IN from 1 CROSS from 1 /\
                     tmono2 (FST y * SND y) (FST y * SND y) = m}
                (\y. &(SND y))))`,
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
  REWRITE_TAC[tate_x1_series; poly_sub; poly_add; ring_sub; INTEGER_RING] THEN
  REWRITE_TAC[BETA_RULE(ISPECL [`\n:num d:num. n + d`; `\d:num. (&d:int)`]
                LAMBERT_FIBRE_ISUM);
              BETA_RULE(ISPECL [`\n:num d:num. n - d`; `\d:num. (&d:int)`]
                LAMBERT_FIBRE_ISUM);
              BETA_RULE(ISPECL [`\n:num d:num. n`; `\d:num. (&d:int)`]
                LAMBERT_FIBRE_ISUM)] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_ADD_LID; INT_NEG_0] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE {d | d divides (m:num->num) 1}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DIVISORS THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM ISUM_ADD; GSYM ISUM_NEG] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `d <= (m:num->num) 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:num`; `(m:num->num) 1`] DIVIDES_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((m:num->num) 0 = m 1 - d) <=> (m 0 + d = m 1)`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!p x:int. (if p then &2 * x else &0) =
                         &2 * (if p then x else &0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
  INT_ARITH_TAC);;

let REAL_OF_NUM_TRIANGULAR_DIV2 = prove
 (`!d. 1 <= d
       ==> &((d * (d - 1)) DIV 2) = &d * (&d - &1) / &2 /\
           &((d * (d + 1)) DIV 2) = &d * (&d + &1) / &2`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `EVEN(d * (d - 1)) /\ EVEN(d * (d + 1))` MP_TAC THENL
   [REWRITE_TAC[EVEN_MULT; EVEN_SUB; EVEN_ADD; ARITH] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  REWRITE_TAC[EVEN_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a:num`)
    (X_CHOOSE_TAC `b:num`)) THEN
  ASM_SIMP_TAC[DIV_MULT; ARITH_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_num`) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_num`) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_SUB;
               GSYM REAL_OF_NUM_ADD] THEN
  CONV_TAC REAL_FIELD);;

let TATE_Y1_SERIES_FAMILIES = prove
 (`tate_y1_series =
   poly_add integer_ring
    (poly_sub integer_ring
      (\m. isum {y | y IN from 1 CROSS from 1 /\
                     tmono2 (FST y * SND y + SND y) (FST y * SND y) = m}
                (\y. &((SND y * (SND y - 1)) DIV 2)))
      (\m. isum {y | y IN from 1 CROSS from 1 /\
                     tmono2 (FST y * SND y - SND y) (FST y * SND y) = m}
                (\y. &((SND y * (SND y + 1)) DIV 2))))
    (\m. isum {y | y IN from 1 CROSS from 1 /\
                   tmono2 (FST y * SND y) (FST y * SND y) = m}
              (\y. &(SND y)))`,
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
  REWRITE_TAC[tate_y1_series; poly_sub; poly_add; ring_sub; INTEGER_RING] THEN
  REWRITE_TAC[BETA_RULE(ISPECL [`\n:num d:num. n + d`;
                                `\d:num. (&((d * (d - 1)) DIV 2):int)`]
                LAMBERT_FIBRE_ISUM);
              BETA_RULE(ISPECL [`\n:num d:num. n - d`;
                                `\d:num. (&((d * (d + 1)) DIV 2):int)`]
                LAMBERT_FIBRE_ISUM);
              BETA_RULE(ISPECL [`\n:num d:num. n`; `\d:num. (&d:int)`]
                LAMBERT_FIBRE_ISUM)] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_ADD_LID; INT_NEG_0] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE {d | d divides (m:num->num) 1}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DIVISORS THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM ISUM_ADD; GSYM ISUM_NEG] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `d <= (m:num->num) 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:num`; `(m:num->num) 1`] DIVIDES_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((m:num->num) 0 = m 1 - d) <=> (m 0 + d = m 1)`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  INT_ARITH_TAC);;

let DIVIDES_12_TATE_A6_TERM = prove
 (`!d. 12 divides 5 * d EXP 3 + 7 * d EXP 5`,
  GEN_TAC THEN REWRITE_TAC[DIVIDES_MOD] THEN
  SUBGOAL_THEN
   `(5 * d EXP 3 + 7 * d EXP 5) MOD 12 =
    (5 * (d MOD 12) EXP 3 + 7 * (d MOD 12) EXP 5) MOD 12`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
    ONCE_REWRITE_TAC[GSYM MOD_MULT_RMOD] THEN REWRITE_TAC[MOD_EXP_MOD];
    ALL_TAC] THEN
  SUBGOAL_THEN `d MOD 12 < 12` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`d MOD 12`,`r:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let REAL_OF_NUM_TATE_A6_TERM = prove
 (`!d. &((5 * d EXP 3 + 7 * d EXP 5) DIV 12) =
       (&5 * &d pow 3 + &7 * &d pow 5) / &12`,
  GEN_TAC THEN
  MP_TAC(SPEC `d:num` DIVIDES_12_TATE_A6_TERM) THEN
  REWRITE_TAC[DIVIDES_DIV_MULT] THEN
  DISCH_THEN(MP_TAC o AP_TERM `real_of_num`) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_POW] THEN
  CONV_TAC REAL_FIELD);;

let TATE_A4_SERIES_FAMILY = prove
 (`tate_a4_series =
   (\m. isum {y | y IN from 1 CROSS from 1 /\
                  tmono2 (FST y * SND y) (FST y * SND y) = m}
             (\y. --(&5 * &(SND y) pow 3)))`,
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
  REWRITE_TAC[tate_a4_series] THEN
  REWRITE_TAC[BETA_RULE(ISPECL [`\n:num d:num. n`;
                                `\d:num. --(&5 * &d pow 3):int`]
                LAMBERT_FIBRE_ISUM)] THEN
  ASM_CASES_TAC `(m:num->num) 0 = m 1` THEN
  ASM_REWRITE_TAC[ISUM_0; COND_ID] THEN
  REWRITE_TAC[ISUM_NEG; ISUM_LMUL]);;

let TATE_A6_SERIES_FAMILY = prove
 (`tate_a6_series =
   (\m. isum {y | y IN from 1 CROSS from 1 /\
                  tmono2 (FST y * SND y) (FST y * SND y) = m}
             (\y. --(&((5 * SND y EXP 3 + 7 * SND y EXP 5) DIV 12))))`,
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
  REWRITE_TAC[tate_a6_series] THEN
  REWRITE_TAC[BETA_RULE(ISPECL
   [`\n:num d:num. n`;
    `\d:num. --(&((5 * d EXP 3 + 7 * d EXP 5) DIV 12)):int`]
   LAMBERT_FIBRE_ISUM)] THEN
  ASM_CASES_TAC `(m:num->num) 0 = m 1` THEN
  ASM_REWRITE_TAC[ISUM_0; COND_ID] THEN
  REWRITE_TAC[ISUM_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The values at a point of the punctured bidisc: X1 and Y1 give the         *)
(* q-series sum_n wpqcoeff u n q^n and sum_n tateycoeff u n q^n, a4 and a6   *)
(* the series of TATE_A4_QEXPANSION and TATE_A6_QEXPANSION, with q = u t.    *)
(* ------------------------------------------------------------------------- *)

let TATE_NORMS_LT_1 = prove
 (`!x:num->complex.
        ~(x 0 = Cx(&0)) /\ norm(x 0) < &1 /\ norm(x 1) < &1
        ==> norm(x 0 * x 1) < &1 /\
            norm(x 0 * x 1) * norm(x 0) < &1 /\
            norm(x 0 * x 1) * norm(inv(x 0)) < &1 /\
            norm(x 0 * x 1) * norm(Cx(&1)) < &1`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_CX;
              REAL_ABS_NUM; REAL_MUL_RID] THEN
  SUBGOAL_THEN `&0 < norm((x:num->complex) 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_FIELD `&0 < a ==> (a * b) * inv a = b`] THEN
  SUBGOAL_THEN `norm((x:num->complex) 0) * norm(x 1) < &1` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LT_MUL2 THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_MUL]);;

let TEVAL_TATE_X1_SERIES = prove
 (`!x:num->complex.
        ~(x 0 = Cx(&0)) /\ norm(x 0) < &1 /\ norm(x 1) < &1
        ==> tevable 2 tate_x1_series x /\
            teval 2 tate_x1_series x =
            infsum (from 1) (\N. wpqcoeff (x 0) N * (x 0 * x 1) pow N)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `x:num->complex` TATE_NORMS_LT_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM TEVALS_EQ_TEVAL; TATE_X1_SERIES_FAMILIES] THEN
  ABBREV_TAC `q = (x:num->complex) 0 * x 1` THEN
  ABBREV_TAC
   `w = \v:complex. family_sum (from 1 CROSS from 1)
          (\y. Cx(real_of_int(&(SND y))) * v pow (SND y) *
               q pow (FST y * SND y))` THEN
  SUBGOAL_THEN
   `!v:complex. norm q * norm v < &1
        ==> ((\y. Cx(real_of_int(&(SND y))) * v pow (SND y) *
                  q pow (FST y * SND y)) family_sums (w v))
             (from 1 CROSS from 1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC USUMS_USUM THEN MATCH_MP_TAC LAMBERT_FAMILY_USUMMABLE_NUM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tevals 2
     (poly_sub integer_ring
      (poly_add integer_ring
        (\m. isum {y | y IN from 1 CROSS from 1 /\
                       tmono2 (FST y * SND y + SND y) (FST y * SND y) = m}
                  (\y. &(SND y)))
        (\m. isum {y | y IN from 1 CROSS from 1 /\
                       tmono2 (FST y * SND y - SND y) (FST y * SND y) = m}
                  (\y. &(SND y))))
      (poly_add integer_ring
        (\m. isum {y | y IN from 1 CROSS from 1 /\
                       tmono2 (FST y * SND y) (FST y * SND y) = m}
                  (\y. &(SND y)))
        (\m. isum {y | y IN from 1 CROSS from 1 /\
                       tmono2 (FST y * SND y) (FST y * SND y) = m}
                  (\y. &(SND y)))))
     x ((w(x 0) + w(inv(x 0))) - (w(Cx(&1)) + w(Cx(&1))))`
  MP_TAC THENL
   [MATCH_MP_TAC TEVALS_SUB THEN CONJ_TAC THEN MATCH_MP_TAC TEVALS_ADD THEN
    EXPAND_TAC "w" THEN REWRITE_TAC[] THEN EXPAND_TAC "q" THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL [`\d:num. (&d:int)`; `x:num->complex`]
        LAMBERT2_SHIFT_UP));
      MP_TAC(BETA_RULE(ISPECL [`\d:num. (&d:int)`; `x:num->complex`]
        LAMBERT2_SHIFT_DOWN));
      MP_TAC(BETA_RULE(ISPECL [`\d:num. (&d:int)`; `x:num->complex`]
        LAMBERT2_DIAGONAL))] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LAMBERT_FAMILY_USUMMABLE_NUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!a b. a = b ==> tevals 2 p x a ==> tevals 2 p x b`) THEN
  MATCH_MP_TAC(GSYM INFSUM_UNIQUE) THEN
  MP_TAC(ISPECL [`\k:num j:num. (x:num->complex) 0 pow j + inv(x 0) pow j -
                                Cx(&2)`; `1`; `q:complex`]
    LAMBERT_USUM_SUMS) THEN
  REWRITE_TAC[GSYM WPQCOEFF_DSIGGEN] THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`(x:num->complex) 0`; `q:complex`] WP_LAMBERT_USUMMABLE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC
   `\y:num#num. (Cx(real_of_int(&(SND y))) * x 0 pow (SND y) *
                 q pow (FST y * SND y) +
                 Cx(real_of_int(&(SND y))) * inv(x 0) pow (SND y) *
                 q pow (FST y * SND y)) -
                (Cx(real_of_int(&(SND y))) * Cx(&1) pow (SND y) *
                 q pow (FST y * SND y) +
                 Cx(real_of_int(&(SND y))) * Cx(&1) pow (SND y) *
                 q pow (FST y * SND y))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; int_of_num_th; COMPLEX_POW_ONE;
                COMPLEX_POW_1] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC FAMILY_SUMS_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC FAMILY_SUMS_ADD THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let TATEYCOEFF_DSIGGEN = prove
 (`!u n. tateycoeff u n =
         dsiggen (\m d. Cx(&d) * (Cx(&d) - Cx(&1)) / Cx(&2) * u pow d -
                        Cx(&d) * (Cx(&d) + Cx(&1)) / Cx(&2) * inv u pow d +
                        Cx(&d)) 0 n`,
  REWRITE_TAC[tateycoeff; dsiggen; complex_pow; COMPLEX_MUL_RID]);;

let TEVAL_TATE_Y1_SERIES = prove
 (`!x:num->complex.
        ~(x 0 = Cx(&0)) /\ norm(x 0) < &1 /\ norm(x 1) < &1
        ==> tevable 2 tate_y1_series x /\
            teval 2 tate_y1_series x =
            infsum (from 1) (\N. tateycoeff (x 0) N * (x 0 * x 1) pow N)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `x:num->complex` TATE_NORMS_LT_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM TEVALS_EQ_TEVAL; TATE_Y1_SERIES_FAMILIES] THEN
  ABBREV_TAC `q = (x:num->complex) 0 * x 1` THEN
  ABBREV_TAC
   `lamp = \v:complex. family_sum (from 1 CROSS from 1)
          (\y. Cx(real_of_int(&((SND y * (SND y - 1)) DIV 2))) *
               v pow (SND y) * q pow (FST y * SND y))` THEN
  ABBREV_TAC
   `lamm = \v:complex. family_sum (from 1 CROSS from 1)
          (\y. Cx(real_of_int(&((SND y * (SND y + 1)) DIV 2))) *
               v pow (SND y) * q pow (FST y * SND y))` THEN
  ABBREV_TAC
   `lamz = \v:complex. family_sum (from 1 CROSS from 1)
          (\y. Cx(real_of_int(&(SND y))) * v pow (SND y) *
               q pow (FST y * SND y))` THEN
  SUBGOAL_THEN
   `tevals 2
     (poly_add integer_ring
      (poly_sub integer_ring
        (\m. isum {y | y IN from 1 CROSS from 1 /\
                       tmono2 (FST y * SND y + SND y) (FST y * SND y) = m}
                  (\y. &((SND y * (SND y - 1)) DIV 2)))
        (\m. isum {y | y IN from 1 CROSS from 1 /\
                       tmono2 (FST y * SND y - SND y) (FST y * SND y) = m}
                  (\y. &((SND y * (SND y + 1)) DIV 2))))
      (\m. isum {y | y IN from 1 CROSS from 1 /\
                     tmono2 (FST y * SND y) (FST y * SND y) = m}
                (\y. &(SND y))))
     x ((lamp(x 0) - lamm(inv(x 0))) + lamz(Cx(&1)))`
  MP_TAC THENL
   [MATCH_MP_TAC TEVALS_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC TEVALS_SUB; ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["lamp"; "lamm"; "lamz"] THEN REWRITE_TAC[] THEN
    EXPAND_TAC "q" THEN REPEAT CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL [`\d:num. (&((d * (d - 1)) DIV 2):int)`;
                               `x:num->complex`] LAMBERT2_SHIFT_UP));
      MP_TAC(BETA_RULE(ISPECL [`\d:num. (&((d * (d + 1)) DIV 2):int)`;
                               `x:num->complex`] LAMBERT2_SHIFT_DOWN));
      MP_TAC(BETA_RULE(ISPECL [`\d:num. (&d:int)`; `x:num->complex`]
        LAMBERT2_DIAGONAL))] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC LAMBERT_FAMILY_USUMMABLE_TRI_MINUS;
      MATCH_MP_TAC LAMBERT_FAMILY_USUMMABLE_TRI_PLUS;
      MATCH_MP_TAC LAMBERT_FAMILY_USUMMABLE_NUM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!a b. a = b ==> tevals 2 p x a ==> tevals 2 p x b`) THEN
  MATCH_MP_TAC(GSYM INFSUM_UNIQUE) THEN
  ABBREV_TAC
   `cy = \k:num j:num.
          Cx(&j) * (Cx(&j) - Cx(&1)) / Cx(&2) * (x:num->complex) 0 pow j -
          Cx(&j) * (Cx(&j) + Cx(&1)) / Cx(&2) * inv(x 0) pow j + Cx(&j)` THEN
  SUBGOAL_THEN
   `!y. y IN from 1 CROSS from 1
        ==> (Cx(real_of_int(&((SND y * (SND y - 1)) DIV 2))) *
             (x:num->complex) 0 pow (SND y) * q pow (FST y * SND y) -
             Cx(real_of_int(&((SND y * (SND y + 1)) DIV 2))) *
             inv(x 0) pow (SND y) * q pow (FST y * SND y)) +
            Cx(real_of_int(&(SND y))) * Cx(&1) pow (SND y) *
            q pow (FST y * SND y) =
            cy (FST y) (SND y) * Cx(&(SND y)) pow 0 * q pow (FST y * SND y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `j:num`] THEN STRIP_TAC THEN
    EXPAND_TAC "cy" THEN
    ASM_SIMP_TAC[int_of_num_th; REAL_OF_NUM_TRIANGULAR_DIV2] THEN
    REWRITE_TAC[CX_DIV; CX_MUL; CX_SUB; CX_ADD; COMPLEX_POW_ONE;
                complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\y. cy (FST y) (SND y) * Cx(&(SND y)) pow 0 * q pow (FST y * SND y))
     family_sums ((lamp((x:num->complex) 0) - lamm(inv(x 0))) + lamz(Cx(&1))))
     (from 1 CROSS from 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC
     `\y:num#num.
        (Cx(real_of_int(&((SND y * (SND y - 1)) DIV 2))) *
         (x:num->complex) 0 pow (SND y) * q pow (FST y * SND y) -
         Cx(real_of_int(&((SND y * (SND y + 1)) DIV 2))) *
         inv(x 0) pow (SND y) * q pow (FST y * SND y)) +
        Cx(real_of_int(&(SND y))) * Cx(&1) pow (SND y) *
        q pow (FST y * SND y)` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC FAMILY_SUMS_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_SUMS_SUB THEN CONJ_TAC; ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["lamp"; "lamm"; "lamz"] THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC USUMS_USUM THENL
     [MATCH_MP_TAC LAMBERT_FAMILY_USUMMABLE_TRI_MINUS;
      MATCH_MP_TAC LAMBERT_FAMILY_USUMMABLE_TRI_PLUS;
      MATCH_MP_TAC LAMBERT_FAMILY_USUMMABLE_NUM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`cy:num->num->complex`; `0`; `q:complex`]
    LAMBERT_USUM_SUMS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC USUMMABLE_EQ_ON THEN
    EXISTS_TAC
     `\y:num#num.
        (Cx(real_of_int(&((SND y * (SND y - 1)) DIV 2))) *
         (x:num->complex) 0 pow (SND y) * q pow (FST y * SND y) -
         Cx(real_of_int(&((SND y * (SND y + 1)) DIV 2))) *
         inv(x 0) pow (SND y) * q pow (FST y * SND y)) +
        Cx(real_of_int(&(SND y))) * Cx(&1) pow (SND y) *
        q pow (FST y * SND y)` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC USUMMABLE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC USUMMABLE_SUB THEN CONJ_TAC; ALL_TAC] THEN
    REWRITE_TAC[ETA_AX] THENL
     [MATCH_MP_TAC LAMBERT_FAMILY_USUMMABLE_TRI_MINUS;
      MATCH_MP_TAC LAMBERT_FAMILY_USUMMABLE_TRI_PLUS;
      MATCH_MP_TAC LAMBERT_FAMILY_USUMMABLE_NUM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  EXPAND_TAC "cy" THEN REWRITE_TAC[GSYM TATEYCOEFF_DSIGGEN]);;

let DSIGGEN_TATE_A4 = prove
 (`!N. ~(N = 0)
       ==> dsiggen (\k j. Cx(real_of_int(--(&5 * &j pow 3)))) 0 N =
           --Cx(&(5 * divisor_sum 3 N))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[dsiggen; divisor_sum; complex_pow; COMPLEX_MUL_RID;
               GSYM REAL_OF_NUM_MUL; CX_MUL; CX_REAL_OF_NUM_NSUM;
               FINITE_DIVISORS] THEN
  REWRITE_TAC[int_neg_th; int_mul_th; int_pow_th; int_of_num_th; CX_NEG;
              CX_MUL; CX_POW; GSYM REAL_OF_NUM_POW] THEN
  ASM_SIMP_TAC[VSUM_NEG; VSUM_COMPLEX_LMUL; FINITE_DIVISORS]);;

let DSIGGEN_TATE_A6 = prove
 (`!N. ~(N = 0)
       ==> dsiggen (\k j. Cx(real_of_int
                          (--(&((5 * j EXP 3 + 7 * j EXP 5) DIV 12))))) 0 N =
           --Cx(&(5 * divisor_sum 3 N + 7 * divisor_sum 5 N) / &12)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[dsiggen; divisor_sum; complex_pow; COMPLEX_MUL_RID] THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; REAL_OF_NUM_TATE_A6_TERM] THEN
  ASM_SIMP_TAC[CX_NEG; CX_DIV; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
               CX_ADD; CX_MUL; CX_REAL_OF_NUM_NSUM; FINITE_DIVISORS] THEN
  REWRITE_TAC[CX_POW; GSYM REAL_OF_NUM_POW] THEN
  ASM_SIMP_TAC[VSUM_NEG; complex_div; VSUM_COMPLEX_RMUL; VSUM_ADD;
               VSUM_COMPLEX_LMUL; FINITE_DIVISORS]);;

let TEVAL_TATE_A4_SERIES = prove
 (`!x:num->complex.
        norm(x 0 * x 1) < &1
        ==> tevable 2 tate_a4_series x /\
            teval 2 tate_a4_series x =
            infsum (from 1)
              (\N. --Cx(&(5 * divisor_sum 3 N)) * (x 0 * x 1) pow N)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM TEVALS_EQ_TEVAL; TATE_A4_SERIES_FAMILY] THEN
  ABBREV_TAC `q = (x:num->complex) 0 * x 1` THEN
  SUBGOAL_THEN
   `family_summable (from 1 CROSS from 1)
      (\y. Cx(real_of_int(--(&5 * &(SND y) pow 3))) * Cx(&1) pow (SND y) *
           q pow (FST y * SND y))`
  ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`\j:num. Cx(real_of_int(--(&5 * &j pow 3)))`; `Cx(&1)`; `q:complex`;
      `3`; `&5`] LAMBERT_FAMILY_USUMMABLE)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_RID] THEN
    REWRITE_TAC[int_neg_th; int_mul_th; int_pow_th; int_of_num_th;
                REAL_ABS_NEG; REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NUM;
                REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`\d:num. --(&5 * &d pow 3):int`;
                           `x:num->complex`] LAMBERT2_DIAGONAL)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `!a b. a = b ==> tevals 2 p x a ==> tevals 2 p x b`) THEN
  MATCH_MP_TAC(GSYM INFSUM_UNIQUE) THEN
  MP_TAC(ISPECL [`\k:num j:num. Cx(real_of_int(--(&5 * &j pow 3)))`; `0`;
                 `q:complex`] LAMBERT_USUM_SUMS) THEN
  REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; COMPLEX_POW_ONE] THEN
  UNDISCH_TAC
   `family_summable (from 1 CROSS from 1)
      (\y. Cx(real_of_int(--(&5 * &(SND y) pow 3))) * Cx(&1) pow (SND y) *
           q pow (FST y * SND y))` THEN
  REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_LID] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `N:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[DSIGGEN_TATE_A4; ARITH_RULE `1 <= N ==> ~(N = 0)`]);;

let TEVAL_TATE_A6_SERIES = prove
 (`!x:num->complex.
        norm(x 0 * x 1) < &1
        ==> tevable 2 tate_a6_series x /\
            teval 2 tate_a6_series x =
            infsum (from 1)
              (\N. --Cx(&(5 * divisor_sum 3 N + 7 * divisor_sum 5 N) / &12) *
                   (x 0 * x 1) pow N)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM TEVALS_EQ_TEVAL; TATE_A6_SERIES_FAMILY] THEN
  ABBREV_TAC `q = (x:num->complex) 0 * x 1` THEN
  SUBGOAL_THEN
   `family_summable (from 1 CROSS from 1)
      (\y. Cx(real_of_int(--(&((5 * SND y EXP 3 + 7 * SND y EXP 5) DIV 12)))) *
           Cx(&1) pow (SND y) * q pow (FST y * SND y))`
  ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`\j:num. Cx(real_of_int(--(&((5 * j EXP 3 + 7 * j EXP 5) DIV 12))))`;
      `Cx(&1)`; `q:complex`; `5`; `&1`] LAMBERT_FAMILY_USUMMABLE)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_RID] THEN
    REWRITE_TAC[int_neg_th; int_of_num_th; REAL_ABS_NEG; REAL_ABS_NUM;
                REAL_OF_NUM_TATE_A6_TERM; REAL_MUL_LID] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&1 <= &j` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `&j pow 3 <= &j pow 5` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &j pow 3` MP_TAC THENL
     [SIMP_TAC[REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\d:num. --(&((5 * d EXP 3 + 7 * d EXP 5) DIV 12)):int`;
    `x:num->complex`] LAMBERT2_DIAGONAL)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `!a b. a = b ==> tevals 2 p x a ==> tevals 2 p x b`) THEN
  MATCH_MP_TAC(GSYM INFSUM_UNIQUE) THEN
  MP_TAC(ISPECL
   [`\k:num j:num. Cx(real_of_int
                       (--(&((5 * j EXP 3 + 7 * j EXP 5) DIV 12))))`;
    `0`; `q:complex`] LAMBERT_USUM_SUMS) THEN
  REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; COMPLEX_POW_ONE] THEN
  UNDISCH_TAC
   `family_summable (from 1 CROSS from 1)
      (\y. Cx(real_of_int(--(&((5 * SND y EXP 3 + 7 * SND y EXP 5) DIV 12)))) *
           Cx(&1) pow (SND y) * q pow (FST y * SND y))` THEN
  REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_LID] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `N:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[DSIGGEN_TATE_A6; ARITH_RULE `1 <= N ==> ~(N = 0)`]);;

(* ------------------------------------------------------------------------- *)
(* Points of the punctured polydisc as Tate parameters: for                  *)
(* 0 < |q| < |w| < 1 there are t in the upper half-plane and z off the       *)
(* lattice of t with nome t = q, nome z = w and |Im z| < Im t.               *)
(* ------------------------------------------------------------------------- *)

let QNOME_1_REAL_OF_INT = prove
 (`!b. nome (&1) (Cx(real_of_int b)) = Cx(&1)`,
  GEN_TAC THEN REWRITE_TAC[nome; COMPLEX_DIV_1] THEN
  SUBGOAL_THEN `Cx(&2) * Cx pi * ii * Cx(real_of_int b) =
                Cx(&2 * real_of_int b * pi) * ii`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC CEXP_INTEGER_2PI THEN REWRITE_TAC[INTEGER_REAL_OF_INT]]);;

let NOT_IN_LATTICE_QNOME = prove
 (`!t z. t IN upper_halfplane /\ abs(Im z) < Im t /\ ~(nome (&1) z = Cx(&1))
         ==> ~(z IN lattice t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_LATTICE; NOT_EXISTS_THM; FORALL_PAIR_THM; mf_lat] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN DISCH_TAC THEN
  UNDISCH_TAC `abs(Im z) < Im t` THEN
  UNDISCH_TAC `~(nome (&1) z = Cx(&1))` THEN
  ASM_REWRITE_TAC[IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID; REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  ASM_CASES_TAC `real_of_int a = &0` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; QNOME_1_REAL_OF_INT] THEN
  MP_TAC(SPEC `real_of_int a` REAL_ABS_INTEGER_LEMMA) THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 * Im t <= abs(real_of_int a) * Im t` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NORM_QNOME_1 = prove
 (`!z. norm(nome (&1) z) = exp(--(&2 * pi * Im z))`,
  REWRITE_TAC[NORM_NOME; REAL_DIV_1]);;

let QNOME_1_NORM_LT = prove
 (`!z w. norm(nome (&1) w) < norm(nome (&1) z) <=> Im z < Im w`,
  REWRITE_TAC[NORM_QNOME_1; REAL_EXP_MONO_LT; REAL_LT_NEG2] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LT_LMUL_EQ THEN MP_TAC PI_POS THEN REAL_ARITH_TAC);;

let QNOME_1_NORM_LT_1 = prove
 (`!z. norm(nome (&1) z) < &1 <=> &0 < Im z`,
  GEN_TAC THEN REWRITE_TAC[NORM_QNOME_1] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LT; REAL_NEG_LT0] THEN
  MP_TAC PI_POS THEN SIMP_TAC[REAL_LT_MUL_EQ; REAL_ARITH `&0 < &2`]);;

let TATE_NOME_EXISTS = prove
 (`!q. ~(q = Cx(&0)) /\ norm q < &1
  ==> ?t. t IN upper_halfplane /\ nome (&1) t = q`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `mf_qlog (&1) q` THEN
  ASM_SIMP_TAC[QLOG_UHP; QNOME_QLOG; IN_BALL_CX0; REAL_LT_01]);;

let TATE_POINT_EXISTS = prove
 (`!t w. t IN upper_halfplane /\ ~(w = Cx(&0)) /\ norm(nome (&1) t) < norm w /\
         norm w < &1
         ==> ?z. nome (&1) z = w /\ &0 < Im z /\ abs(Im z) < Im t`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `mf_qlog (&1) w` THEN
  ASM_SIMP_TAC[QNOME_QLOG; REAL_LT_01] THEN
  SUBGOAL_THEN `&0 < Im(mf_qlog (&1) w) /\ Im(mf_qlog (&1) w) < Im t`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  REWRITE_TAC[GSYM QNOME_1_NORM_LT_1; GSYM QNOME_1_NORM_LT] THEN
  ASM_SIMP_TAC[QNOME_QLOG; REAL_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* The values of Tate's series at a point of the punctured bidisc, in terms  *)
(* of t and z with nome z = u and nome t = q = u t.                          *)
(* ------------------------------------------------------------------------- *)

let TEVAL_TATE_SERIES = prove
 (`!x t z.
        ~(x 0 = Cx(&0)) /\ norm(x 0) < &1 /\ norm(x 1) < &1 /\
        t IN upper_halfplane /\ nome (&1) z = x 0 /\ nome (&1) t = x 0 * x 1 /\
        abs(Im z) < Im t /\ ~(z IN lattice t)
        ==> tevable 2 tate_x1_series x /\
            teval 2 tate_x1_series x =
            tate_x t z - x 0 / (Cx(&1) - x 0) pow 2 /\
            tevable 2 tate_y1_series x /\
            teval 2 tate_y1_series x =
            tate_y t z - x 0 pow 2 / (Cx(&1) - x 0) pow 3 /\
            tevable 2 tate_a4_series x /\
            teval 2 tate_a4_series x = tate_a4 t /\
            tevable 2 tate_a6_series x /\
            teval 2 tate_a6_series x = tate_a6 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `x:num->complex` TATE_NORMS_LT_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TEVAL_TATE_X1_SERIES; TEVAL_TATE_Y1_SERIES;
               TEVAL_TATE_A4_SERIES; TEVAL_TATE_A6_SERIES] THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] TATE_XY_QEXPANSION_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[COMPLEX_RING `(a + b) - a:complex = b`] THEN
  UNDISCH_TAC `nome (&1) t = x 0 * x 1` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
  ASM_SIMP_TAC[TATE_A4_QEXPANSION; TATE_A6_QEXPANSION]);;

(* ------------------------------------------------------------------------- *)
(* The substitutions as pushforwards (tmono2 form) and their values.         *)
(* ------------------------------------------------------------------------- *)

let TATE_SUBSTITUTIONS_TMONO2 = prove
 (`(!p. tate_swap2 p =
        \m. if (!i. 2 <= i ==> m i = 0) then p (tmono2 (m 1) (m 0))
            else &0) /\
   (!p. tate_at_u3 p =
        \m. if (!i. 3 <= i ==> m i = 0) /\ m 1 = m 2
            then p (tmono2 (m 0) (m 1)) else &0) /\
   (!p. tate_at_v3 p =
        \m. if (!i. 3 <= i ==> m i = 0) /\ m 0 = m 2
            then p (tmono2 (m 1) (m 0)) else &0) /\
   (!p. tate_at_uv3 p =
        \m. if (!i. 3 <= i ==> m i = 0) /\ m 0 = m 1
            then p (tmono2 (m 0) (m 2)) else &0)`,
  REWRITE_TAC[tate_swap2; tate_at_u3; tate_at_v3; tate_at_uv3; tmono2]);;

let TSUPP_TATE_SERIES = prove
 (`tsupp 2 tate_x1_series /\ tsupp 2 tate_y1_series /\
   tsupp 2 tate_a4_series /\ tsupp 2 tate_a6_series /\
   (!p. tsupp 2 (tate_swap2 p)) /\ (!p. tsupp 3 (tate_at_u3 p)) /\
   (!p. tsupp 3 (tate_at_v3 p)) /\ (!p. tsupp 3 (tate_at_uv3 p))`,
  REWRITE_TAC[tsupp; tmonos; IN_ELIM_THM; tate_x1_series; tate_y1_series;
              tate_a4_series; tate_a6_series; tate_swap2; tate_at_u3;
              tate_at_v3; tate_at_uv3] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation rules for the operations of powser_ring integer_ring s with    *)
(* explicit values, for proving identities by matching.                      *)
(* ------------------------------------------------------------------------- *)

let TEVALS_RING_ADD = prove
 (`!k s p q x a b.
        tevals k p x a /\ tevals k q x b
        ==> tevals k (ring_add (powser_ring integer_ring s) p q) x (a + b)`,
  REWRITE_TAC[POWSER_RING; TEVALS_ADD]);;

let TEVALS_RING_SUB = prove
 (`!k s p q x a b.
        tevals k p x a /\ tevals k q x b
        ==> tevals k (ring_sub (powser_ring integer_ring s) p q) x (a - b)`,
  REWRITE_TAC[ring_sub; POWSER_RING; GSYM POLY_SUB; TEVALS_SUB]);;

let TEVALS_RING_MUL = prove
 (`!k s p q x a b.
        tevals k p x a /\ tevals k q x b
        ==> tevals k (ring_mul (powser_ring integer_ring s) p q) x (a * b)`,
  REWRITE_TAC[POWSER_RING; TEVALS_MUL]);;

let TEVALS_RING_NEG = prove
 (`!k s p x a.
        tevals k p x a
        ==> tevals k (ring_neg (powser_ring integer_ring s) p) x (--a)`,
  REWRITE_TAC[POWSER_RING; TEVALS_NEG]);;

let TEVALS_RING_POW = prove
 (`!k s p x a n.
        tevals k p x a
        ==> tevals k (ring_pow (powser_ring integer_ring s) p n) x (a pow n)`,
  REWRITE_TAC[TEVALS_EQ_TEVAL] THEN MESON_TAC[TEVAL_RING_POW]);;

let TEVALS_RING_1 = prove
 (`!k s x. tevals k (ring_1 (powser_ring integer_ring s)) x (Cx(&1))`,
  REWRITE_TAC[TEVALS_EQ_TEVAL; TEVAL_RING_1]);;

let TSUPP_RING_NEG = prove
 (`!k s p. tsupp k p ==> tsupp k (ring_neg (powser_ring integer_ring s) p)`,
  REWRITE_TAC[POWSER_RING; TSUPP_NEG]);;

let TEVALS_IDENTITY_STEP = prove
 (`!k p q x a b.
        tevals k p x a /\ tevals k q x b /\ a = b
        ==> tevable k p x /\ tevable k q x /\ teval k p x = teval k q x`,
  REWRITE_TAC[TEVALS_EQ_TEVAL] THEN MESON_TAC[]);;

let TEVALS_TATE_SERIES = prove
 (`!x t z.
        ~(x 0 = Cx(&0)) /\ norm(x 0) < &1 /\ norm(x 1) < &1 /\
        t IN upper_halfplane /\ nome (&1) z = x 0 /\ nome (&1) t = x 0 * x 1 /\
        abs(Im z) < Im t /\ ~(z IN lattice t)
        ==> tevals 2 tate_x1_series x
              (tate_x t z - x 0 / (Cx(&1) - x 0) pow 2) /\
            tevals 2 tate_y1_series x
              (tate_y t z - x 0 pow 2 / (Cx(&1) - x 0) pow 3) /\
            tevals 2 tate_a4_series x (tate_a4 t) /\
            tevals 2 tate_a6_series x (tate_a6 t)`,
  REWRITE_TAC[TEVALS_EQ_TEVAL] THEN SMT_TAC[TEVAL_TATE_SERIES]);;

let TEVALS_TATE_SUBSTITUTIONS = prove
 (`(!p x y l.
        y 0 = x 1 /\ y 1 = x 0 /\ tevals 2 p y l
        ==> tevals 2 (tate_swap2 p) x l) /\
   (!p x y l.
        y 0 = x 0 /\ y 1 = x 1 * x 2 /\ tevals 2 p y l
        ==> tevals 3 (tate_at_u3 p) x l) /\
   (!p x y l.
        y 0 = x 1 /\ y 1 = x 0 * x 2 /\ tevals 2 p y l
        ==> tevals 3 (tate_at_v3 p) x l) /\
   (!p x y l.
        y 0 = x 0 * x 1 /\ y 1 = x 2 /\ tevals 2 p y l
        ==> tevals 3 (tate_at_uv3 p) x l)`,
  REWRITE_TAC[TATE_SUBSTITUTIONS_TMONO2] THEN
  REWRITE_TAC[TEVALS_SWAP2; TEVALS_POINT_U3; TEVALS_POINT_V3;
              TEVALS_POINT_UV3]);;

let TATE_BIDISC_PARAMETERS = prove
 (`!x:num->complex.
        ~(x 0 = Cx(&0)) /\ norm(x 0) < &1 /\
        ~(x 1 = Cx(&0)) /\ norm(x 1) < &1
        ==> ?t z. t IN upper_halfplane /\ nome (&1) t = x 0 * x 1 /\
                  nome (&1) z = x 0 /\ &0 < Im z /\ abs(Im z) < Im t /\
                  ~(z IN lattice t)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `(x:num->complex) 0 * x 1` TATE_NOME_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN
    MP_TAC(SPEC `x:num->complex` TATE_NORMS_LT_1) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t:complex` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`t:complex`; `(x:num->complex) 0`] TATE_POINT_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ];
    DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC [`t:complex`; `z:complex`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NOT_IN_LATTICE_QNOME THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `norm((x:num->complex) 0) < &1` THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* (I1), the curve: with XH = u + (1-u)^2 X1 and YH = u^2 + (1-u)^3 Y1 in    *)
(* Z[[u, t]], YH^2 + (1-u) XH YH = XH^3 + a4 (1-u)^4 XH + a6 (1-u)^6, which  *)
(* is y^2 + x y = x^3 + a4 x + a6 times (1-u)^6.                             *)
(* ------------------------------------------------------------------------- *)

let TATE_SERIES_CURVE = prove
 (`let R = powser_ring integer_ring (:num) in
   let u = poly_var integer_ring 0 in
   let d = ring_sub R (ring_1 R) u in
   let xh = ring_add R u (ring_mul R (ring_pow R d 2) tate_x1_series) in
   let yh = ring_add R (ring_pow R u 2)
                       (ring_mul R (ring_pow R d 3) tate_y1_series) in
   ring_add R (ring_pow R yh 2) (ring_mul R d (ring_mul R xh yh)) =
   ring_add R (ring_pow R xh 3)
     (ring_add R
       (ring_mul R tate_a4_series (ring_mul R (ring_pow R d 4) xh))
       (ring_mul R tate_a6_series (ring_pow R d 6)))`,
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC TEVAL_IDENTITY THEN EXISTS_TAC `2` THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(FIRST [MATCH_MP_TAC TSUPP_RING_ADD; MATCH_MP_TAC TSUPP_RING_SUB;
                  MATCH_MP_TAC TSUPP_RING_MUL; MATCH_MP_TAC TSUPP_RING_POW;
                  CONJ_TAC]) THEN
    REWRITE_TAC[TSUPP_RING_1; TSUPP_TATE_SERIES] THEN
    MATCH_MP_TAC TSUPP_VAR THEN ARITH_TAC;
    REPEAT(FIRST [MATCH_MP_TAC TSUPP_RING_ADD; MATCH_MP_TAC TSUPP_RING_SUB;
                  MATCH_MP_TAC TSUPP_RING_MUL; MATCH_MP_TAC TSUPP_RING_POW;
                  CONJ_TAC]) THEN
    REWRITE_TAC[TSUPP_RING_1; TSUPP_TATE_SERIES] THEN
    MATCH_MP_TAC TSUPP_VAR THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:num->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(x 0 = Cx(&0)) /\ norm((x:num->complex) 0) < &1 /\
    ~(x 1 = Cx(&0)) /\ norm(x 1) < &1`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`]; ALL_TAC] THEN
  MP_TAC(SPEC `x:num->complex` TATE_BIDISC_PARAMETERS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:complex`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:num->complex`; `t:complex`; `z:complex`]
    TEVALS_TATE_SERIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC TEVALS_IDENTITY_STEP THEN
  EXISTS_TAC
   `let u = (x:num->complex) 0 in
    let d = Cx(&1) - u in
    let xh = u + d pow 2 * (tate_x t z - x 0 / (Cx(&1) - x 0) pow 2) in
    let yh = u pow 2 +
             d pow 3 * (tate_y t z - x 0 pow 2 / (Cx(&1) - x 0) pow 3) in
    yh pow 2 + d * (xh * yh)` THEN
  EXISTS_TAC
   `let u = (x:num->complex) 0 in
    let d = Cx(&1) - u in
    let xh = u + d pow 2 * (tate_x t z - x 0 / (Cx(&1) - x 0) pow 2) in
    xh pow 3 + (tate_a4 t * (d pow 4 * xh) + tate_a6 t * d pow 6)` THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(FIRST [MATCH_MP_TAC TEVALS_RING_ADD; MATCH_MP_TAC TEVALS_RING_SUB;
                  MATCH_MP_TAC TEVALS_RING_MUL; MATCH_MP_TAC TEVALS_RING_POW;
                  CONJ_TAC]) THEN
    ASM_REWRITE_TAC[TEVALS_RING_1] THEN
    MATCH_MP_TAC TEVALS_VAR THEN ARITH_TAC;
    REPEAT(FIRST [MATCH_MP_TAC TEVALS_RING_ADD; MATCH_MP_TAC TEVALS_RING_SUB;
                  MATCH_MP_TAC TEVALS_RING_MUL; MATCH_MP_TAC TEVALS_RING_POW;
                  CONJ_TAC]) THEN
    ASM_REWRITE_TAC[TEVALS_RING_1] THEN
    MATCH_MP_TAC TEVALS_VAR THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] TATE_CURVE_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(Cx(&1) - x 0 = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `norm(Cx(&1)) < &1` THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`tate_x t z`,`X:complex`) THEN
  SPEC_TAC(`tate_y t z`,`Y:complex`) THEN
  SPEC_TAC(`(x:num->complex) 0`,`u:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* (I3), the inversion u |-> q/u, which is the swap u <-> t under q = u t:   *)
(* XH(t, u) (1-u)^2 = XH(u, t) (1-t)^2 and                                   *)
(* YH(t, u) (1-u)^3 = -(1-t)^3 ((1-u) XH(u, t) + YH(u, t)), from             *)
(* X(q/u) = X(u) and Y(q/u) = -X(u) - Y(u).                                  *)
(* ------------------------------------------------------------------------- *)

let TEVALS_TATE_SWAP_VALUES = prove
 (`!x t0 z.
        ~(x 0 = Cx(&0)) /\ norm(x 0) < &1 /\
        ~(x 1 = Cx(&0)) /\ norm(x 1) < &1 /\
        t0 IN upper_halfplane /\ nome (&1) t0 = x 0 * x 1 /\
            nome (&1) z = x 0 /\
        &0 < Im z /\ abs(Im z) < Im t0 /\ ~(z IN lattice t0)
        ==> tevals 2 (tate_swap2 tate_x1_series) x
              (tate_x t0 z - x 1 / (Cx(&1) - x 1) pow 2) /\
            tevals 2 (tate_swap2 tate_y1_series) x
              ((--(tate_x t0 z) - tate_y t0 z) -
               x 1 pow 2 / (Cx(&1) - x 1) pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nome (&1) (t0 - z) = (x:num->complex) 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `t0 - z:complex`; `z:complex`] NOME_ADD) THEN
    REWRITE_TAC[COMPLEX_RING `(t0 - z) + z:complex = t0`] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~((x:num->complex) 0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(Im(t0 - z)) < Im t0` ASSUME_TAC THENL
   [REWRITE_TAC[IM_SUB] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(t0 - z IN lattice t0)` ASSUME_TAC THENL
   [MATCH_MP_TAC NOT_IN_LATTICE_QNOME THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `norm((x:num->complex) 1) < &1` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`\i. if i = 0 then (x:num->complex) 1 else x 0`;
                `t0:complex`; `t0 - z:complex`] TEVALS_TATE_SERIES) THEN
  REWRITE_TAC[ARITH_EQ] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [REWRITE_TAC[COMPLEX_MUL_SYM]; ALL_TAC] THEN
  MP_TAC(SPECL [`t0:complex`; `z:complex`] TATE_INVERSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC(CONJUNCT1 TEVALS_TATE_SUBSTITUTIONS) THEN
  EXISTS_TAC `\i. if i = 0 then (x:num->complex) 1 else x 0` THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let TATE_SERIES_INVERSION = prove
 (`let R = powser_ring integer_ring (:num) in
   let u = poly_var integer_ring 0 in
   let t = poly_var integer_ring 1 in
   let du = ring_sub R (ring_1 R) u in
   let dt = ring_sub R (ring_1 R) t in
   let xh = ring_add R u (ring_mul R (ring_pow R du 2) tate_x1_series) in
   let yh = ring_add R (ring_pow R u 2)
                       (ring_mul R (ring_pow R du 3) tate_y1_series) in
   let xht = ring_add R t (ring_mul R (ring_pow R dt 2)
                                      (tate_swap2 tate_x1_series)) in
   let yht = ring_add R (ring_pow R t 2)
                        (ring_mul R (ring_pow R dt 3)
                                    (tate_swap2 tate_y1_series)) in
   ring_mul R xht (ring_pow R du 2) = ring_mul R xh (ring_pow R dt 2) /\
   ring_mul R yht (ring_pow R du 3) =
   ring_neg R (ring_mul R (ring_pow R dt 3)
                          (ring_add R (ring_mul R du xh) yh))`,
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONJ_TAC THEN
  MATCH_MP_TAC TEVAL_IDENTITY THEN EXISTS_TAC `2` THEN
  (REPEAT CONJ_TAC THENL
    [REPEAT(FIRST [MATCH_MP_TAC TSUPP_RING_ADD; MATCH_MP_TAC TSUPP_RING_SUB;
                   MATCH_MP_TAC TSUPP_RING_MUL; MATCH_MP_TAC TSUPP_RING_POW;
                   MATCH_MP_TAC TSUPP_RING_NEG; CONJ_TAC]) THEN
     REWRITE_TAC[TSUPP_RING_1; TSUPP_TATE_SERIES] THEN
     MATCH_MP_TAC TSUPP_VAR THEN ARITH_TAC;
     REPEAT(FIRST [MATCH_MP_TAC TSUPP_RING_ADD; MATCH_MP_TAC TSUPP_RING_SUB;
                   MATCH_MP_TAC TSUPP_RING_MUL; MATCH_MP_TAC TSUPP_RING_POW;
                   MATCH_MP_TAC TSUPP_RING_NEG; CONJ_TAC]) THEN
     REWRITE_TAC[TSUPP_RING_1; TSUPP_TATE_SERIES] THEN
     MATCH_MP_TAC TSUPP_VAR THEN ARITH_TAC;
     ALL_TAC]) THEN
  X_GEN_TAC `x:num->complex` THEN STRIP_TAC THEN
  (SUBGOAL_THEN
    `~(x 0 = Cx(&0)) /\ norm((x:num->complex) 0) < &1 /\
     ~(x 1 = Cx(&0)) /\ norm(x 1) < &1`
   STRIP_ASSUME_TAC THENL
    [ASM_MESON_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`]; ALL_TAC]) THEN
  MP_TAC(SPEC `x:num->complex` TATE_BIDISC_PARAMETERS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t0:complex`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:num->complex`; `t0:complex`; `z:complex`]
    TEVALS_TATE_SERIES) THEN
  MP_TAC(SPECL [`x:num->complex`; `t0:complex`; `z:complex`]
    TEVALS_TATE_SWAP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TEVALS_IDENTITY_STEP THENL
   [EXISTS_TAC
     `(x 1 + (Cx(&1) - x 1) pow 2 *
             (tate_x t0 z - x 1 / (Cx(&1) - x 1) pow 2)) *
      (Cx(&1) - (x:num->complex) 0) pow 2` THEN
    EXISTS_TAC
     `(x 0 + (Cx(&1) - x 0) pow 2 *
             (tate_x t0 z - x 0 / (Cx(&1) - x 0) pow 2)) *
      (Cx(&1) - (x:num->complex) 1) pow 2`;
    EXISTS_TAC
     `(x 1 pow 2 + (Cx(&1) - x 1) pow 3 *
       ((--(tate_x t0 z) - tate_y t0 z) -
        x 1 pow 2 / (Cx(&1) - x 1) pow 3)) *
      (Cx(&1) - (x:num->complex) 0) pow 3` THEN
    EXISTS_TAC
     `--((Cx(&1) - (x:num->complex) 1) pow 3 *
         ((Cx(&1) - x 0) *
          (x 0 + (Cx(&1) - x 0) pow 2 *
                 (tate_x t0 z - x 0 / (Cx(&1) - x 0) pow 2)) +
          (x 0 pow 2 + (Cx(&1) - x 0) pow 3 *
                 (tate_y t0 z - x 0 pow 2 / (Cx(&1) - x 0) pow 3))))`] THEN
  (REPEAT CONJ_TAC THENL
    [REPEAT(FIRST [MATCH_MP_TAC TEVALS_RING_ADD; MATCH_MP_TAC TEVALS_RING_SUB;
                   MATCH_MP_TAC TEVALS_RING_MUL; MATCH_MP_TAC TEVALS_RING_POW;
                   MATCH_MP_TAC TEVALS_RING_NEG; CONJ_TAC]) THEN
     ASM_REWRITE_TAC[TEVALS_RING_1] THEN
     MATCH_MP_TAC TEVALS_VAR THEN ARITH_TAC;
     REPEAT(FIRST [MATCH_MP_TAC TEVALS_RING_ADD; MATCH_MP_TAC TEVALS_RING_SUB;
                   MATCH_MP_TAC TEVALS_RING_MUL; MATCH_MP_TAC TEVALS_RING_POW;
                   MATCH_MP_TAC TEVALS_RING_NEG; CONJ_TAC]) THEN
     ASM_REWRITE_TAC[TEVALS_RING_1] THEN
     MATCH_MP_TAC TEVALS_VAR THEN ARITH_TAC;
     ALL_TAC]) THEN
  (SUBGOAL_THEN `~(Cx(&1) - x 0 = Cx(&0)) /\ ~(Cx(&1) - x 1 = Cx(&0))`
   MP_TAC THENL
    [REWRITE_TAC[COMPLEX_SUB_0] THEN CONJ_TAC THEN
     DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
     UNDISCH_TAC `norm(Cx(&1)) < &1` THEN
     REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
     ALL_TAC]) THEN
  SPEC_TAC(`tate_x t0 z`,`X:complex`) THEN
  SPEC_TAC(`tate_y t0 z`,`Y:complex`) THEN
  SPEC_TAC(`(x:num->complex) 0`,`u:complex`) THEN
  SPEC_TAC(`(x:num->complex) 1`,`v:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* (I2), the chord rule for a1 = 1: in Z[[u, v, s]] with q = u v s, the     *)
(* points u, v and u v give (XH_w, YH_w) with D_u = 1-u, D_v = 1-v and       *)
(* D_uv = 1-uv, and the cleared chord rule holds:                            *)
(*   (x3 + x1 + x2)(x2 - x1)^2 = (y2 - y1)^2 + (y2 - y1)(x2 - x1),           *)
(*   y3 (x2 - x1) = -(y2 - y1 + x2 - x1) x3 - (y1 x2 - y2 x1),               *)
(* with x_w = XH_w / D_w^2 and y_w = YH_w / D_w^3, times the needed powers   *)
(* of the D_w.                                                               *)
(* ------------------------------------------------------------------------- *)

let NORM_MUL_LT_LEFT = prove
 (`!z w. ~(z = Cx(&0)) /\ norm w < &1 ==> norm(z * w) < norm z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ]);;

let NORM_MUL_LT_1 = prove
 (`!z w. norm z < &1 /\ norm w < &1 ==> norm(z * w) < &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE]);;

let TATE_TRIDISC_PARAMETERS = prove
 (`!x:num->complex.
        ~(x 0 = Cx(&0)) /\ norm(x 0) < &1 /\
        ~(x 1 = Cx(&0)) /\ norm(x 1) < &1 /\
        ~(x 2 = Cx(&0)) /\ norm(x 2) < &1 /\ ~(x 0 = x 1)
        ==> ?t z w. t IN upper_halfplane /\ nome (&1) t = x 0 * x 1 * x 2 /\
                    nome (&1) z = x 0 /\ nome (&1) w = x 1 /\
                    abs(Im z) < Im t /\ abs(Im w) < Im t /\
                    abs(Im(z + w)) < Im t /\
                    ~(z IN lattice t) /\ ~(w IN lattice t) /\
                    ~(z + w IN lattice t) /\ ~(z - w IN lattice t)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((x:num->complex) 0 * x 1 * x 2 = Cx(&0))` ASSUME_TAC
  THENL [ASM_REWRITE_TAC[COMPLEX_ENTIRE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((x:num->complex) 1 * x 2) < &1 /\ norm(x 0 * x 2) < &1 /\
    norm(x 0 * x 1) < &1`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NORM_MUL_LT_1]; ALL_TAC] THEN
  SUBGOAL_THEN `norm((x:num->complex) 0 * x 1 * x 2) < norm(x 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORM_MUL_LT_LEFT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `norm((x:num->complex) 0 * x 1 * x 2) < norm(x 1)`
  ASSUME_TAC THENL
   [SUBST1_TAC(COMPLEX_RING
     `(x:num->complex) 0 * x 1 * x 2 = x 1 * (x 0 * x 2)`) THEN
    MATCH_MP_TAC NORM_MUL_LT_LEFT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm((x:num->complex) 0 * x 1 * x 2) < norm(x 0 * x 1)`
  ASSUME_TAC THENL
   [SUBST1_TAC(COMPLEX_RING
     `(x:num->complex) 0 * x 1 * x 2 = (x 0 * x 1) * x 2`) THEN
    MATCH_MP_TAC NORM_MUL_LT_LEFT THEN ASM_REWRITE_TAC[COMPLEX_ENTIRE];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm((x:num->complex) 0 * x 1 * x 2) < &1` ASSUME_TAC
  THENL [MATCH_MP_TAC NORM_MUL_LT_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `(x:num->complex) 0 * x 1 * x 2` TATE_NOME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`t:complex`; `(x:num->complex) 0`] TATE_POINT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`t:complex`; `(x:num->complex) 1`] TATE_POINT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`t:complex`; `z:complex`; `w:complex`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `nome (&1) (z + w) = (x:num->complex) 0 * x 1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOME_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(Im(z + w)) < Im t` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < Im(z + w) /\ Im(z + w) < Im t` MP_TAC THENL
     [REWRITE_TAC[GSYM QNOME_1_NORM_LT_1; GSYM QNOME_1_NORM_LT] THEN
      ASM_REWRITE_TAC[];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC NOT_IN_LATTICE_QNOME THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN UNDISCH_TAC `norm((x:num->complex) 0) < &1` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    DISCH_TAC THEN UNDISCH_TAC `norm((x:num->complex) 1) < &1` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    DISCH_TAC THEN UNDISCH_TAC `norm((x:num->complex) 0 * x 1) < &1` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    CONJ_TAC THENL
     [REWRITE_TAC[IM_SUB] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`&1`; `z - w:complex`; `w:complex`] NOME_ADD) THEN
    REWRITE_TAC[COMPLEX_RING `(z - w) + w:complex = z`] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~((x:num->complex) 0 = x 1)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID]]);;

let TEVALS_TATE_POINTS3 = prove
 (`!x t z w.
        ~(x 0 = Cx(&0)) /\ norm(x 0) < &1 /\
        ~(x 1 = Cx(&0)) /\ norm(x 1) < &1 /\
        ~(x 2 = Cx(&0)) /\ norm(x 2) < &1 /\
        t IN upper_halfplane /\ nome (&1) t = x 0 * x 1 * x 2 /\
        nome (&1) z = x 0 /\ nome (&1) w = x 1 /\
        abs(Im z) < Im t /\ abs(Im w) < Im t /\ abs(Im(z + w)) < Im t /\
        ~(z IN lattice t) /\ ~(w IN lattice t) /\ ~(z + w IN lattice t)
        ==> tevals 3 (tate_at_u3 tate_x1_series) x
              (tate_x t z - x 0 / (Cx(&1) - x 0) pow 2) /\
            tevals 3 (tate_at_u3 tate_y1_series) x
              (tate_y t z - x 0 pow 2 / (Cx(&1) - x 0) pow 3) /\
            tevals 3 (tate_at_v3 tate_x1_series) x
              (tate_x t w - x 1 / (Cx(&1) - x 1) pow 2) /\
            tevals 3 (tate_at_v3 tate_y1_series) x
              (tate_y t w - x 1 pow 2 / (Cx(&1) - x 1) pow 3) /\
            tevals 3 (tate_at_uv3 tate_x1_series) x
              (tate_x t (z + w) -
               (x 0 * x 1) / (Cx(&1) - x 0 * x 1) pow 2) /\
            tevals 3 (tate_at_uv3 tate_y1_series) x
              (tate_y t (z + w) -
               (x 0 * x 1) pow 2 / (Cx(&1) - x 0 * x 1) pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `norm((x:num->complex) 1 * x 2) < &1 /\ norm(x 0 * x 2) < &1 /\
    norm(x 0 * x 1) < &1 /\ ~(x 0 * x 1 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORM_MUL_LT_1; COMPLEX_ENTIRE]; ALL_TAC] THEN
  SUBGOAL_THEN `nome (&1) (z + w) = (x:num->complex) 0 * x 1` ASSUME_TAC
  THENL [ASM_REWRITE_TAC[NOME_ADD]; ALL_TAC] THEN
  MP_TAC(SPECL [`\i. if i = 0 then (x:num->complex) 0 else x 1 * x 2`;
                `t:complex`; `z:complex`] TEVALS_TATE_SERIES) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`\i. if i = 0 then (x:num->complex) 1 else x 0 * x 2`;
                `t:complex`; `w:complex`] TEVALS_TATE_SERIES) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING; STRIP_TAC] THEN
  MP_TAC(SPECL [`\i. if i = 0 then (x:num->complex) 0 * x 1 else x 2`;
                `t:complex`; `z + w:complex`] TEVALS_TATE_SERIES) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 TEVALS_TATE_SUBSTITUTIONS));
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 TEVALS_TATE_SUBSTITUTIONS));
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 TEVALS_TATE_SUBSTITUTIONS)));
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 TEVALS_TATE_SUBSTITUTIONS)));
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 TEVALS_TATE_SUBSTITUTIONS)));
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 TEVALS_TATE_SUBSTITUTIONS)))]
  THENL
   [EXISTS_TAC `\i. if i = 0 then (x:num->complex) 0 else x 1 * x 2`;
    EXISTS_TAC `\i. if i = 0 then (x:num->complex) 0 else x 1 * x 2`;
    EXISTS_TAC `\i. if i = 0 then (x:num->complex) 1 else x 0 * x 2`;
    EXISTS_TAC `\i. if i = 0 then (x:num->complex) 1 else x 0 * x 2`;
    EXISTS_TAC `\i. if i = 0 then (x:num->complex) 0 * x 1 else x 2`;
    EXISTS_TAC `\i. if i = 0 then (x:num->complex) 0 * x 1 else x 2`] THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let TATE_H_VALUES = prove
 (`!u X. ~(Cx(&1) - u = Cx(&0))
         ==> u + (Cx(&1) - u) pow 2 * (X - u / (Cx(&1) - u) pow 2) =
             (Cx(&1) - u) pow 2 * X /\
             u pow 2 +
             (Cx(&1) - u) pow 3 * (X - u pow 2 / (Cx(&1) - u) pow 3) =
             (Cx(&1) - u) pow 3 * X`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  UNDISCH_TAC `~(Cx(&1) - u = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let TATE_SERIES_ADDITION = prove
 (`let R = powser_ring integer_ring (:num) in
   let u = poly_var integer_ring 0 in
   let v = poly_var integer_ring 1 in
   let a = ring_sub R (ring_1 R) u in
   let b = ring_sub R (ring_1 R) v in
   let c = ring_sub R (ring_1 R) (ring_mul R u v) in
   let x1 = ring_add R u (ring_mul R (ring_pow R a 2)
                                     (tate_at_u3 tate_x1_series)) in
   let y1 = ring_add R (ring_pow R u 2)
                       (ring_mul R (ring_pow R a 3)
                                   (tate_at_u3 tate_y1_series)) in
   let x2 = ring_add R v (ring_mul R (ring_pow R b 2)
                                     (tate_at_v3 tate_x1_series)) in
   let y2 = ring_add R (ring_pow R v 2)
                       (ring_mul R (ring_pow R b 3)
                                   (tate_at_v3 tate_y1_series)) in
   let x3 = ring_add R (ring_mul R u v)
                       (ring_mul R (ring_pow R c 2)
                                   (tate_at_uv3 tate_x1_series)) in
   let y3 = ring_add R (ring_pow R (ring_mul R u v) 2)
                       (ring_mul R (ring_pow R c 3)
                                   (tate_at_uv3 tate_y1_series)) in
   let dx = ring_sub R (ring_mul R x2 (ring_pow R a 2))
                       (ring_mul R x1 (ring_pow R b 2)) in
   let dy = ring_sub R (ring_mul R y2 (ring_pow R a 3))
                       (ring_mul R y1 (ring_pow R b 3)) in
   ring_mul R
     (ring_add R
       (ring_add R (ring_mul R x3 (ring_mul R (ring_pow R a 2)
                                               (ring_pow R b 2)))
                   (ring_mul R x1 (ring_mul R (ring_pow R b 2)
                                               (ring_pow R c 2))))
       (ring_mul R x2 (ring_mul R (ring_pow R a 2) (ring_pow R c 2))))
     (ring_pow R dx 2) =
   ring_add R (ring_mul R (ring_pow R c 2) (ring_pow R dy 2))
     (ring_mul R (ring_mul R a (ring_mul R b (ring_pow R c 2)))
                 (ring_mul R dy dx)) /\
   ring_mul R y3 (ring_mul R dx (ring_mul R a b)) =
   ring_sub R
     (ring_neg R (ring_mul R c (ring_mul R (ring_add R dy
                                              (ring_mul R (ring_mul R a b) dx))
                                           x3)))
     (ring_mul R (ring_pow R c 3)
                 (ring_sub R (ring_mul R y1 (ring_mul R x2 b))
                             (ring_mul R y2 (ring_mul R x1 a))))`,
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONJ_TAC THEN
  MATCH_MP_TAC TEVAL_IDENTITY THEN EXISTS_TAC `3` THEN
  (REPEAT CONJ_TAC THENL
    [REPEAT(FIRST [MATCH_MP_TAC TSUPP_RING_ADD; MATCH_MP_TAC TSUPP_RING_SUB;
                   MATCH_MP_TAC TSUPP_RING_MUL; MATCH_MP_TAC TSUPP_RING_POW;
                   MATCH_MP_TAC TSUPP_RING_NEG; CONJ_TAC]) THEN
     REWRITE_TAC[TSUPP_RING_1; TSUPP_TATE_SERIES] THEN
     MATCH_MP_TAC TSUPP_VAR THEN ARITH_TAC;
     REPEAT(FIRST [MATCH_MP_TAC TSUPP_RING_ADD; MATCH_MP_TAC TSUPP_RING_SUB;
                   MATCH_MP_TAC TSUPP_RING_MUL; MATCH_MP_TAC TSUPP_RING_POW;
                   MATCH_MP_TAC TSUPP_RING_NEG; CONJ_TAC]) THEN
     REWRITE_TAC[TSUPP_RING_1; TSUPP_TATE_SERIES] THEN
     MATCH_MP_TAC TSUPP_VAR THEN ARITH_TAC;
     ALL_TAC]) THEN
  X_GEN_TAC `x:num->complex` THEN STRIP_TAC THEN
  (SUBGOAL_THEN
    `~(x 0 = Cx(&0)) /\ norm((x:num->complex) 0) < &1 /\
     ~(x 1 = Cx(&0)) /\ norm(x 1) < &1 /\
     ~(x 2 = Cx(&0)) /\ norm(x 2) < &1 /\ ~(x 0 = x 1)`
   STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[ARITH_RULE `0 < 3 /\ 1 < 3 /\ 2 < 3 /\ 0 < 1`];
     ALL_TAC]) THEN
  MP_TAC(SPEC `x:num->complex` TATE_TRIDISC_PARAMETERS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:complex`; `z:complex`; `w:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`x:num->complex`; `t:complex`; `z:complex`; `w:complex`]
    TEVALS_TATE_POINTS3) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC TEVALS_IDENTITY_STEP THENL
   [EXISTS_TAC
     `let u = (x:num->complex) 0 in let v = x 1 in
      let a = Cx(&1) - u in let b = Cx(&1) - v in
      let c = Cx(&1) - u * v in
      let x1 = u + a pow 2 * (tate_x t z - x 0 / (Cx(&1) - x 0) pow 2) in
      let x2 = v + b pow 2 * (tate_x t w - x 1 / (Cx(&1) - x 1) pow 2) in
      let x3 = u * v + c pow 2 *
               (tate_x t (z + w) - (x 0 * x 1) / (Cx(&1) - x 0 * x 1) pow 2) in
      let dx = x2 * a pow 2 - x1 * b pow 2 in
      ((x3 * (a pow 2 * b pow 2) + x1 * (b pow 2 * c pow 2)) +
       x2 * (a pow 2 * c pow 2)) * dx pow 2` THEN
    EXISTS_TAC
     `let u = (x:num->complex) 0 in let v = x 1 in
      let a = Cx(&1) - u in let b = Cx(&1) - v in
      let c = Cx(&1) - u * v in
      let x1 = u + a pow 2 * (tate_x t z - x 0 / (Cx(&1) - x 0) pow 2) in
      let y1 = u pow 2 + a pow 3 *
               (tate_y t z - x 0 pow 2 / (Cx(&1) - x 0) pow 3) in
      let x2 = v + b pow 2 * (tate_x t w - x 1 / (Cx(&1) - x 1) pow 2) in
      let y2 = v pow 2 + b pow 3 *
               (tate_y t w - x 1 pow 2 / (Cx(&1) - x 1) pow 3) in
      let dx = x2 * a pow 2 - x1 * b pow 2 in
      let dy = y2 * a pow 3 - y1 * b pow 3 in
      c pow 2 * dy pow 2 + (a * (b * c pow 2)) * (dy * dx)`;
    EXISTS_TAC
     `let u = (x:num->complex) 0 in let v = x 1 in
      let a = Cx(&1) - u in let b = Cx(&1) - v in
      let c = Cx(&1) - u * v in
      let x1 = u + a pow 2 * (tate_x t z - x 0 / (Cx(&1) - x 0) pow 2) in
      let x2 = v + b pow 2 * (tate_x t w - x 1 / (Cx(&1) - x 1) pow 2) in
      let y3 = (u * v) pow 2 + c pow 3 *
               (tate_y t (z + w) -
                (x 0 * x 1) pow 2 / (Cx(&1) - x 0 * x 1) pow 3) in
      let dx = x2 * a pow 2 - x1 * b pow 2 in
      y3 * (dx * (a * b))` THEN
    EXISTS_TAC
     `let u = (x:num->complex) 0 in let v = x 1 in
      let a = Cx(&1) - u in let b = Cx(&1) - v in
      let c = Cx(&1) - u * v in
      let x1 = u + a pow 2 * (tate_x t z - x 0 / (Cx(&1) - x 0) pow 2) in
      let y1 = u pow 2 + a pow 3 *
               (tate_y t z - x 0 pow 2 / (Cx(&1) - x 0) pow 3) in
      let x2 = v + b pow 2 * (tate_x t w - x 1 / (Cx(&1) - x 1) pow 2) in
      let y2 = v pow 2 + b pow 3 *
               (tate_y t w - x 1 pow 2 / (Cx(&1) - x 1) pow 3) in
      let x3 = u * v + c pow 2 *
               (tate_x t (z + w) - (x 0 * x 1) / (Cx(&1) - x 0 * x 1) pow 2) in
      let dx = x2 * a pow 2 - x1 * b pow 2 in
      let dy = y2 * a pow 3 - y1 * b pow 3 in
      --(c * ((dy + (a * b) * dx) * x3)) -
      c pow 3 * (y1 * (x2 * b) - y2 * (x1 * a))`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  (REPEAT CONJ_TAC THENL
    [REPEAT(FIRST [MATCH_MP_TAC TEVALS_RING_ADD; MATCH_MP_TAC TEVALS_RING_SUB;
                   MATCH_MP_TAC TEVALS_RING_MUL; MATCH_MP_TAC TEVALS_RING_POW;
                   MATCH_MP_TAC TEVALS_RING_NEG; CONJ_TAC]) THEN
     ASM_REWRITE_TAC[TEVALS_RING_1] THEN
     MATCH_MP_TAC TEVALS_VAR THEN ARITH_TAC;
     REPEAT(FIRST [MATCH_MP_TAC TEVALS_RING_ADD; MATCH_MP_TAC TEVALS_RING_SUB;
                   MATCH_MP_TAC TEVALS_RING_MUL; MATCH_MP_TAC TEVALS_RING_POW;
                   MATCH_MP_TAC TEVALS_RING_NEG; CONJ_TAC]) THEN
     ASM_REWRITE_TAC[TEVALS_RING_1] THEN
     MATCH_MP_TAC TEVALS_VAR THEN ARITH_TAC;
     ALL_TAC]) THEN
  (SUBGOAL_THEN
    `~(Cx(&1) - x 0 = Cx(&0)) /\ ~(Cx(&1) - x 1 = Cx(&0)) /\
     ~(Cx(&1) - x 0 * x 1 = Cx(&0))`
   STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[COMPLEX_SUB_0] THEN REPEAT CONJ_TAC THEN
     DISCH_THEN(ASSUME_TAC o SYM) THENL
      [UNDISCH_TAC `norm((x:num->complex) 0) < &1`;
       UNDISCH_TAC `norm((x:num->complex) 1) < &1`;
       MP_TAC(SPECL [`(x:num->complex) 0`; `(x:num->complex) 1`]
         NORM_MUL_LT_1)] THEN
     ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
     ALL_TAC]) THEN
  ASM_SIMP_TAC[TATE_H_VALUES] THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `w:complex`] TATE_ADDITION) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`tate_x t z`,`X1:complex`) THEN
  SPEC_TAC(`tate_y t z`,`Y1:complex`) THEN
  SPEC_TAC(`tate_x t w`,`X2:complex`) THEN
  SPEC_TAC(`tate_y t w`,`Y2:complex`) THEN
  SPEC_TAC(`tate_x t (z + w)`,`X3:complex`) THEN
  SPEC_TAC(`tate_y t (z + w)`,`Y3:complex`) THEN
  SPEC_TAC(`(x:num->complex) 0`,`u:complex`) THEN
  SPEC_TAC(`(x:num->complex) 1`,`v:complex`) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The support bounds: a nonzero coefficient of X1, Y1, a4 or a6 at u^i      *)
(* t^n has i <= 2 n and no other variables; at the points u, v and u v in    *)
(* three variables both exponents of u and v are at most twice that of s,    *)
(* plus the constant of the series in two variables.                         *)
(* ------------------------------------------------------------------------- *)

let TATE_DIVISOR_SUPPORT = prove
 (`!n s i. ~(isum {d | d divides n} (s:num->int) = &0)
           ==> 1 <= n
               ==> (!d. ~(i = n + d) /\ ~(i + d = n) /\ ~(i = n) ==> s d = &0)
                   ==> i <= 2 * n:num`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(isum {d | d divides n} (s:num->int) = &0)` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `d <= n:num` ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:num`; `n:num`] DIVIDES_LE) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
    UNDISCH_TAC `d divides n` THEN DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let TATE_SERIES_SUPPORT = prove
 (`(!m. ~(tate_x1_series m = &0)
        ==> m 0 <= 2 * m 1 /\ (!k. ~(k = 0) /\ ~(k = 1) ==> m k = 0)) /\
   (!m. ~(tate_y1_series m = &0)
        ==> m 0 <= 2 * m 1 /\ (!k. ~(k = 0) /\ ~(k = 1) ==> m k = 0)) /\
   (!m. ~(tate_a4_series m = &0)
        ==> m 0 <= 2 * m 1 /\ (!k. ~(k = 0) /\ ~(k = 1) ==> m k = 0)) /\
   (!m. ~(tate_a6_series m = &0)
        ==> m 0 <= 2 * m 1 /\ (!k. ~(k = 0) /\ ~(k = 1) ==> m k = 0))`,
  REWRITE_TAC[tate_x1_series; tate_y1_series; tate_a4_series;
              tate_a6_series] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `m:num->num` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
  (CONJ_TAC THENL
    [ALL_TAC;
     REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]) THEN
  TRY(ASM_ARITH_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(m:num->num) 0` o
    MATCH_MP TATE_DIVISOR_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let TATE_SUBSTITUTION_SUPPORT = prove
 (`!p c. (!m. ~(p m = &0)
              ==> m 0 <= 2 * m 1 + c /\
                  (!k. ~(k = 0) /\ ~(k = 1) ==> m k = 0))
         ==> (!m. ~(tate_swap2 p m = &0)
                  ==> m 1 <= 2 * m 0 + c /\
                      (!k. ~(k = 0) /\ ~(k = 1) ==> m k = 0)) /\
             (!m. ~(tate_at_u3 p m = &0)
                  ==> m 0 <= 2 * m 2 + c /\ m 1 <= 2 * m 2 + c /\
                      (!k. ~(k = 0) /\ ~(k = 1) /\ ~(k = 2) ==> m k = 0)) /\
             (!m. ~(tate_at_v3 p m = &0)
                  ==> m 0 <= 2 * m 2 + c /\ m 1 <= 2 * m 2 + c /\
                      (!k. ~(k = 0) /\ ~(k = 1) /\ ~(k = 2) ==> m k = 0)) /\
             (!m. ~(tate_at_uv3 p m = &0)
                  ==> m 0 <= 2 * m 2 + c /\ m 1 <= 2 * m 2 + c /\
                      (!k. ~(k = 0) /\ ~(k = 1) /\ ~(k = 2) ==> m k = 0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tate_swap2; tate_at_u3; tate_at_v3; tate_at_uv3] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `m:num->num` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN TRY(ASM_ARITH_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;
the_interface := mf_tateinterface_saved_interface;;
