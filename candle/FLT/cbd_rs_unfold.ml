(* ========================================================================= *)
(* Integrals over slab domains of GL2 of the adeles of a number field k and  *)
(* the unfolding of a sum over the nonzero rows of k^2 to the mirabolic      *)
(* group (Langlands-Tunnell).                                                *)
(*                                                                           *)
(* The two main statements:                                                  *)
(*                                                                           *)
(* RS_SLAB_INTEGRAL_SIEGEL_BOUND: there is a Siegel union whose part in the  *)
(*   slab alpha <= |det g| <= beta has finite Haar measure, such that every  *)
(*   nonnegative Borel function ft that is left invariant under GL2(k) and   *)
(*   integrable over that part is integrable over a slab fundamental domain, *)
(*   with at most that integral.                                             *)
(*                                                                           *)
(* RS_MIRABOLIC_UNFOLD: for ft as above and a nonnegative Borel function qr  *)
(*   of two adeles, the integral over (slab domain) x (fundamental domain of *)
(*   the ideles modulo the principal ideles) of ft(z(t) g) times the sum of  *)
(*   qr(t (a1,a2) g) over the nonzero rows (a1,a2) of k^2 is a positive      *)
(*   constant c0 times                                                       *)
(*   the integral of ft(n(x) z(u) d(t) v) qr(u * lower row of v) / |t| over  *)
(*   (box) x (ideles) x (fundamental domain) x (maximal compact subgroup),   *)
(*   whenever the latter function is integrable.                             *)
(*                                                                           *)
(* Contents, in this order:                                                  *)
(*   - general measure theory (unfolding of an integral                      *)
(*     along a sequence of measure preserving maps with a.e. disjoint        *)
(*     images, restriction to subsets, fundamental domains and covers,       *)
(*     Tonelli by slices, reassociation of products, transfer of integrals   *)
(*     between product measures, swap of the factors, Borel maps);           *)
(*   - RS_SLAB_INTEGRAL_SIEGEL_BOUND;                                        *)
(*   - the Haar measure of GL2 of the adeles in the coordinates              *)
(*     (x,u,t,v) |-> n(x) z(u) d(t) v with the weight 1/|t|                  *)
(*     (RSUA_IWASAWA_PROD, from the theorem of the tree                      *)
(*     ADELE_GL2_HAAR_INTEGRAL_EQ_SCALE_IWASAWA_COORD);                      *)
(*   - the action of the matrices [a,b;0,1] of GL2(k) on the coordinates     *)
(*     (RSUA_ACTION, RSUA_ACTION_MATRIX), representatives of the nonzero     *)
(*     rows (RSUA_ROW_REPRESENTATIVES) and the two unfoldings (RSUA_XSIDE,   *)
(*     RSUA_GSIDE, RSUA_XCORE, RSUA_GCORE, RSUA_CORE_FIXED);                 *)
(*   - the transfer from the box and the fundamental domain to the Haar      *)
(*     measures (RSUA_TRANSFER_X), the scaling by the centre (RSUA_USCALE,   *)
(*     RSUA_PI_DET_NORM, RSUA_GG_SCALE) and the norm band (RSUA_BAND);       *)
(*   - RSUA_MIRABOLIC_CORE (all choices as parameters; monotone convergence  *)
(*     on the product and on the idele domain) and RS_MIRABOLIC_UNFOLD.      *)
(*                                                                           *)
(* The types of the adeles and of GL2 of the adeles are abbreviated in this  *)
(* file by rsua_ad and rsua_gl (type abbreviations, removed at the end).     *)
(* The values rsua_tm_..., rsua_..._tac and rsua_..._conv are terms, tactics *)
(* and a conversion used to state and prove the lemmas RSUA_...; lemmas with *)
(* other names are general.                                                  *)
(* ========================================================================= *)

let cbd_rs_unfold_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcarrier.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/siegelvolume.ml";;
type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := true;;

let cbd_rs_unfold_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas on measure spaces.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A measure preserving bijection f with inverse f' and a measurable set d:  *)
(* the integral of h(f' y) over d is the integral of h over the preimage of  *)
(* d under f.                                                                *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_TRANSLATE_CASES = prove
 (`!(m:A measure_space) (f:A->A) (f':A->A) (d:A->bool) (h:A->real).
        (!x. x IN measure_carrier m ==> f x IN measure_carrier m) /\
        (!x. x IN measure_carrier m ==> f'(f x) = x) /\
        pushforward_measure f (measure_carrier m) m = m /\
        d IN measure_sets m /\
        measure_measurable m (lift o h)
        ==> measure_measurable m
              (lift o (\x. if f x IN d then h x else &0)) /\
            measure_measurable m
              (lift o (\y. if y IN d then h(f' y) else &0)) /\
            (measure_real_integrable m (\y. if y IN d then h(f' y) else &0) <=>
             measure_real_integrable m (\x. if f x IN d then h x else &0)) /\
            measure_real_integral m (\y. if y IN d then h(f' y) else &0) =
            measure_real_integral m (\x. if f x IN d then h x else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN measure_carrier (m:A measure_space) /\ (f:A->A) x IN
     (d:A->bool)} IN measure_sets m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(f:A->A):A->A`; `measure_carrier(m:A measure_space)`;
                   `(m:A measure_space):A measure_space`] PUSHFORWARD_MEASURE)
                     THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\a:(A->bool)->bool. (d:A->bool) IN a` o
               CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (m:A measure_space) (lift o (\x:A. if (f:A->A) x IN
     (d:A->bool) then (h:A->real) x else &0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
    EXISTS_TAC
     `lift o (\x:A. if x IN {x | x IN measure_carrier (m:A measure_space) /\
       (f:A->A) x IN (d:A->bool)}
                    then (h:A->real) x else &0)` THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CASES_ZERO] THEN
    SIMP_TAC[o_THM; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(f:A->A):A->A`; `measure_carrier(m:A measure_space)`;
                 `(m:A measure_space):A measure_space`;
                 `lift o (\y:A. if y IN (d:A->bool) then (h:A->real)((f':A->A)
                   y) else &0)`]
        MEASURE_MEASURABLE_PUSHFORWARD) THEN
  MP_TAC(ISPECL [`(f:A->A):A->A`; `measure_carrier(m:A measure_space)`;
                 `(m:A measure_space):A measure_space`;
                 `\y:A. if y IN (d:A->bool) then (h:A->real)((f':A->A) y) else
                   &0`]
        MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
    EXISTS_TAC `lift o (\x:A. if (f:A->A) x IN (d:A->bool) then (h:A->real) x
      else &0)` THEN
    ASM_SIMP_TAC[o_THM];
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Partial sums of a sequence with at most one nonzero term c >= 0.          *)
(* ------------------------------------------------------------------------- *)

let REALLIM_SUM_CASES_UNIQUE = prove
 (`!(P:num->bool) c.
        &0 <= c /\ (c = &0 \/ ?!n. P n)
        ==> (!N. sum (0..N) (\n. if P n then c else &0) <= c) /\
            ((\N. sum (0..N) (\n. if P n then c else &0)) ---> c)
            sequentially`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [ASM_REWRITE_TAC[COND_ID; SUM_0; REAL_LE_REFL; REALLIM_CONST];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n0:num` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [EXISTS_UNIQUE]) THEN
  SUBGOAL_THEN `!n:num. P n <=> n = n0` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUM_DELTA; IN_NUMSEG; LE_0] THEN CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    MATCH_MP_TAC REALLIM_EVENTUALLY THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `n0:num` THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding along a sequence of measure preserving bijections e n (with     *)
(* inverses e' n): if almost every point where h is not 0 has exactly one    *)
(* translate e n x in the measurable set d, then the integral of h is the    *)
(* integral over d of the sum of the h(e' n y), in the sense of monotone     *)
(* convergence of the partial sums.                                          *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_UNFOLD_SEQUENCE = prove
 (`!(m:A measure_space) (e:num->A->A) (e':num->A->A) (d:A->bool)
    (h:A->real).
        (!n x. x IN measure_carrier m ==> e n x IN measure_carrier m) /\
        (!n x. x IN measure_carrier m ==> e' n x IN measure_carrier m) /\
        (!n x. x IN measure_carrier m ==> e' n (e n x) = x) /\
        (!n. pushforward_measure (e n) (measure_carrier m) m = m) /\
        d IN measure_sets m /\
        (!x. x IN measure_carrier m ==> &0 <= h x) /\
        measure_ae m (\x. h x = &0 \/ ?!n. e n x IN d) /\
        measure_real_integrable m h
        ==> (!n. measure_real_integrable m
                   (\y. if y IN d then h(e' n y) else &0)) /\
            (!N. measure_real_integral m
                   (\y. sum (0..N) (\n. if y IN d then h(e' n y) else &0)) <=
                 measure_real_integral m h) /\
            ((\N. measure_real_integral m
                   (\y. sum (0..N) (\n. if y IN d then h(e' n y) else &0)))
             ---> measure_real_integral m h) sequentially /\
            ?(gg:A->real). measure_real_integrable m gg /\
                measure_ae m
                 (\y. ((\N. sum (0..N)
                             (\n. if y IN d then h(e' n y) else &0))
                       ---> gg y) sequentially) /\
                measure_real_integral m gg = measure_real_integral m h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. measure_measurable (m:A measure_space)
          (lift o (\x:A. if (e:num->A->A) n x IN (d:A->bool) then (h:A->real) x
            else &0)) /\
        measure_measurable m
          (lift o (\y:A. if y IN d then h((e':num->A->A) n y) else &0)) /\
        (measure_real_integrable m
          (\y:A. if y IN d then h(e' n y) else &0) <=>
         measure_real_integrable m (\x:A. if e n x IN d then h x else &0)) /\
        measure_real_integral m (\y:A. if y IN d then h(e' n y) else &0) =
        measure_real_integral m (\x:A. if e n x IN d then h x else &0)`
  (LABEL_TAC "tr") THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_TRANSLATE_CASES THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable (m:A measure_space) (\x:A. if (e:num->A->A) n x
     IN (d:A->bool) then (h:A->real) x else &0)`
  (LABEL_TAC "psi") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`(m:A measure_space):A measure_space`;
                   `\x:A. if (e:num->A->A) (n:num) x IN (d:A->bool) then
                     (h:A->real) x else &0`;
                   `(h:A->real):A->real`] MEASURE_REAL_INTEGRABLE_POS_MONO)
                     THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. measure_real_integrable (m:A measure_space)
          (\y:A. sum (0..N) (\n. if y IN (d:A->bool) then
            (h:A->real)((e':num->A->A) n y) else &0)) /\
        measure_real_integrable m
          (\x:A. sum (0..N) (\n. if (e:num->A->A) n x IN d then h x else &0))
            /\
        measure_real_integral m
          (\y:A. sum (0..N) (\n. if y IN d then h(e' n y) else &0)) =
        measure_real_integral m
          (\x:A. sum (0..N) (\n. if e n x IN d then h x else &0))`
  (LABEL_TAC "sums") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`(m:A measure_space):A measure_space`;
      `\(n:num) (y:A). if y IN (d:A->bool) then (h:A->real)((e':num->A->A) n y)
        else &0`;
      `0..N`] MEASURE_REAL_INTEGRAL_SUM) THEN
    MP_TAC(ISPECL
     [`(m:A measure_space):A measure_space`;
      `\(n:num) (x:A). if (e:num->A->A) n x IN (d:A->bool) then (h:A->real) x
        else &0`;
      `0..N`] MEASURE_REAL_INTEGRAL_SUM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae (m:A measure_space)
     (\x:A. (!N. sum (0..N) (\n. if (e:num->A->A) n x IN (d:A->bool) then
       (h:A->real) x else &0) <= h x) /\
            ((\N. sum (0..N) (\n. if e n x IN d then h x else &0))
             ---> h x) sequentially)`
  (LABEL_TAC "ae") THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:A. (h:A->real) x = &0 \/ ?!n. (e:num->A->A) n x IN
      (d:A->bool)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC(ISPECL [`\n:num. (e:num->A->A) n x IN (d:A->bool)`; `(h:A->real) x`]
      REALLIM_SUM_CASES_UNIQUE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. measure_real_integral (m:A measure_space)
          (\x:A. sum (0..N) (\n. if (e:num->A->A) n x IN (d:A->bool) then
            (h:A->real) x else &0)) <=
        measure_real_integral m h`
  (LABEL_TAC "bd") THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ae" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(m:A measure_space):A measure_space`;
    `\(N:num) (x:A).
        sum (0..N) (\n. if (e:num->A->A) n x IN (d:A->bool) then (h:A->real) x
          else &0)`;
    `measure_real_integral (m:A measure_space) (h:A->real)`]
   MEASURE_MONOTONE_CONVERGENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN X_GEN_TAC `N:num` THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
      REWRITE_TAC[REAL_LE_ADDR] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `(g2:A->real):A->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "g2ae") (LABEL_TAC "g2lim")))) THEN
  SUBGOAL_THEN
   `((\N. measure_real_integral (m:A measure_space)
            (\x:A. sum (0..N) (\n. if (e:num->A->A) n x IN (d:A->bool) then
              (h:A->real) x else &0)))
     ---> measure_real_integral m h) sequentially`
  (LABEL_TAC "hlim") THENL
   [SUBGOAL_THEN
     `measure_real_integral (m:A measure_space) (h:A->real) =
       measure_real_integral m (g2:A->real)`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`(m:A measure_space):A measure_space`;
      `(h:A->real):A->real`; `(g2:A->real):A->real`]
      MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    USE_THEN "ae" (fun th1 -> USE_THEN "g2ae" (fun th2 ->
      MP_TAC(CONJ th1 th2))) THEN
    REWRITE_TAC[GSYM MEASURE_AE_AND] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`sequentially`;
      `\N. sum (0..N) (\n. if (e:num->A->A) n x IN (d:A->bool)
                           then (h:A->real) x else &0)`;
      `(h:A->real) x`; `(g2:A->real) x`] REALLIM_UNIQUE) THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(m:A measure_space):A measure_space`;
    `\(N:num) (y:A).
        sum (0..N) (\n. if y IN (d:A->bool) then (h:A->real)((e':num->A->A) n
          y) else &0)`;
    `measure_real_integral (m:A measure_space) (h:A->real)`]
   MEASURE_MONOTONE_CONVERGENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN X_GEN_TAC `N:num` THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
      REWRITE_TAC[REAL_LE_ADDR] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `(g1:A->real):A->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "g1ae") (LABEL_TAC "g1lim")))) THEN
  EXISTS_TAC `(g1:A->real):A->real` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`sequentially`;
    `\N. measure_real_integral (m:A measure_space)
          (\x:A. sum (0..N) (\n. if (e:num->A->A) n x IN (d:A->bool)
                                 then (h:A->real) x else &0))`;
    `measure_real_integral (m:A measure_space) (g1:A->real)`;
    `measure_real_integral (m:A measure_space) (h:A->real)`]
   REALLIM_UNIQUE) THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY]);;

(* ------------------------------------------------------------------------- *)
(* The converse: if the partial sums over d converge almost everywhere to    *)
(* an integrable function g, then h is integrable with the integral of g.    *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRABLE_UNFOLD_SEQUENCE = prove
 (`!(m:A measure_space) (e:num->A->A) (e':num->A->A) (d:A->bool)
    (h:A->real) (gg:A->real).
        (!n x. x IN measure_carrier m ==> e n x IN measure_carrier m) /\
        (!n x. x IN measure_carrier m ==> e' n x IN measure_carrier m) /\
        (!n x. x IN measure_carrier m ==> e' n (e n x) = x) /\
        (!n. pushforward_measure (e n) (measure_carrier m) m = m) /\
        d IN measure_sets m /\
        measure_measurable m (lift o h) /\
        (!x. x IN measure_carrier m ==> &0 <= h x) /\
        measure_ae m (\x. h x = &0 \/ ?!n. e n x IN d) /\
        measure_real_integrable m gg /\
        measure_ae m
         (\y. ((\N. sum (0..N) (\n. if y IN d then h(e' n y) else &0))
               ---> gg y) sequentially)
        ==> measure_real_integrable m h /\
            measure_real_integral m h = measure_real_integral m gg`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "e1 e2 e3 inv dm hm hpos hae gint gae" THEN
  SUBGOAL_THEN
   `!n. measure_measurable (m:A measure_space)
          (lift o (\x:A. if (e:num->A->A) n x IN (d:A->bool) then (h:A->real) x
            else &0)) /\
        measure_measurable m
          (lift o (\y:A. if y IN d then h((e':num->A->A) n y) else &0)) /\
        (measure_real_integrable m
          (\y:A. if y IN d then h(e' n y) else &0) <=>
         measure_real_integrable m (\x:A. if e n x IN d then h x else &0)) /\
        measure_real_integral m (\y:A. if y IN d then h(e' n y) else &0) =
        measure_real_integral m (\x:A. if e n x IN d then h x else &0)`
  (LABEL_TAC "tr") THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_TRANSLATE_CASES THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae (m:A measure_space)
     (\y:A. !N. sum (0..N) (\n. if y IN (d:A->bool) then
       (h:A->real)((e':num->A->A) n y) else &0) <= (gg:A->real) y)`
  (LABEL_TAC "dom") THENL
   [USE_THEN "gae" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    X_GEN_TAC `y:A` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\N. sum (0..N) (\n. if (y:A) IN (d:A->bool) then
       (h:A->real)((e':num->A->A) n y) else &0)`;
      `(gg:A->real) y`; `N:num`] REALLIM_INCREASING_LE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_LE_ADDR] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable (m:A measure_space) (\y:A. if y IN (d:A->bool)
     then (h:A->real)((e':num->A->A) n y) else &0)`
  (LABEL_TAC "phi") THENL
   [X_GEN_TAC `p:num` THEN
    MP_TAC(ISPECL
     [`(m:A measure_space):A measure_space`;
      `\y:A. min (if y IN (d:A->bool) then (h:A->real)((e':num->A->A) (p:num)
        y) else &0)
                 (abs((gg:A->real) y))`;
      `\y:A. if y IN (d:A->bool) then (h:A->real)((e':num->A->A) (p:num) y)
        else &0`]
     MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
    ANTS_TAC THENL
     [USE_THEN "dom" (MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
      X_GEN_TAC `y:A` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> min a (abs b) = a`) THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum (0..p) (\n. if (y:A) IN (d:A->bool) then (h:A->real)((e':num->A->A)
         n y) else &0)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`\n. if (y:A) IN (d:A->bool) then (h:A->real)((e':num->A->A) n y) else
         &0`;
        `sum (0..p) (\n. if (y:A) IN (d:A->bool) then
          (h:A->real)((e':num->A->A) n y) else &0)`;
        `0..p`] SUM_POS_BOUND) THEN
      REWRITE_TAC[FINITE_NUMSEG; REAL_LE_REFL; IN_NUMSEG; LE_0] THEN
      ANTS_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[REAL_LE_REFL];
        DISCH_THEN(MP_TAC o SPEC `p:num`) THEN REWRITE_TAC[LE_REFL]];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_DOMINATED THEN
    EXISTS_TAC `\y:A. abs((gg:A->real) y)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_MIN THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ABS THEN
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE]];
      USE_THEN "gint" (MP_TAC o
        GEN_REWRITE_RULE I [MEASURE_REAL_INTEGRABLE_ABS_EQ]) THEN
      SIMP_TAC[];
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `&0 <= (if (y:A) IN (d:A->bool) then (h:A->real)((e':num->A->A) (p:num)
         y) else &0)`
      MP_TAC THENL
       [COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
        SPEC_TAC(`if (y:A) IN (d:A->bool) then (h:A->real)((e':num->A->A)
          (p:num) y) else &0`,
                 `a:real`) THEN
        GEN_TAC THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable (m:A measure_space) (\x:A. if (e:num->A->A) n x
     IN (d:A->bool) then (h:A->real) x else &0)`
  (LABEL_TAC "psi") THENL
   [GEN_TAC THEN USE_THEN "phi" (MP_TAC o SPEC `n:num`) THEN
    USE_THEN "tr" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. measure_real_integrable (m:A measure_space)
          (\y:A. sum (0..N) (\n. if y IN (d:A->bool) then
            (h:A->real)((e':num->A->A) n y) else &0)) /\
        measure_real_integrable m
          (\x:A. sum (0..N) (\n. if (e:num->A->A) n x IN d then h x else &0))
            /\
        measure_real_integral m
          (\y:A. sum (0..N) (\n. if y IN d then h(e' n y) else &0)) =
        measure_real_integral m
          (\x:A. sum (0..N) (\n. if e n x IN d then h x else &0))`
  (LABEL_TAC "sums") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`(m:A measure_space):A measure_space`;
      `\(n:num) (y:A). if y IN (d:A->bool) then (h:A->real)((e':num->A->A) n y)
        else &0`;
      `0..N`] MEASURE_REAL_INTEGRAL_SUM) THEN
    MP_TAC(ISPECL
     [`(m:A measure_space):A measure_space`;
      `\(n:num) (x:A). if (e:num->A->A) n x IN (d:A->bool) then (h:A->real) x
        else &0`;
      `0..N`] MEASURE_REAL_INTEGRAL_SUM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. measure_real_integral (m:A measure_space)
          (\x:A. sum (0..N) (\n. if (e:num->A->A) n x IN (d:A->bool) then
            (h:A->real) x else &0)) <=
        measure_real_integral m (gg:A->real)`
  (LABEL_TAC "bd") THENL
   [GEN_TAC THEN
    USE_THEN "sums" (fun th -> REWRITE_TAC
      [GSYM(CONJUNCT2(CONJUNCT2(SPEC `N:num` th)))]) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "dom" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae (m:A measure_space)
     (\x:A. ((\N. sum (0..N) (\n. if (e:num->A->A) n x IN (d:A->bool) then
       (h:A->real) x else &0))
             ---> h x) sequentially)`
  (LABEL_TAC "ae") THENL
   [USE_THEN "hae" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`\n:num. (e:num->A->A) n x IN (d:A->bool)`; `(h:A->real) x`]
      REALLIM_SUM_CASES_UNIQUE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(m:A measure_space):A measure_space`;
    `\(N:num) (x:A).
        sum (0..N) (\n. if (e:num->A->A) n x IN (d:A->bool) then (h:A->real) x
          else &0)`;
    `measure_real_integral (m:A measure_space) (gg:A->real)`]
   MEASURE_MONOTONE_CONVERGENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN X_GEN_TAC `N:num` THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
      REWRITE_TAC[REAL_LE_ADDR] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `(g2:A->real):A->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "g2ae") (K ALL_TAC)))) THEN
  SUBGOAL_THEN `measure_real_integrable (m:A measure_space) (h:A->real)`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(m:A measure_space):A measure_space`;
     `(h:A->real):A->real`; `(g2:A->real):A->real`]
      MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
    ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    USE_THEN "ae" (fun th1 -> USE_THEN "g2ae" (fun th2 ->
      MP_TAC(CONJ th1 th2))) THEN
    REWRITE_TAC[GSYM MEASURE_AE_AND] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`sequentially`;
      `\N. sum (0..N) (\n. if (e:num->A->A) n x IN (d:A->bool)
                           then (h:A->real) x else &0)`;
      `(h:A->real) x`; `(g2:A->real) x`] REALLIM_UNIQUE) THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(m:A measure_space):A measure_space`; `(e:num->A->A):num->A->A`;
     `(e':num->A->A):num->A->A`; `(d:A->bool):A->bool`;
    `(h:A->real):A->real`] MEASURE_REAL_INTEGRAL_UNFOLD_SEQUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `(g1:A->real):A->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "g1ae") ASSUME_TAC)) o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `measure_real_integral (m:A measure_space) (g1:A->real) =
     measure_real_integral m (gg:A->real)`
  MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`(m:A measure_space):A measure_space`; `(g1:A->real):A->real`;
    `(gg:A->real):A->real`]
    MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  USE_THEN "g1ae" (fun th1 -> USE_THEN "gae" (fun th2 ->
    MP_TAC(CONJ th1 th2))) THEN
  REWRITE_TAC[GSYM MEASURE_AE_AND] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
  X_GEN_TAC `y:A` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`sequentially`;
    `\N. sum (0..N) (\n. if (y:A) IN (d:A->bool) then
      (h:A->real)((e':num->A->A) n y) else &0)`;
    `(g1:A->real) y`; `(gg:A->real) y`] REALLIM_UNIQUE) THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY]);;

(* ------------------------------------------------------------------------- *)
(* The integral over a measurable subset s of a measurable set t, read on    *)
(* the restriction to t.                                                     *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_RESTRICT_SUBSET = prove
 (`!(m:A measure_space) (s:A->bool) (t:A->bool) (gg:A->real).
        s IN measure_sets m /\ t IN measure_sets m /\ s SUBSET t
        ==> (measure_real_integrable (restrict_measure m s) gg <=>
             measure_real_integrable (restrict_measure m t)
               (\x. if x IN s then gg x else &0)) /\
            measure_real_integral (restrict_measure m s) gg =
            measure_real_integral (restrict_measure m t)
              (\x. if x IN s then gg x else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`restrict_measure (m:A measure_space) t`; `s:A->bool`;
                 `gg:A->real`] MEASURE_REAL_INTEGRAL_RESTRICT) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE_RESTRICT_MEASURE_SUBSET; RESTRICT_MEASURE;
               IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Two type abbreviations for this file only (removed at its end): the type  *)
(* of the adeles of a number field on the type A and the type of the 2 x 2   *)
(* matrices over it.                                                         *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("rsua_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("rsua_gl",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;

(* ------------------------------------------------------------------------- *)
(* A subgroup gam acting by left translation on a measurable set s that it   *)
(* maps into itself: this is a group action on s, and it preserves the       *)
(* restriction to s of a left invariant measure.                             *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_MEASURE_RESTRICT_SUBGROUP_ACTION = prove
 (`!(G:A group) (m:A measure_space) (gam:A->bool) (s:A->bool).
        left_invariant_measure G m /\ gam subgroup_of G /\
        s IN measure_sets m /\
        (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s)
        ==> group_action (subgroup_generated G gam) s (group_mul G) /\
            (!z. z IN gam
                 ==> pushforward_measure (group_mul G z) s
                       (restrict_measure m s) = restrict_measure m s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  SUBGOAL_THEN `!x:A. x IN s ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN gam ==> z IN group_carrier G /\ group_inv G z IN gam`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_action] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN ASM_SIMP_TAC[GROUP_MUL_LID] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                 `group_mul G (z:A)`; `s:A->bool`]
        PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `x = group_mul G (group_inv G z) (group_mul G z (x:A))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                 GROUP_INV];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A fundamental domain d of a countably infinite group acting by measure    *)
(* preserving maps, and a measurable set s that meets the orbit of every     *)
(* point of d: the integral over d of a nonnegative invariant function is    *)
(* at most its integral over s.                                              *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_LE_COVER = prove
 (`!(H:B group) (act:B->A->A) (m:A measure_space) (d:A->bool) (s:A->bool)
    (f:A->real).
        group_action H (measure_carrier m) act /\
        COUNTABLE (group_carrier H) /\ INFINITE (group_carrier H) /\
        (!w. w IN group_carrier H
             ==> pushforward_measure (act w) (measure_carrier m) m = m) /\
        fundamental_domain (group_carrier H) act m d /\
        s IN measure_sets m /\
        (!x. x IN d ==> ?w. w IN group_carrier H /\ act w x IN s) /\
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        (!w x. w IN group_carrier H /\ x IN measure_carrier m
               ==> f(act w x) = f x) /\
        measure_real_integrable m (\x. if x IN s then f x else &0)
        ==> measure_real_integrable m (\x. if x IN d then f x else &0) /\
            measure_real_integral m (\x. if x IN d then f x else &0) <=
            measure_real_integral m (\x. if x IN s then f x else &0)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "act cnt inf inv fd sm cov fm fpos finv sint" THEN
  MP_TAC(ISPEC `group_carrier (H:B group)` COUNTABLE_AS_INJECTIVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `(z:num->B):num->B`
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "zinj"))) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `(!n. (z:num->B) n IN group_carrier (H:B group)) /\
      (!w. w IN group_carrier H ==> ?n. (z:num->B) n = w)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[th; IN_IMAGE; IN_UNIV] THEN MESON_TAC[]; ALL_TAC]) THEN
  SUBGOAL_THEN `(d:A->bool) IN measure_sets (m:A measure_space)` ASSUME_TAC
    THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(m:A measure_space):A measure_space`; `\n:num. (act:B->A->A) ((z:num->B)
     n)`;
    `\n:num. (act:B->A->A) (group_inv (H:B group) ((z:num->B) n))`;
      `(d:A->bool):A->bool`;
    `\x:A. if x IN (s:A->bool) then (f:A->real) x else &0`]
   MEASURE_REAL_INTEGRAL_UNFOLD_SEQUENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[group_action];
      ASM_SMT_TAC[group_action; GROUP_INV];
      ASM_SMT_TAC[GROUP_ACTION_LINV];
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_LE_REFL];
      MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x:A. ?!w:B. w IN group_carrier (H:B group) /\ (act:B->A->A)
        w x IN (d:A->bool)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FUNDAMENTAL_DOMAIN_AE_UNIQUE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      STRIP_TAC THEN DISJ2_TAC THEN CONJ_TAC THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `(gg:A->real):A->real` (CONJUNCTS_THEN2 (LABEL_TAC
    "gint")
    (CONJUNCTS_THEN2 (LABEL_TAC "gae") (LABEL_TAC "geq"))) o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `measure_ae (m:A measure_space) (\y:A. (if y IN (d:A->bool) then (f:A->real)
     y else &0) <= (gg:A->real) y)`
  (LABEL_TAC "le") THENL
   [USE_THEN "gae" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    X_GEN_TAC `y:A` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(y:A) IN (d:A->bool)` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_TAC THEN REMOVE_THEN "cov" (MP_TAC o SPEC `y:A`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `?n0. (z:num->B) n0 = group_inv (H:B group) w`
      (X_CHOOSE_TAC `n0:num`) THENL [ASM_SMT_TAC[GROUP_INV]; ALL_TAC] THEN
      MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
      EXISTS_TAC
       `\N. sum (0..N)
             (\n. if (act:B->A->A) (group_inv (H:B group) ((z:num->B) n)) y IN
               (s:A->bool)
                  then (f:A->real) (act (group_inv H (z n)) y) else &0)` THEN
      ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
      EXISTS_TAC `n0:num` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\n. if (act:B->A->A) (group_inv (H:B group) ((z:num->B) n)) y IN
         (s:A->bool)
             then (f:A->real) (act (group_inv H (z n)) y) else &0`;
        `sum (0..N)
          (\n. if (act:B->A->A) (group_inv (H:B group) ((z:num->B) n)) y IN
            (s:A->bool)
               then (f:A->real) (act (group_inv H (z n)) y) else &0)`;
        `0..N`] SUM_POS_BOUND) THEN
      REWRITE_TAC[FINITE_NUMSEG; REAL_LE_REFL; IN_NUMSEG; LE_0] THEN
      ANTS_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[REAL_LE_REFL] THEN
        ASM_SMT_TAC[group_action; GROUP_INV];
        DISCH_THEN(MP_TAC o SPEC `n0:num`) THEN
        ASM_SIMP_TAC[GROUP_INV_INV; GROUP_INV]];
      REWRITE_TAC[SUM_0] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`sequentially`; `\N:num. &0`; `&0`; `(gg:A->real) y`]
        REALLIM_UNIQUE) THEN
      ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; REALLIM_CONST] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (m:A measure_space) (lift o (\y:A. if y IN (d:A->bool)
     then (f:A->real) y else &0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(m:A measure_space):A measure_space`;
    `\y:A. min (if y IN (d:A->bool) then (f:A->real) y else &0)
      (abs((gg:A->real) y))`;
    `\y:A. if y IN (d:A->bool) then (f:A->real) y else &0`]
   MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
  ANTS_TAC THENL
   [USE_THEN "le" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    X_GEN_TAC `y:A` THEN REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> min a (abs b) = a`) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `measure_real_integrable (m:A measure_space)
     (\y:A. min (if y IN (d:A->bool) then (f:A->real) y else &0)
       (abs((gg:A->real) y)))`
  MP_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_DOMINATED THEN
    EXISTS_TAC `\y:A. abs((gg:A->real) y)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_MIN THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ABS THEN
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE]];
      USE_THEN "gint" (MP_TAC o
        GEN_REWRITE_RULE I [MEASURE_REAL_INTEGRABLE_ABS_EQ]) THEN
      SIMP_TAC[];
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= (if (y:A) IN (d:A->bool) then (f:A->real) y else &0)`
      MP_TAC THENL
       [COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
        SPEC_TAC(`if (y:A) IN (d:A->bool) then (f:A->real) y else &0`,`a:real`)
          THEN
        GEN_TAC THEN REAL_ARITH_TAC]];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "geq" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pushforward of a Haar measure under a right translation is a Haar     *)
(* measure (the text of a local lemma of FLT/siegelvolume.ml).               *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_PUSHFORWARD_RIGHT_TRANSLATE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (y:A).
     haar_measure G top m /\ y IN group_carrier G
     ==> haar_measure G top
          (pushforward_measure (\x:A. group_mul G x y)
           (group_carrier G) m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
              [left_invariant_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [topological_group]) THEN
  SUBGOAL_THEN `!x:A. x IN measure_carrier m ==> group_mul G x y IN
                group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `top:A topology`;
                   `\x:A. group_mul G x y`;
                   `\x:A. group_mul G x (group_inv G y)`;
                   `m:A measure_space`]
                  RADON_MEASURE_PUSHFORWARD_HOMEOMORPHIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[homeomorphic_maps] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `y:A`]
                    TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
      ASM_SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `group_inv G (y:A)`]
                    TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
      ASM_SIMP_TAC[GROUP_INV; HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID]];
    REWRITE_TAC[left_invariant_measure] THEN
    ASM_SIMP_TAC[PUSHFORWARD_MEASURE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\x:A. group_mul G x y`; `group_mul G (a:A)`;
                   `\x:A. group_mul G (group_mul G a x) y`;
                   `group_carrier G:A->bool`; `group_carrier G:A->bool`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE_COMPOSE) THEN
    MP_TAC(ISPECL [`group_mul G (a:A)`; `\x:A. group_mul G x y`;
                   `\x:A. group_mul G (group_mul G a x) y`;
                   `group_carrier G:A->bool`; `group_carrier G:A->bool`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE_COMPOSE) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC;
    SUBGOAL_THEN `{x:A | x IN group_carrier G /\ group_mul G x y IN
                   group_carrier G} =
                  group_carrier G` ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[GROUP_MUL];
      ALL_TAC] THEN
    UNDISCH_TAC `~measure_null m (group_carrier G:A->bool)` THEN
    REWRITE_TAC[measure_null] THEN
    ASM_SIMP_TAC[PUSHFORWARD_MEASURE; IN_ELIM_THM; SUBSET_REFL]]);;

(* ========================================================================= *)
(* Integrals over slab domains: the Siegel bound.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Right translates of a Siegel set cut in the centre have finite Haar       *)
(* measure (the text of a local lemma of FLT/siegelvolume.ml).               *)
(* ------------------------------------------------------------------------- *)

let RSUA_SIEGEL_RIGHT_TRANSLATE_HAAR_FINITE = prove
 (`!(k:A ring) m c u d1 d2 x.
     number_field k /\
     haar_measure (general_linear_group (adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k)) m /\
     &0 < c /\ &0 < d1 /\
     x IN group_carrier (general_linear_group (adele_ring k))
     ==> IMAGE (\h. ring_matrix_mul (adele_ring k) h x)
               (centre_cut_siegel_set k c u d1 d2) IN measure_finite m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SV_GL_MUL] THEN
  SUBGOAL_THEN `measure_carrier
                (m:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2)) measure_space) =
                group_carrier (general_linear_group
                               (adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
     `pushforward_measure
       (\h. group_mul (general_linear_group (adele_ring (k:A ring))) h
             (group_inv (general_linear_group (adele_ring k))
              (x:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2)))))
       (group_carrier (general_linear_group (adele_ring k))) m`;
     `c:real`; `u:real`; `d1:real`; `d2:real`]
     CENTRE_CUT_SIEGEL_SET_HAAR_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_RIGHT_TRANSLATE THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`\h. group_mul (general_linear_group (adele_ring (k:A ring))) h
           (group_inv (general_linear_group (adele_ring k))
            (x:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2))))`;
     `group_carrier (general_linear_group
                     (adele_ring
                      (k:A ring))):(((((A->complex)->complex)#((A->bool)->
                        (num->A->bool)#
                 (num->A->bool)->bool))^2^2))->bool`;
     `m:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2)) measure_space`]
    PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
  MATCH_MP_TAC(MESON[] `(a:B) = b ==> a IN s ==> b IN s`) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC
    `h:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2))` THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC `group_mul (general_linear_group (adele_ring (k:A ring))) h
                 (group_inv (general_linear_group (adele_ring k))
                  (x:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2))))` THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    DISCH_THEN(X_CHOOSE_THEN
               `s:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2))` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(s:(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2))) IN
      group_carrier (general_linear_group (adele_ring (k:A ring)))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Left multiplication by a matrix of GL2(k) keeps GL2 of the adeles and the *)
(* idele norm of the determinant (the text of a local lemma of               *)
(* FLT/siegelvolume.ml).                                                     *)
(* ------------------------------------------------------------------------- *)

let RSUA_GLOBAL_MUL_DET_NORM = prove
 (`!(k:A ring) (q:A^2^2)
    (h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2)).
     number_field k /\ q IN group_carrier (general_linear_group k) /\
     h IN group_carrier (general_linear_group (adele_ring k))
     ==> ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) q) h IN
         group_carrier (general_linear_group (adele_ring k)) /\
         idele_norm k (ring_matrix_det (adele_ring k)
           (ring_matrix_mul (adele_ring k)
            (ring_matrix_map (adele_map k) q) h)) =
         idele_norm k (ring_matrix_det (adele_ring k) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_map (adele_map k) (q:A^2^2) IN
                group_carrier (general_linear_group (adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP;
                  RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SV_GL_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_matrix_map (adele_map k) (q:A^2^2) IN
     group_carrier (general_linear_group (adele_ring (k:A ring)))`;
    `(h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2)) IN
     group_carrier (general_linear_group (adele_ring (k:A ring)))`] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; IDELE_NORM_MUL;
               IDELE_NORM_DET_GLOBAL_POINTS; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The chosen Haar measure of GL2 of the adeles is a Haar measure, and the   *)
(* image of GL2(k) is infinite.                                              *)
(* ------------------------------------------------------------------------- *)

let RSUA_GL2_HAAR_SELECT = prove
 (`!k:A ring.
        number_field k
        ==> haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k))
              (@m:rsua_gl measure_space.
                   haar_measure (general_linear_group(adele_ring k))
                     (general_linear_topology (adele_ring k)
                                              (adele_topology k)) m)`,
  REPEAT STRIP_TAC THEN CONV_TAC SELECT_CONV THEN
  ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD]);;

let RSUA_NUMBER_FIELD_INFINITE = prove
 (`!k:A ring. number_field k ==> INFINITE(ring_carrier k)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP NUMBER_FIELD_INJECTIVE_ENUMERATION) THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num->A`
    (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC)) THEN
  MATCH_MP_TAC INFINITE_IMAGE THEN
  ASM_REWRITE_TAC[num_INFINITE; IN_UNIV]);;

let RSUA_GLOBAL_POINTS_INFINITE = prove
 (`!k:A ring.
        number_field k
        ==> INFINITE (IMAGE (ring_matrix_map (adele_map k))
                       (group_carrier(general_linear_group k:(A^2^2)group)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_SUPERSET THEN
  EXISTS_TAC
   `IMAGE (\a:A. ring_matrix_map (adele_map k)
                  (ring_mat2 (ring_1 k) a (ring_0 k) (ring_1 k):A^2^2))
          (ring_carrier k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INFINITE_IMAGE THEN
    ASM_SIMP_TAC[RSUA_NUMBER_FIELD_INFINITE] THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
    DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LID;
                 RING_SUB_RZERO; RING_UNIT_1]]);;

(* ------------------------------------------------------------------------- *)
(* RS_SLAB_INTEGRAL_SIEGEL_BOUND: a Siegel union that covers the slab modulo *)
(* GL2(k) has finite Haar measure in the slab, and the integral over a slab  *)
(* domain of a nonnegative Borel function that is left invariant under       *)
(* GL2(k) is at most its integral over the Siegel union in the slab.         *)
(* ------------------------------------------------------------------------- *)

let RS_SLAB_INTEGRAL_SIEGEL_BOUND = prove
 (`!(k:A ring) alpha beta s0.
   number_field k /\ is_slab_fundamental_domain k alpha beta s0
   ==> ?ts c0 u0 d1 d2.
         FINITE ts /\
         ts SUBSET group_carrier(general_linear_group(adele_ring k)) /\
         &0 < c0 /\ &0 < d1 /\
         (siegel_union k ts c0 u0 d1 d2 INTER det_norm_slab k alpha beta) IN
         measure_finite
          (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 m) /\
         !(ft:rsua_gl->real).
            borel_measurable_map
             ((general_linear_topology (adele_ring k) (adele_topology k)),
              euclidean) (lift o ft) /\
            (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
                  ==> &0 <= ft gx) /\
            (!(q:A^2^2) gx.
                q IN group_carrier(general_linear_group k) /\
                gx IN group_carrier(general_linear_group(adele_ring k))
                ==> ft((ring_matrix_mul (adele_ring k)
                         ((ring_matrix_map (adele_map k) (q):rsua_gl))
                         (gx))) = ft gx) /\
            measure_real_integrable
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                (siegel_union k ts c0 u0 d1 d2 INTER
                 det_norm_slab k alpha beta)) ft
            ==> measure_real_integrable
                  (restrict_measure
                    (@m. haar_measure (general_linear_group(adele_ring k))
                           (general_linear_topology (adele_ring k)
                                                    (adele_topology k)) m)
                    s0) ft /\
                measure_real_integral
                  (restrict_measure
                    (@m. haar_measure (general_linear_group(adele_ring k))
                           (general_linear_topology (adele_ring k)
                                                    (adele_topology k)) m)
                    s0) ft <=
                measure_real_integral
                  (restrict_measure
                    (@m. haar_measure (general_linear_group(adele_ring k))
                           (general_linear_topology (adele_ring k)
                                                    (adele_topology k)) m)
                    (siegel_union k ts c0 u0 d1 d2 INTER
                     det_norm_slab k alpha beta)) ft`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS
    (CONJ (ASSUME `number_field (k:A ring)`) th))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RSUA_GL2_HAAR_SELECT) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RSUA_GLOBAL_POINTS_INFINITE) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
  ABBREV_TAC
   `mG:rsua_gl measure_space =
    @m. haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring k) (adele_topology k)) m` THEN
  ABBREV_TAC
   `gam:rsua_gl->bool =
    IMAGE (ring_matrix_map (adele_map (k:A ring)))
          (group_carrier(general_linear_group k:(A^2^2)group))` THEN
  ABBREV_TAC `sl:rsua_gl->bool = det_norm_slab (k:A ring) alpha beta` THEN
  DISCH_THEN(LABEL_TAC "ginf") THEN DISCH_THEN(LABEL_TAC "haar") THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!w:rsua_gl.
        w IN gam
        ==> ?q. q IN group_carrier(general_linear_group (k:A ring)) /\
                w = ring_matrix_map (adele_map k) (q:A^2^2)) /\
    (!q:A^2^2.
        q IN group_carrier(general_linear_group (k:A ring))
        ==> ring_matrix_map (adele_map k) q IN (gam:rsua_gl->bool))`
  (CONJUNCTS_THEN2 (LABEL_TAC "gamel") (LABEL_TAC "gamin")) THENL
   [EXPAND_TAC "gam" THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CENTRE_CUT_SIEGEL_SET_FINITE_COVER) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&1:real`; `&2:real`]) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `u:real`; `&1:real`; `&2:real`;
    `t:rsua_gl->bool`; `alpha:real`; `beta:real`]
   CENTRE_CUT_SIEGEL_SET_SLAB_COVER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ts:rsua_gl->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "slab")))) THEN
  MAP_EVERY EXISTS_TAC
   [`ts:rsua_gl->bool`; `c:real`; `u:real`; `&1:real`; `&2:real`] THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  ABBREV_TAC
   `U:rsua_gl->bool = siegel_union (k:A ring) ts c u (&1) (&2)` THEN
  SUBGOAL_THEN
   `UNIONS (IMAGE
      (\x. IMAGE (\h. ring_matrix_mul (adele_ring (k:A ring)) h x)
                 (centre_cut_siegel_set k c u (&1) (&2))) ts) =
    (U:rsua_gl->bool)`
  (LABEL_TAC "Ueq") THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[siegel_union; SIMPLE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(U:rsua_gl->bool) IN measure_finite mG` ASSUME_TAC THENL
   [USE_THEN "Ueq" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MEASURE_FINITE_UNIONS_FINITE THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RSUA_SIEGEL_RIGHT_TRANSLATE_HAAR_FINITE THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `((U:rsua_gl->bool) INTER sl) IN measure_finite mG`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MEASURE_FINITE_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN `((U:rsua_gl->bool) INTER sl) IN measure_sets mG`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_FINITE_SUBSET_SETS; SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `ft:rsua_gl->real` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:rsua_gl.
        x IN sl
        ==> x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
            alpha <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
            idele_norm k (ring_matrix_det (adele_ring k) x) <= beta`
  (LABEL_TAC "slf") THENL
   [EXPAND_TAC "sl" THEN REWRITE_TAC[det_norm_slab; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:rsua_gl) x.
        z IN gam /\ x IN sl
        ==> group_mul (general_linear_group(adele_ring (k:A ring))) z x IN sl`
  (LABEL_TAC "inv3") THENL
   [EXPAND_TAC "gam" THEN EXPAND_TAC "sl" THEN
    REWRITE_TAC[det_norm_slab; IN_IMAGE; IN_ELIM_THM; SV_GL_MUL] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RSUA_GLOBAL_MUL_DET_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (general_linear_group(adele_ring (k:A ring))) (gam:rsua_gl->bool)) =
    gam`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):rsua_gl group`;
    `mG:rsua_gl measure_space`; `gam:rsua_gl->bool`; `sl:rsua_gl->bool`]
   LEFT_INVARIANT_MEASURE_RESTRICT_SUBGROUP_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`mG:rsua_gl measure_space`; `sl:rsua_gl->bool`]
    RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_measurable (restrict_measure (mG:rsua_gl measure_space) sl)
      (lift o (ft:rsua_gl->real))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_topology (adele_ring (k:A ring))
         (adele_topology k):rsua_gl topology`;
      `general_linear_topology (adele_ring (k:A ring))
         (adele_topology k):rsua_gl topology`;
      `mG:rsua_gl measure_space`; `\x:rsua_gl. x`;
      `lift o (ft:rsua_gl->real)`]
     MEASURE_MEASURABLE_BOREL_O_CONTINUOUS) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[haar_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:rsua_gl. x IN sl ==> &0 <= ft x` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(w:rsua_gl) x.
        w IN gam /\ x IN sl
        ==> (ft:rsua_gl->real)
              (group_mul (general_linear_group(adele_ring (k:A ring))) w x) =
            ft x`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w:rsua_gl`; `x:rsua_gl`] THEN STRIP_TAC THEN
    USE_THEN "gamel" (MP_TAC o SPEC `w:rsua_gl`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    ASM_SIMP_TAC[SV_GL_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:rsua_gl.
        x IN s0
        ==> ?w. w IN gam /\
                group_mul (general_linear_group(adele_ring (k:A ring))) w x
                IN U INTER sl`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:rsua_gl` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:rsua_gl) IN sl` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    REMOVE_THEN "slab" (MP_TAC o SPEC `x:rsua_gl`) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
      (gam:rsua_gl->bool)`
    ASSUME_TAC THENL
     [USE_THEN "gamin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2):rsua_gl` THEN
    ASM_REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[SV_GL_MUL];
      USE_THEN "inv3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mG:rsua_gl measure_space`; `(U:rsua_gl->bool) INTER sl`;
    `sl:rsua_gl->bool`; `ft:rsua_gl->real`]
   MEASURE_REAL_INTEGRAL_RESTRICT_SUBSET) THEN
  ASM_REWRITE_TAC[INTER_SUBSET] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  SUBGOAL_THEN `(s0:rsua_gl->bool) IN measure_sets mG` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [fundamental_domain]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mG:rsua_gl measure_space`; `s0:rsua_gl->bool`; `sl:rsua_gl->bool`;
    `ft:rsua_gl->real`] MEASURE_REAL_INTEGRAL_RESTRICT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`subgroup_generated (general_linear_group(adele_ring (k:A ring)))
       (gam:rsua_gl->bool)`;
    `group_mul (general_linear_group(adele_ring (k:A ring)):rsua_gl group)`;
    `restrict_measure (mG:rsua_gl measure_space) sl`;
    `s0:rsua_gl->bool`; `(U:rsua_gl->bool) INTER sl`; `ft:rsua_gl->real`]
   FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_LE_COVER) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; INTER_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Integrability is not changed by a nonzero constant factor.                *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRABLE_LMUL_EQ = prove
 (`!(m:A measure_space) (f:A->real) c.
        ~(c = &0)
        ==> (measure_real_integrable m (\x. c * f x) <=>
             measure_real_integrable m f)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\x:A. c * (f:A->real) x`;
                   `inv c:real`] MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX] THEN
    SIMP_TAC[];
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]]);;

let MEASURE_REAL_INTEGRAL_LMUL_ALL = prove
 (`!(m:A measure_space) (f:A->real) c.
        measure_real_integral m (\x. c * f x) =
        c * measure_real_integral m f`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; MEASURE_REAL_INTEGRAL_ZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `measure_real_integrable m (f:A->real)` THENL
   [ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `~measure_real_integrable m (\x:A. c * (f:A->real) x)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_LMUL_EQ]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[measure_real_integral] THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Two nonnegative measurable functions on a product of sigma-finite         *)
(* measure spaces whose slices in the second variable are integrable         *)
(* together and have the same integrals: they are integrable together and    *)
(* have the same integral (Tonelli in both directions).                      *)
(* ------------------------------------------------------------------------- *)

let PROD_TONELLI_SLICES = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A#B->real) (gg:A#B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable (prod_measure m1 m2) (lift o f) /\
        measure_measurable (prod_measure m1 m2) (lift o gg) /\
        (!z. z IN measure_carrier (prod_measure m1 m2)
             ==> &0 <= f z /\ &0 <= gg z) /\
        (!x. x IN measure_carrier m1
             ==> (measure_real_integrable m2 (\y. f(x,y)) <=>
                  measure_real_integrable m2 (\y. gg(x,y))) /\
                 measure_real_integral m2 (\y. f(x,y)) =
                 measure_real_integral m2 (\y. gg(x,y)))
        ==> (measure_real_integrable (prod_measure m1 m2) f <=>
             measure_real_integrable (prod_measure m1 m2) gg) /\
            measure_real_integral (prod_measure m1 m2) f =
            measure_real_integral (prod_measure m1 m2) gg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(measure_ae m1 (\x. measure_real_integrable m2 (\y. (f:A#B->real)(x,y)))
     <=>
     measure_ae m1 (\x. measure_real_integrable m2 (\y. (gg:A#B->real)(x,y))))
    /\
    (measure_real_integrable m1
       (\x. measure_real_integral m2 (\y. (f:A#B->real)(x,y))) <=>
     measure_real_integrable m1
       (\x. measure_real_integral m2 (\y. (gg:A#B->real)(x,y)))) /\
    measure_real_integral m1
       (\x. measure_real_integral m2 (\y. (f:A#B->real)(x,y))) =
    measure_real_integral m1
       (\x. measure_real_integral m2 (\y. (gg:A#B->real)(x,y)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_IFF THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `f:A#B->real`]
    PROD_TONELLI_IFF) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) (LABEL_TAC "if")) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `gg:A#B->real`]
    PROD_TONELLI_IFF) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) (LABEL_TAC "ig")) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `measure_ae m1 (\x. measure_real_integrable m2 (\y. (gg:A#B->real)(x,y))) /\
    measure_real_integrable m1
      (\x. measure_real_integral m2 (\y. (gg:A#B->real)(x,y)))`
  THENL
   [REMOVE_THEN "ig" MP_TAC THEN REMOVE_THEN "if" MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REWRITE_TAC[measure_real_integral] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same for slices in the first variable.                                *)
(* ------------------------------------------------------------------------- *)

let PROD_TONELLI_SLICES_FST = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A#B->real) (gg:A#B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable (prod_measure m1 m2) (lift o f) /\
        measure_measurable (prod_measure m1 m2) (lift o gg) /\
        (!z. z IN measure_carrier (prod_measure m1 m2)
             ==> &0 <= f z /\ &0 <= gg z) /\
        (!y. y IN measure_carrier m2
             ==> (measure_real_integrable m1 (\x. f(x,y)) <=>
                  measure_real_integrable m1 (\x. gg(x,y))) /\
                 measure_real_integral m1 (\x. f(x,y)) =
                 measure_real_integral m1 (\x. gg(x,y)))
        ==> (measure_real_integrable (prod_measure m1 m2) f <=>
             measure_real_integrable (prod_measure m1 m2) gg) /\
            measure_real_integral (prod_measure m1 m2) f =
            measure_real_integral (prod_measure m1 m2) gg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(measure_ae m2 (\y. measure_real_integrable m1 (\x. (f:A#B->real)(x,y)))
     <=>
     measure_ae m2 (\y. measure_real_integrable m1 (\x. (gg:A#B->real)(x,y))))
    /\
    (measure_real_integrable m2
       (\y. measure_real_integral m1 (\x. (f:A#B->real)(x,y))) <=>
     measure_real_integrable m2
       (\y. measure_real_integral m1 (\x. (gg:A#B->real)(x,y)))) /\
    measure_real_integral m2
       (\y. measure_real_integral m1 (\x. (f:A#B->real)(x,y))) =
    measure_real_integral m2
       (\y. measure_real_integral m1 (\x. (gg:A#B->real)(x,y)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_IFF THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `f:A#B->real`]
    PROD_TONELLI_IFF) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT2) (LABEL_TAC "if")) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `gg:A#B->real`]
    PROD_TONELLI_IFF) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT2) (LABEL_TAC "ig")) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `measure_ae m2 (\y. measure_real_integrable m1 (\x. (gg:A#B->real)(x,y))) /\
    measure_real_integrable m2
      (\y. measure_real_integral m1 (\x. (gg:A#B->real)(x,y)))`
  THENL
   [REMOVE_THEN "ig" MP_TAC THEN REMOVE_THEN "if" MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REWRITE_TAC[measure_real_integral] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Reassociation of a fourfold product of sigma-finite measure spaces:       *)
(* (((a,b),c),d) |-> (c,(a,(b,d))) carries ((m1 x m2) x m3) x m4 to          *)
(* m3 x (m1 x (m2 x m4)).                                                    *)
(* ------------------------------------------------------------------------- *)

let PROD_MEASURE_REASSOCIATE = prove
 (`!(m1:A measure_space) (m2:B measure_space) (m3:C measure_space)
    (m4:D measure_space).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        sigma_finite_measure m3 /\ sigma_finite_measure m4
        ==> pushforward_measure
             (\z. SND(FST z),(FST(FST(FST z)),(SND(FST(FST z)),SND z)))
             (measure_carrier m3 CROSS
              (measure_carrier m1 CROSS
               (measure_carrier m2 CROSS measure_carrier m4)))
             (prod_measure (prod_measure (prod_measure m1 m2) m3) m4) =
            prod_measure m3 (prod_measure m1 (prod_measure m2 m4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[PROD_MEASURE_CARRIER] (ISPECL
   [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
    `m3:C measure_space`; `m4:D measure_space`] PROD_MEASURE_ASSOC)) THEN
  ASM_SIMP_TAC[PROD_SIGMA_FINITE] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[PROD_MEASURE_CARRIER] (ISPECL
   [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
    `prod_measure (m3:C measure_space) (m4:D measure_space)`]
   PROD_MEASURE_SWAP)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z:((A#B)#C)#D. FST(FST z),(SND(FST z),SND z)`;
    `\z:(A#B)#(C#D). SND z,FST z`;
    `\z:((A#B)#C)#D. (SND(FST z),SND z),FST(FST z)`;
    `(measure_carrier (m1:A measure_space) CROSS
      measure_carrier (m2:B measure_space)) CROSS
     (measure_carrier (m3:C measure_space) CROSS
      measure_carrier (m4:D measure_space))`;
    `(measure_carrier (m3:C measure_space) CROSS
      measure_carrier (m4:D measure_space)) CROSS
     (measure_carrier (m1:A measure_space) CROSS
      measure_carrier (m2:B measure_space))`;
    `prod_measure (prod_measure (prod_measure (m1:A measure_space)
        (m2:B measure_space)) (m3:C measure_space)) (m4:D measure_space)`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(REWRITE_RULE[PROD_MEASURE_CARRIER] (ISPECL
   [`m3:C measure_space`; `m4:D measure_space`;
    `prod_measure (m1:A measure_space) (m2:B measure_space)`]
   PROD_MEASURE_ASSOC)) THEN
  ASM_SIMP_TAC[PROD_SIGMA_FINITE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z:((A#B)#C)#D. (SND(FST z),SND z),FST(FST z)`;
    `\z:(C#D)#(A#B). FST(FST z),(SND(FST z),SND z)`;
    `\z:((A#B)#C)#D. SND(FST z),(SND z,FST(FST z))`;
    `(measure_carrier (m3:C measure_space) CROSS
      measure_carrier (m4:D measure_space)) CROSS
     (measure_carrier (m1:A measure_space) CROSS
      measure_carrier (m2:B measure_space))`;
    `measure_carrier (m3:C measure_space) CROSS
     (measure_carrier (m4:D measure_space) CROSS
      (measure_carrier (m1:A measure_space) CROSS
       measure_carrier (m2:B measure_space)))`;
    `prod_measure (prod_measure (prod_measure (m1:A measure_space)
        (m2:B measure_space)) (m3:C measure_space)) (m4:D measure_space)`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(REWRITE_RULE[PROD_MEASURE_CARRIER] (ISPECL
   [`m3:C measure_space`;
    `prod_measure (m4:D measure_space)
       (prod_measure (m1:A measure_space) (m2:B measure_space))`;
    `prod_measure (prod_measure (m1:A measure_space) (m2:B measure_space))
       (m4:D measure_space)`;
    `\z:D#(A#B). SND z,FST z`; `\z:(A#B)#D. SND z,FST z`]
   PROD_MEASURE_PUSHFORWARD_BIJ_SND)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PROD_SIGMA_FINITE;
      REWRITE_RULE[PROD_MEASURE_CARRIER] (ISPECL
       [`m4:D measure_space`;
        `prod_measure (m1:A measure_space) (m2:B measure_space)`]
       PROD_MEASURE_SWAP)] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\z:((A#B)#C)#D. SND(FST z),(SND z,FST(FST z))`;
    `\z:C#(D#(A#B)). FST z,(SND(SND z),FST(SND z))`;
    `\z:((A#B)#C)#D. SND(FST z),(FST(FST z),SND z)`;
    `measure_carrier (m3:C measure_space) CROSS
     (measure_carrier (m4:D measure_space) CROSS
      (measure_carrier (m1:A measure_space) CROSS
       measure_carrier (m2:B measure_space)))`;
    `measure_carrier (m3:C measure_space) CROSS
     ((measure_carrier (m1:A measure_space) CROSS
       measure_carrier (m2:B measure_space)) CROSS
      measure_carrier (m4:D measure_space))`;
    `prod_measure (prod_measure (prod_measure (m1:A measure_space)
        (m2:B measure_space)) (m3:C measure_space)) (m4:D measure_space)`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(REWRITE_RULE[PROD_MEASURE_CARRIER] (ISPECL
   [`m3:C measure_space`;
    `prod_measure (prod_measure (m1:A measure_space) (m2:B measure_space))
       (m4:D measure_space)`;
    `prod_measure (m1:A measure_space)
       (prod_measure (m2:B measure_space) (m4:D measure_space))`;
    `\z:(A#B)#D. FST(FST z),(SND(FST z),SND z)`;
    `\z:A#(B#D). (FST z,FST(SND z)),SND(SND z)`]
   PROD_MEASURE_PUSHFORWARD_BIJ_SND)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PROD_SIGMA_FINITE;
      REWRITE_RULE[PROD_MEASURE_CARRIER] (ISPECL
       [`m1:A measure_space`; `m2:B measure_space`; `m4:D measure_space`]
       PROD_MEASURE_ASSOC)] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\z:((A#B)#C)#D. SND(FST z),(FST(FST z),SND z)`;
    `\z:C#((A#B)#D).
        FST z,(FST(FST(SND z)),(SND(FST(SND z)),SND(SND z)))`;
    `\z:((A#B)#C)#D. SND(FST z),(FST(FST(FST z)),(SND(FST(FST z)),SND z))`;
    `measure_carrier (m3:C measure_space) CROSS
     ((measure_carrier (m1:A measure_space) CROSS
       measure_carrier (m2:B measure_space)) CROSS
      measure_carrier (m4:D measure_space))`;
    `measure_carrier (m3:C measure_space) CROSS
     (measure_carrier (m1:A measure_space) CROSS
      (measure_carrier (m2:B measure_space) CROSS
       measure_carrier (m4:D measure_space)))`;
    `prod_measure (prod_measure (prod_measure (m1:A measure_space)
        (m2:B measure_space)) (m3:C measure_space)) (m4:D measure_space)`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Transfer of integrability between two product measures, one level: the    *)
(* first factor n1 is related to m1 through a set s and a constant c (as a   *)
(* scaled restriction is), and the slices transfer from n2 to m2. Fubini on  *)
(* the first product, Tonelli on the second.                                 *)
(* ------------------------------------------------------------------------- *)

let PROD_FUBINI_TONELLI_TRANSFER = prove
 (`!(n1:A measure_space) (m1:A measure_space) (n2:B measure_space)
    (m2:B measure_space) (s:A->bool) (c:real) (f:A#B->real) (f':A#B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        (!P. measure_ae n1 P ==> measure_ae m1 (\x. x IN s ==> P x)) /\
        (!fu. measure_real_integrable n1 fu
              ==> measure_real_integrable m1
                    (\x. if x IN s then fu x else &0) /\
                  measure_real_integral m1
                    (\x. if x IN s then fu x else &0) =
                  c * measure_real_integral n1 fu) /\
        measure_real_integrable (prod_measure n1 n2) f /\
        (!z. z IN measure_carrier (prod_measure n1 n2) ==> &0 <= f z) /\
        measure_measurable (prod_measure m1 m2) (lift o f') /\
        (!z. z IN measure_carrier (prod_measure m1 m2) ==> &0 <= f' z) /\
        (!x y. ~(x IN s) ==> f'(x,y) = &0) /\
        (!x. x IN s /\ measure_real_integrable n2 (\y. f(x,y))
             ==> measure_real_integrable m2 (\y. f'(x,y)) /\
                 measure_real_integral m2 (\y. f'(x,y)) =
                 measure_real_integral n2 (\y. f(x,y)))
        ==> measure_real_integrable (prod_measure m1 m2) f' /\
            measure_real_integral (prod_measure m1 m2) f' =
            c * measure_real_integral (prod_measure n1 n2) f`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "s1 s2 aet intt fint fpos gm gpos gz inner" THEN
  MP_TAC(ISPECL [`n1:A measure_space`; `n2:B measure_space`; `f:A#B->real`]
    PROD_FUBINI_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1")
    (CONJUNCTS_THEN2 (LABEL_TAC "a2") (LABEL_TAC "a3"))) THEN
  USE_THEN "a1" (fun th -> USE_THEN "aet" (fun ae ->
    LABEL_TAC "good" (BETA_RULE(MATCH_MP ae th)))) THEN
  USE_THEN "a2" (fun th -> USE_THEN "intt" (fun it ->
    CONJUNCTS_THEN2 (LABEL_TAC "H1") (LABEL_TAC "H2")
     (BETA_RULE(MATCH_MP it th)))) THEN
  SUBGOAL_THEN
   `measure_ae m1
     (\x:A. measure_real_integrable m2 (\y:B. (f':A#B->real)(x,y)) /\
            measure_real_integral m2 (\y. f'(x,y)) =
            (if x IN s
             then measure_real_integral n2 (\y. (f:A#B->real)(x,y))
             else &0))`
  (LABEL_TAC "key") THENL
   [USE_THEN "good" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:A) IN s` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_TAC THEN REMOVE_THEN "inner" (MP_TAC o SPEC `x:A`) THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(\y:B. (f':A#B->real)(x,y)) = (\y. &0)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[];
        REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae m1
     (\x:A. (\x. measure_real_integral m2 (\y:B. (f':A#B->real)(x,y))) x =
            (\x. if x IN s
                 then measure_real_integral n2 (\y. (f:A#B->real)(x,y))
                 else &0) x)`
  (LABEL_TAC "keq") THENL
   [USE_THEN "key" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "keq" (STRIP_ASSUME_TAC o
    MATCH_MP MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
  SUBGOAL_THEN `measure_real_integrable (prod_measure m1 m2) (f':A#B->real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "key" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `f':A#B->real`] PROD_FUBINI_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "a3" (SUBST1_TAC o SYM) THEN
  USE_THEN "H2" (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same reassociation for integrals.                                     *)
(* ------------------------------------------------------------------------- *)

let PROD_MEASURE_REASSOCIATE_INTEGRAL = prove
 (`!(m1:A measure_space) (m2:B measure_space) (m3:C measure_space)
    (m4:D measure_space) (f:C#A#B#D->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        sigma_finite_measure m3 /\ sigma_finite_measure m4
        ==> (measure_real_integrable
               (prod_measure m3 (prod_measure m1 (prod_measure m2 m4))) f <=>
             measure_real_integrable
               (prod_measure (prod_measure (prod_measure m1 m2) m3) m4)
               (\z. f(SND(FST z),FST(FST(FST z)),SND(FST(FST z)),SND z))) /\
            measure_real_integral
               (prod_measure m3 (prod_measure m1 (prod_measure m2 m4))) f =
            measure_real_integral
               (prod_measure (prod_measure (prod_measure m1 m2) m3) m4)
               (\z. f(SND(FST z),FST(FST(FST z)),SND(FST(FST z)),SND z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP PROD_MEASURE_REASSOCIATE) THEN
  MP_TAC(ISPECL
   [`\z:((A#B)#C)#D. SND(FST z),(FST(FST(FST z)),(SND(FST(FST z)),SND z))`;
    `measure_carrier (m3:C measure_space) CROSS
     (measure_carrier (m1:A measure_space) CROSS
      (measure_carrier (m2:B measure_space) CROSS
       measure_carrier (m4:D measure_space)))`;
    `prod_measure (prod_measure (prod_measure (m1:A measure_space)
        (m2:B measure_space)) (m3:C measure_space)) (m4:D measure_space)`;
    `f:C#A#B#D->real`] MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product of two measure preserving bijections preserves the product    *)
(* measure and is a bijection of its carrier (stated with the inverse).      *)
(* ------------------------------------------------------------------------- *)

let PROD_MEASURE_PUSHFORWARD_BIJ_BOTH = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A->A) (f':A->A)
    (h:B->B) (h':B->B).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        (!x. x IN measure_carrier m1
             ==> f x IN measure_carrier m1 /\ f'(f x) = x) /\
        (!y. y IN measure_carrier m1
             ==> f' y IN measure_carrier m1 /\ f(f' y) = y) /\
        pushforward_measure f (measure_carrier m1) m1 = m1 /\
        (!x. x IN measure_carrier m2
             ==> h x IN measure_carrier m2 /\ h'(h x) = x) /\
        (!y. y IN measure_carrier m2
             ==> h' y IN measure_carrier m2 /\ h(h' y) = y) /\
        pushforward_measure h (measure_carrier m2) m2 = m2
        ==> pushforward_measure (\z. f(FST z),h(SND z))
              (measure_carrier (prod_measure m1 m2)) (prod_measure m1 m2) =
            prod_measure m1 m2 /\
            (!z. z IN measure_carrier (prod_measure m1 m2)
                 ==> (\z. f(FST z),h(SND z)) z IN
                     measure_carrier (prod_measure m1 m2) /\
                     (\z. f'(FST z),h'(SND z)) ((\z. f(FST z),h(SND z)) z) =
                     z) /\
            (!z. z IN measure_carrier (prod_measure m1 m2)
                 ==> (\z. f'(FST z),h'(SND z)) z IN
                     measure_carrier (prod_measure m1 m2) /\
                     (\z. f(FST z),h(SND z)) ((\z. f'(FST z),h'(SND z)) z) =
                     z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m1:A measure_space`;
                 `m2:B measure_space`; `f:A->A`; `f':A->A`]
    PROD_MEASURE_PUSHFORWARD_BIJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `m2:B measure_space`; `h:B->B`; `h':B->B`]
    PROD_MEASURE_PUSHFORWARD_BIJ_SND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z:A#B. (f:A->A)(FST z),SND z`; `\z:A#B. FST z,(h:B->B)(SND z)`;
    `\z:A#B. (f:A->A)(FST z),(h:B->B)(SND z)`;
    `measure_carrier (m1:A measure_space) CROSS
     measure_carrier (m2:B measure_space)`;
    `measure_carrier (m1:A measure_space) CROSS
     measure_carrier (m2:B measure_space)`;
    `prod_measure (m1:A measure_space) (m2:B measure_space)`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Continuity: slices of a continuous map on a product, and the map          *)
(* (x,y) |-> b(x) * inv(y) into a topological group, y in a subspace.        *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_SLICE_FST = prove
 (`!(top1:A topology) (tq2:B topology) (top:C topology) (c:A#B->C) y.
        continuous_map (prod_topology top1 tq2,top) c /\ y IN topspace tq2
        ==> continuous_map (top1,top) (\x. c(x,y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:A. (c:A#B->C)(x,y)) = c o (\x. x,y)` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `prod_topology (top1:A topology) (tq2:B topology)` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                  CONTINUOUS_MAP_CONST]);;

let CONTINUOUS_MAP_SLICE_SND = prove
 (`!(top1:A topology) (tq2:B topology) (top:C topology) (c:A#B->C) x.
        continuous_map (prod_topology top1 tq2,top) c /\ x IN topspace top1
        ==> continuous_map (tq2,top) (\y. c(x,y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y:B. (c:A#B->C)(x,y)) = c o (\y. x,y)` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `prod_topology (top1:A topology) (tq2:B topology)` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                  CONTINUOUS_MAP_CONST]);;

let CONTINUOUS_MAP_GROUP_MUL_INV_SND = prove
 (`!(G:A group) (top:A topology) (top1:B topology) (s:A->bool) (b:B->A).
        topological_group G top /\ continuous_map (top1,top) b
        ==> continuous_map (prod_topology top1 (subtopology top s),top)
              (\z. group_mul G (b(FST z)) (group_inv G (SND z)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology (top1:B topology)
                      (subtopology (top:A topology) s),top) (SND:B#A->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`prod_topology (top1:B topology) (subtopology (top:A topology) s)`;
      `top1:B topology`; `subtopology (top:A topology) s`; `\z:B#A. z`]
     CONTINUOUS_MAP_SND_OF) THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_IN_SUBTOPOLOGY; ETA_AX] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[CONTINUOUS_MAP_OF_FST];
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[ETA_AX]]);;

(* ========================================================================= *)
(* The unfolding to the mirabolic group.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Basic facts on the Haar measures of the ideles, the adeles and the        *)
(* maximal compact subgroup.                                                 *)
(* ------------------------------------------------------------------------- *)

let RSUA_HAAR_FACTS = prove
 (`!(k:A ring) (mi:rsua_ad measure_space) (ma:rsua_ad measure_space)
    (mK:rsua_gl measure_space).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
          ma /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (adelic_maximal_compact k))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (adelic_maximal_compact k)) mK
        ==> sigma_finite_measure mi /\ sigma_finite_measure ma /\
            sigma_finite_measure mK /\
            measure_carrier mi = {x | ring_unit (adele_ring k) x} /\
            measure_carrier ma = ring_carrier (adele_ring k) /\
            measure_carrier mK = adelic_maximal_compact k /\
            adelic_maximal_compact k SUBSET
            group_carrier(general_linear_group(adele_ring k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] HAAR_MEASURE_SIGMA_FINITE)) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY];
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] HAAR_MEASURE_SIGMA_FINITE)) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY];
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] HAAR_MEASURE_SIGMA_FINITE)) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY;
                 SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY];
    SUBGOAL_THEN
     `measure_carrier (mi:rsua_ad measure_space) =
      group_carrier(unit_group(adele_ring (k:A ring)))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[haar_measure; left_invariant_measure];
      REWRITE_TAC[UNIT_GROUP]];
    SUBGOAL_THEN
     `measure_carrier (ma:rsua_ad measure_space) =
      group_carrier(ring_additive_group(adele_ring (k:A ring)))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[haar_measure; left_invariant_measure];
      REWRITE_TAC[RING_ADDITIVE_GROUP]];
    SUBGOAL_THEN
     `measure_carrier (mK:rsua_gl measure_space) =
      group_carrier(subgroup_generated
        (general_linear_group(adele_ring (k:A ring)))
        (adelic_maximal_compact k))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[haar_measure; left_invariant_measure];
      SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL]];
    SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL]]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the shear ((u,t),x) |-> ((u t,u),x) on ideles x ideles x    *)
(* adeles.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RSUA_SHEAR_CONTINUOUS =
  let xt = `prod_topology
              (prod_topology (idele_topology (k:A ring)) (idele_topology k))
              (adele_topology k)`
  and iit = `prod_topology (idele_topology (k:A ring)) (idele_topology k)`
  and at = `adele_topology (k:A ring)`
  and idw = `\w:(rsua_ad#rsua_ad)#rsua_ad. w` in
  prove
   (`!k:A ring.
        number_field k
        ==> continuous_map
             (prod_topology
               (prod_topology (idele_topology k) (idele_topology k))
               (adele_topology k),
              prod_topology
               (prod_topology (idele_topology k) (idele_topology k))
               (adele_topology k))
             (\w. (ring_mul (adele_ring k) (FST(FST w)) (SND(FST w)),
                   FST(FST w)),SND w)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [xt; iit; at; idw] CONTINUOUS_MAP_FST_OF) THEN
    MP_TAC(ISPECL [xt; iit; at; idw] CONTINUOUS_MAP_SND_OF) THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `continuous_map
       (prod_topology
         (prod_topology (idele_topology (k:A ring)) (idele_topology k))
         (adele_topology k),idele_topology k)
       (\w:(rsua_ad#rsua_ad)#rsua_ad. FST(FST w)) /\
      continuous_map
       (prod_topology
         (prod_topology (idele_topology (k:A ring)) (idele_topology k))
         (adele_topology k),idele_topology k)
       (\w:(rsua_ad#rsua_ad)#rsua_ad. SND(FST w))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FST_OF THEN
        EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[ETA_AX];
        MATCH_MP_TAC CONTINUOUS_MAP_SND_OF THEN
        EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[ETA_AX]];
      ALL_TAC] THEN
    REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`; xt;
      `\w:(rsua_ad#rsua_ad)#rsua_ad. FST(FST w)`;
      `\w:(rsua_ad#rsua_ad)#rsua_ad. SND(FST w)`]
     CONTINUOUS_MAP_GROUP_MUL) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the two coordinate maps of GL2 of the adeles on             *)
(* (ideles x ideles x adeles) x K: (((u,t),x),v) |-> [u t, (u t) x; 0, u]    *)
(* inv(v) and (((u,t),x),v) |-> n(x) z(u) d(t) inv(v).                       *)
(* ------------------------------------------------------------------------- *)

let RSUA_IWASAWA_MAPS_CONTINUOUS =
  let xt = `prod_topology
              (prod_topology (idele_topology (k:A ring)) (idele_topology k))
              (adele_topology k)`
  and gt = `general_linear_topology (adele_ring (k:A ring))
              (adele_topology k):rsua_gl topology`
  and ga = `general_linear_group(adele_ring (k:A ring)):rsua_gl group`
  and kc = `adelic_maximal_compact (k:A ring)`
  and bf = `\w:(rsua_ad#rsua_ad)#rsua_ad.
              ring_mat2 (ring_mul (adele_ring (k:A ring))
                           (FST(FST w)) (SND(FST w)))
                        (ring_mul (adele_ring k)
                           (ring_mul (adele_ring k) (FST(FST w)) (SND(FST w)))
                           (SND w))
                        (ring_0(adele_ring k)) (FST(FST w))`
  and bg = `\w:(rsua_ad#rsua_ad)#rsua_ad.
              ring_matrix_mul (adele_ring (k:A ring))
               (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (ring_1(adele_ring k)) (SND w)
                            (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                 (ring_mat2 (FST(FST w)) (ring_0(adele_ring k))
                            (ring_0(adele_ring k)) (FST(FST w))))
               (ring_mat2 (SND(FST w)) (ring_0(adele_ring k))
                          (ring_0(adele_ring k)) (ring_1(adele_ring k)))` in
  prove
   (`!k:A ring.
        number_field k
        ==> continuous_map
             (prod_topology
               (prod_topology
                 (prod_topology (idele_topology k) (idele_topology k))
                 (adele_topology k))
               (subtopology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (adelic_maximal_compact k)),
              general_linear_topology (adele_ring k) (adele_topology k))
             (\z. group_mul (general_linear_group(adele_ring k))
                   (ring_mat2
                     (ring_mul (adele_ring k)
                        (FST(FST(FST z))) (SND(FST(FST z))))
                     (ring_mul (adele_ring k)
                        (ring_mul (adele_ring k)
                           (FST(FST(FST z))) (SND(FST(FST z))))
                        (SND(FST z)))
                     (ring_0(adele_ring k)) (FST(FST(FST z))))
                   (group_inv (general_linear_group(adele_ring k))
                     (SND z)):rsua_gl) /\
            continuous_map
             (prod_topology
               (prod_topology
                 (prod_topology (idele_topology k) (idele_topology k))
                 (adele_topology k))
               (subtopology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (adelic_maximal_compact k)),
              general_linear_topology (adele_ring k) (adele_topology k))
             (\z. group_mul (general_linear_group(adele_ring k))
                   (ring_matrix_mul (adele_ring k)
                     (ring_matrix_mul (adele_ring k)
                       (ring_mat2 (ring_1(adele_ring k)) (SND(FST z))
                          (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                       (ring_mat2 (FST(FST(FST z))) (ring_0(adele_ring k))
                          (ring_0(adele_ring k)) (FST(FST(FST z)))))
                     (ring_mat2 (SND(FST(FST z))) (ring_0(adele_ring k))
                        (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                   (group_inv (general_linear_group(adele_ring k))
                     (SND z)):rsua_gl)`,
    REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [ga; gt; xt; kc; bf] CONTINUOUS_MAP_GROUP_MUL_INV_SND) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING] THEN
      SUBGOAL_THEN
       `(\w:(rsua_ad#rsua_ad)#rsua_ad.
            ring_mat2 (ring_mul (adele_ring (k:A ring))
                         (FST(FST w)) (SND(FST w)))
                      (ring_mul (adele_ring k)
                         (ring_mul (adele_ring k) (FST(FST w)) (SND(FST w)))
                         (SND w))
                      (ring_0(adele_ring k)) (FST(FST w)):rsua_gl) =
        (\w. ring_mat2 (FST(FST w))
                       (ring_mul (adele_ring k) (FST(FST w)) (SND w))
                       (ring_0(adele_ring k)) (SND(FST w))) o
        (\w. (ring_mul (adele_ring k) (FST(FST w)) (SND(FST w)),
              FST(FST w)),SND w)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC xt THEN
      ASM_SIMP_TAC[RSUA_SHEAR_CONTINUOUS] THEN
      MP_TAC(SPEC `k:A ring` ADELE_BOREL_COORD_CONTINUOUS) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN SIMP_TAC[];
      MP_TAC(ISPECL [ga; gt; xt; kc; bg] CONTINUOUS_MAP_GROUP_MUL_INV_SND) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING] THEN
      MP_TAC(SPEC `k:A ring` ADELE_BOREL_IWASAWA_COORD_CONTINUOUS) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The scaling of the adelic variable in a slice: for fixed ideles u, t and  *)
(* v in K the integral over x of fv([u t, (u t) x; 0, u] inv(v)) is the      *)
(* integral over x of (1 / |t|) fv(n(x) z(u) d(t) inv(v)).                  *)
(* ------------------------------------------------------------------------- *)

let RSUA_SCALE_SLICE = prove
 (`!(k:A ring) (ma:rsua_ad measure_space) (fv:rsua_gl->real) u t
    (kap:rsua_gl).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
          ma /\
        borel_measurable_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) (lift o fv) /\
        (!gx. &0 <= fv gx) /\
        ring_unit (adele_ring k) u /\ ring_unit (adele_ring k) t /\
        kap IN adelic_maximal_compact k
        ==> (measure_real_integrable ma
              (\x. fv(group_mul (general_linear_group(adele_ring k))
                       (ring_mat2 (ring_mul (adele_ring k) u t)
                          (ring_mul (adele_ring k)
                             (ring_mul (adele_ring k) u t) x)
                          (ring_0(adele_ring k)) u)
                       (group_inv (general_linear_group(adele_ring k))
                          kap))) <=>
             measure_real_integrable ma
              (\x. inv(idele_norm k t) *
                   fv(group_mul (general_linear_group(adele_ring k))
                       (ring_matrix_mul (adele_ring k)
                         (ring_matrix_mul (adele_ring k)
                           (ring_mat2 (ring_1(adele_ring k)) x
                              (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                           (ring_mat2 u (ring_0(adele_ring k))
                              (ring_0(adele_ring k)) u))
                         (ring_mat2 t (ring_0(adele_ring k))
                            (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                       (group_inv (general_linear_group(adele_ring k))
                          kap)))) /\
            measure_real_integral ma
              (\x. fv(group_mul (general_linear_group(adele_ring k))
                       (ring_mat2 (ring_mul (adele_ring k) u t)
                          (ring_mul (adele_ring k)
                             (ring_mul (adele_ring k) u t) x)
                          (ring_0(adele_ring k)) u)
                       (group_inv (general_linear_group(adele_ring k))
                          kap))) =
            measure_real_integral ma
              (\x. inv(idele_norm k t) *
                   fv(group_mul (general_linear_group(adele_ring k))
                       (ring_matrix_mul (adele_ring k)
                         (ring_matrix_mul (adele_ring k)
                           (ring_mat2 (ring_1(adele_ring k)) x
                              (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                           (ring_mat2 u (ring_0(adele_ring k))
                              (ring_0(adele_ring k)) u))
                         (ring_mat2 t (ring_0(adele_ring k))
                            (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                       (group_inv (general_linear_group(adele_ring k))
                          kap)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map
     (adele_topology (k:A ring),
      general_linear_topology (adele_ring k) (adele_topology k))
     (\x. group_mul (general_linear_group(adele_ring k))
           (ring_mat2 (ring_mul (adele_ring k) u t)
              (ring_mul (adele_ring k) (ring_mul (adele_ring k) u t) x)
              (ring_0(adele_ring k)) u)
           (group_inv (general_linear_group(adele_ring k)) kap):rsua_gl)`
  ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1(UNDISCH(SPEC `k:A ring`
      RSUA_IWASAWA_MAPS_CONTINUOUS))) THEN
    DISCH_THEN(MP_TAC o SPEC `kap:rsua_gl` o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTINUOUS_MAP_SLICE_FST)) THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                IN_INTER] THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL;
                    SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(u:rsua_ad,t:rsua_ad)` o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTINUOUS_MAP_SLICE_SND)) THEN
    ASM_SIMP_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY; IN_CROSS;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `hz = \x:rsua_ad. (fv:rsua_gl->real)
           (group_mul (general_linear_group(adele_ring (k:A ring)))
             (ring_mat2 (ring_mul (adele_ring k) u t)
                (ring_mul (adele_ring k) (ring_mul (adele_ring k) u t) x)
                (ring_0(adele_ring k)) u)
             (group_inv (general_linear_group(adele_ring k)) kap))` THEN
  SUBGOAL_THEN
   `borel_measurable_map (adele_topology (k:A ring),euclidean)
      (lift o (hz:rsua_ad->real))`
  ASSUME_TAC THENL
   [EXPAND_TAC "hz" THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      MATCH_MP CONTINUOUS_IMP_BOREL_MEASURABLE_MAP) THEN
    FIRST_ASSUM(fun th1 -> FIRST_ASSUM(fun th2 ->
      MP_TAC(MATCH_MP BOREL_MEASURABLE_MAP_COMPOSE (CONJ th1 th2)))) THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(idele_norm (k:A ring) t = &0) /\ ~(inv(idele_norm k t) = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_INV_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `t:rsua_ad`] IDELE_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ma:rsua_ad measure_space`; `t:rsua_ad`;
                 `hz:rsua_ad->real`]
    ADELE_HAAR_REAL_INTEGRAL_UNIT_MUL_SCALE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "hz" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sc1") (LABEL_TAC "sc2")) THEN
  REWRITE_TAC[MEASURE_REAL_INTEGRAL_LMUL_ALL] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_LMUL_EQ] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
   [`ma:rsua_ad measure_space`;
    `\x:rsua_ad. (hz:rsua_ad->real)
        (ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring k) t) x)`;
    rand(rand(lhand w))] MEASURE_REAL_INTEGRAL_EQ_ON)) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN
     `measure_carrier (ma:rsua_ad measure_space) =
      ring_carrier(adele_ring (k:A ring))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[haar_measure; left_invariant_measure;
                    RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    X_GEN_TAC `x:rsua_ad` THEN DISCH_TAC THEN EXPAND_TAC "hz" THEN
    ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_SCALAR_DIAGONAL_MUL];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Measurability, for a Radon measure m on a space top, of z |-> fv(c z)     *)
(* and of z |-> fv(c z) / |pr z| for continuous maps c into GL2 of the       *)
(* adeles and pr into the ideles and a Borel function fv.                    *)
(* ------------------------------------------------------------------------- *)

let RSUA_WEIGHTED_MEASURABLE = prove
 (`!(k:A ring) (top:B topology) (m:B measure_space) (c:B->rsua_gl)
    (pr:B->rsua_ad) (fv:rsua_gl->real).
        number_field k /\ radon_measure top m /\
        continuous_map
          (top,general_linear_topology (adele_ring k) (adele_topology k)) c /\
        continuous_map (top,idele_topology k) pr /\
        borel_measurable_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) (lift o fv)
        ==> measure_measurable m (lift o (\z. fv(c z))) /\
            measure_measurable m
              (lift o (\z. inv(idele_norm k (pr z)) * fv(c z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_measurable m (lift o (\z:B. (fv:rsua_gl->real)(c z)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `lift o (\z:B. (fv:rsua_gl->real)(c z)) = (\z. (lift o fv) (c z))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_BOREL_O_CONTINUOUS THEN
    MAP_EVERY EXISTS_TAC
     [`top:B topology`;
      `general_linear_topology (adele_ring (k:A ring))
         (adele_topology k):rsua_gl topology`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_LIFT_O_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_LIFT_O_INV_OF_POS THEN CONJ_TAC THENL
   [MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    EXISTS_TAC `top:B topology` THEN
    ASM_REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
    SUBGOAL_THEN
     `(\z:B. idele_norm (k:A ring) (pr z)) = idele_norm k o pr`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM];
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(pr:B->rsua_ad) z IN topspace(idele_topology (k:A ring))`
    MP_TAC THENL
     [ASM_SMT_TAC[continuous_map; radon_measure];
      ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM]]]);;

(* ------------------------------------------------------------------------- *)
(* The product measures of the Iwasawa coordinates are Radon measures, and   *)
(* the projection to the second idele is continuous.                         *)
(* ------------------------------------------------------------------------- *)

let RSUA_PROD_HAAR = prove
 (`!(k:A ring) (mi:rsua_ad measure_space) (ma:rsua_ad measure_space)
    (mK:rsua_gl measure_space).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
          ma /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (adelic_maximal_compact k))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (adelic_maximal_compact k)) mK
        ==> radon_measure
             (prod_topology
               (prod_topology (idele_topology k) (idele_topology k))
               (adele_topology k))
             (prod_measure (prod_measure mi mi) ma) /\
            radon_measure
             (prod_topology
               (prod_topology
                 (prod_topology (idele_topology k) (idele_topology k))
                 (adele_topology k))
               (subtopology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (adelic_maximal_compact k)))
             (prod_measure (prod_measure (prod_measure mi mi) ma) mK) /\
            sigma_finite_measure (prod_measure mi mi) /\
            sigma_finite_measure (prod_measure (prod_measure mi mi) ma)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsua_ad measure_space`;
                 `ma:rsua_ad measure_space`; `mK:rsua_gl measure_space`]
    RSUA_HAAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsua_ad measure_space`;
                 `ma:rsua_ad measure_space`]
    ADELE_IDELE_PROD_HAAR_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `second_countable
     (prod_topology
       (prod_topology (idele_topology (k:A ring)) (idele_topology k))
       (adele_topology k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SECOND_COUNTABLE_PROD_TOPOLOGY;
                 SECOND_COUNTABLE_IDELE_TOPOLOGY;
                 SECOND_COUNTABLE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PROD_SIGMA_FINITE] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[haar_measure; HAAR_MEASURE_PROD_GROUP]
   `!(G:C group) (H:D group) top top' m1 m2.
        haar_measure G top m1 /\ haar_measure H top' m2 /\
        second_countable top /\ second_countable top'
        ==> radon_measure (prod_topology top top') (prod_measure m1 m2)`) THEN
  ASM_SMT_TAC[SECOND_COUNTABLE_SUBTOPOLOGY;
                SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY]);;

let RSUA_PROJ_CONTINUOUS =
  let xt = `prod_topology
              (prod_topology (idele_topology (k:A ring)) (idele_topology k))
              (adele_topology k)`
  and iit = `prod_topology (idele_topology (k:A ring)) (idele_topology k)`
  and at = `adele_topology (k:A ring)`
  and kt = `subtopology
              (general_linear_topology (adele_ring (k:A ring))
                 (adele_topology k):rsua_gl topology)
              (adelic_maximal_compact k)`
  and xkt = `prod_topology
               (prod_topology
                 (prod_topology (idele_topology (k:A ring))
                                (idele_topology k))
                 (adele_topology k))
               (subtopology
                 (general_linear_topology (adele_ring k)
                    (adele_topology k):rsua_gl topology)
                 (adelic_maximal_compact k))` in
  prove
   (`!k:A ring.
        continuous_map
         (prod_topology
           (prod_topology (idele_topology k) (idele_topology k))
           (adele_topology k),idele_topology k)
         (\w. SND(FST w)) /\
        continuous_map
         (prod_topology
           (prod_topology
             (prod_topology (idele_topology k) (idele_topology k))
             (adele_topology k))
           (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (adelic_maximal_compact k):rsua_gl topology),idele_topology k)
         (\z. SND(FST(FST z)))`,
    GEN_TAC THEN MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [xt; iit; at; `\w:(rsua_ad#rsua_ad)#rsua_ad. w`]
        CONTINUOUS_MAP_FST_OF) THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID] THEN
      DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_SND_OF) THEN
      REWRITE_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL [xkt; xt; kt;
          `\z:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl. z`]
        CONTINUOUS_MAP_FST_OF) THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID] THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(fun th' ->
        MP_TAC(MATCH_MP CONTINUOUS_MAP_COMPOSE (CONJ th th')))) THEN
      REWRITE_TAC[o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* The scaling of the adelic variable on the product measure: the integral   *)
(* of fv([u t, (u t) x; 0, u] inv(v)) over (ideles x ideles x adeles) x K    *)
(* is the integral of (1 / |t|) fv(n(x) z(u) d(t) inv(v)), and the two       *)
(* functions are integrable together (Tonelli in both directions).           *)
(* ------------------------------------------------------------------------- *)

let RSUA_IWASAWA_SCALE =
  let xt = `prod_topology
              (prod_topology (idele_topology (k:A ring)) (idele_topology k))
              (adele_topology k)`
  and xkt = `prod_topology
               (prod_topology
                 (prod_topology (idele_topology (k:A ring))
                                (idele_topology k))
                 (adele_topology k))
               (subtopology
                 (general_linear_topology (adele_ring k)
                    (adele_topology k):rsua_gl topology)
                 (adelic_maximal_compact k))`
  and mub = `prod_measure (prod_measure (mi:rsua_ad measure_space) mi)
               (ma:rsua_ad measure_space)`
  and mu1 = `prod_measure
               (prod_measure (prod_measure (mi:rsua_ad measure_space) mi)
                  (ma:rsua_ad measure_space))
               (mK:rsua_gl measure_space)`
  and cf = `\z:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl.
              group_mul (general_linear_group(adele_ring (k:A ring)))
               (ring_mat2
                 (ring_mul (adele_ring k)
                    (FST(FST(FST z))) (SND(FST(FST z))))
                 (ring_mul (adele_ring k)
                    (ring_mul (adele_ring k)
                       (FST(FST(FST z))) (SND(FST(FST z))))
                    (SND(FST z)))
                 (ring_0(adele_ring k)) (FST(FST(FST z))))
               (group_inv (general_linear_group(adele_ring k))
                 (SND z)):rsua_gl`
  and cg = `\z:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl.
              group_mul (general_linear_group(adele_ring (k:A ring)))
               (ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                   (ring_mat2 (ring_1(adele_ring k)) (SND(FST z))
                      (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                   (ring_mat2 (FST(FST(FST z))) (ring_0(adele_ring k))
                      (ring_0(adele_ring k)) (FST(FST(FST z)))))
                 (ring_mat2 (SND(FST(FST z))) (ring_0(adele_ring k))
                    (ring_0(adele_ring k)) (ring_1(adele_ring k))))
               (group_inv (general_linear_group(adele_ring k))
                 (SND z)):rsua_gl`
  and prz = `\z:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl. SND(FST(FST z))`
  and prw = `\w:(rsua_ad#rsua_ad)#rsua_ad. SND(FST w)`
  and fvt = `fv:rsua_gl->real` and kt = `k:A ring` in
  let cfs = mk_abs(`w:(rsua_ad#rsua_ad)#rsua_ad`,
              rand(concl(REWRITE_CONV[]
                (mk_comb(cf,`(w:(rsua_ad#rsua_ad)#rsua_ad),(kap:rsua_gl)`)))))
  and cgs = mk_abs(`w:(rsua_ad#rsua_ad)#rsua_ad`,
              rand(concl(REWRITE_CONV[]
                (mk_comb(cg,`(w:(rsua_ad#rsua_ad)#rsua_ad),(kap:rsua_gl)`)))))
  in
  let stmt =
    let f1 = mk_abs(`z:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl`,
               mk_comb(fvt,rand(concl(BETA_CONV
                 (mk_comb(cf,`z:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl`))))))
    and f2 = mk_abs(`z:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl`,
               mk_binop `( * ):real->real->real`
                `inv(idele_norm (k:A ring)
                   (SND(FST(FST (z:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl)))))`
                (mk_comb(fvt,rand(concl(BETA_CONV
                 (mk_comb(cg,`z:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl`))))))) in
    let hyp = `number_field (k:A ring) /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
          ma /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (adelic_maximal_compact k))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (adelic_maximal_compact k)) (mK:rsua_gl measure_space) /\
        borel_measurable_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) (lift o (fv:rsua_gl->real)) /\
        (!gx. &0 <= fv gx)` in
    let ig = `measure_real_integrable:
       ((((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl)measure_space)->
       ((((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl)->real)->bool`
    and il = `measure_real_integral:
       ((((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl)measure_space)->
       ((((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl)->real)->real` in
    let c1 = mk_eq(list_mk_comb(ig,[mu1;f1]),list_mk_comb(ig,[mu1;f2]))
    and c2 = mk_eq(list_mk_comb(il,[mu1;f1]),list_mk_comb(il,[mu1;f2])) in
    list_mk_forall([kt; `mi:rsua_ad measure_space`;
                    `ma:rsua_ad measure_space`; `mK:rsua_gl measure_space`;
                    fvt],mk_imp(hyp,mk_conj(c1,c2))) in
  let gt = `general_linear_topology (adele_ring (k:A ring))
              (adele_topology k):rsua_gl topology` in
  let ccf = list_mk_icomb "continuous_map" [mk_pair(xkt,gt); cf]
  and ccg = list_mk_icomb "continuous_map" [mk_pair(xkt,gt); cg]
  and mtys = [kt; `mi:rsua_ad measure_space`; `ma:rsua_ad measure_space`;
              `mK:rsua_gl measure_space`] in
  let nonneg_tac =
    REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC IDELE_NORM_POS THEN
    ASM_REWRITE_TAC[] in
  prove(stmt,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL mtys RSUA_HAAR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL mtys RSUA_PROD_HAAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC kt RSUA_IWASAWA_MAPS_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC kt RSUA_PROJ_CONTINUOUS) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [kt; xkt; mu1; cf; prz; fvt] RSUA_WEIGHTED_MEASURABLE) THEN
    MP_TAC(ISPECL [kt; xkt; mu1; cg; prz; fvt] RSUA_WEIGHTED_MEASURABLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC PROD_TONELLI_SLICES_FST THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [nonneg_tac; ALL_TAC] THEN
    X_GEN_TAC `kap:rsua_gl` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(kap:rsua_gl) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(SPEC `kap:rsua_gl` (MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTINUOUS_MAP_SLICE_FST) (ASSUME ccf))) THEN
    MP_TAC(SPEC `kap:rsua_gl` (MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTINUOUS_MAP_SLICE_FST) (ASSUME ccg))) THEN
    ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                    IN_INTER] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [kt; xt; mub; cfs; prw; fvt] RSUA_WEIGHTED_MEASURABLE) THEN
    MP_TAC(ISPECL [kt; xt; mub; cgs; prw; fvt] RSUA_WEIGHTED_MEASURABLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC PROD_TONELLI_SLICES THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [nonneg_tac; ALL_TAC] THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER] THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN REWRITE_TAC[IN_CROSS] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:rsua_ad`; `t:rsua_ad`] THEN STRIP_TAC THEN
    MATCH_MP_TAC RSUA_SCALE_SLICE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A measure preserving map of the carrier into itself does not change       *)
(* integrals, and the shear (u,t) |-> (u t,u) on the product measure         *)
(* of the Iwasawa coordinates.                                               *)
(* ------------------------------------------------------------------------- *)

let PUSHFORWARD_INTEGRAL_TRANSFER = prove
 (`!(m:A measure_space) (f:A->A) (h:A->real).
        (!x. x IN measure_carrier m ==> f x IN measure_carrier m) /\
        pushforward_measure f (measure_carrier m) m = m
        ==> (measure_real_integrable m h <=>
             measure_real_integrable m (\x. h(f x))) /\
            measure_real_integral m h = measure_real_integral m (\x. h(f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->A`; `measure_carrier (m:A measure_space)`;
                 `m:A measure_space`; `h:A->real`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[o_DEF] THEN SIMP_TAC[]);;

let RSUA_SHEAR_TRANSFER =
  let s2 = `\p:rsua_ad#rsua_ad.
              ring_mul (adele_ring (k:A ring)) (FST p) (SND p),FST p`
  and s2' = `\p:rsua_ad#rsua_ad.
               SND p,ring_mul (adele_ring (k:A ring))
                       (ring_inv (adele_ring k) (SND p)) (FST p)`
  and ida = `\x:rsua_ad. x` and idg = `\x:rsua_gl. x`
  and mub = `prod_measure (prod_measure (mi:rsua_ad measure_space) mi)
               (ma:rsua_ad measure_space)`
  and mu1 = `prod_measure
               (prod_measure (prod_measure (mi:rsua_ad measure_space) mi)
                  (ma:rsua_ad measure_space))
               (mK:rsua_gl measure_space)`
  and mtys = [`k:A ring`; `mi:rsua_ad measure_space`;
              `ma:rsua_ad measure_space`; `mK:rsua_gl measure_space`] in
  let pm f h zty =
    let z = mk_var("z",zty) in
    mk_abs(z,mk_pair(mk_comb(f,mk_icomb(`FST:C#D->C`,z)),
                     mk_comb(h,mk_icomb(`SND:C#D->D`,z)))) in
  let f1 = pm s2 ida `:(rsua_ad#rsua_ad)#rsua_ad`
  and f1' = pm s2' ida `:(rsua_ad#rsua_ad)#rsua_ad` in
  let sg = pm f1 idg `:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl` in
  prove
   (`!(k:A ring) (mi:rsua_ad measure_space) (ma:rsua_ad measure_space)
      (mK:rsua_gl measure_space)
      (ph:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl->real).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
          ma /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (adelic_maximal_compact k))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (adelic_maximal_compact k)) mK
        ==> (measure_real_integrable
              (prod_measure (prod_measure (prod_measure mi mi) ma) mK) ph <=>
             measure_real_integrable
              (prod_measure (prod_measure (prod_measure mi mi) ma) mK)
              (\z. ph(((ring_mul (adele_ring k)
                          (FST(FST(FST z))) (SND(FST(FST z))),
                        FST(FST(FST z))),SND(FST z)),SND z))) /\
            measure_real_integral
              (prod_measure (prod_measure (prod_measure mi mi) ma) mK) ph =
            measure_real_integral
              (prod_measure (prod_measure (prod_measure mi mi) ma) mK)
              (\z. ph(((ring_mul (adele_ring k)
                          (FST(FST(FST z))) (SND(FST(FST z))),
                        FST(FST(FST z))),SND(FST z)),SND z))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL mtys RSUA_HAAR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL mtys RSUA_PROD_HAAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`prod_measure (mi:rsua_ad measure_space) mi`;
      `ma:rsua_ad measure_space`; s2; s2'; ida; ida]
     PROD_MEASURE_PUSHFORWARD_BIJ_BOTH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PUSHFORWARD_MEASURE_ID;
                   IDELE_HAAR_PROD_MEASURE_SHEAR_INVARIANT] THEN
      REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_ASSOC; RING_INV;
                   RING_UNIT_IN_CARRIER; RING_MUL_LINV; RING_MUL_RINV;
                   RING_MUL_LID];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [mub; `mK:rsua_gl measure_space`; f1; f1'; idg; idg]
      PROD_MEASURE_PUSHFORWARD_BIJ_BOTH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PUSHFORWARD_MEASURE_ID] THEN SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [mu1; sg;
                   `ph:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl->real`]
      PUSHFORWARD_INTEGRAL_TRANSFER) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_TAC THEN DISCH_THEN(fun th -> FIRST_ASSUM(fun b ->
          ACCEPT_TAC(CONJUNCT1(MATCH_MP b th))));
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The inversion on the maximal compact subgroup, on the product measure.    *)
(* ------------------------------------------------------------------------- *)

let RSUA_KINV_TRANSFER =
  let idb = `\x:(rsua_ad#rsua_ad)#rsua_ad. x`
  and inv = `group_inv (general_linear_group(adele_ring (k:A ring))):
             rsua_gl->rsua_gl`
  and mub = `prod_measure (prod_measure (mi:rsua_ad measure_space) mi)
               (ma:rsua_ad measure_space)`
  and mu1 = `prod_measure
               (prod_measure (prod_measure (mi:rsua_ad measure_space) mi)
                  (ma:rsua_ad measure_space))
               (mK:rsua_gl measure_space)`
  and mtys = [`k:A ring`; `mi:rsua_ad measure_space`;
              `ma:rsua_ad measure_space`; `mK:rsua_gl measure_space`] in
  let sg =
    let z = `z:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl` in
    mk_abs(z,mk_pair(mk_comb(idb,mk_icomb(`FST:C#D->C`,z)),
                     mk_comb(inv,mk_icomb(`SND:C#D->D`,z)))) in
  prove
   (`!(k:A ring) (mi:rsua_ad measure_space) (ma:rsua_ad measure_space)
      (mK:rsua_gl measure_space)
      (ph:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl->real).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
          ma /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (adelic_maximal_compact k))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (adelic_maximal_compact k)) mK
        ==> (measure_real_integrable
              (prod_measure (prod_measure (prod_measure mi mi) ma) mK) ph <=>
             measure_real_integrable
              (prod_measure (prod_measure (prod_measure mi mi) ma) mK)
              (\z. ph(FST z,
                      group_inv (general_linear_group(adele_ring k))
                        (SND z)))) /\
            measure_real_integral
              (prod_measure (prod_measure (prod_measure mi mi) ma) mK) ph =
            measure_real_integral
              (prod_measure (prod_measure (prod_measure mi mi) ma) mK)
              (\z. ph(FST z,
                      group_inv (general_linear_group(adele_ring k))
                        (SND z)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL mtys RSUA_HAAR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL mtys RSUA_PROD_HAAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [mub; `mK:rsua_gl measure_space`; idb; idb; inv; inv]
      PROD_MEASURE_PUSHFORWARD_BIJ_BOTH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PUSHFORWARD_MEASURE_ID;
                   ADELIC_MAXIMAL_COMPACT_HAAR_PUSHFORWARD_INV] THEN
      REPEAT STRIP_TAC THENL
       [ASM_SMT_TAC[IN_SUBGROUP_INV; ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL];
        ASM_SMT_TAC[GROUP_INV_INV; SUBSET]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [mu1; sg;
                   `ph:((rsua_ad#rsua_ad)#rsua_ad)#rsua_gl->real`]
      PUSHFORWARD_INTEGRAL_TRANSFER) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_TAC THEN DISCH_THEN(fun th -> FIRST_ASSUM(fun b ->
          ACCEPT_TAC(CONJUNCT1(MATCH_MP b th))));
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Iwasawa integral formula on the product measure, in the coordinates   *)
(* (x,u,t,v) |-> n(x) z(u) d(t) v and with the weight 1/|t|: a nonnegative   *)
(* Borel function is integrable for the Haar measure of GL2 of the adeles    *)
(* if and only if its coordinate form is integrable on adeles x ideles x     *)
(* ideles x K, and the integrals agree up to a positive constant.            *)
(* ------------------------------------------------------------------------- *)

let RSUA_IWASAWA_PROD =
  let mtys = [`k:A ring`; `mi:rsua_ad measure_space`;
              `ma:rsua_ad measure_space`; `mK:rsua_gl measure_space`] in
  prove
   (`!(k:A ring) (mi:rsua_ad measure_space) (ma:rsua_ad measure_space)
      (mK:rsua_gl measure_space).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
          ma /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (adelic_maximal_compact k))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (adelic_maximal_compact k)) mK
        ==> ?c. &0 < c /\
                !fv:rsua_gl->real.
                  borel_measurable_map
                   (general_linear_topology (adele_ring k) (adele_topology k),
                    euclidean) (lift o fv) /\
                  (!gx. &0 <= fv gx)
                  ==> (measure_real_integrable
                        (@m. haar_measure (general_linear_group(adele_ring k))
                               (general_linear_topology (adele_ring k)
                                  (adele_topology k)) m) fv <=>
                       measure_real_integrable
                        (prod_measure ma
                          (prod_measure mi (prod_measure mi mK)))
                        (\p. inv(idele_norm k (FST(SND(SND p)))) *
                             fv(ring_matrix_mul (adele_ring k)
                                 (ring_matrix_mul (adele_ring k)
                                   (ring_matrix_mul (adele_ring k)
                                     (ring_mat2 (ring_1(adele_ring k))
                                        (FST p) (ring_0(adele_ring k))
                                        (ring_1(adele_ring k)))
                                     (ring_mat2 (FST(SND p))
                                        (ring_0(adele_ring k))
                                        (ring_0(adele_ring k))
                                        (FST(SND p))))
                                   (ring_mat2 (FST(SND(SND p)))
                                      (ring_0(adele_ring k))
                                      (ring_0(adele_ring k))
                                      (ring_1(adele_ring k))))
                                 (SND(SND(SND p)))))) /\
                      measure_real_integral
                        (@m. haar_measure (general_linear_group(adele_ring k))
                               (general_linear_topology (adele_ring k)
                                  (adele_topology k)) m) fv =
                      c * measure_real_integral
                        (prod_measure ma
                          (prod_measure mi (prod_measure mi mK)))
                        (\p. inv(idele_norm k (FST(SND(SND p)))) *
                             fv(ring_matrix_mul (adele_ring k)
                                 (ring_matrix_mul (adele_ring k)
                                   (ring_matrix_mul (adele_ring k)
                                     (ring_mat2 (ring_1(adele_ring k))
                                        (FST p) (ring_0(adele_ring k))
                                        (ring_1(adele_ring k)))
                                     (ring_mat2 (FST(SND p))
                                        (ring_0(adele_ring k))
                                        (ring_0(adele_ring k))
                                        (FST(SND p))))
                                   (ring_mat2 (FST(SND(SND p)))
                                      (ring_0(adele_ring k))
                                      (ring_0(adele_ring k))
                                      (ring_1(adele_ring k))))
                                 (SND(SND(SND p)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL mtys RSUA_HAAR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (mtys @
     [`@m:rsua_gl measure_space.
          haar_measure (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring k) (adele_topology k)) m`])
     ADELE_GL2_HAAR_INTEGRAL_EQ_SCALE_IWASAWA_COORD) THEN
    ASM_SIMP_TAC[RSUA_GL2_HAAR_SELECT] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `fv:rsua_gl->real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `fv:rsua_gl->real`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    W(fun (asl,w) -> MP_TAC(ISPECL (mtys @ [rand(lhand(lhand w))])
      RSUA_SHEAR_TRANSFER)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL (mtys @ [`fv:rsua_gl->real`]) RSUA_IWASAWA_SCALE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    W(fun (asl,w) -> MP_TAC(ISPECL (mtys @ [rand(lhand(lhand w))])
      RSUA_KINV_TRANSFER)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
     [`mi:rsua_ad measure_space`; `mi:rsua_ad measure_space`;
      `ma:rsua_ad measure_space`; `mK:rsua_gl measure_space`;
      rand(rand(lhand w))] PROD_MEASURE_REASSOCIATE_INTEGRAL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC(MESON[]
     `(a <=> b) /\ x = y ==> (a <=> b) /\ c * x = c * y`) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER] THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    REWRITE_TAC[IN_CROSS] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`u:rsua_ad`; `t:rsua_ad`; `x:rsua_ad`; `v:rsua_gl`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(v:rsua_gl) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_INV; SV_GL_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Cylinders over null sets are null in a product with a sigma-finite        *)
(* measure space.                                                            *)
(* ------------------------------------------------------------------------- *)

let PROD_MEASURE_NULL_CROSS_SND = prove
 (`!(m1:A measure_space) (m2:B measure_space) n.
        sigma_finite_measure m1 /\ measure_null m2 n
        ==> measure_null (prod_measure m1 m2) (measure_carrier m1 CROSS n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma_finite_measure] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c:(A->bool)->bool` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  ASM_CASES_TAC `c:(A->bool)->bool = {}` THENL
   [UNDISCH_TAC `UNIONS c = measure_carrier (m1:A measure_space)` THEN
    ASM_REWRITE_TAC[UNIONS_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CROSS_EMPTY; MEASURE_NULL_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPEC `c:(A->bool)->bool` COUNTABLE_AS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->A->bool` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `measure_carrier (m1:A measure_space) CROSS (n:B->bool) =
    UNIONS {(f:num->A->bool) j CROSS n | j IN (:num)}`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[UNIONS_IMAGE; UNIONS_GSPEC; EXTENSION; FORALL_PAIR_THM;
                IN_CROSS; IN_ELIM_THM; IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[measure_null] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `(f:num->A->bool) j`; `n:B->bool`]
    PROD_MEASURE_RECTANGLE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ASM_MESON_TAC[measure_null]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `measure_value (m2:B measure_space) n = &0` SUBST1_TAC THENL
   [ASM_MESON_TAC[measure_null]; REWRITE_TAC[REAL_MUL_RZERO]]);;

let PROD_MEASURE_NULL_CROSS_FST = prove
 (`!(m1:A measure_space) (m2:B measure_space) n.
        measure_null m1 n /\ sigma_finite_measure m2
        ==> measure_null (prod_measure m1 m2) (n CROSS measure_carrier m2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma_finite_measure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c:(B->bool)->bool` STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `c:(B->bool)->bool = {}` THENL
   [UNDISCH_TAC `UNIONS c = measure_carrier (m2:B measure_space)` THEN
    ASM_REWRITE_TAC[UNIONS_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CROSS_EMPTY; MEASURE_NULL_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPEC `c:(B->bool)->bool` COUNTABLE_AS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->B->bool` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `(n:A->bool) CROSS measure_carrier (m2:B measure_space) =
    UNIONS {n CROSS (f:num->B->bool) j | j IN (:num)}`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[UNIONS_IMAGE; UNIONS_GSPEC; EXTENSION; FORALL_PAIR_THM;
                IN_CROSS; IN_ELIM_THM; IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[measure_null] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `n:A->bool`; `(f:num->B->bool) j`]
    PROD_MEASURE_RECTANGLE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[measure_null]; ASM SET_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `measure_value (m1:A measure_space) n = &0` SUBST1_TAC THENL
   [ASM_MESON_TAC[measure_null]; REWRITE_TAC[REAL_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The action of the rational mirabolic group on the Iwasawa coordinates:    *)
(* for a nonzero a and any b in k the map (x,u,t,v) |-> (b + a x,u,a t,v)    *)
(* preserves the product measure and is a bijection of its carrier.          *)
(* ------------------------------------------------------------------------- *)

let RSUA_ADELE_MAP_FACTS = prove
 (`!(k:A ring) a.
        number_field k /\ a IN ring_carrier k
        ==> adele_map k a IN ring_carrier(adele_ring k) /\
            (~(a = ring_0 k)
             ==> ring_unit (adele_ring k) (adele_map k a) /\
                 idele_norm k (adele_map k a) = &1)`,
  REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism;
                  ring_homomorphism; SUBSET; IN_IMAGE];
    MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
    ASM_MESON_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    ASM_SIMP_TAC[IDELE_NORM_ADELE_MAP]]);;

let RSUA_ACTION =
  let f1 = `\x:rsua_ad. ring_add (adele_ring (k:A ring)) (adele_map k b)
                 (ring_mul (adele_ring k) (adele_map k a) x)`
  and f1' = `\x:rsua_ad. ring_mul (adele_ring (k:A ring))
                 (ring_inv (adele_ring k) (adele_map k a))
                 (ring_sub (adele_ring k) x (adele_map k b))`
  and f3 = `ring_mul (adele_ring (k:A ring)) (adele_map k a)`
  and f3' = `ring_mul (adele_ring (k:A ring))
               (ring_inv (adele_ring k) (adele_map k a))`
  and ida = `\x:rsua_ad. x` and idg = `\x:rsua_gl. x`
  and mtys = [`k:A ring`; `mi:rsua_ad measure_space`;
              `ma:rsua_ad measure_space`; `mK:rsua_gl measure_space`] in
  let pm f h zty =
    let z = mk_var("z",zty) in
    mk_abs(z,mk_pair(mk_comb(f,mk_icomb(`FST:C#D->C`,z)),
                     mk_comb(h,mk_icomb(`SND:C#D->D`,z)))) in
  let q1 = pm f3 idg `:rsua_ad#rsua_gl`
  and q1' = pm f3' idg `:rsua_ad#rsua_gl` in
  let q2 = pm ida q1 `:rsua_ad#rsua_ad#rsua_gl`
  and q2' = pm ida q1' `:rsua_ad#rsua_ad#rsua_gl` in
  let unit_tac =
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_ASSOC; RING_INV;
                 RING_UNIT_IN_CARRIER; RING_MUL_LINV; RING_MUL_RINV;
                 RING_MUL_LID; RING_ADD; RING_MUL; RING_SUB] in
  prove
   (`!(k:A ring) (mi:rsua_ad measure_space) (ma:rsua_ad measure_space)
      (mK:rsua_gl measure_space) a b.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
          ma /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (adelic_maximal_compact k))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (adelic_maximal_compact k)) mK /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\ b IN ring_carrier k
        ==> pushforward_measure
             (\p. ring_add (adele_ring k) (adele_map k b)
                    (ring_mul (adele_ring k) (adele_map k a) (FST p)),
                  FST(SND p),
                  ring_mul (adele_ring k) (adele_map k a) (FST(SND(SND p))),
                  SND(SND(SND p)))
             (measure_carrier
               (prod_measure ma (prod_measure mi (prod_measure mi mK))))
             (prod_measure ma (prod_measure mi (prod_measure mi mK))) =
            prod_measure ma (prod_measure mi (prod_measure mi mK)) /\
            (!x u t (v:rsua_gl).
                x IN ring_carrier(adele_ring k) /\
                ring_unit (adele_ring k) u /\ ring_unit (adele_ring k) t
                ==> ring_add (adele_ring k) (adele_map k b)
                      (ring_mul (adele_ring k) (adele_map k a) x) IN
                    ring_carrier(adele_ring k) /\
                    ring_unit (adele_ring k)
                      (ring_mul (adele_ring k) (adele_map k a) t) /\
                    ring_mul (adele_ring k)
                      (ring_inv (adele_ring k) (adele_map k a))
                      (ring_sub (adele_ring k)
                        (ring_add (adele_ring k) (adele_map k b)
                          (ring_mul (adele_ring k) (adele_map k a) x))
                        (adele_map k b)) = x /\
                    ring_mul (adele_ring k)
                      (ring_inv (adele_ring k) (adele_map k a))
                      (ring_mul (adele_ring k) (adele_map k a) t) = t /\
                    ring_mul (adele_ring k)
                      (ring_inv (adele_ring k) (adele_map k a))
                      (ring_sub (adele_ring k) x (adele_map k b)) IN
                    ring_carrier(adele_ring k) /\
                    ring_unit (adele_ring k)
                      (ring_mul (adele_ring k)
                        (ring_inv (adele_ring k) (adele_map k a)) t))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL mtys RSUA_HAAR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`] RSUA_ADELE_MAP_FACTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `b:A`] RSUA_ADELE_MAP_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_sub (adele_ring (k:A ring))
         (ring_add (adele_ring k) (adele_map k b)
           (ring_mul (adele_ring k) (adele_map k a) x))
         (adele_map k b) =
        ring_mul (adele_ring k) (adele_map k a) x`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r (p:C) q. p IN ring_carrier r /\ q IN ring_carrier r
                      ==> ring_sub r (ring_add r p q) p = q`) THEN
        ASM_SIMP_TAC[RING_MUL];
        unit_tac];
      DISCH_THEN(LABEL_TAC "el")] THEN
    SUBGOAL_THEN
     `pushforward_measure
       (ring_mul (adele_ring (k:A ring)) (adele_map k a))
       (measure_carrier (mi:rsua_ad measure_space)) mi = mi /\
      (!c. c IN ring_carrier(adele_ring k)
           ==> pushforward_measure (ring_add (adele_ring k) c)
                 (measure_carrier (ma:rsua_ad measure_space)) ma = ma)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME
       `haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k)
          mi`) THEN
      MP_TAC(ASSUME
       `haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) ma`) THEN
      REWRITE_TAC[haar_measure; left_invariant_measure; UNIT_GROUP;
                  RING_ADDITIVE_GROUP; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `pushforward_measure
       (\x. ring_add (adele_ring (k:A ring)) (adele_map k b)
              (ring_mul (adele_ring k) (adele_map k a) x))
       (measure_carrier (ma:rsua_ad measure_space)) ma = ma`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [f3; `ring_add (adele_ring (k:A ring)) (adele_map k b)`; f1;
        `measure_carrier (ma:rsua_ad measure_space)`;
        `measure_carrier (ma:rsua_ad measure_space)`;
        `ma:rsua_ad measure_space`] PUSHFORWARD_MEASURE_COMPOSE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_ADD]; ALL_TAC] THEN
      ASM_SIMP_TAC[ADELE_RING_MEASURE_PRESERVING_MUL_ADELE_MAP] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `adele_map (k:A ring) b`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mi:rsua_ad measure_space`; `mK:rsua_gl measure_space`;
                   f3; f3'; idg; idg] PROD_MEASURE_PUSHFORWARD_BIJ_BOTH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PUSHFORWARD_MEASURE_ID] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN unit_tac;
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`mi:rsua_ad measure_space`;
                   `prod_measure (mi:rsua_ad measure_space)
                      (mK:rsua_gl measure_space)`;
                   ida; ida; q1; q1'] PROD_MEASURE_PUSHFORWARD_BIJ_BOTH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PUSHFORWARD_MEASURE_ID; PROD_SIGMA_FINITE]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`ma:rsua_ad measure_space`;
                   `prod_measure (mi:rsua_ad measure_space)
                      (prod_measure mi (mK:rsua_gl measure_space))`;
                   f1; f1'; q2; q2'] PROD_MEASURE_PUSHFORWARD_BIJ_BOTH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PROD_SIGMA_FINITE] THEN
      X_GEN_TAC `x:rsua_ad` THEN DISCH_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `!r (p:C) q s x.
          p IN ring_carrier r /\ q IN ring_carrier r /\
          s IN ring_carrier r /\ x IN ring_carrier r /\
          ring_mul r p s = ring_1 r
          ==> ring_add r q (ring_mul r p (ring_mul r s (ring_sub r x q))) =
              x`) THEN
      unit_tac;
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The action in matrix form: [a, b; 0, 1] n(x) z(u) d(t) v =                *)
(* n(b + a x) z(u) d(a t) v.                                                 *)
(* ------------------------------------------------------------------------- *)

let RSUA_ACTION_MATRIX = prove
 (`!(k:A ring) a b x u t (v:rsua_gl).
        number_field k /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\ b IN ring_carrier k /\
        x IN ring_carrier(adele_ring k) /\
        ring_unit (adele_ring k) u /\ ring_unit (adele_ring k) t /\
        v IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_map (adele_map k)
                (ring_mat2 a b (ring_0 k) (ring_1 k)))
              (ring_matrix_mul (adele_ring k)
                (ring_matrix_mul (adele_ring k)
                  (ring_matrix_mul (adele_ring k)
                    (ring_mat2 (ring_1(adele_ring k)) x
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                    (ring_mat2 u (ring_0(adele_ring k))
                       (ring_0(adele_ring k)) u))
                  (ring_mat2 t (ring_0(adele_ring k))
                     (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                v) =
            ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
                (ring_matrix_mul (adele_ring k)
                  (ring_mat2 (ring_1(adele_ring k))
                     (ring_add (adele_ring k) (adele_map k b)
                        (ring_mul (adele_ring k) (adele_map k a) x))
                     (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                  (ring_mat2 u (ring_0(adele_ring k))
                     (ring_0(adele_ring k)) u))
                (ring_mat2 (ring_mul (adele_ring k) (adele_map k a) t)
                   (ring_0(adele_ring k))
                   (ring_0(adele_ring k)) (ring_1(adele_ring k))))
              v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RSUA_ADELE_MAP_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] RSUA_ADELE_MAP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `u IN ring_carrier(adele_ring (k:A ring)) /\
    t IN ring_carrier(adele_ring k) /\
    ring_unit (adele_ring k)
      (ring_mul (adele_ring k) (adele_map k a) t) /\
    ring_add (adele_ring k) (adele_map k b)
      (ring_mul (adele_ring k) (adele_map k a) x) IN
    ring_carrier(adele_ring k) /\
    ring_matrix (adele_ring k) (v:rsua_gl)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_ADD; RING_MUL; RING_UNIT_IN_CARRIER] THEN
    UNDISCH_TAC
     `(v:rsua_gl) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_SCALAR_DIAGONAL_MUL] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring))
      (ring_mat2 a b (ring_0 k) (ring_1 k)):rsua_gl =
    ring_mat2 (adele_map k a) (adele_map k b)
              (ring_0(adele_ring k)) (ring_1(adele_ring k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism;
                  RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  W(fun (asl,w) ->
     let l = lhand w in
     let p = lhand l and mv = rand l in
     let m = lhand mv in
     MP_TAC(ISPECL [`adele_ring (k:A ring)`; p; m; `v:rsua_gl`]
       RING_MATRIX_MUL_ASSOC)) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAT2] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_1; RING_MUL; RING_UNIT_IN_CARRIER; RING_INV];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (k:A ring)) u t IN ring_carrier(adele_ring k) /\
    ring_mul (adele_ring k) (ring_mul (adele_ring k) u t)
      (ring_mul (adele_ring k) (ring_inv (adele_ring k) t) x) IN
    ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL;
               RING_UNIT_IN_CARRIER; RING_INV; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `t:rsua_ad`] RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`;
                 `ring_mul (adele_ring (k:A ring)) (adele_map k a) t`]
    RING_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun tm -> MP_TAC(ISPECL [`adele_ring (k:A ring)`; tm]
    RING_UNIT_IN_CARRIER))
   [`t:rsua_ad`; `u:rsua_ad`;
    `ring_mul (adele_ring (k:A ring)) (adele_map k a) t`] THEN
  MAP_EVERY (fun tm -> MP_TAC(ISPECL [`adele_ring (k:A ring)`; tm] RING_INV))
   [`t:rsua_ad`;
    `ring_mul (adele_ring (k:A ring)) (adele_map k a) t`] THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MUL] THEN
  MAP_EVERY UNDISCH_TAC
   [`(u:rsua_ad) IN ring_carrier(adele_ring (k:A ring))`;
    `(t:rsua_ad) IN ring_carrier(adele_ring (k:A ring))`;
    `adele_map (k:A ring) a IN ring_carrier(adele_ring k)`;
    `adele_map (k:A ring) b IN ring_carrier(adele_ring k)`;
    `(x:rsua_ad) IN ring_carrier(adele_ring (k:A ring))`] THEN
  SPEC_TAC(`ring_inv (adele_ring (k:A ring))
              (ring_mul (adele_ring k) (adele_map k a) t)`,`w:rsua_ad`) THEN
  SPEC_TAC(`ring_inv (adele_ring (k:A ring)) t`,`ti:rsua_ad`) THEN
  SPEC_TAC(`adele_map (k:A ring) a`,`az:rsua_ad`) THEN
  SPEC_TAC(`adele_map (k:A ring) b`,`bz:rsua_ad`) THEN
  SPEC_TAC(`adele_ring (k:A ring)`,`r:rsua_ad ring`) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A Borel function cut off outside a Borel set is Borel.                    *)
(* ------------------------------------------------------------------------- *)

let BOREL_MEASURABLE_MAP_REAL_CASES_ZERO = prove
 (`!(top:A topology) (s:A->bool) (f:A->real).
        borel_in top s /\ borel_measurable_map (top,euclidean) (lift o f)
        ==> borel_measurable_map (top,euclidean)
              (lift o (\x. if x IN s then f x else &0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN; TOPSPACE_EUCLIDEAN; IN_UNIV;
              o_THM] THEN
  STRIP_TAC THEN X_GEN_TAC `c:real^1->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN topspace top /\ lift(if x IN s then f x else &0) IN c} =
    ({x | x IN topspace top /\ lift(f x) IN c} INTER s) UNION
    (if lift(&0) IN c then topspace top DIFF s else {})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN s` THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[IN_DIFF; NOT_IN_EMPTY];
    MATCH_MP_TAC BOREL_IN_UNION THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_IN_INTER THEN ASM_SIMP_TAC[];
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[BOREL_IN_DIFF; BOREL_IN_TOPSPACE; BOREL_IN_EMPTY]]]);;

(* ------------------------------------------------------------------------- *)
(* Unique existence of a pair.                                               *)
(* ------------------------------------------------------------------------- *)

let EXISTS_UNIQUE_PAIR_THM = prove
 (`!P:A#B->bool.
        (?!p. P p) <=>
        (?a b. P(a,b)) /\
        (!a b a' b'. P(a,b) /\ P(a',b') ==> a = a' /\ b = b')`,
  REWRITE_TAC[EXISTS_UNIQUE_THM; EXISTS_PAIR_THM; FORALL_PAIR_THM;
              PAIR_EQ]);;
(* ------------------------------------------------------------------------- *)
(* For almost every point (x,u,t,v) of the Iwasawa coordinates there is      *)
(* exactly one pair (a,b) of elements of k, a nonzero, with b + a x in the   *)
(* adelic box and a t in the fundamental domain of the principal ideles.     *)
(* ------------------------------------------------------------------------- *)

let RSUA_UNIQUE_PAIR =
  let mtys = [`k:A ring`; `mi:rsua_ad measure_space`;
              `ma:rsua_ad measure_space`; `mK:rsua_gl measure_space`] in
  prove
   (`!(k:A ring) (mi:rsua_ad measure_space) (ma:rsua_ad measure_space)
      (mK:rsua_gl measure_space) dom w.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
          ma /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (adelic_maximal_compact k))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (adelic_maximal_compact k)) mK /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
          mi dom /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {},k) I) w
        ==> measure_ae
             (prod_measure ma (prod_measure mi (prod_measure mi mK)))
             (\p. ?!ab. FST ab IN ring_carrier k /\
                        ~(FST ab = ring_0 k) /\
                        SND ab IN ring_carrier k /\
                        ring_add (adele_ring k) (adele_map k (SND ab))
                          (ring_mul (adele_ring k) (adele_map k (FST ab))
                             (FST p)) IN adelic_box k w /\
                        ring_mul (adele_ring k) (adele_map k (FST ab))
                          (FST(SND(SND p))) IN dom)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL mtys RSUA_HAAR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated (unit_group(adele_ring (k:A ring)))
         (principal_ideles k)`;
      `ring_mul (adele_ring (k:A ring))`; `mi:rsua_ad measure_space`;
      `dom:rsua_ad->bool`] FUNDAMENTAL_DOMAIN_AE_UNIQUE) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 PRINCIPAL_IDELES_SUBGROUP; COUNTABLE_PRINCIPAL_IDELES] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`;
                     `principal_ideles (k:A ring)`]
        GROUP_ACTION_SUBGROUP_TRANSLATION) THEN
      REWRITE_TAC[UNIT_GROUP];
      ALL_TAC] THEN
    REWRITE_TAC[measure_ae] THEN
    DISCH_THEN(X_CHOOSE_THEN `nt:rsua_ad->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "aet"))) THEN
    EXISTS_TAC
     `measure_carrier (ma:rsua_ad measure_space) CROSS
      (measure_carrier (mi:rsua_ad measure_space) CROSS
       ((nt:rsua_ad->bool) CROSS
        measure_carrier (mK:rsua_gl measure_space)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PROD_MEASURE_NULL_CROSS_SND THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC PROD_MEASURE_NULL_CROSS_SND THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC PROD_MEASURE_NULL_CROSS_FST THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER] THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN X_GEN_TAC `x:rsua_ad` THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN X_GEN_TAC `u:rsua_ad` THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`t:rsua_ad`; `v:rsua_gl`] THEN
    REWRITE_TAC[IN_CROSS] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "aet" (MP_TAC o SPEC `t:rsua_ad`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
                    ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [EXISTS_UNIQUE_PAIR_THM] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; principal_ideles; IN_IMAGE;
                IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`] ADELIC_BOX_UNIQUE_TRANSLATE) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(LABEL_TAC "box") THEN
    SUBGOAL_THEN
     `(!c. ring_unit k c <=>
           c IN ring_carrier k /\ ~(c = ring_0 (k:A ring))) /\
      (!c d. c IN ring_carrier k /\ d IN ring_carrier k /\
             adele_map k c = adele_map k d ==> c = d) /\
      (!c. c IN ring_carrier k
           ==> ring_mul (adele_ring k) (adele_map k c) x IN
               ring_carrier(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
        ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
        ASM_SIMP_TAC[RING_MUL; RSUA_ADELE_MAP_FACTS]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `z0:rsua_ad` (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC) ASSUME_TAC))
     (LABEL_TAC "zu")) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `a0:A` THEN
      USE_THEN "box" (MP_TAC o SPEC
       `ring_mul (adele_ring (k:A ring)) (adele_map k a0) x`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b0:A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
      EXISTS_TAC `b0:A` THEN ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`c1:A`; `d1:A`; `c2:A`; `d2:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `c1:A = c2` SUBST_ALL_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "zu" MATCH_MP_TAC THEN ASM_SMT_TAC[];
        ASM_REWRITE_TAC[] THEN
        USE_THEN "box" (MP_TAC o SPEC
         `ring_mul (adele_ring (k:A ring)) (adele_map k c2) x`) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]]);;
(* ------------------------------------------------------------------------- *)
(* The product measure of the coordinates (x,u,t,v) is a Radon measure for   *)
(* the product topology; the coordinate map (x,u,t,v) |-> n(x) z(u) d(t) v   *)
(* and the projection to t are continuous.                                   *)
(* ------------------------------------------------------------------------- *)

let RSUA_MU_TOPOLOGY =
  let kt = `subtopology
              (general_linear_topology (adele_ring (k:A ring))
                 (adele_topology k):rsua_gl topology)
              (adelic_maximal_compact k)`
  and gt = `general_linear_topology (adele_ring (k:A ring))
              (adele_topology k):rsua_gl topology`
  and ga = `general_linear_group(adele_ring (k:A ring)):rsua_gl group`
  and it = `idele_topology (k:A ring)` and at = `adele_topology (k:A ring)`
  and mi = `mi:rsua_ad measure_space` and ma = `ma:rsua_ad measure_space`
  and mk = `mK:rsua_gl measure_space` in
  let pt a b = list_mk_icomb "prod_topology" [a;b]
  and pm a b = list_mk_icomb "prod_measure" [a;b]
  and ptty t = hd(snd(dest_type(type_of t))) in
  let t2 = pt it kt in let t3 = pt it t2 in let t4 = pt at t3 in
  let xt = pt (pt it it) at in
  let m2 = pm mi mk in let m3 = pm mi m2 in let m4 = pm ma m3 in
  let fstc a b =
    let z = mk_var("z",ptty(pt a b)) in
    REWRITE_RULE[CONTINUOUS_MAP_ID; ETA_AX]
     (ISPECL [pt a b; a; b; mk_abs(z,z)] CONTINUOUS_MAP_FST_OF)
  and sndc a b =
    let z = mk_var("z",ptty(pt a b)) in
    REWRITE_RULE[CONTINUOUS_MAP_ID; ETA_AX]
     (ISPECL [pt a b; a; b; mk_abs(z,z)] CONTINUOUS_MAP_SND_OF)
  and comp th1 th2 =
    REWRITE_RULE[o_DEF; ETA_AX]
     (MATCH_MP CONTINUOUS_MAP_COMPOSE (CONJ th1 th2)) in
  let c_x = fstc at t3 and c_s1 = sndc at t3 in
  let c_u = comp c_s1 (fstc it t2) and c_s2 = comp c_s1 (sndc it t2) in
  let c_t = comp c_s2 (fstc it kt) and c_v0 = comp c_s2 (sndc it kt) in
  let c_v = CONJUNCT1(REWRITE_RULE[CONTINUOUS_MAP_IN_SUBTOPOLOGY] c_v0) in
  let p = mk_var("p",ptty t4) in
  let fst_ t = mk_icomb(`FST:C#D->C`,t)
  and snd_ t = mk_icomb(`SND:C#D->D`,t) in
  let px = fst_ p and pu = fst_(snd_ p) and ptt = fst_(snd_(snd_ p))
  and pv = snd_(snd_(snd_ p)) in
  let cm top1 top2 f =
    list_mk_icomb "continuous_map" [mk_pair(top1,top2); f] in
  let rearr = mk_abs(p,mk_pair(mk_pair(pu,ptt),px)) in
  let c_rearr = prove(cm t4 xt rearr,
    REWRITE_TAC[CONTINUOUS_MAP_PAIRED; ETA_AX; c_x; c_u; c_t]) in
  let bgb = `ring_matrix_mul (adele_ring (k:A ring))
              (ring_matrix_mul (adele_ring k)
                (ring_mat2 (ring_1(adele_ring k)) (x:rsua_ad)
                           (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                (ring_mat2 (u:rsua_ad) (ring_0(adele_ring k))
                           (ring_0(adele_ring k)) u))
              (ring_mat2 (t:rsua_ad) (ring_0(adele_ring k))
                         (ring_0(adele_ring k)) (ring_1(adele_ring k))):
             rsua_gl` in
  let flam = mk_abs(p,vsubst [px,`x:rsua_ad`; pu,`u:rsua_ad`;
                              ptt,`t:rsua_ad`] bgb)
  and glam = mk_abs(p,pv) in
  let pilam = mk_abs(p,
    list_mk_icomb "ring_matrix_mul"
     [`adele_ring (k:A ring)`;
      vsubst [px,`x:rsua_ad`; pu,`u:rsua_ad`; ptt,`t:rsua_ad`] bgb; pv])
  and tlam = mk_abs(p,ptt) in
  let ex_haar top m =
    let g = mk_var("G",mk_type("group",[ptty top])) in
    mk_exists(g,list_mk_icomb "haar_measure" [g; top; m]) in
  let sc top = mk_icomb(`second_countable:C topology->bool`,top) in
  let hyp = `number_field (k:A ring) /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k)
          (mi:rsua_ad measure_space) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
          (ma:rsua_ad measure_space) /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (adelic_maximal_compact k))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (adelic_maximal_compact k)) (mK:rsua_gl measure_space)` in
  let concl3 = list_mk_conj
   [list_mk_icomb "radon_measure" [t4; m4];
    cm t4 gt pilam; cm t4 it tlam] in
  prove
   (list_mk_forall([`k:A ring`; mi; ma; mk],mk_imp(hyp,concl3)),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[c_t] THEN
    SUBGOAL_THEN (list_mk_conj [sc it; sc at; sc kt]) STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY;
                   SECOND_COUNTABLE_ADELE_TOPOLOGY;
                   SECOND_COUNTABLE_SUBTOPOLOGY;
                   SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_conj(ex_haar t2 m2,sc t2)) STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[HAAR_MEASURE_PROD_GROUP; SECOND_COUNTABLE_PROD_TOPOLOGY];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_conj(ex_haar t3 m3,sc t3)) STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[HAAR_MEASURE_PROD_GROUP; SECOND_COUNTABLE_PROD_TOPOLOGY];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[haar_measure]
       `(?G:C group. haar_measure G top m) ==> radon_measure top m`) THEN
      ASM_MESON_TAC[HAAR_MEASURE_PROD_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN (cm t4 gt flam) ASSUME_TAC THENL
     [MP_TAC(SPEC `k:A ring` ADELE_BOREL_IWASAWA_COORD_CONTINUOUS) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
      DISCH_THEN(MP_TAC o CONJ c_rearr o CONJUNCT1) THEN
      DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF];
      ALL_TAC] THEN
    MP_TAC(ISPECL [ga; gt; t4; flam; glam] CONTINUOUS_MAP_GROUP_MUL) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; c_v] THEN
    REWRITE_TAC[SV_GL_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Two by two matrices over a commutative ring: entries, the lower row of a  *)
(* product, and scalar matrices commute with everything.                     *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_IN_CARRIER_2 = prove
 (`!(r:A ring) (m:A^2^2).
        ring_matrix r m <=>
        m$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
        m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`,
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2]);;

let RING_MATRIX_MUL_LOWER_ROW_2 = prove
 (`!(r:A ring) (m:A^2^2) (gx:A^2^2).
        ring_matrix r m /\ ring_matrix r gx
        ==> (ring_matrix_mul r m gx)$2$1 =
            ring_add r (ring_mul r (m$2$1) (gx$1$1))
                       (ring_mul r (m$2$2) (gx$2$1)) /\
            (ring_matrix_mul r m gx)$2$2 =
            ring_add r (ring_mul r (m$2$1) (gx$1$2))
                       (ring_mul r (m$2$2) (gx$2$2))`,
  REWRITE_TAC[RING_MATRIX_IN_CARRIER_2] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL]);;

let RING_MATRIX_MUL_MAT2_SCALAR_COMM = prove
 (`!(r:A ring) t (gx:A^2^2).
        t IN ring_carrier r /\ ring_matrix r gx
        ==> ring_matrix_mul r (ring_mat2 t (ring_0 r) (ring_0 r) t) gx =
            ring_matrix_mul r gx (ring_mat2 t (ring_0 r) (ring_0 r) t)`,
  REWRITE_TAC[RING_MATRIX_IN_CARRIER_2] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBST1_TAC(ISPEC `gx:A^2^2` RING_MAT2_EXPAND) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_MUL] THEN
  ASM_MESON_TAC[RING_MUL_SYM]);;

let RING_MATRIX_MUL_MAT2_SCALAR_ASSOC = prove
 (`!(r:A ring) t (m:A^2^2) (gx:A^2^2).
        t IN ring_carrier r /\ ring_matrix r m /\ ring_matrix r gx
        ==> ring_matrix_mul r (ring_mat2 t (ring_0 r) (ring_0 r) t)
                              (ring_matrix_mul r m gx) =
            ring_matrix_mul r m
              (ring_matrix_mul r (ring_mat2 t (ring_0 r) (ring_0 r) t) gx)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix r (ring_mat2 t (ring_0 r) (ring_0 r) (t:A))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MATRIX_MUL_MAT2_SCALAR_COMM THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The Iwasawa product n(x) z(u) d(t) v: multiplication by a scalar matrix   *)
(* on the left moves u, and the lower row is u times the lower row of v.     *)
(* ------------------------------------------------------------------------- *)

let RSUA_PI_SCALE = prove
 (`!(r:A ring) s x u t (v:A^2^2).
        ring_unit r s /\ x IN ring_carrier r /\ ring_unit r u /\
        ring_unit r t /\ ring_matrix r v
        ==> ring_matrix_mul r (ring_mat2 s (ring_0 r) (ring_0 r) s)
              (ring_matrix_mul r
                (ring_matrix_mul r
                  (ring_matrix_mul r
                    (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))
                    (ring_mat2 u (ring_0 r) (ring_0 r) u))
                  (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r)))
                v) =
            ring_matrix_mul r
              (ring_matrix_mul r
                (ring_matrix_mul r
                  (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))
                  (ring_mat2 (ring_mul r s u) (ring_0 r) (ring_0 r)
                             (ring_mul r s u)))
                (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r)))
              v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:A) IN ring_carrier r /\ u IN ring_carrier r /\
    t IN ring_carrier r /\ ring_inv r t IN ring_carrier r /\
    ring_unit r (ring_mul r s u)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_UNIT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r u t IN ring_carrier r /\
    ring_mul r (ring_inv r t) (x:A) IN ring_carrier r /\
    ring_mul r (ring_mul r u t) (ring_mul r (ring_inv r t) x) IN
    ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_SCALAR_DIAGONAL_MUL] THEN
  W(fun (asl,w) ->
     let l = lhand w in
     MP_TAC(ISPECL [`r:A ring`; lhand l; lhand(rand l); `v:A^2^2`]
       RING_MATRIX_MUL_ASSOC)) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_MUL; RING_0; RING_MUL_ASSOC] THEN
  MATCH_MP_TAC RING_ADD_RZERO THEN
  REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[]);;

let RSUA_PI_LOWER_ROW = prove
 (`!(r:A ring) x u t (v:A^2^2).
        x IN ring_carrier r /\ ring_unit r u /\ ring_unit r t /\
        ring_matrix r v
        ==> (ring_matrix_mul r
              (ring_matrix_mul r
                (ring_matrix_mul r
                  (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))
                  (ring_mat2 u (ring_0 r) (ring_0 r) u))
                (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r)))
              v)$2$1 = ring_mul r u (v$2$1) /\
            (ring_matrix_mul r
              (ring_matrix_mul r
                (ring_matrix_mul r
                  (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))
                  (ring_mat2 u (ring_0 r) (ring_0 r) u))
                (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r)))
              v)$2$2 = ring_mul r u (v$2$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ t IN ring_carrier r /\
    ring_inv r t IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r u t IN ring_carrier r /\
    ring_mul r (ring_inv r t) (x:A) IN ring_carrier r /\
    ring_mul r (ring_mul r u t) (ring_mul r (ring_inv r t) x) IN
    ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_SCALAR_DIAGONAL_MUL] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `ring_mat2 (ring_mul r u t)
       (ring_mul r (ring_mul r u t) (ring_mul r (ring_inv r t) x))
       (ring_0 r) (u:A)`; `v:A^2^2`] RING_MATRIX_MUL_LOWER_ROW_2) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_MAT2_COMPONENT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_IN_CARRIER_2]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL]);;
(* ------------------------------------------------------------------------- *)
(* More general lemmas: integrals on a product measure with the factors      *)
(* swapped; Borel measurability of lift o f and of products; the sum of      *)
(* a nonnegative family along a bijective enumeration.                       *)
(* ------------------------------------------------------------------------- *)

let PROD_MEASURE_SWAP_INTEGRAL = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A#B->real).
        (measure_real_integrable (prod_measure m2 m1) (\z. f(SND z,FST z)) <=>
         measure_real_integrable (prod_measure m1 m2) f) /\
        measure_real_integral (prod_measure m2 m1) (\z. f(SND z,FST z)) =
        measure_real_integral (prod_measure m1 m2) f`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\z:B#A. SND z,FST z`;
                 `measure_carrier (m1:A measure_space) CROSS
                  measure_carrier (m2:B measure_space)`;
                 `prod_measure (m2:B measure_space) (m1:A measure_space)`;
                 `f:A#B->real`] MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  REWRITE_TAC[PROD_MEASURE_SWAP; o_DEF; PROD_MEASURE_CARRIER;
              FORALL_PAIR_THM; IN_CROSS] THEN
  ANTS_TAC THENL [SIMP_TAC[]; SIMP_TAC[]]);;

let BOREL_MEASURABLE_MAP_LIFT_O = prove
 (`!(top:A topology) (f:A->real).
        borel_measurable_map (top,euclidean) (lift o f) <=>
        borel_measurable_map (top,euclideanreal) f`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `(f:A->real) = drop o (lift o f)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:(real^1)topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; CONTINUOUS_MAP_DROP];
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `euclideanreal` THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; CONTINUOUS_MAP_LIFT]]);;

let BOREL_MEASURABLE_MAP_LIFT_O_MUL = prove
 (`!(top:A topology) (f:A->real) (h:A->real).
        borel_measurable_map (top,euclidean) (lift o f) /\
        borel_measurable_map (top,euclidean) (lift o h) /\
        (!x. x IN topspace top ==> &0 <= f x /\ &0 <= h x)
        ==> borel_measurable_map (top,euclidean) (lift o (\x. f x * h x))`,
  REWRITE_TAC[BOREL_MEASURABLE_MAP_LIFT_O;
              BOREL_MEASURABLE_MAP_REAL_MUL_NONNEG]);;

let FAMILY_SUM_REINDEX_REALLIM_POS = prove
 (`!(s:A->bool) (en:num->A) (f:A->real^1) (l:real).
        (!m n. en m = en n ==> m = n) /\ IMAGE en (:num) = s /\
        (!x. x IN s ==> &0 <= drop(f x)) /\
        ((\N. sum (0..N) (\n. drop(f(en n)))) ---> l) sequentially
        ==> family_sum s f = lift l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  SUBGOAL_THEN `!n. &0 <= drop((f:A->real^1)((en:num->A) n))`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`en:num->A`; `(:num)`; `f:A->real^1`; `lift (l:real)`]
    FAMILY_SUMS_REINDEX) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(((f:A->real^1) o (en:num->A)) sums lift (l:real)) (:num)`
  ASSUME_TAC THENL
   [REWRITE_TAC[sums; INTER_UNIV; o_DEF] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RATOR_CONV [TENDSTO_REAL]) THEN
    SIMP_TAC[o_DEF; LIFT_SUM; FINITE_NUMSEG; LIFT_DROP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(:num)`; `(f:A->real^1) o (en:num->A)`; `lift (l:real)`]
    FAMILY_SUMS_SERIES_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[summable] THEN EXISTS_TAC `lift (l:real)` THEN
    SUBGOAL_THEN
     `(\n. lift(norm(((f:A->real^1) o (en:num->A)) n))) = f o en`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; NORM_REAL; GSYM drop] THEN
      ASM_SIMP_TAC[real_abs; LIFT_DROP];
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* Two invertible two by two matrices over a field with the same lower row   *)
(* differ by a left factor [a,b;0,1] with a nonzero.                         *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_MAT2_SAME_LOWER_ROW = prove
 (`!(k:A ring) (q:A^2^2) (r:A^2^2).
        field k /\
        q IN group_carrier(general_linear_group k) /\
        r IN group_carrier(general_linear_group k) /\
        q$2$1 = r$2$1 /\ q$2$2 = r$2$2
        ==> ?a b. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                  b IN ring_carrier k /\
                  q = ring_matrix_mul k
                        (ring_mat2 a b (ring_0 k) (ring_1 k)) r`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`q11:A`; `q12:A`; `q21:A`; `q22:A`;
    `r11:A`; `r12:A`; `r21:A`; `r22:A`] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  ABBREV_TAC
   `dq:A = ring_sub k (ring_mul k q11 r22) (ring_mul k q12 r21)` THEN
  ABBREV_TAC
   `dr:A = ring_sub k (ring_mul k r11 r22) (ring_mul k r12 r21)` THEN
  ABBREV_TAC
   `nb:A = ring_sub k (ring_mul k q12 r11) (ring_mul k q11 r12)` THEN
  SUBGOAL_THEN
   `(dq:A) IN ring_carrier k /\ dr IN ring_carrier k /\
    nb IN ring_carrier k /\ ring_inv k dr IN ring_carrier k /\
    ring_mul k (ring_inv k dr) dr = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_LINV] THEN
    EXPAND_TAC "nb" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k dq (ring_inv k dr):A`;
    `ring_mul k nb (ring_inv k dr):A`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_mul k dq (ring_inv k dr):A`]
      FIELD_UNIT) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL;
               RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN
  MAP_EVERY EXPAND_TAC ["dq"; "nb"] THEN
  UNDISCH_TAC `ring_mul k (ring_inv k dr) dr = ring_1 (k:A ring)` THEN
  UNDISCH_TAC `ring_inv k dr IN ring_carrier (k:A ring)` THEN
  SPEC_TAC(`ring_inv k dr:A`,`di:A`) THEN EXPAND_TAC "dr" THEN
  MAP_EVERY UNDISCH_TAC
   [`(q11:A) IN ring_carrier k`; `(q12:A) IN ring_carrier k`;
    `(r11:A) IN ring_carrier k`; `(r12:A) IN ring_carrier k`;
    `(r21:A) IN ring_carrier k`; `(r22:A) IN ring_carrier k`] THEN
  RING_TAC);;
(* ------------------------------------------------------------------------- *)
(* Representatives for the nonzero rows: an injective enumeration rw of the  *)
(* nonzero pairs of elements of k and global matrices rr n with lower row    *)
(* rw n; every global matrix is [a,b;0,1] rr n for exactly one (n,a,b).      *)
(* ------------------------------------------------------------------------- *)

let RSUA_ROW_REPRESENTATIVES = prove
 (`!k:A ring.
        number_field k
        ==> ?(rw:num->A#A) (rr:num->rsua_gl).
              (!m n. rw m = rw n ==> m = n) /\
              IMAGE rw (:num) =
              (ring_carrier k CROSS ring_carrier k) DELETE
              (ring_0 k,ring_0 k) /\
              (!n. rr n IN IMAGE (ring_matrix_map (adele_map k))
                             (group_carrier(general_linear_group k)) /\
                   (rr n)$2$1 = adele_map k (FST(rw n)) /\
                   (rr n)$2$2 = adele_map k (SND(rw n))) /\
              (!gm. gm IN IMAGE (ring_matrix_map (adele_map k))
                             (group_carrier(general_linear_group k))
                    ==> ?n a b.
                          a IN ring_carrier k /\ ~(a = ring_0 k) /\
                          b IN ring_carrier k /\
                          gm = ring_matrix_mul (adele_ring k)
                                (ring_matrix_map (adele_map k)
                                  (ring_mat2 a b (ring_0 k) (ring_1 k)))
                                (rr n)) /\
              (!n n' a b a' b'.
                    a IN ring_carrier k /\ ~(a = ring_0 k) /\
                    b IN ring_carrier k /\
                    a' IN ring_carrier k /\ ~(a' = ring_0 k) /\
                    b' IN ring_carrier k /\
                    ring_matrix_mul (adele_ring k)
                      (ring_matrix_map (adele_map k)
                        (ring_mat2 a b (ring_0 k) (ring_1 k))) (rr n) =
                    ring_matrix_mul (adele_ring k)
                      (ring_matrix_map (adele_map k)
                        (ring_mat2 a' b' (ring_0 k) (ring_1 k))) (rr n')
                    ==> n = n' /\ a = a' /\ b = b')`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "inj")) THEN
  SUBGOAL_THEN `COUNTABLE(ring_carrier (k:A ring))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_INJECTIVE_ENUMERATION) THEN
    DISCH_THEN(X_CHOOSE_THEN `en:num->A` (SUBST1_TAC o SYM o CONJUNCT1)) THEN
    SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RSUA_NUMBER_FIELD_INFINITE) THEN
  MP_TAC(ISPEC
   `(ring_carrier k CROSS ring_carrier k) DELETE
    (ring_0 k,ring_0 (k:A ring))`
   COUNTABLE_AS_INJECTIVE_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_SUBSET THEN
      EXISTS_TAC `ring_carrier (k:A ring) CROSS ring_carrier k` THEN
      ASM_SIMP_TAC[COUNTABLE_CROSS] THEN SET_TAC[];
      REWRITE_TAC[SET_RULE `s DELETE (x:A#A) = s DIFF {x}`] THEN
      MATCH_MP_TAC INFINITE_DIFF_FINITE THEN
      REWRITE_TAC[FINITE_SING; INFINITE_CROSS_EQ] THEN
      ASM_MESON_TAC[INFINITE_NONEMPTY]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rw:num->A#A`
    (CONJUNCTS_THEN2 (LABEL_TAC "rwim") (LABEL_TAC "rwinj"))) THEN
  SUBGOAL_THEN
   `!n. FST((rw:num->A#A) n) IN ring_carrier k /\
        SND(rw n) IN ring_carrier k /\
        ~(FST(rw n) = ring_0 k /\ SND(rw n) = ring_0 k)`
  (LABEL_TAC "rws") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `(rw:num->A#A) n IN
      (ring_carrier k CROSS ring_carrier k) DELETE (ring_0 k,ring_0 k)`
    MP_TAC THENL
     [USE_THEN "rwim" SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SPEC_TAC(`(rw:num->A#A) n`,`p:A#A`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_DELETE; IN_CROSS; PAIR_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?r0:num->A^2^2.
        !n. r0 n IN group_carrier(general_linear_group k) /\
            (r0 n)$2$1 = FST((rw:num->A#A) n) /\ (r0 n)$2$2 = SND(rw n)`
  (X_CHOOSE_THEN `r0:num->A^2^2` (LABEL_TAC "r0")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_MAT2_EXISTS_BOTTOM_ROW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`rw:num->A#A`;
    `\n. ring_matrix_map (adele_map (k:A ring))
           ((r0:num->A^2^2) n):rsua_gl`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!c d m.
        c IN ring_carrier k /\ d IN ring_carrier k
        ==> (ring_matrix_mul (adele_ring k)
              (ring_matrix_map (adele_map (k:A ring))
                (ring_mat2 c d (ring_0 k) (ring_1 k)))
              (ring_matrix_map (adele_map k) ((r0:num->A^2^2) m):rsua_gl))
            $2$1 = adele_map k (FST((rw:num->A#A) m)) /\
            (ring_matrix_mul (adele_ring k)
              (ring_matrix_map (adele_map k)
                (ring_mat2 c d (ring_0 k) (ring_1 k)))
              (ring_matrix_map (adele_map k) (r0 m):rsua_gl))
            $2$2 = adele_map k (SND(rw m))`
  (LABEL_TAC "low") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k)
        (ring_matrix_map (adele_map (k:A ring))
          (ring_mat2 c d (ring_0 k) (ring_1 k)):rsua_gl) /\
      ring_matrix (adele_ring k)
        (ring_matrix_map (adele_map (k:A ring))
          ((r0:num->A^2^2) m):rsua_gl)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
      USE_THEN "r0" (MP_TAC o CONJUNCT1 o SPEC `m:num`) THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_LOWER_ROW_2] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [RING_MATRIX_IN_CARRIER_2]) THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_COMPONENT] THEN
    USE_THEN "hom" (fun th -> REWRITE_TAC
     [MATCH_MP RING_HOMOMORPHISM_0 th; MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_ADD_LZERO] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(q:A^2^2)$2$1 IN ring_carrier k /\ q$2$2 IN ring_carrier k /\
      ~(q$2$1 = ring_0 k /\ q$2$2 = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(q:A^2^2) IN group_carrier(general_linear_group k)` THEN
      SPEC_TAC(`q:A^2^2`,`q:A^2^2`) THEN
      REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
                  RING_MAT2_COMPONENT] THEN
      MAP_EVERY X_GEN_TAC [`q11:A`; `q12:A`; `q21:A`; `q22:A`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC
       `ring_unit k
         (ring_sub k (ring_mul k q11 q22) (ring_mul k q12 q21):A)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; RING_0; FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `?n. (rw:num->A#A) n = ((q:A^2^2)$2$1,q$2$2)`
    (X_CHOOSE_TAC `n:num`) THENL
     [SUBGOAL_THEN
       `((q:A^2^2)$2$1,q$2$2) IN
        (ring_carrier k CROSS ring_carrier k) DELETE (ring_0 k,ring_0 k)`
      MP_TAC THENL
       [REWRITE_TAC[IN_DELETE; IN_CROSS; PAIR_EQ] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "rwim" SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A^2^2`; `(r0:num->A^2^2) n`]
      GENERAL_LINEAR_GROUP_MAT2_SAME_LOWER_ROW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `a:A`; `b:A`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
    USE_THEN "r0" (MP_TAC o CONJUNCT1 o SPEC `n:num`) THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(AP_TERM `\(m:rsua_gl). m$2$1` th) THEN
      MP_TAC(AP_TERM `\(m:rsua_gl). m$2$2` th)) THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `n:num = n'` SUBST_ALL_TAC THENL
     [USE_THEN "rwinj" MATCH_MP_TAC THEN ONCE_REWRITE_TAC[GSYM PAIR] THEN
      REWRITE_TAC[PAIR_EQ] THEN
      CONJ_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map (k:A ring))
        (ring_mat2 a b (ring_0 k) (ring_1 k)):rsua_gl =
      ring_matrix_map (adele_map k) (ring_mat2 a' b' (ring_0 k) (ring_1 k))`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group(adele_ring (k:A ring)):rsua_gl group`;
        `ring_matrix_map (adele_map (k:A ring))
           (ring_mat2 a b (ring_0 k) (ring_1 k)):rsua_gl`;
        `ring_matrix_map (adele_map (k:A ring))
           (ring_mat2 a' b' (ring_0 k) (ring_1 k)):rsua_gl`;
        `ring_matrix_map (adele_map (k:A ring))
           ((r0:num->A^2^2) n'):rsua_gl`] GROUP_MUL_RCANCEL) THEN
      ASM_REWRITE_TAC[SV_GL_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN
      MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1] THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN STRIP_TAC THEN
    CONJ_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The fundamental domain of the slab up to null sets: a Borel set s0b in    *)
(* the slab and a Borel null set nz such that for every point gx outside nz  *)
(* all the translates of gx by global matrices lie in s0 iff they lie in     *)
(* s0b, and if gx is in the slab exactly one translate lies in s0.           *)
(* ------------------------------------------------------------------------- *)

let RSUA_GAMMA_AE = prove
 (`!(k:A ring) alpha beta s0.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0
        ==> ?s0b nz.
              borel_in (general_linear_topology (adele_ring k)
                          (adele_topology k)) s0b /\
              s0b SUBSET det_norm_slab k alpha beta /\
              borel_in (general_linear_topology (adele_ring k)
                          (adele_topology k)) nz /\
              measure_null
               (@m:rsua_gl measure_space.
                   haar_measure (general_linear_group(adele_ring k))
                     (general_linear_topology (adele_ring k)
                                              (adele_topology k)) m) nz /\
              !gx. gx IN group_carrier(general_linear_group(adele_ring k)) /\
                   ~(gx IN nz)
                   ==> (!gm. gm IN IMAGE (ring_matrix_map (adele_map k))
                               (group_carrier(general_linear_group k))
                             ==> (ring_matrix_mul (adele_ring k) gm gx IN s0
                               <=>
                                  ring_matrix_mul (adele_ring k) gm gx IN
                                  s0b)) /\
                       (gx IN det_norm_slab k alpha beta
                        ==> ?!gm. gm IN IMAGE (ring_matrix_map (adele_map k))
                                    (group_carrier(general_linear_group k)) /\
                                  ring_matrix_mul (adele_ring k) gm gx IN
                                  s0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsua_gl->bool`]
    GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RSUA_GL2_HAAR_SELECT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
  ABBREV_TAC
   `mG:rsua_gl measure_space =
    @m. haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring k) (adele_topology k)) m` THEN
  ABBREV_TAC
   `gam:rsua_gl->bool =
    IMAGE (ring_matrix_map (adele_map (k:A ring)))
          (group_carrier(general_linear_group k:(A^2^2)group))` THEN
  ABBREV_TAC `sl:rsua_gl->bool = det_norm_slab (k:A ring) alpha beta` THEN
  DISCH_THEN(LABEL_TAC "haar") THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(z:rsua_gl) x.
        z IN gam /\ x IN sl
        ==> group_mul (general_linear_group(adele_ring (k:A ring))) z x IN sl`
  (LABEL_TAC "inv3") THENL
   [EXPAND_TAC "gam" THEN EXPAND_TAC "sl" THEN
    REWRITE_TAC[det_norm_slab; IN_IMAGE; IN_ELIM_THM; SV_GL_MUL] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RSUA_GLOBAL_MUL_DET_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `radon_measure
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
      (mG:rsua_gl measure_space) /\
    measure_carrier mG = group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "haar" MP_TAC THEN
    SIMP_TAC[haar_measure; left_invariant_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s0:rsua_gl->bool) IN measure_sets mG /\ s0 SUBSET sl`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [fundamental_domain]) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `s0:rsua_gl->bool` o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [radon_measure]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tb:rsua_gl->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `zd:rsua_gl->bool = (s0 DIFF tb) UNION (tb DIFF s0)` THEN
  SUBGOAL_THEN
   `borel_in
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
      (sl:rsua_gl->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`]
      BOREL_IN_IDELE_NORM_DET_REAL_INTERVAL) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    EXPAND_TAC "sl" THEN
    REWRITE_TAC[det_norm_slab; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                IN_REAL_INTERVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?zn:num->rsua_gl.
        (!i. zn i IN gam) /\ (!gm. gm IN gam ==> ?i. zn i = gm)`
  (X_CHOOSE_THEN `zn:num->rsua_gl` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPEC `gam:rsua_gl->bool` COUNTABLE_AS_IMAGE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBGROUP_OF_IMP_NONEMPTY]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae (mG:rsua_gl measure_space)
     (\gx. !i. ~(group_mul (general_linear_group(adele_ring (k:A ring)))
                   ((zn:num->rsua_gl) i) gx IN zd))`
  (LABEL_TAC "ae1") THENL
   [REWRITE_TAC[MEASURE_AE_COUNTABLE] THEN X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL
     [`group_mul (general_linear_group(adele_ring (k:A ring)))
         ((zn:num->rsua_gl) i)`;
      `group_carrier(general_linear_group(adele_ring (k:A ring))):
       rsua_gl->bool`;
      `mG:rsua_gl measure_space`; `\gx:rsua_gl. ~(gx IN zd)`]
     MEASURE_AE_PUSHFORWARD) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL; SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `pushforward_measure
       (group_mul (general_linear_group(adele_ring (k:A ring)))
          ((zn:num->rsua_gl) i))
       (group_carrier(general_linear_group(adele_ring k))) mG = mG`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [left_invariant_measure]) THEN
      ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(fst(EQ_IMP_RULE th))) THEN
    MATCH_MP_TAC MEASURE_AE_NULL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae (mG:rsua_gl measure_space)
     (\gx. gx IN sl
           ==> ?!gm. gm IN gam /\
                     group_mul (general_linear_group(adele_ring (k:A ring)))
                       gm gx IN s0)`
  (LABEL_TAC "ae2") THENL
   [SUBGOAL_THEN
     `group_carrier(subgroup_generated
        (general_linear_group(adele_ring (k:A ring))) (gam:rsua_gl->bool)) =
      gam`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):rsua_gl group`;
      `mG:rsua_gl measure_space`; `gam:rsua_gl->bool`; `sl:rsua_gl->bool`]
     LEFT_INVARIANT_MEASURE_RESTRICT_SUBGROUP_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`subgroup_generated (general_linear_group(adele_ring (k:A ring)))
         (gam:rsua_gl->bool)`;
      `group_mul (general_linear_group(adele_ring (k:A ring)):rsua_gl group)`;
      `restrict_measure (mG:rsua_gl measure_space) sl`;
      `s0:rsua_gl->bool`] FUNDAMENTAL_DOMAIN_AE_UNIQUE) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN REWRITE_TAC[measure_ae] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `nn:rsua_gl->bool` THEN
    ASM_SIMP_TAC[MEASURE_NULL_RESTRICT; RESTRICT_MEASURE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ae1" (fun th1 -> USE_THEN "ae2" (fun th2 ->
    MP_TAC(CONJ th1 th2))) THEN
  REWRITE_TAC[GSYM MEASURE_AE_AND] THEN REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:rsua_gl->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "good"))) THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
     rsua_gl topology`;
    `mG:rsua_gl measure_space`; `n1:rsua_gl->bool`]
   RADON_MEASURE_NULL_BOREL_HULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nz:rsua_gl->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`(tb:rsua_gl->bool) INTER sl`; `nz:rsua_gl->bool`] THEN
  ASM_SIMP_TAC[BOREL_IN_INTER; INTER_SUBSET] THEN
  X_GEN_TAC `gx:rsua_gl` THEN STRIP_TAC THEN
  USE_THEN "good" (MP_TAC o SPEC `gx:rsua_gl`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[SV_GL_MUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i1") (fun th -> REWRITE_TAC[th])) THEN
  X_GEN_TAC `gm:rsua_gl` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(ring_matrix_mul (adele_ring (k:A ring)) (gm:rsua_gl) (gx:rsua_gl) IN
      (zd:rsua_gl->bool))`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "zd" THEN
  UNDISCH_TAC `(s0:rsua_gl->bool) SUBSET sl` THEN SET_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The set dp of the points with a translate by the inverse of some row      *)
(* representative rr n in s0b: outside a Borel null set, a point of dp has   *)
(* exactly one such translate in s0, the rr n translate s0 into dp, and a    *)
(* point of the slab has exactly one translate by the inverse of some pj j   *)
(* in dp (no translate if it is outside the slab).                           *)
(* ------------------------------------------------------------------------- *)

let RSUA_GSIDE = prove
 (`!(k:A ring) alpha beta s0 (rr:num->rsua_gl) (pj:num->rsua_gl).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        (!n. rr n IN IMAGE (ring_matrix_map (adele_map k))
                       (group_carrier(general_linear_group k))) /\
        (!j. pj j IN IMAGE (ring_matrix_map (adele_map k))
                       (group_carrier(general_linear_group k))) /\
        (!gm. gm IN IMAGE (ring_matrix_map (adele_map k))
                      (group_carrier(general_linear_group k))
              ==> ?j n. gm = ring_matrix_mul (adele_ring k) (pj j) (rr n)) /\
        (!j n j' n'.
              ring_matrix_mul (adele_ring k) (pj j) (rr n) =
              ring_matrix_mul (adele_ring k) (pj j') (rr n')
              ==> j = j' /\ n = n')
        ==> ?dp nz.
              borel_in (general_linear_topology (adele_ring k)
                          (adele_topology k)) dp /\
              borel_in (general_linear_topology (adele_ring k)
                          (adele_topology k)) nz /\
              measure_null
               (@m:rsua_gl measure_space.
                   haar_measure (general_linear_group(adele_ring k))
                     (general_linear_topology (adele_ring k)
                                              (adele_topology k)) m) nz /\
              !gx. gx IN group_carrier(general_linear_group(adele_ring k)) /\
                   ~(gx IN nz)
                   ==> (gx IN dp
                        ==> ?!n. ring_matrix_mul (adele_ring k)
                                  (group_inv
                                    (general_linear_group(adele_ring k))
                                    (rr n)) gx IN s0) /\
                       (gx IN s0
                        ==> !n. ring_matrix_mul (adele_ring k) (rr n) gx IN
                                dp) /\
                       (gx IN det_norm_slab k alpha beta
                        ==> ?!j. ring_matrix_mul (adele_ring k)
                                  (group_inv
                                    (general_linear_group(adele_ring k))
                                    (pj j)) gx IN dp) /\
                       (~(gx IN det_norm_slab k alpha beta)
                        ==> !j. ~(ring_matrix_mul (adele_ring k)
                                   (group_inv
                                     (general_linear_group(adele_ring k))
                                     (pj j)) gx IN dp))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rrg") (CONJUNCTS_THEN2 (LABEL_TAC "pjg")
     (CONJUNCTS_THEN2 (LABEL_TAC "dec") (LABEL_TAC "uniq")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsua_gl->bool`]
    RSUA_GAMMA_AE) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsua_gl->bool`]
    GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_GROUP_GL2_ADELE_RING) THEN
  SUBGOAL_THEN
   `!(z:rsua_gl) x.
        z IN IMAGE (ring_matrix_map (adele_map (k:A ring)))
                   (group_carrier(general_linear_group k)) /\
        x IN det_norm_slab k alpha beta
        ==> ring_matrix_mul (adele_ring k) z x IN det_norm_slab k alpha beta`
  (LABEL_TAC "inv3") THENL
   [REWRITE_TAC[det_norm_slab; IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RSUA_GLOBAL_MUL_DET_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:rsua_gl.
        x IN det_norm_slab (k:A ring) alpha beta
        ==> x IN group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "slc") THENL
   [SIMP_TAC[det_norm_slab; IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
  REWRITE_TAC[GSYM SV_GL_MUL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM SV_GL_MUL]) THEN
  ABBREV_TAC
   `ga:rsua_gl group = general_linear_group(adele_ring (k:A ring))` THEN
  ABBREV_TAC
   `gam:rsua_gl->bool =
    IMAGE (ring_matrix_map (adele_map (k:A ring)))
          (group_carrier(general_linear_group k:(A^2^2)group))` THEN
  ABBREV_TAC `sl:rsua_gl->bool = det_norm_slab (k:A ring) alpha beta` THEN
  DISCH_THEN(X_CHOOSE_THEN `s0b:rsua_gl->bool`
   (X_CHOOSE_THEN `nz:rsua_gl->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "good"))))))) THEN
  SUBGOAL_THEN `gam SUBSET group_carrier (ga:rsua_gl group)`
  (LABEL_TAC "sub") THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. (rr:num->rsua_gl) n IN group_carrier ga) /\
    (!j. (pj:num->rsua_gl) j IN group_carrier ga)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. group_inv ga ((rr:num->rsua_gl) n) IN gam) /\
    (!j. group_inv ga ((pj:num->rsua_gl) j) IN gam) /\
    (!j n. group_inv ga (group_mul ga (pj j) (rr n)) IN gam) /\
    group_id ga IN gam`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBGROUP_INV; IN_SUBGROUP_MUL; IN_SUBGROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j n x. x IN group_carrier ga
             ==> group_mul ga (group_inv ga ((rr:num->rsua_gl) n))
                   (group_mul ga (group_inv ga ((pj:num->rsua_gl) j)) x) =
                 group_mul ga (group_inv ga (group_mul ga (pj j) (rr n))) x) /\
    (!n x. x IN group_carrier ga
           ==> group_mul ga (group_inv ga (rr n)) (group_mul ga (rr n) x) =
               x) /\
    (!j x. x IN group_carrier ga
           ==> group_mul ga (group_inv ga (pj j)) x IN group_carrier ga)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `!G (a:C) b x.
          a IN group_carrier G /\ b IN group_carrier G /\
          x IN group_carrier G
          ==> group_mul G (group_inv G b) (group_mul G (group_inv G a) x) =
              group_mul G (group_inv G (group_mul G a b)) x`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(GROUP_RULE
       `!G (a:C) x.
          a IN group_carrier G /\ x IN group_carrier G
          ==> group_mul G (group_inv G a) (group_mul G a x) = x`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j n j' n'.
        group_inv ga (group_mul ga ((pj:num->rsua_gl) j)
                                   ((rr:num->rsua_gl) n)) =
        group_inv ga (group_mul ga (pj j') (rr n'))
        ==> j = j' /\ n = n') /\
    (!n n'. group_inv ga (rr n) = group_inv ga (rr n') ==> n = n') /\
    (!gm. gm IN gam
          ==> ?j n. gm = group_inv ga (group_mul ga (pj j) (rr n)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "k3")
    (CONJUNCTS_THEN2 (LABEL_TAC "k10") (LABEL_TAC "k4"))) THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      REMOVE_THEN "uniq" MATCH_MP_TAC THEN
      MP_TAC(ISPECL
       [`ga:rsua_gl group`;
        `group_mul ga ((pj:num->rsua_gl) j) ((rr:num->rsua_gl) n)`;
        `group_mul ga ((pj:num->rsua_gl) j') ((rr:num->rsua_gl) n')`]
       GROUP_INV_EQ) THEN
      ASM_SIMP_TAC[GROUP_MUL];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(rr:num->rsua_gl) n = rr n'` ASSUME_TAC THENL
       [ASM_SMT_TAC[GROUP_INV_EQ]; ALL_TAC] THEN
      REMOVE_THEN "uniq" (MP_TAC o SPECL
       [`0`; `n:num`; `0`; `n':num`]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `gm:rsua_gl` THEN DISCH_TAC THEN
      USE_THEN "dec" (MP_TAC o SPEC `group_inv ga (gm:rsua_gl)`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[IN_SUBGROUP_INV]; ALL_TAC] THEN
      REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_INV_INV THEN ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:rsua_gl) x.
        z IN gam /\ x IN group_carrier ga
        ==> (group_mul ga z x IN sl <=> x IN sl)`
  (LABEL_TAC "slinv") THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `x:rsua_gl = group_mul ga (group_inv ga z) (group_mul ga z x)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(GROUP_RULE
         `!G (a:C) x.
            a IN group_carrier G /\ x IN group_carrier G
            ==> group_mul G (group_inv G a) (group_mul G a x) = x`) THEN
        ASM_SMT_TAC[SUBSET];
        USE_THEN "inv3" MATCH_MP_TAC THEN ASM_SMT_TAC[IN_SUBGROUP_INV]];
      USE_THEN "inv3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `dp:rsua_gl->bool =
    UNIONS (IMAGE
     (\n. {gx | gx IN topspace(general_linear_topology
                         (adele_ring (k:A ring)) (adele_topology k)) /\
                group_mul ga (group_inv ga ((rr:num->rsua_gl) n)) gx IN s0b})
     (:num))` THEN
  SUBGOAL_THEN
   `!gx:rsua_gl.
        gx IN dp <=>
        gx IN group_carrier ga /\
        ?n. group_mul ga (group_inv ga ((rr:num->rsua_gl) n)) gx IN s0b`
  (LABEL_TAC "dpm") THENL
   [EXPAND_TAC "dp" THEN EXPAND_TAC "ga" THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_UNIV; IN_ELIM_THM;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `borel_in
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
      (dp:rsua_gl->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "dp" THEN MATCH_MP_TAC BOREL_IN_UNIONS THEN
    SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; FORALL_IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC BOREL_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
      rsua_gl topology` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `continuous_map
       (general_linear_topology (adele_ring (k:A ring)) (adele_topology k),
        general_linear_topology (adele_ring k) (adele_topology k))
       (\gx:rsua_gl.
          group_mul ga
            ((\gx. group_inv ga ((rr:num->rsua_gl) n)) gx) ((\gx. gx) gx))`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      DISJ2_TAC THEN ASM_SIMP_TAC[GROUP_INV];
      REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`dp:rsua_gl->bool`; `nz:rsua_gl->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `gx:rsua_gl` THEN STRIP_TAC THEN
  REMOVE_THEN "good" (MP_TAC o SPEC `gx:rsua_gl`) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga1") (LABEL_TAC "gb1")) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN CONJ_TAC THENL
     [EXISTS_TAC `n:num` THEN ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`n1:num`; `n2:num`] THEN STRIP_TAC THEN
      USE_THEN "k10" MATCH_MP_TAC THEN
      SUBGOAL_THEN `(gx:rsua_gl) IN sl` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SMT_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[] THEN
    REMOVE_THEN "ga1" (MP_TAC o SPEC `group_id ga:rsua_gl`) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID];
    DISCH_TAC THEN REMOVE_THEN "gb1" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `gm0:rsua_gl` STRIP_ASSUME_TAC) (LABEL_TAC "un")) THEN
    CONJ_TAC THENL
     [REMOVE_THEN "k4" (MP_TAC o SPEC `gm0:rsua_gl`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `n:num`
        SUBST_ALL_TAC)) THEN
      EXISTS_TAC `j:num` THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC `n:num` THEN ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`j1:num`; `j2:num`] THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n1:num`)
        (X_CHOOSE_TAC `n2:num`)) THEN
      SUBGOAL_THEN `j1:num = j2 /\ n1:num = n2`
       (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "k3" MATCH_MP_TAC THEN
      USE_THEN "un" MATCH_MP_TAC THEN ASM_SMT_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `j:num` THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    SUBGOAL_THEN
     `group_mul ga (group_inv ga (group_mul ga ((pj:num->rsua_gl) j)
                                    ((rr:num->rsua_gl) n))) gx IN sl`
    MP_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* Unfolding with a weight and a map pim to another space on which the       *)
(* inverse maps e' n act through maps qi n: if the sums of ph over the       *)
(* qi n converge to tq, then wt * (ph o pim) is integrable and its integral  *)
(* is that of wt * (tq o pim) over d.                                        *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRABLE_UNFOLD_WEIGHTED = prove
 (`!(m:A measure_space) (e:num->A->A) (e':num->A->A) (d:A->bool)
    (wt:A->real) (pim:A->B) (qi:num->B->B) (ph:B->real) (tq:B->real).
        (!n x. x IN measure_carrier m ==> e n x IN measure_carrier m) /\
        (!n x. x IN measure_carrier m ==> e' n x IN measure_carrier m) /\
        (!n x. x IN measure_carrier m ==> e' n (e n x) = x) /\
        (!n. pushforward_measure (e n) (measure_carrier m) m = m) /\
        d IN measure_sets m /\
        measure_ae m (\x. ?!n. e n x IN d) /\
        (!n y. y IN measure_carrier m
               ==> wt(e' n y) = wt y /\ pim(e' n y) = qi n (pim y)) /\
        (!x. x IN measure_carrier m ==> &0 <= wt x) /\
        (!z. &0 <= ph z) /\
        measure_measurable m (lift o (\x. wt x * ph(pim x))) /\
        measure_ae m
         (\y. ((\N. sum (0..N) (\n. ph(qi n (pim y)))) ---> tq(pim y))
              sequentially) /\
        measure_real_integrable m
         (\y. if y IN d then wt y * tq(pim y) else &0)
        ==> measure_real_integrable m (\x. wt x * ph(pim x)) /\
            measure_real_integral m (\x. wt x * ph(pim x)) =
            measure_real_integral m
             (\y. if y IN d then wt y * tq(pim y) else &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["c1"; "c2"; "iv"; "pf"; "dm"; "uq"; "wq"; "wpos"; "ppos"; "hm";
         "lm"; "gi"] (CONJUNCTS th))) THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_UNFOLD_SEQUENCE THEN
  MAP_EVERY EXISTS_TAC [`e:num->A->A`; `e':num->A->A`; `d:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[];
    USE_THEN "uq" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    SIMP_TAC[];
    USE_THEN "lm" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    X_GEN_TAC `y:A` THEN REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC `(y:A) IN d` THEN
    ASM_REWRITE_TAC[SUM_0; REALLIM_CONST] THEN
    ASM_SIMP_TAC[SUM_LMUL] THEN MATCH_MP_TAC REALLIM_LMUL THEN
    ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* Terms used to state the remaining lemmas: the hypotheses on the Haar      *)
(* measures, the Iwasawa formula for a constant c, the product measure of    *)
(* the Iwasawa coordinates, the Haar measure of GL2 of the adeles and the    *)
(* Iwasawa product as a function of the point p = (x,u,t,v).                 *)
(* ------------------------------------------------------------------------- *)

let rsua_tm_hyp,rsua_tm_iw =
  let th = SPEC_ALL RSUA_IWASAWA_PROD in
  let hy,ex = dest_imp(concl th) in
  hy,snd(dest_exists ex);;

let rsua_tm_mu =
  `prod_measure (ma:rsua_ad measure_space)
     (prod_measure (mi:rsua_ad measure_space)
        (prod_measure mi (mK:rsua_gl measure_space)))`;;

let rsua_tm_mg =
  `@m:rsua_gl measure_space.
        haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring k) (adele_topology k)) m`;;

let rsua_tm_pi =
  let c = snd(dest_imp(snd(strip_forall(concl RSUA_MU_TOPOLOGY)))) in
  rand(el 1 (conjuncts c));;

let rsua_pi_at tm = rand(concl(BETA_CONV(mk_comb(rsua_tm_pi,tm))));;

let rsua_mk_in x s = mk_icomb(mk_icomb(`(IN):C->(C->bool)->bool`,x),s);;

(* ------------------------------------------------------------------------- *)
(* A Borel null set of GL2 of the adeles is avoided by the Iwasawa product   *)
(* of almost every point.                                                    *)
(* ------------------------------------------------------------------------- *)

let RSUA_NULL_PULLBACK =
  let p = `p:rsua_ad#rsua_ad#rsua_ad#rsua_gl` in
  let stmt = list_mk_forall
   ([`k:A ring`; `mi:rsua_ad measure_space`; `ma:rsua_ad measure_space`;
     `mK:rsua_gl measure_space`; `nz:rsua_gl->bool`],
    mk_imp(mk_conj(rsua_tm_hyp,
      mk_conj(`borel_in (general_linear_topology (adele_ring (k:A ring))
                           (adele_topology k)) (nz:rsua_gl->bool)`,
              list_mk_icomb "measure_null" [rsua_tm_mg; `nz:rsua_gl->bool`])),
      list_mk_icomb "measure_ae"
       [rsua_tm_mu;
        mk_abs(p,mk_neg(rsua_mk_in (rsua_pi_at p) `nz:rsua_gl->bool`))])) in
  prove(stmt,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RSUA_HAAR_FACTS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL RSUA_IWASAWA_PROD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPEC `\gx:rsua_gl. if gx IN nz then &1 else &0`))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_CASES_ZERO THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[o_DEF; BOREL_MEASURABLE_MAP_CONST; TOPSPACE_EUCLIDEAN;
                    IN_UNIV];
        GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_POS]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [rsua_tm_mg; `\gx:rsua_gl. if gx IN nz then &1 else &0`;
                   `\gx:rsua_gl. &0`]
      MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO) o
        MATCH_MP MEASURE_AE_NULL) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_REAL_INTEGRAL_POS_EQ_0)) THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS_FST_SND] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
        MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
        COND_CASES_TAC THEN REWRITE_TAC[REAL_POS]];
      ALL_TAC] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[REAL_ENTIRE; REAL_LT_REFL]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS_FST_SND] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_MUL_RID; REAL_INV_EQ_0; REAL_MUL_RZERO] THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC IDELE_NORM_POS THEN
    ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The inverse of the action of [a,b;0,1] on the Iwasawa coordinates: it     *)
(* keeps the norm of t and multiplies the Iwasawa product by the inverse     *)
(* of the global matrix.                                                     *)
(* ------------------------------------------------------------------------- *)

let RSUA_ACTION_INVERSE =
  let x = `x:rsua_ad` and u = `u:rsua_ad` and t = `t:rsua_ad`
  and v = `v:rsua_gl` in
  let x' = `ring_mul (adele_ring (k:A ring))
              (ring_inv (adele_ring k) (adele_map k a))
              (ring_sub (adele_ring k) x (adele_map k b))`
  and t' = `ring_mul (adele_ring (k:A ring))
              (ring_inv (adele_ring k) (adele_map k a)) t` in
  let pt a b c d = mk_pair(a,mk_pair(b,mk_pair(c,d))) in
  let pim tm = rand(concl(REWRITE_CONV[] (rsua_pi_at tm))) in
  let pm = `ring_matrix_map (adele_map (k:A ring))
              (ring_mat2 a b (ring_0 k) (ring_1 k)):rsua_gl` in
  let hy = `number_field (k:A ring) /\
            a IN ring_carrier k /\ ~(a = ring_0 k) /\ b IN ring_carrier k /\
            (x:rsua_ad) IN ring_carrier(adele_ring k) /\
            ring_unit (adele_ring k) (u:rsua_ad) /\
            ring_unit (adele_ring k) (t:rsua_ad) /\
            (v:rsua_gl) IN
            group_carrier(general_linear_group(adele_ring k))` in
  let c1 = mk_eq(mk_comb(`idele_norm (k:A ring)`,t'),
                 mk_comb(`idele_norm (k:A ring)`,t))
  and c2 = mk_eq(pim(pt x' u t' v),
    list_mk_icomb "ring_matrix_mul"
     [`adele_ring (k:A ring)`;
      mk_comb(`group_inv (general_linear_group(adele_ring (k:A ring))):
               rsua_gl->rsua_gl`,pm);
      pim(pt x u t v)]) in
  prove
   (list_mk_forall([`k:A ring`; `a:A`; `b:A`; x; u; t; v],
      mk_imp(hy,mk_conj(c1,c2))),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`] RSUA_ADELE_MAP_FACTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `b:A`] RSUA_ADELE_MAP_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(u:rsua_ad) IN ring_carrier(adele_ring (k:A ring)) /\
      (t:rsua_ad) IN ring_carrier(adele_ring k) /\
      ring_inv (adele_ring k) (adele_map k a) IN ring_carrier(adele_ring k) /\
      ring_unit (adele_ring k) (ring_inv (adele_ring k) (adele_map k a))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_UNIT_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (adele_ring (k:A ring)) (adele_map k b)
        (ring_mul (adele_ring k) (adele_map k a)
          (ring_mul (adele_ring k)
            (ring_inv (adele_ring k) (adele_map k a))
            (ring_sub (adele_ring k) x (adele_map k b)))) = x /\
      ring_mul (adele_ring k) (adele_map k a)
        (ring_mul (adele_ring k)
          (ring_inv (adele_ring k) (adele_map k a)) t) = t`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r (p:C) q s x.
            p IN ring_carrier r /\ q IN ring_carrier r /\
            s IN ring_carrier r /\ x IN ring_carrier r /\
            ring_mul r p s = ring_1 r
            ==> ring_add r q (ring_mul r p (ring_mul r s (ring_sub r x q))) =
                x`) THEN
        ASM_SIMP_TAC[RING_MUL_RINV];
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `adele_map (k:A ring) a`; t']
        IDELE_NORM_MUL) THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; REAL_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; x'; u; t'; v]
      RSUA_ACTION_MATRIX) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_MUL; RING_SUB] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM SV_GL_MUL] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC(GROUP_RULE
     `!G (a:C) x.
        a IN group_carrier G /\ x IN group_carrier G
        ==> group_mul G (group_inv G a) (group_mul G a x) = x`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1;
                   FIELD_UNIT; NUMBER_FIELD_IMP_FIELD] THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
      REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0;
                   RING_UNIT_MUL; RING_MUL; RING_SUB]]);;
(* ------------------------------------------------------------------------- *)
(* The set of the points (x,u,t,v) with x in the adelic box and t in the     *)
(* fundamental domain of the principal ideles is measurable.                 *)
(* ------------------------------------------------------------------------- *)

let rsua_tm_fd =
  `fundamental_domain (principal_ideles (k:A ring))
     (ring_mul (adele_ring k)) (mi:rsua_ad measure_space) dom /\
   free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
     (extension_degree (subfield_generated k {},k) I) (w:num->A)`;;

let rsua_tm_es =
  `adelic_box (k:A ring) w CROSS
   (measure_carrier (mi:rsua_ad measure_space) CROSS
    ((dom:rsua_ad->bool) CROSS
     measure_carrier (mK:rsua_gl measure_space)))`;;

let rsua_tm_vars =
  [`k:A ring`; `mi:rsua_ad measure_space`; `ma:rsua_ad measure_space`;
   `mK:rsua_gl measure_space`; `dom:rsua_ad->bool`; `w:num->A`];;

let RSUA_ES_MEASURABLE = prove
 (list_mk_forall(rsua_tm_vars,
    mk_imp(mk_conj(rsua_tm_hyp,rsua_tm_fd),
      rsua_mk_in rsua_tm_es
        (mk_icomb(`measure_sets:C measure_space->(C->bool)->bool`,
                  rsua_tm_mu)))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RSUA_HAAR_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(CONJ (CONJUNCT1 th)
    (CONJ (CONJUNCT1(CONJUNCT2 th)) (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))))
      THEN
  MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
  ASM_SIMP_TAC[PROD_SIGMA_FINITE] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure] o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [haar_measure]) THEN
    MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
  ASM_SIMP_TAC[PROD_SIGMA_FINITE; MEASURE_SETS_CARRIER] THEN
  MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
  ASM_REWRITE_TAC[MEASURE_SETS_CARRIER] THEN
  FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [fundamental_domain]));;
(* ------------------------------------------------------------------------- *)
(* The maps of the unfolding along the matrices [a,b;0,1]: an injective      *)
(* enumeration ab of the pairs (a,b) with a nonzero, the measure preserving  *)
(* maps e n of the Iwasawa coordinates with inverses e' n, almost every      *)
(* point has exactly one image in the set of the points with x in the box    *)
(* and t in the fundamental domain, and e' n multiplies the Iwasawa product  *)
(* by the inverse of the matrix of ab n and keeps the norm of t. First a     *)
(* tactic: a theorem rewritten with the assumptions as a new antecedent.     *)
(* ------------------------------------------------------------------------- *)

let rsua_use_tac ths th : tactic =
  fun (asl,w) -> MP_TAC(REWRITE_RULE (ths @ map snd asl) th) (asl,w);;

let RSUA_XSIDE =
  let body =
   `?(ab:num->A#A) e e'.
       (!j. FST(ab j) IN ring_carrier (k:A ring) /\
            ~(FST(ab j) = ring_0 k) /\ SND(ab j) IN ring_carrier k) /\
       (!a b. a IN ring_carrier k /\ ~(a = ring_0 k) /\ b IN ring_carrier k
              ==> ?j. ab j = (a,b)) /\
       (!i j. ab i = ab j ==> i = j) /\
       (!n x. x IN measure_carrier mm
              ==> e n x IN measure_carrier
                    (mm:(rsua_ad#rsua_ad#rsua_ad#rsua_gl)measure_space)) /\
       (!n x. x IN measure_carrier mm ==> e' n x IN measure_carrier mm) /\
       (!n x. x IN measure_carrier mm ==> e' n (e n x) = x) /\
       (!n. pushforward_measure (e n) (measure_carrier mm) mm = mm) /\
       (esv:rsua_ad#rsua_ad#rsua_ad#rsua_gl->bool) IN measure_sets mm /\
       measure_ae mm (\x. ?!n. e n x IN esv) /\
       (!n y. y IN measure_carrier mm
              ==> idele_norm k (FST(SND(SND(e' n y)))) =
                  idele_norm k (FST(SND(SND y))) /\
                  (pif:rsua_ad#rsua_ad#rsua_ad#rsua_gl->rsua_gl) (e' n y) =
                  ring_matrix_mul (adele_ring k)
                    (group_inv (general_linear_group(adele_ring k))
                      (ring_matrix_map (adele_map k)
                        (ring_mat2 (FST(ab n)) (SND(ab n))
                                   (ring_0 k) (ring_1 k))))
                    (pif y))` in
  let cl = rand(concl(DEPTH_CONV BETA_CONV
   (vsubst [rsua_tm_mu,
            `mm:(rsua_ad#rsua_ad#rsua_ad#rsua_gl)measure_space`;
            rsua_tm_es,`esv:rsua_ad#rsua_ad#rsua_ad#rsua_gl->bool`;
            rsua_tm_pi,`pif:rsua_ad#rsua_ad#rsua_ad#rsua_gl->rsua_gl`]
           body))) in
  let etm =
   `\(n:num) (p:rsua_ad#rsua_ad#rsua_ad#rsua_gl).
        ring_add (adele_ring (k:A ring)) (adele_map k (SND((ab:num->A#A) n)))
          (ring_mul (adele_ring k) (adele_map k (FST(ab n))) (FST p)),
        FST(SND p),
        ring_mul (adele_ring k) (adele_map k (FST(ab n))) (FST(SND(SND p))),
        SND(SND(SND p))`
  and etm' =
   `\(n:num) (p:rsua_ad#rsua_ad#rsua_ad#rsua_gl).
        ring_mul (adele_ring (k:A ring))
          (ring_inv (adele_ring k) (adele_map k (FST((ab:num->A#A) n))))
          (ring_sub (adele_ring k) (FST p) (adele_map k (SND(ab n)))),
        FST(SND p),
        ring_mul (adele_ring k)
          (ring_inv (adele_ring k) (adele_map k (FST(ab n))))
          (FST(SND(SND p))),
        SND(SND(SND p))` in
  let ety = type_of etm in
  prove
   (list_mk_forall(rsua_tm_vars,mk_imp(mk_conj(rsua_tm_hyp,rsua_tm_fd),cl)),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RSUA_ES_MEASURABLE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(SPEC_ALL RSUA_UNIQUE_PAIR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "up") THEN
    ABBREV_TAC(mk_eq
     (`mm:(rsua_ad#rsua_ad#rsua_ad#rsua_gl)measure_space`,rsua_tm_mu)) THEN
    ABBREV_TAC(mk_eq
     (`esv:rsua_ad#rsua_ad#rsua_ad#rsua_gl->bool`,rsua_tm_es)) THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `COUNTABLE(ring_carrier (k:A ring))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_INJECTIVE_ENUMERATION) THEN
      DISCH_THEN(X_CHOOSE_THEN `en:num->A`
        (SUBST1_TAC o SYM o CONJUNCT1)) THEN
      SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RSUA_NUMBER_FIELD_INFINITE) THEN
    SUBGOAL_THEN
     `?ab:num->A#A.
         (!j. FST(ab j) IN ring_carrier (k:A ring) /\
              ~(FST(ab j) = ring_0 k) /\ SND(ab j) IN ring_carrier k) /\
         (!a b. a IN ring_carrier k /\ ~(a = ring_0 k) /\ b IN ring_carrier k
                ==> ?j. ab j = (a,b)) /\
         (!i j. ab i = ab j ==> i = j)`
    (X_CHOOSE_THEN `ab:num->A#A` (CONJUNCTS_THEN2 (LABEL_TAC "v1")
      (CONJUNCTS_THEN2 (LABEL_TAC "v2") (LABEL_TAC "v3")))) THENL
     [MP_TAC(ISPEC
       `(ring_carrier k DELETE ring_0 (k:A ring)) CROSS ring_carrier k`
       COUNTABLE_AS_INJECTIVE_IMAGE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC COUNTABLE_CROSS THEN ASM_SIMP_TAC[COUNTABLE_DELETE];
          REWRITE_TAC[INFINITE_CROSS_EQ] THEN DISJ2_TAC THEN CONJ_TAC THENL
           [REWRITE_TAC[SET_RULE `s DELETE (x:A) = s DIFF {x}`] THEN
            MATCH_MP_TAC INFINITE_DIFF_FINITE THEN
            ASM_REWRITE_TAC[FINITE_SING];
            ASM_SMT_TAC[INFINITE_NONEMPTY]]];
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ab:num->A#A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "im") ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN
        SUBGOAL_THEN
         `(ab:num->A#A) j IN
          (ring_carrier k DELETE ring_0 k) CROSS ring_carrier k`
        MP_TAC THENL
         [USE_THEN "im" SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
          MESON_TAC[];
          REWRITE_TAC[IN_CROSS_FST_SND; IN_DELETE] THEN SIMP_TAC[]];
        MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `(a:A,b:A) IN
          (ring_carrier k DELETE ring_0 k) CROSS ring_carrier k`
        MP_TAC THENL
         [REWRITE_TAC[IN_CROSS; IN_DELETE] THEN ASM_REWRITE_TAC[];
          USE_THEN "im" SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
          MESON_TAC[]]];
      ALL_TAC] THEN
    ABBREV_TAC(mk_eq(mk_var("e",ety),etm)) THEN
    ABBREV_TAC(mk_eq(mk_var("e'",ety),etm')) THEN
    SUBGOAL_THEN
     (mk_conj(mk_forall(`n:num`,mk_forall(`p:rsua_ad#rsua_ad#rsua_ad#rsua_gl`,
        mk_eq(list_mk_comb(mk_var("e",ety),
                [`n:num`; `p:rsua_ad#rsua_ad#rsua_ad#rsua_gl`]),
              rand(concl((RATOR_CONV BETA_CONV THENC BETA_CONV)
                (list_mk_comb(etm,
                   [`n:num`; `p:rsua_ad#rsua_ad#rsua_ad#rsua_gl`]))))))),
        mk_forall(`n:num`,mk_forall(`p:rsua_ad#rsua_ad#rsua_ad#rsua_gl`,
        mk_eq(list_mk_comb(mk_var("e'",ety),
                [`n:num`; `p:rsua_ad#rsua_ad#rsua_ad#rsua_gl`]),
              rand(concl((RATOR_CONV BETA_CONV THENC BETA_CONV)
                (list_mk_comb(etm',
                   [`n:num`; `p:rsua_ad#rsua_ad#rsua_ad#rsua_gl`])))))))))
    (CONJUNCTS_THEN2 (LABEL_TAC "ed") (LABEL_TAC "ed2")) THENL
     [MAP_EVERY EXPAND_TAC ["e"; "e'"] THEN REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC_ALL RSUA_HAAR_FACTS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN measure_carrier
               (mm:(rsua_ad#rsua_ad#rsua_ad#rsua_gl)measure_space) <=>
          FST x IN ring_carrier(adele_ring (k:A ring)) /\
          ring_unit (adele_ring k) (FST(SND x)) /\
          ring_unit (adele_ring k) (FST(SND(SND x))) /\
          SND(SND(SND x)) IN adelic_maximal_compact k`
    (LABEL_TAC "cm") THENL
     [EXPAND_TAC "mm" THEN
      REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS_FST_SND] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN (esv:rsua_ad#rsua_ad#rsua_ad#rsua_gl->bool) <=>
          FST x IN adelic_box (k:A ring) w /\
          ring_unit (adele_ring k) (FST(SND x)) /\
          FST(SND(SND x)) IN dom /\
          SND(SND(SND x)) IN adelic_maximal_compact k`
    (LABEL_TAC "esm") THENL
     [EXPAND_TAC "esv" THEN REWRITE_TAC[IN_CROSS_FST_SND] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    rsua_use_tac [FORALL_AND_THM] (GEN `n:num` (ISPECL
     [`k:A ring`; `mi:rsua_ad measure_space`; `ma:rsua_ad measure_space`;
      `mK:rsua_gl measure_space`; `FST((ab:num->A#A) n)`;
      `SND((ab:num->A#A) n)`] RSUA_ACTION)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pf") (LABEL_TAC "el")) THEN
    SUBGOAL_THEN
     `(!n x. x IN measure_carrier mm
             ==> (e:num->rsua_ad#rsua_ad#rsua_ad#rsua_gl->
                    rsua_ad#rsua_ad#rsua_ad#rsua_gl) n x IN
                 measure_carrier
                  (mm:(rsua_ad#rsua_ad#rsua_ad#rsua_gl)measure_space)) /\
      (!n x. x IN measure_carrier mm
             ==> (e':num->rsua_ad#rsua_ad#rsua_ad#rsua_gl->
                     rsua_ad#rsua_ad#rsua_ad#rsua_gl) n x IN
                 measure_carrier mm) /\
      (!n x. x IN measure_carrier mm ==> e' n (e n x) = x)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      REMOVE_THEN "el" (MP_TAC o SPECL
       [`n:num`; `FST(x:rsua_ad#rsua_ad#rsua_ad#rsua_gl)`;
        `FST(SND(x:rsua_ad#rsua_ad#rsua_ad#rsua_gl))`;
        `FST(SND(SND(x:rsua_ad#rsua_ad#rsua_ad#rsua_gl)))`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. pushforward_measure
            ((e:num->rsua_ad#rsua_ad#rsua_ad#rsua_gl->
                rsua_ad#rsua_ad#rsua_ad#rsua_gl) n)
            (measure_carrier mm)
            (mm:(rsua_ad#rsua_ad#rsua_ad#rsua_gl)measure_space) = mm`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN
       (mk_eq(mk_comb(mk_var("e",ety),`n:num`),
              rand(concl(BETA_CONV(mk_comb(etm,`n:num`))))))
      SUBST1_TAC THENL
       [EXPAND_TAC "e" THEN REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_ae (mm:(rsua_ad#rsua_ad#rsua_ad#rsua_gl)measure_space)
       (\x. ?!n. (e:num->rsua_ad#rsua_ad#rsua_ad#rsua_gl->
                    rsua_ad#rsua_ad#rsua_ad#rsua_gl) n x IN esv)`
    ASSUME_TAC THENL
     [USE_THEN "up" (MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
      X_GEN_TAC `p:rsua_ad#rsua_ad#rsua_ad#rsua_gl` THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `q:A#A` STRIP_ASSUME_TAC) (LABEL_TAC "uq")) THEN
      CONJ_TAC THENL
       [REMOVE_THEN "v2" (MP_TAC o SPECL [`FST(q:A#A)`; `SND(q:A#A)`]) THEN
        ASM_REWRITE_TAC[PAIR] THEN MATCH_MP_TAC MONO_EXISTS THEN
        GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`n1:num`; `n2:num`] THEN STRIP_TAC THEN
        USE_THEN "v3" MATCH_MP_TAC THEN USE_THEN "uq" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ab:num->A#A`; mk_var("e",ety); mk_var("e'",ety)] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `y:rsua_ad#rsua_ad#rsua_ad#rsua_gl`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `FST((ab:num->A#A) n)`; `SND((ab:num->A#A) n)`;
      `FST(y:rsua_ad#rsua_ad#rsua_ad#rsua_gl)`;
      `FST(SND(y:rsua_ad#rsua_ad#rsua_ad#rsua_gl))`;
      `FST(SND(SND(y:rsua_ad#rsua_ad#rsua_ad#rsua_gl)))`;
      `SND(SND(SND(y:rsua_ad#rsua_ad#rsua_ad#rsua_gl)))`]
     RSUA_ACTION_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]);;
(* ------------------------------------------------------------------------- *)
(* The comparison on the side of the Iwasawa coordinates: for a Borel set    *)
(* dp that contains, outside a Borel null set, exactly one translate by the  *)
(* inverse of a matrix pj j of every point of the slab and none of a point   *)
(* outside it, the integral of an invariant function hh over dp is c times   *)
(* the integral over the box, the fundamental domain and the slab in the     *)
(* Iwasawa coordinates.                                                      *)
(* ------------------------------------------------------------------------- *)

let rsua_tm_xbody =
  snd(strip_exists(rand(snd(strip_forall(concl RSUA_XSIDE)))));;

let rsua_tm_gb,rsua_tm_ga =
  let cs = conjuncts(snd(strip_exists(rand(snd(strip_forall
            (concl RSUA_GSIDE)))))) in
  let gx,imp = dest_forall(el 3 cs) in
  let ante,bd = dest_imp imp in
  let l = conjuncts bd in
  mk_forall(gx,mk_imp(ante,mk_conj(el 2 l,el 3 l))),
  mk_forall(gx,mk_imp(ante,mk_conj(el 0 l,el 1 l)));;

let rsua_tm_hh =
  `borel_measurable_map
     (general_linear_topology (adele_ring (k:A ring)) (adele_topology k),
      euclidean) (lift o (hh:rsua_gl->real)) /\
   (!gx. &0 <= hh gx) /\
   (!a b gx.
        a IN ring_carrier k /\ ~(a = ring_0 k) /\ b IN ring_carrier k /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> hh(ring_matrix_mul (adele_ring k)
                (ring_matrix_map (adele_map k)
                  (ring_mat2 a b (ring_0 k) (ring_1 k))) gx) = hh gx)`;;

let rsua_tm_pjd =
  `!j. (pj:num->rsua_gl) j =
       ring_matrix_map (adele_map (k:A ring))
         (ring_mat2 (FST((ab:num->A#A) j)) (SND(ab j))
                    (ring_0 k) (ring_1 k))`;;

let rsua_tm_tmu,rsua_tm_tp =
  let cs = conjuncts(snd(dest_imp(snd(strip_forall
             (concl RSUA_MU_TOPOLOGY))))) in
  lhand(el 0 cs),rand(el 2 cs);;

let rsua_tm_wt =
  `\p:rsua_ad#rsua_ad#rsua_ad#rsua_gl.
        inv(idele_norm (k:A ring) (FST(SND(SND p))))`;;

let rsua_tm_ph =
  `\gx:rsua_gl. if gx IN dp then (hh:rsua_gl->real) gx else &0`;;

let rsua_tm_tq =
  `\gx:rsua_gl. if gx IN det_norm_slab (k:A ring) alpha beta
                then (hh:rsua_gl->real) gx else &0`;;

let rsua_tm_qi =
  `\(n:num) (gx:rsua_gl).
        ring_matrix_mul (adele_ring (k:A ring))
          (group_inv (general_linear_group(adele_ring k))
             ((pj:num->rsua_gl) n)) gx`;;

let rsua_xcore_inst =
  let ety = type_of(fst(dest_exists(snd(dest_exists
              (rand(snd(strip_forall(concl RSUA_XSIDE)))))))) in
  BETA_RULE(ISPECL
   [rsua_tm_mu; mk_var("e",ety); mk_var("e'",ety); rsua_tm_es; rsua_tm_wt;
    rsua_tm_pi; rsua_tm_qi; rsua_tm_ph; rsua_tm_tq]
   MEASURE_REAL_INTEGRABLE_UNFOLD_WEIGHTED);;

let rsua_tm_gg = rand(el 11 (conjuncts(lhand(concl rsua_xcore_inst))));;
let RSUA_XCORE =
  let hs = conjuncts(lhand(concl rsua_xcore_inst)) in
  let xty = `:rsua_ad#rsua_ad#rsua_ad#rsua_gl` in
  let y = mk_var("y",xty) in
  let gac = `group_carrier(general_linear_group(adele_ring (k:A ring))):
             rsua_gl->bool` in
  let cl = mk_conj
   (list_mk_icomb "measure_real_integrable" [rsua_tm_mg; rsua_tm_ph],
    mk_eq(list_mk_icomb "measure_real_integral" [rsua_tm_mg; rsua_tm_ph],
          mk_binop `( * ):real->real->real` `c:real`
           (list_mk_icomb "measure_real_integral"
             [rsua_tm_mu; rsua_tm_gg]))) in
  let hy = list_mk_conj
   [rsua_tm_hyp; rsua_tm_fd; rsua_tm_iw; rsua_tm_xbody; rsua_tm_pjd;
    `borel_in (general_linear_topology (adele_ring (k:A ring))
                 (adele_topology k)) (dp:rsua_gl->bool)`;
    `borel_in (general_linear_topology (adele_ring (k:A ring))
                 (adele_topology k)) (nz:rsua_gl->bool)`;
    list_mk_icomb "measure_null" [rsua_tm_mg; `nz:rsua_gl->bool`];
    rsua_tm_gb; rsua_tm_hh; el 11 hs] in
  let stmt = mk_imp(hy,cl) in
  let labs = ["nf"; "hi"; "ha"; "hk"; "fd"; "fb"; "cpos"; "iw"; "v1"; "v2";
              "v3"; "l1"; "l2"; "l3"; "l4"; "l5"; "l6"; "l7"; "pjd"; "bdp";
              "bnz"; "nnz"; "gb"; "hb"; "hpos"; "hinv"; "gi"] in
  let bph = vsubst [rsua_tm_ph,`fv:rsua_gl->real`]
             (lhand(lhand(snd(dest_forall(rand rsua_tm_iw))))) in
  let pimt = mk_forall(y,mk_imp
   (rsua_mk_in y (mk_icomb(`measure_carrier:C measure_space->C->bool`,
                           rsua_tm_mu)),
    rsua_mk_in (rsua_pi_at y) gac)) in
  prove
   (list_mk_forall(sort Term.(<) (frees stmt),stmt),
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
      (zip labs (CONJUNCTS th))) THEN
    rsua_use_tac [] (SPEC_ALL RSUA_HAAR_FACTS) THEN STRIP_TAC THEN
    rsua_use_tac [] (SPEC_ALL RSUA_MU_TOPOLOGY) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rad")
      (CONJUNCTS_THEN2 (LABEL_TAC "pic") (LABEL_TAC "tpc"))) THEN
    SUBGOAL_THEN
     `!n. (pj:num->rsua_gl) n IN
          group_carrier(general_linear_group(adele_ring (k:A ring)))`
    (LABEL_TAC "pg") THENL
     [GEN_TAC THEN USE_THEN "pjd" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1;
                   FIELD_UNIT; NUMBER_FIELD_IMP_FIELD] THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n gx. gx IN group_carrier(general_linear_group(adele_ring (k:A ring)))
             ==> (hh:rsua_gl->real)
                   (ring_matrix_mul (adele_ring k) ((pj:num->rsua_gl) n) gx) =
                 hh gx`
    (LABEL_TAC "hinv2") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "pjd" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "hinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN pimt (LABEL_TAC "pim") THENL
     [USE_THEN "pic" (MP_TAC o MATCH_MP
        CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      USE_THEN "rad" (fun th -> REWRITE_TAC
       [SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
        GSYM(CONJUNCT1(GEN_REWRITE_RULE I [radon_measure] th))]);
      ALL_TAC] THEN
    SUBGOAL_THEN bph (LABEL_TAC "bph") THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_CASES_ZERO THEN
      ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 6 hs) (LABEL_TAC "wq") THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      REMOVE_THEN "l7" (MP_TAC o SPECL [`n:num`; y]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 7 hs) (LABEL_TAC "wpos") THENL
     [REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS_FST_SND] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 8 hs) (LABEL_TAC "ppos") THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 9 hs) (LABEL_TAC "hm") THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`k:A ring`; rsua_tm_tmu; rsua_tm_mu; rsua_tm_pi; rsua_tm_tp;
        rsua_tm_ph] RSUA_WEIGHTED_MEASURABLE)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 10 hs) (LABEL_TAC "lm") THENL
     [rsua_use_tac [] (SPEC_ALL RSUA_NULL_PULLBACK) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
      X_GEN_TAC y THEN REWRITE_TAC[] THEN DISCH_TAC THEN
      REMOVE_THEN "pim" (MP_TAC o SPEC y) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SPEC_TAC(rsua_pi_at y,`gy:rsua_gl`) THEN
      X_GEN_TAC `gy:rsua_gl` THEN DISCH_TAC THEN DISCH_TAC THEN
      REMOVE_THEN "pjd" (K ALL_TAC) THEN REWRITE_TAC[GSYM SV_GL_MUL] THEN
      SUBGOAL_THEN
       `!n. (hh:rsua_gl->real)
              (group_mul (general_linear_group(adele_ring (k:A ring)))
                (group_inv (general_linear_group(adele_ring k))
                   ((pj:num->rsua_gl) n)) gy) = hh gy`
      (fun th -> REWRITE_TAC[th]) THENL
       [X_GEN_TAC `n:num` THEN
        REMOVE_THEN "hinv2" (MP_TAC o SPECL
         [`n:num`;
          `group_mul (general_linear_group(adele_ring (k:A ring)))
             (group_inv (general_linear_group(adele_ring k))
                ((pj:num->rsua_gl) n)) gy`]) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
        REWRITE_TAC[GSYM SV_GL_MUL] THEN MATCH_MP_TAC(GROUP_RULE
         `!G (a:C) x.
            a IN group_carrier G /\ x IN group_carrier G
            ==> group_mul G a (group_mul G (group_inv G a) x) = x`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_CASES_TAC `(gy:rsua_gl) IN det_norm_slab (k:A ring) alpha beta` THEN
      ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "gb" (MP_TAC o SPEC `gy:rsua_gl`) THEN
      ASM_REWRITE_TAC[GSYM SV_GL_MUL] THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL
         [`\n:num. group_mul (general_linear_group(adele_ring (k:A ring)))
                    (group_inv (general_linear_group(adele_ring k))
                       ((pj:num->rsua_gl) n)) gy IN dp`;
          `(hh:rsua_gl->real) gy`] REALLIM_SUM_CASES_UNIQUE) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        DISCH_THEN(fun th -> REWRITE_TAC[th; SUM_0; REALLIM_CONST])];
      ALL_TAC] THEN
    MP_TAC rsua_xcore_inst THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "iw" (MP_TAC o SPEC rsua_tm_ph) THEN REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The unfolding on GL2 of the adeles along the row representatives rr n:    *)
(* the functions hh(rr n gx) are integrable on the fundamental domain s0 of  *)
(* the slab and the partial sums of their integrals increase to the          *)
(* integral of hh over dp.                                                   *)
(* ------------------------------------------------------------------------- *)

let RSUA_GCORE =
  let t1 =
   `\(n:num) (y:rsua_gl).
        if y IN s0
        then (if group_mul (general_linear_group(adele_ring (k:A ring)))
                   ((rr:num->rsua_gl) n) y IN dp
              then (hh:rsua_gl->real)
                    (group_mul (general_linear_group(adele_ring k)) (rr n) y)
              else &0)
        else &0`
  and t2 =
   `\y:rsua_gl.
        if y IN s0
        then (hh:rsua_gl->real)
              (group_mul (general_linear_group(adele_ring (k:A ring)))
                 ((rr:num->rsua_gl) n) y)
        else &0`
  and t3 =
   `\gx:rsua_gl.
        (hh:rsua_gl->real)
         (ring_matrix_mul (adele_ring (k:A ring)) ((rr:num->rsua_gl) n) gx)`
  and t3' =
   `\gx:rsua_gl.
        (hh:rsua_gl->real)
         (group_mul (general_linear_group(adele_ring (k:A ring)))
            ((rr:num->rsua_gl) n) gx)` in
  let t1n = rand(concl(BETA_CONV(mk_comb(t1,`n:num`)))) in
  let rm = list_mk_icomb "restrict_measure"
            [rsua_tm_mg; `s0:rsua_gl->bool`] in
  let ing m f = list_mk_icomb "measure_real_integrable" [m; f]
  and itg m f = list_mk_icomb "measure_real_integral" [m; f] in
  let iph = itg rsua_tm_mg rsua_tm_ph in
  let sm = mk_abs(`N:num`,
    mk_comb(mk_comb(`sum:(num->bool)->(num->real)->real`,`0..N`),
            mk_abs(`n:num`,itg rm t3))) in
  let sub tm = rand(concl(DEPTH_CONV BETA_CONV
    (vsubst [sm,`sq:num->real`; iph,`lq:real`] tm))) in
  let cl = list_mk_conj
   [mk_forall(`n:num`,ing rm t3);
    sub `!N:num. (sq:num->real) N <= lq`;
    vsubst [sm,`sq:num->real`; iph,`lq:real`]
      `((sq:num->real) ---> lq) sequentially`] in
  let hy = list_mk_conj
   [`number_field (k:A ring)`;
    `is_slab_fundamental_domain (k:A ring) alpha beta s0`;
    `!n. (rr:num->rsua_gl) n IN
         IMAGE (ring_matrix_map (adele_map (k:A ring)))
               (group_carrier(general_linear_group k))`;
    list_mk_icomb "measure_null" [rsua_tm_mg; `nz:rsua_gl->bool`];
    rsua_tm_ga;
    `!gx:rsua_gl. &0 <= hh gx`;
    ing rsua_tm_mg rsua_tm_ph] in
  let stmt = mk_imp(hy,cl) in
  let uinst = BETA_RULE(ISPECL
   [rsua_tm_mg;
    `\n:num. group_mul (general_linear_group(adele_ring (k:A ring)))
              (group_inv (general_linear_group(adele_ring k))
                 ((rr:num->rsua_gl) n))`;
    `\n:num. group_mul (general_linear_group(adele_ring (k:A ring)))
              ((rr:num->rsua_gl) n)`;
    `s0:rsua_gl->bool`; rsua_tm_ph] MEASURE_REAL_INTEGRAL_UNFOLD_SEQUENCE) in
  let us = conjuncts(lhand(concl uinst)) in
  let gac = `group_carrier(general_linear_group(adele_ring (k:A ring))):
             rsua_gl->bool` in
  let cct = mk_forall(`n:num`,mk_conj(ing rm t3',
              mk_eq(itg rm t3',itg rsua_tm_mg t1n))) in
  let ae_tac =
    USE_THEN "nnz" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO) o MATCH_MP MEASURE_AE_NULL) THEN
    X_GEN_TAC `x:rsua_gl` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_TAC THEN REMOVE_THEN "ga" (MP_TAC o SPEC `x:rsua_gl`) THEN
    ASM_REWRITE_TAC[] in
  prove
   (list_mk_forall(sort Term.(<) (frees stmt),stmt),
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
      (zip ["nf"; "slab"; "rrg"; "nnz"; "ga"; "hpos"; "phi"]
           (CONJUNCTS th))) THEN
    rsua_use_tac []
     (ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsua_gl->bool`]
        GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN
      LABEL_TAC "linv" (el 2 (CONJUNCTS th)) THEN
      ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
      LABEL_TAC "fund" (el 4 (CONJUNCTS th))) THEN
    SUBGOAL_THEN
     (rsua_mk_in `s0:rsua_gl->bool`
       (mk_icomb(`measure_sets:C measure_space->(C->bool)->bool`,
                 rsua_tm_mg)))
    ASSUME_TAC THENL
     [USE_THEN "fund" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [fundamental_domain]) THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_eq(mk_icomb(`measure_carrier:C measure_space->C->bool`,rsua_tm_mg),
            gac))
    ASSUME_TAC THENL
     [USE_THEN "linv" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [left_invariant_measure]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (rr:num->rsua_gl) n IN
          group_carrier(general_linear_group(adele_ring (k:A ring)))`
    (LABEL_TAC "rrc") THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[GSYM SV_GL_MUL] THEN
    REMOVE_THEN "ga" (LABEL_TAC "ga" o REWRITE_RULE[GSYM SV_GL_MUL]) THEN
    SUBGOAL_THEN (el 0 us) ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 1 us) ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 2 us) ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC(GROUP_RULE
       `!G (a:C) x.
          a IN group_carrier G /\ x IN group_carrier G
          ==> group_mul G a (group_mul G (group_inv G a) x) = x`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 3 us) ASSUME_TAC THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "linv" (MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [left_invariant_measure]) THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 5 us) ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 6 us) ASSUME_TAC THENL
     [ae_tac THEN ASM_CASES_TAC `(x:rsua_gl) IN dp` THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC uinst THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1")
      (CONJUNCTS_THEN2 (LABEL_TAC "u2") (LABEL_TAC "u3" o CONJUNCT1))) THEN
    SUBGOAL_THEN cct (LABEL_TAC "cc") THENL
     [X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [rsua_tm_mg; `s0:rsua_gl->bool`; t3']
        MEASURE_REAL_INTEGRAL_RESTRICT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [rsua_tm_mg; t2; t1n]
        MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ae_tac THEN ASM_CASES_TAC `(x:rsua_gl) IN s0` THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(GEN `N:num` (BETA_RULE(ISPECL [rsua_tm_mg; t1; `0..N`]
      MEASURE_REAL_INTEGRAL_SUM))) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; FORALL_AND_THM] THEN
    DISCH_THEN(LABEL_TAC "ds" o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "ds" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The two unfoldings together, for an invariant function hh: the functions  *)
(* hh(rr n gx) are integrable on the fundamental domain s0 of the slab and   *)
(* the partial sums of their integrals increase to c times the integral of   *)
(* hh over the box, the fundamental domain of the ideles and the slab in     *)
(* the Iwasawa coordinates.                                                  *)
(* ------------------------------------------------------------------------- *)

let rsua_tm_rrp =
  let rb = conjuncts(snd(strip_exists(rand(snd(strip_forall
            (concl RSUA_ROW_REPRESENTATIVES)))))) in
  list_mk_conj
   [`!n. (rr:num->rsua_gl) n IN
         IMAGE (ring_matrix_map (adele_map (k:A ring)))
               (group_carrier(general_linear_group k))`;
    el 3 rb; el 4 rb];;

let RSUA_CORE_FIXED =
  let gimp = snd(strip_forall(concl RSUA_GCORE)) in
  let iph = list_mk_icomb "measure_real_integral" [rsua_tm_mg; rsua_tm_ph] in
  let cig = mk_binop `( * ):real->real->real` `c:real`
             (list_mk_icomb "measure_real_integral"
               [rsua_tm_mu; rsua_tm_gg]) in
  let cl = subst [cig,iph] (rand gimp) in
  let hy = list_mk_conj
   [rsua_tm_hyp; rsua_tm_fd;
    `is_slab_fundamental_domain (k:A ring) alpha beta s0`;
    rsua_tm_iw; rsua_tm_rrp; rsua_tm_hh;
    list_mk_icomb "measure_real_integrable" [rsua_tm_mu; rsua_tm_gg]] in
  let stmt = mk_imp(hy,cl) in
  let labs = ["nf"; "hi"; "ha"; "hk"; "fd"; "fb"; "slab"; "cpos"; "iw";
              "rrg"; "dec"; "uniq"; "hb"; "hpos"; "hinv"; "gi"] in
  let ety = type_of(fst(dest_exists(snd(dest_exists
              (rand(snd(strip_forall(concl RSUA_XSIDE)))))))) in
  let derive i j th =
    let gx,_ = dest_forall(concl th) in
    let th1 = SPEC gx th in
    let ante = lhand(concl th1) in
    let cs = CONJUNCTS(UNDISCH th1) in
    GEN gx (DISCH ante (CONJ (el i cs) (el j cs))) in
  prove
   (list_mk_forall(sort Term.(<) (frees stmt),stmt),
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
      (zip labs (CONJUNCTS th))) THEN
    rsua_use_tac [] (SPEC_ALL RSUA_XSIDE) THEN
    DISCH_THEN(X_CHOOSE_THEN `ab:num->A#A`
     (X_CHOOSE_THEN (mk_var("e",ety))
       (X_CHOOSE_THEN (mk_var("e'",ety))
         (fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
           (zip ["v1"; "v2"; "v3"; "l1"; "l2"; "l3"; "l4"; "l5"; "l6"; "l7"]
                (CONJUNCTS th)))))) THEN
    ABBREV_TAC
     `pj:num->rsua_gl =
      \j. ring_matrix_map (adele_map (k:A ring))
            (ring_mat2 (FST((ab:num->A#A) j)) (SND(ab j))
                       (ring_0 k) (ring_1 k))` THEN
    SUBGOAL_THEN rsua_tm_pjd (LABEL_TAC "pjd") THENL
     [EXPAND_TAC "pj" THEN REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsua_gl->bool`;
      `rr:num->rsua_gl`; `pj:num->rsua_gl`] RSUA_GSIDE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN USE_THEN "pjd" (fun th -> REWRITE_TAC[th]) THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN
        ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1;
                     FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
        X_GEN_TAC `gm:rsua_gl` THEN DISCH_TAC THEN
        USE_THEN "dec" (MP_TAC o SPEC `gm:rsua_gl`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `a:A`
          (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
        USE_THEN "v2" (MP_TAC o SPECL [`a:A`; `b:A`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
        MAP_EVERY EXISTS_TAC [`j:num`; `n:num`] THEN
        USE_THEN "pjd" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
        REPEAT GEN_TAC THEN USE_THEN "pjd" (fun th -> REWRITE_TAC[th]) THEN
        DISCH_TAC THEN
        USE_THEN "uniq" (MP_TAC o SPECL
         [`n:num`; `n':num`; `FST((ab:num->A#A) j)`; `SND((ab:num->A#A) j)`;
          `FST((ab:num->A#A) j')`; `SND((ab:num->A#A) j')`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "v3" MATCH_MP_TAC THEN ONCE_REWRITE_TAC[GSYM PAIR] THEN
        ASM_REWRITE_TAC[PAIR_EQ]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `dp:rsua_gl->bool`
     (X_CHOOSE_THEN `nz:rsua_gl->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
            LABEL_TAC "gb" (derive 2 3 th) THEN
            LABEL_TAC "ga" (derive 0 1 th))))))) THEN
    rsua_use_tac [] (SPEC_ALL RSUA_XCORE) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x1") (LABEL_TAC "x2")) THEN
    rsua_use_tac [] (SPEC_ALL RSUA_GCORE) THEN
    DISCH_THEN ACCEPT_TAC);;
(* ------------------------------------------------------------------------- *)
(* More general lemmas: Borel sets and Borel maps are measurable for a       *)
(* measure whose carrier is the topspace and whose measurable sets           *)
(* contain the open sets; slices of Borel maps; such measures on second      *)
(* countable spaces are closed under products and restrictions.              *)
(* ------------------------------------------------------------------------- *)

let BOREL_IN_IMP_MEASURE_SETS = prove
 (`!(top:A topology) (m:A measure_space).
        measure_carrier m = topspace top /\
        (!u. open_in top u ==> u IN measure_sets m)
        ==> !s. borel_in top s ==> s IN measure_sets m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC borel_in_INDUCT THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[MEASURE_SETS_COMPL];
    X_GEN_TAC `u:(A->bool)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_SETS_UNIONS THEN ASM_REWRITE_TAC[SUBSET]]);;

let MEASURE_MEASURABLE_BOREL_MAP = prove
 (`!(top:A topology) (m:A measure_space) (f:A->real^N).
        measure_carrier m = topspace top /\
        (!u. open_in top u ==> u IN measure_sets m) /\
        borel_measurable_map (top,euclidean) f
        ==> measure_measurable m f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN; measure_measurable;
              GSYM OPEN_IN] THEN
  STRIP_TAC THEN X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`]
    BOREL_IN_IMP_MEASURE_SETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let BOREL_MEASURABLE_MAP_SLICE_SND = prove
 (`!(top1:A topology) (tq2:B topology) (top:C topology) (f:A#B->C) x.
        borel_measurable_map (prod_topology top1 tq2,top) f /\
        x IN topspace top1
        ==> borel_measurable_map (tq2,top) (\y. f(x,y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y:B. (f:A#B->C)(x,y)) = f o (\y. (x,y))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
  EXISTS_TAC `prod_topology (top1:A topology) (tq2:B topology)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                  CONTINUOUS_MAP_CONST]);;

let PROD_MEASURE_OPEN_IN_MEASURE_SETS = prove
 (`!(top1:A topology) (tq2:B topology) (m1:A measure_space)
    (m2:B measure_space).
        second_countable top1 /\ second_countable tq2 /\
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_carrier m1 = topspace top1 /\
        measure_carrier m2 = topspace tq2 /\
        (!u. open_in top1 u ==> u IN measure_sets m1) /\
        (!v. open_in tq2 v ==> v IN measure_sets m2)
        ==> second_countable (prod_topology top1 tq2) /\
            sigma_finite_measure (prod_measure m1 m2) /\
            measure_carrier (prod_measure m1 m2) =
            topspace (prod_topology top1 tq2) /\
            (!u. open_in (prod_topology top1 tq2) u
                 ==> u IN measure_sets (prod_measure m1 m2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_PROD_TOPOLOGY; PROD_SIGMA_FINITE;
               PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
  MAP_EVERY EXISTS_TAC [`top1:A topology`; `tq2:B topology`] THEN
  ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]);;

let RESTRICT_MEASURE_OPEN_IN_MEASURE_SETS = prove
 (`!(top:A topology) (m:A measure_space) s.
        second_countable top /\ sigma_finite_measure m /\
        measure_carrier m = topspace top /\
        (!u. open_in top u ==> u IN measure_sets m) /\
        s IN measure_sets m
        ==> second_countable (subtopology top s) /\
            sigma_finite_measure (restrict_measure m s) /\
            measure_carrier (restrict_measure m s) =
            topspace (subtopology top s) /\
            (!u. open_in (subtopology top s) u
                 ==> u IN measure_sets (restrict_measure m s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; SIGMA_FINITE_MEASURE_RESTRICT]
    THEN
  MATCH_MP_TAC RESTRICT_MEASURE_SUBTOPOLOGY_OPEN_SETS THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER]);;
(* ------------------------------------------------------------------------- *)
(* The function h gx = ft gx * qr(lower row of gx) of the unfolding is a     *)
(* nonnegative Borel function, invariant under the matrices [a,b;0,1].       *)
(* ------------------------------------------------------------------------- *)

let rsua_tm_fq =
  `borel_measurable_map
     (general_linear_topology (adele_ring (k:A ring)) (adele_topology k),
      euclidean) (lift o (ft:rsua_gl->real)) /\
   borel_measurable_map
     (prod_topology (adele_topology k) (adele_topology k),euclidean)
     (lift o (qr:rsua_ad#rsua_ad->real)) /\
   (!gx. &0 <= ft gx) /\ (!p. &0 <= qr p) /\
   (!(q:A^2^2) gx.
        q IN group_carrier(general_linear_group k) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> ft(ring_matrix_mul (adele_ring k)
                (ring_matrix_map (adele_map k) q) gx) = ft gx)`;;

let rsua_tm_h =
  `\gx:rsua_gl.
        (ft:rsua_gl->real) gx * (qr:rsua_ad#rsua_ad->real) (gx$2$1,gx$2$2)`;;

let rsua_beta tm = rand(concl(DEPTH_CONV BETA_CONV tm));;

let RSUA_H_FACTS = prove
 (list_mk_forall([`k:A ring`; `ft:rsua_gl->real`; `qr:rsua_ad#rsua_ad->real`],
    mk_imp(mk_conj(`number_field (k:A ring)`,rsua_tm_fq),
           rsua_beta(vsubst [rsua_tm_h,`hh:rsua_gl->real`] rsua_tm_hh))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BOREL_MEASURABLE_MAP_LIFT_O_MUL THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN
     `lift o (\gx:rsua_gl. (qr:rsua_ad#rsua_ad->real) (gx$2$1,gx$2$2)) =
      (lift o qr) o (\gx. (gx$2$1,gx$2$2))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (adele_topology (k:A ring)) (adele_topology k)`
      THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN
    MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
                   `2`; `1`]
      (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
    MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
                   `2`; `2`]
      (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2; ARITH] THEN
    SIMP_TAC[];
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism (k,adele_ring k) (adele_map (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k)
        (ring_matrix_map (adele_map (k:A ring))
          (ring_mat2 a b (ring_0 k) (ring_1 k)):rsua_gl) /\
      ring_matrix (adele_ring k) (gx:rsua_gl)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `k:A ring` THEN
        ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1];
        UNDISCH_TAC
         `(gx:rsua_gl) IN
          group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
        SIMP_TAC[IN_GENERAL_LINEAR_GROUP]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_LOWER_ROW_2] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [RING_MATRIX_IN_CARRIER_2]) THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH;
             RING_MAT2_COMPONENT] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC
     [MATCH_MP RING_HOMOMORPHISM_0 th; MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_ADD_LZERO] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1;
                 FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]]);;
(* ------------------------------------------------------------------------- *)
(* The lower row of a scalar multiple; translation by a scalar matrix        *)
(* keeps the properties of an invariant function; and the value of h at      *)
(* z(t) rm gx for a global matrix rm.                                        *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MUL_MAT2_SCALAR_LOWER_ROW = prove
 (`!(r:A ring) t (m:A^2^2).
        t IN ring_carrier r /\ ring_matrix r m
        ==> (ring_matrix_mul r (ring_mat2 t (ring_0 r) (ring_0 r) t) m)$2$1 =
            ring_mul r t (m$2$1) /\
            (ring_matrix_mul r (ring_mat2 t (ring_0 r) (ring_0 r) t) m)$2$2 =
            ring_mul r t (m$2$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix r (ring_mat2 t (ring_0 r) (ring_0 r) (t:A))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_LOWER_ROW_2; RING_MAT2_COMPONENT] THEN
  UNDISCH_TAC `ring_matrix r (m:A^2^2)` THEN
  REWRITE_TAC[RING_MATRIX_IN_CARRIER_2] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL]);;

let rsua_tm_hhs =
  `\gx:rsua_gl.
        (hh:rsua_gl->real)
         (ring_matrix_mul (adele_ring (k:A ring))
           (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k)) t)
           gx)`;;

let RSUA_HH_SCALE = prove
 (list_mk_forall([`k:A ring`; `t:rsua_ad`; `hh:rsua_gl->real`],
    mk_imp(mk_conj(`number_field (k:A ring) /\
                    ring_unit (adele_ring k) (t:rsua_ad)`,rsua_tm_hh),
           rsua_beta(vsubst [rsua_tm_hhs,`hh:rsua_gl->real`] rsua_tm_hh))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:rsua_ad) IN ring_carrier(adele_ring (k:A ring)) /\
    (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k)) t:rsua_gl) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_IN_CARRIER;
                 RING_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `lift o (\gx:rsua_gl. (hh:rsua_gl->real)
               (ring_matrix_mul (adele_ring (k:A ring))
                 (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k)) t)
                 gx)) =
      (lift o hh) o
      (\gx. ring_matrix_mul (adele_ring k)
              (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k)) t)
              gx)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
      rsua_gl topology` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    SUBGOAL_THEN
     `continuous_map
       (general_linear_topology (adele_ring (k:A ring)) (adele_topology k),
        general_linear_topology (adele_ring k) (adele_topology k))
       (\gx:rsua_gl.
          group_mul (general_linear_group(adele_ring k))
            ((\gx. ring_mat2 t (ring_0(adele_ring k))
                     (ring_0(adele_ring k)) t) gx)
            ((\gx. gx) gx))`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_ID;
                   CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      REWRITE_TAC[SV_GL_MUL]];
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `t:rsua_ad`;
      `ring_matrix_map (adele_map (k:A ring))
         (ring_mat2 a b (ring_0 k) (ring_1 k)):rsua_gl`; `gx:rsua_gl`]
     RING_MATRIX_MUL_MAT2_SCALAR_ASSOC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `k:A ring` THEN
        ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
        ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
        UNDISCH_TAC
         `(gx:rsua_gl) IN
          group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
        SIMP_TAC[IN_GENERAL_LINEAR_GROUP]];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM SV_GL_MUL] THEN
    ASM_SIMP_TAC[GROUP_MUL]]);;
(* ------------------------------------------------------------------------- *)
(* The value of h at z(t) rm gx for a global matrix rm: the factor ft does   *)
(* not see rm, and the lower row is t times the lower row of rm gx.          *)
(* ------------------------------------------------------------------------- *)

let RSUA_ROW_TERM =
  let zt = `ring_mat2 t (ring_0(adele_ring (k:A ring)))
              (ring_0(adele_ring k)) (t:rsua_ad):rsua_gl` in
  let mm a b = list_mk_icomb "ring_matrix_mul"
                [`adele_ring (k:A ring)`; a; b] in
  let lhs = rsua_beta(mk_comb(rsua_tm_h,
              mm zt (mm `rm:rsua_gl` `gx:rsua_gl`))) in
  let rhs = mk_binop `( * ):real->real->real`
   (mk_comb(`ft:rsua_gl->real`,mm zt `gx:rsua_gl`))
   `(qr:rsua_ad#rsua_ad->real)
     (ring_mul (adele_ring (k:A ring)) t
        (ring_add (adele_ring k)
           (ring_mul (adele_ring k) ((rm:rsua_gl)$2$1) ((gx:rsua_gl)$1$1))
           (ring_mul (adele_ring k) (rm$2$2) (gx$2$1))),
      ring_mul (adele_ring k) t
        (ring_add (adele_ring k)
           (ring_mul (adele_ring k) (rm$2$1) (gx$1$2))
           (ring_mul (adele_ring k) (rm$2$2) (gx$2$2))))` in
  let hy = list_mk_conj
   [`number_field (k:A ring)`; el 4 (conjuncts rsua_tm_fq);
    `(rm:rsua_gl) IN IMAGE (ring_matrix_map (adele_map (k:A ring)))
                          (group_carrier(general_linear_group k))`;
    `(gx:rsua_gl) IN
     group_carrier(general_linear_group(adele_ring (k:A ring)))`;
    `ring_unit (adele_ring (k:A ring)) (t:rsua_ad)`] in
  let stmt = mk_imp(hy,mk_eq(lhs,rhs)) in
  prove
   (list_mk_forall(sort Term.(<) (frees stmt),stmt),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:A^2^2`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) o
      GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2):rsua_gl IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(t:rsua_ad) IN ring_carrier(adele_ring (k:A ring)) /\
      (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k)) t:rsua_gl)
      IN group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_IN_CARRIER;
                   RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (adele_ring k)
        (ring_matrix_map (adele_map (k:A ring)) (q:A^2^2):rsua_gl) /\
      ring_matrix (adele_ring k) (gx:rsua_gl) /\
      ring_matrix (adele_ring k)
        (ring_matrix_mul (adele_ring k)
          (ring_matrix_map (adele_map k) q) gx:rsua_gl) /\
      ring_matrix_mul (adele_ring k)
        (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k)) t) gx IN
      group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SV_GL_MUL] THEN
      MP_TAC(ISPEC `adele_ring (k:A ring)`
       (INST_TYPE [`:2`,`:N`] IN_GENERAL_LINEAR_GROUP)) THEN
      DISCH_THEN(fun th -> ASM_SMT_TAC[th; GROUP_MUL]);
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_SCALAR_LOWER_ROW] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_LOWER_ROW_2] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_SCALAR_ASSOC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Almost everywhere on a restricted measure, and the topological facts on   *)
(* the three Haar measures of the Iwasawa coordinates.                       *)
(* ------------------------------------------------------------------------- *)

let MEASURE_AE_RESTRICT_IMP = prove
 (`!(m:A measure_space) s P.
        s IN measure_sets m /\ measure_ae (restrict_measure m s) P
        ==> measure_ae m (\x. x IN s ==> P x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:A->bool` THEN
  ASM_SIMP_TAC[MEASURE_NULL_RESTRICT; RESTRICT_MEASURE] THEN MESON_TAC[]);;

let rsua_tm_kt =
  `subtopology
     (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
     (adelic_maximal_compact k):rsua_gl topology`;;

let RSUA_FACTOR_FACTS = prove
 (list_mk_forall
   ([`k:A ring`; `mi:rsua_ad measure_space`; `ma:rsua_ad measure_space`;
     `mK:rsua_gl measure_space`],
    mk_imp(rsua_tm_hyp,
     vsubst [rsua_tm_kt,`kt:rsua_gl topology`]
      `second_countable (adele_topology (k:A ring)) /\
       measure_carrier (ma:rsua_ad measure_space) =
       topspace (adele_topology k) /\
       (!u. open_in (adele_topology k) u ==> u IN measure_sets ma) /\
       second_countable (idele_topology k) /\
       measure_carrier (mi:rsua_ad measure_space) =
       topspace (idele_topology k) /\
       (!u. open_in (idele_topology k) u ==> u IN measure_sets mi) /\
       second_countable (kt:rsua_gl topology) /\
       measure_carrier (mK:rsua_gl measure_space) = topspace kt /\
       (!u. open_in kt u ==> u IN measure_sets mK) /\
       sigma_finite_measure mi /\ sigma_finite_measure ma /\
       sigma_finite_measure mK`)),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RSUA_HAAR_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC
   [CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th);
    CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY;
               SECOND_COUNTABLE_ADELE_TOPOLOGY; SECOND_COUNTABLE_SUBTOPOLOGY;
               SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [radon_measure] o el 3 o CONJUNCTS o
    GEN_REWRITE_RULE I [haar_measure])) THEN
  ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]);;
(* ------------------------------------------------------------------------- *)
(* Transfer of integrability from the product with the Haar measure of the   *)
(* ideles restricted to dom to the product with the full measure (innermost  *)
(* level: the coordinates t and v).                                          *)
(* ------------------------------------------------------------------------- *)

let RSUA_TRANSFER_T =
  let f' =
   `\z:rsua_ad#rsua_gl.
        if z IN dom CROSS measure_carrier (mK:rsua_gl measure_space)
        then (g3:rsua_ad#rsua_gl->real) z else &0` in
  let inst = BETA_RULE(ISPECL
   [`restrict_measure (mi:rsua_ad measure_space) dom`;
    `mi:rsua_ad measure_space`; `mK:rsua_gl measure_space`;
    `mK:rsua_gl measure_space`; `dom:rsua_ad->bool`; `&1`;
    `g3:rsua_ad#rsua_gl->real`; f'] PROD_FUBINI_TONELLI_TRANSFER) in
  let hs = conjuncts(lhand(concl inst)) in
  let t2 = mk_icomb(mk_icomb(`prod_topology:C topology->D topology->
                               (C#D)topology`,
                             `idele_topology (k:A ring)`),rsua_tm_kt) in
  let hy = list_mk_conj
   [rsua_tm_hyp; `(dom:rsua_ad->bool) IN measure_sets mi`;
    list_mk_icomb "borel_measurable_map"
     [mk_pair(t2,`euclidean:(real^1)topology`);
      `lift o (g3:rsua_ad#rsua_gl->real)`];
    `!z:rsua_ad#rsua_gl. &0 <= g3 z`; el 4 hs] in
  let stmt = mk_imp(hy,rand(concl(REWRITE_CONV[REAL_MUL_LID] (rand(concl
               inst))))) in
  prove
   (list_mk_forall(sort Term.(<) (frees stmt),stmt),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RSUA_FACTOR_FACTS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN (el 2 hs) ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MEASURE_AE_RESTRICT_IMP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 3 hs) ASSUME_TAC THENL
     [GEN_TAC THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT; REAL_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 6 hs) ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN CONJ_TAC THENL
       [MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
        ASM_REWRITE_TAC[MEASURE_SETS_CARRIER];
        MATCH_MP_TAC MEASURE_MEASURABLE_BOREL_MAP THEN EXISTS_TAC t2 THEN
        MP_TAC(ISPECL
         [`idele_topology (k:A ring)`; rsua_tm_kt;
          `mi:rsua_ad measure_space`; `mK:rsua_gl measure_space`]
         PROD_MEASURE_OPEN_IN_MEASURE_SETS) THEN
        ASM_REWRITE_TAC[ETA_AX] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 7 hs) ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 8 hs) ASSUME_TAC THENL
     [SIMP_TAC[IN_CROSS]; ALL_TAC] THEN
    SUBGOAL_THEN (el 9 hs) ASSUME_TAC THENL
     [X_GEN_TAC `x:rsua_ad` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`mK:rsua_gl measure_space`;
        `\y:rsua_gl. if (x,y) IN
                        dom CROSS measure_carrier (mK:rsua_gl measure_space)
                     then (g3:rsua_ad#rsua_gl->real) (x,y) else &0`;
        `\y:rsua_gl. (g3:rsua_ad#rsua_gl->real) (x,y)`]
       MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[IN_CROSS];
        DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])];
      ALL_TAC] THEN
    MP_TAC inst THEN ASM_REWRITE_TAC[REAL_MUL_LID]);;
(* ------------------------------------------------------------------------- *)
(* The same transfer one level up (the coordinates u, t and v).              *)
(* ------------------------------------------------------------------------- *)

let RSUA_TRANSFER_U =
  let f' =
   `\y:rsua_ad#rsua_ad#rsua_gl.
        if y IN measure_carrier (mi:rsua_ad measure_space) CROSS
                (dom CROSS measure_carrier (mK:rsua_gl measure_space))
        then (g2:rsua_ad#rsua_ad#rsua_gl->real) y else &0` in
  let inst = BETA_RULE(ISPECL
   [`mi:rsua_ad measure_space`; `mi:rsua_ad measure_space`;
    `prod_measure (restrict_measure (mi:rsua_ad measure_space) dom)
                  (mK:rsua_gl measure_space)`;
    `prod_measure (mi:rsua_ad measure_space) (mK:rsua_gl measure_space)`;
    `measure_carrier (mi:rsua_ad measure_space)`; `&1`;
    `g2:rsua_ad#rsua_ad#rsua_gl->real`; f']
   PROD_FUBINI_TONELLI_TRANSFER) in
  let hs = conjuncts(lhand(concl inst)) in
  let pt a b = mk_icomb(mk_icomb(`prod_topology:C topology->D topology->
                                   (C#D)topology`,a),b) in
  let t2 = pt `idele_topology (k:A ring)` rsua_tm_kt in
  let t3 = pt `idele_topology (k:A ring)` t2 in
  let hy = list_mk_conj
   [rsua_tm_hyp; `(dom:rsua_ad->bool) IN measure_sets mi`;
    list_mk_icomb "borel_measurable_map"
     [mk_pair(t3,`euclidean:(real^1)topology`);
      `lift o (g2:rsua_ad#rsua_ad#rsua_gl->real)`];
    `!z:rsua_ad#rsua_ad#rsua_gl. &0 <= g2 z`; el 4 hs] in
  let stmt = mk_imp(hy,rand(concl(REWRITE_CONV[REAL_MUL_LID] (rand(concl
               inst))))) in
  let slt = list_mk_icomb "borel_measurable_map"
     [mk_pair(t2,`euclidean:(real^1)topology`);
      `lift o (\y:rsua_ad#rsua_gl.
                 (g2:rsua_ad#rsua_ad#rsua_gl->real) (x,y))`] in
  prove
   (list_mk_forall(sort Term.(<) (frees stmt),stmt),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    rsua_use_tac [] (SPEC_ALL RSUA_HAAR_FACTS) THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC(CONJ (CONJUNCT1 th)
      (CONJ (CONJUNCT1(CONJUNCT2 th))
            (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))))) THEN
    SUBGOAL_THEN
     `measure_carrier (mi:rsua_ad measure_space) CROSS
      (dom CROSS measure_carrier (mK:rsua_gl measure_space)) IN
      measure_sets (prod_measure mi (prod_measure mi mK))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
      ASM_SIMP_TAC[PROD_SIGMA_FINITE; MEASURE_SETS_CARRIER] THEN
      MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
      ASM_REWRITE_TAC[MEASURE_SETS_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 1 hs) ASSUME_TAC THENL
     [ASM_SIMP_TAC[PROD_SIGMA_FINITE]; ALL_TAC] THEN
    rsua_use_tac [] (SPEC_ALL RSUA_FACTOR_FACTS) THEN STRIP_TAC THEN
    rsua_use_tac []
     (ISPECL [`idele_topology (k:A ring)`; rsua_tm_kt;
              `mi:rsua_ad measure_space`; `mK:rsua_gl measure_space`]
        PROD_MEASURE_OPEN_IN_MEASURE_SETS) THEN
    STRIP_TAC THEN
    rsua_use_tac []
     (ISPECL [`idele_topology (k:A ring)`; t2; `mi:rsua_ad measure_space`;
              `prod_measure (mi:rsua_ad measure_space)
                            (mK:rsua_gl measure_space)`]
        PROD_MEASURE_OPEN_IN_MEASURE_SETS) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN (el 2 hs) ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_THEN(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 3 hs) ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`mi:rsua_ad measure_space`;
        `\x:rsua_ad. if x IN measure_carrier (mi:rsua_ad measure_space)
                     then (fu:rsua_ad->real) x else &0`;
        `fu:rsua_ad->real`] MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [SIMP_TAC[];
        DISCH_THEN(fun th -> REWRITE_TAC[th; REAL_MUL_LID]) THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 6 hs) ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC MEASURE_MEASURABLE_BOREL_MAP THEN EXISTS_TAC t3 THEN
        ASM_REWRITE_TAC[ETA_AX]];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 7 hs) ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 8 hs) ASSUME_TAC THENL
     [SIMP_TAC[IN_CROSS]; ALL_TAC] THEN
    SUBGOAL_THEN (el 9 hs) ASSUME_TAC THENL
     [X_GEN_TAC `x:rsua_ad` THEN STRIP_TAC THEN
      SUBGOAL_THEN slt ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`idele_topology (k:A ring)`; t2; `euclidean:(real^1)topology`;
          `lift o (g2:rsua_ad#rsua_ad#rsua_gl->real)`; `x:rsua_ad`]
         BOREL_MEASURABLE_MAP_SLICE_SND) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; o_THM];
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(INST
       [`\y:rsua_ad#rsua_gl. (g2:rsua_ad#rsua_ad#rsua_gl->real) (x,y)`,
        `g3:rsua_ad#rsua_gl->real`] (SPEC_ALL RSUA_TRANSFER_T))) THEN
      ASM_REWRITE_TAC[IN_CROSS];
      ALL_TAC] THEN
    MP_TAC inst THEN ASM_REWRITE_TAC[REAL_MUL_LID]);;
(* ------------------------------------------------------------------------- *)
(* The outer level (the coordinate x): a nonnegative Borel function that is  *)
(* integrable for the normalized measure on the box, the Haar measure of     *)
(* the ideles, its restriction to dom and the measure of the maximal         *)
(* compact subgroup is integrable over the set Es for the Haar measures,     *)
(* and the integral is multiplied by the measure of the box.                 *)
(* ------------------------------------------------------------------------- *)

let RSUA_TRANSFER_X =
  let xty = `:rsua_ad#rsua_ad#rsua_ad#rsua_gl` in
  let p = mk_var("p",xty) and fz = mk_var("fz",mk_fun_ty xty `:real`) in
  let f' = mk_abs(p,mk_cond(rsua_mk_in p rsua_tm_es,mk_comb(fz,p),`&0`)) in
  let inst = BETA_RULE(ISPECL
   [`measure_scale
       (inv(measure_value (ma:rsua_ad measure_space)
                          (adelic_box (k:A ring) w)))
       (restrict_measure ma (adelic_box k w))`;
    `ma:rsua_ad measure_space`;
    `prod_measure (mi:rsua_ad measure_space)
       (prod_measure (restrict_measure mi dom) (mK:rsua_gl measure_space))`;
    `prod_measure (mi:rsua_ad measure_space)
       (prod_measure mi (mK:rsua_gl measure_space))`;
    `adelic_box (k:A ring) w`;
    `measure_value (ma:rsua_ad measure_space) (adelic_box (k:A ring) w)`;
    fz; f'] PROD_FUBINI_TONELLI_TRANSFER) in
  let hs = conjuncts(lhand(concl inst)) in
  let pt a b = mk_icomb(mk_icomb(`prod_topology:C topology->D topology->
                                   (C#D)topology`,a),b) in
  let t3 = pt `idele_topology (k:A ring)`
              (pt `idele_topology (k:A ring)` rsua_tm_kt) in
  let lfz = mk_icomb(mk_icomb(`(o):(D->E)->(C->D)->C->E`,
                              `lift:real->real^1`),fz) in
  let hy = list_mk_conj
   [rsua_tm_hyp; rsua_tm_fd;
    list_mk_icomb "borel_measurable_map"
     [mk_pair(rsua_tm_tmu,`euclidean:(real^1)topology`); lfz];
    mk_forall(p,mk_binop `(<=):real->real->bool` `&0` (mk_comb(fz,p)));
    el 4 hs] in
  let stmt = mk_imp(hy,rand(concl inst)) in
  let y3 = mk_var("y",`:rsua_ad#rsua_ad#rsua_gl`) in
  let slf = mk_abs(y3,mk_comb(fz,mk_pair(`x:rsua_ad`,y3))) in
  let slt = list_mk_icomb "borel_measurable_map"
     [mk_pair(t3,`euclidean:(real^1)topology`);
      mk_icomb(mk_icomb(`(o):(D->E)->(C->D)->C->E`,`lift:real->real^1`),
               slf)] in
  prove
   (list_mk_forall(sort Term.(<) (frees stmt),stmt),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    rsua_use_tac [] (SPEC_ALL RSUA_ES_MEASURABLE) THEN DISCH_TAC THEN
    rsua_use_tac [] (SPEC_ALL RSUA_MU_TOPOLOGY) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    rsua_use_tac []
     (ISPECL [`k:A ring`; `w:num->A`; `ma:rsua_ad measure_space`]
        ADELIC_BOX_HAAR_MEASURE_POS) THEN
    DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP REAL_LT_IMP_NZ) THEN
    rsua_use_tac [] (SPEC_ALL RSUA_FACTOR_FACTS) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `adelic_box (k:A ring) w IN measure_sets (ma:rsua_ad measure_space) /\
      (dom:rsua_ad->bool) IN measure_sets mi`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`adele_topology (k:A ring)`;
                       `ma:rsua_ad measure_space`]
          BOREL_IN_IMP_MEASURE_SETS) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [fundamental_domain])];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 1 hs) ASSUME_TAC THENL
     [ASM_SIMP_TAC[PROD_SIGMA_FINITE]; ALL_TAC] THEN
    SUBGOAL_THEN (el 2 hs) ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MEASURE_AE_RESTRICT_IMP THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
      ASM_SIMP_TAC[measure_ae; measure_null; MEASURE_SCALE_COMPONENTS;
                   REAL_LT_INV_EQ; REAL_ENTIRE; REAL_INV_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 3 hs) ASSUME_TAC THENL
     [GEN_TAC THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_MEASURE_SCALE;
                   MEASURE_REAL_INTEGRAL_MEASURE_SCALE; REAL_LT_INV_EQ;
                   MEASURE_REAL_INTEGRAL_RESTRICT] THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 6 hs) ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [rsua_tm_tmu; rsua_tm_tmu; rsua_tm_mu;
                     mk_abs(p,p); lfz]
        MEASURE_MEASURABLE_BOREL_O_CONTINUOUS) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 7 hs) ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 8 hs) ASSUME_TAC THENL
     [SIMP_TAC[IN_CROSS]; ALL_TAC] THEN
    SUBGOAL_THEN (el 9 hs) ASSUME_TAC THENL
     [X_GEN_TAC `x:rsua_ad` THEN STRIP_TAC THEN
      SUBGOAL_THEN slt ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`adele_topology (k:A ring)`; t3; `euclidean:(real^1)topology`;
          lfz; `x:rsua_ad`] BOREL_MEASURABLE_MAP_SLICE_SND) THEN
        ANTS_TAC THENL
         [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET]; ALL_TAC] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; o_THM];
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(INST
       [slf,`g2:rsua_ad#rsua_ad#rsua_gl->real`]
       (SPEC_ALL RSUA_TRANSFER_U))) THEN
      ASM_REWRITE_TAC[IN_CROSS];
      ALL_TAC] THEN
    MP_TAC inst THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Scaling the coordinate u of the Iwasawa coordinates by an idele t         *)
(* preserves the product measure.                                            *)
(* ------------------------------------------------------------------------- *)

let rsua_tm_et =
  `\p:rsua_ad#rsua_ad#rsua_ad#rsua_gl.
        FST p,ring_mul (adele_ring (k:A ring)) t (FST(SND p)),SND(SND p)`;;

let RSUA_USCALE =
  let ida = `\x:rsua_ad. x` and idq = `\x:rsua_ad#rsua_gl. x` in
  let tm = `ring_mul (adele_ring (k:A ring)) (t:rsua_ad)`
  and tm' = `ring_mul (adele_ring (k:A ring))
               (ring_inv (adele_ring k) (t:rsua_ad))` in
  let pm f h zty =
    let z = mk_var("z",zty) in
    mk_abs(z,mk_pair(mk_comb(f,mk_icomb(`FST:C#D->C`,z)),
                     mk_comb(h,mk_icomb(`SND:C#D->D`,z)))) in
  let q1 = pm tm idq `:rsua_ad#rsua_ad#rsua_gl`
  and q1' = pm tm' idq `:rsua_ad#rsua_ad#rsua_gl` in
  let p = `p:rsua_ad#rsua_ad#rsua_ad#rsua_gl` in
  let car = mk_icomb(`measure_carrier:C measure_space->C->bool`,
                     rsua_tm_mu) in
  let cl = mk_conj
   (mk_eq(list_mk_icomb "pushforward_measure" [rsua_tm_et; car; rsua_tm_mu],
          rsua_tm_mu),
    mk_forall(p,mk_imp(rsua_mk_in p car,
      rsua_mk_in (rsua_beta(mk_comb(rsua_tm_et,p))) car))) in
  prove
   (list_mk_forall
     ([`k:A ring`; `mi:rsua_ad measure_space`; `ma:rsua_ad measure_space`;
       `mK:rsua_gl measure_space`; `t:rsua_ad`],
      mk_imp(mk_conj(rsua_tm_hyp,
               `ring_unit (adele_ring (k:A ring)) (t:rsua_ad)`),cl)),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RSUA_HAAR_FACTS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `pushforward_measure (ring_mul (adele_ring (k:A ring)) t)
        (measure_carrier (mi:rsua_ad measure_space)) mi = mi`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME
       `haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k)
          (mi:rsua_ad measure_space)`) THEN
      REWRITE_TAC[haar_measure; left_invariant_measure; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`mi:rsua_ad measure_space`;
      `prod_measure (mi:rsua_ad measure_space) (mK:rsua_gl measure_space)`;
      tm; tm'; idq; idq] PROD_MEASURE_PUSHFORWARD_BIJ_BOTH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PUSHFORWARD_MEASURE_ID; PROD_SIGMA_FINITE] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_ASSOC; RING_INV;
                   RING_UNIT_IN_CARRIER; RING_MUL_LINV; RING_MUL_RINV;
                   RING_MUL_LID];
      STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`ma:rsua_ad measure_space`;
      `prod_measure (mi:rsua_ad measure_space)
         (prod_measure mi (mK:rsua_gl measure_space))`;
      ida; ida; q1; q1'] PROD_MEASURE_PUSHFORWARD_BIJ_BOTH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PUSHFORWARD_MEASURE_ID; PROD_SIGMA_FINITE]; ALL_TAC] THEN
    REWRITE_TAC[] THEN SIMP_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The idele norm of the determinant of the Iwasawa product.                 *)
(* ------------------------------------------------------------------------- *)

let RSUA_PI_DET_NORM =
  let pt a b c d = mk_pair(a,mk_pair(b,mk_pair(c,d))) in
  let pim = rand(concl(REWRITE_CONV[]
    (rsua_pi_at (pt `x:rsua_ad` `u:rsua_ad` `t:rsua_ad` `v:rsua_gl`)))) in
  let gac = `group_carrier(general_linear_group(adele_ring (k:A ring))):
             rsua_gl->bool` in
  let cl = mk_conj(rsua_mk_in pim gac,
    mk_eq(mk_comb(`idele_norm (k:A ring)`,
            mk_comb(`ring_matrix_det (adele_ring (k:A ring)):
                     rsua_gl->rsua_ad`,pim)),
          `(idele_norm (k:A ring) u * idele_norm k u) * idele_norm k t`)) in
  prove
   (list_mk_forall([`k:A ring`; `x:rsua_ad`; `u:rsua_ad`; `t:rsua_ad`;
                    `v:rsua_gl`],
     mk_imp(`number_field (k:A ring) /\
             (x:rsua_ad) IN ring_carrier(adele_ring k) /\
             ring_unit (adele_ring k) (u:rsua_ad) /\
             ring_unit (adele_ring k) (t:rsua_ad) /\
             (v:rsua_gl) IN adelic_maximal_compact k`,cl)),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(u:rsua_ad) IN ring_carrier(adele_ring (k:A ring)) /\
      (t:rsua_ad) IN ring_carrier(adele_ring k) /\
      ring_inv (adele_ring k) t IN ring_carrier(adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring (k:A ring)) u t IN ring_carrier(adele_ring k) /\
      ring_mul (adele_ring k) (ring_inv (adele_ring k) t) (x:rsua_ad) IN
      ring_carrier(adele_ring k) /\
      ring_mul (adele_ring k) (ring_mul (adele_ring k) u t)
        (ring_mul (adele_ring k) (ring_inv (adele_ring k) t) x) IN
      ring_carrier(adele_ring k) /\
      ring_unit (adele_ring k) (ring_mul (adele_ring k) u t)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_UNIT_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_SCALAR_DIAGONAL_MUL] THEN
    SUBGOAL_THEN
     `(v:rsua_gl) IN
      group_carrier(general_linear_group(adele_ring (k:A ring))) /\
      idele_norm k (ring_matrix_det (adele_ring k) v) = &1`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
        MATCH_MP_TAC IDELE_NORM_DET_EQ_1_COMPACT_SUBGROUP THEN
        EXISTS_TAC `adelic_maximal_compact (k:A ring)` THEN
        ASM_SIMP_TAC[COMPACT_IN_ADELIC_MAXIMAL_COMPACT]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_mul (adele_ring (k:A ring)) u t)
        (ring_mul (adele_ring k) (ring_mul (adele_ring k) u t)
          (ring_mul (adele_ring k) (ring_inv (adele_ring k) t) x))
        (ring_0 (adele_ring k)) (u:rsua_ad):rsua_gl IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SV_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[IDELE_NORM_DET_RING_MATRIX_MUL; RING_MATRIX_DET_MAT2;
                 RING_0; RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL;
                 IDELE_NORM_MUL; REAL_MUL_RID] THEN
    REWRITE_TAC[REAL_MUL_AC]);;
(* ------------------------------------------------------------------------- *)
(* Helpers for the integration over the scalar idele: a real inequality      *)
(* with square roots, and measurability on product measures with restricted  *)
(* factors (the last three lemmas are general).                              *)
(* ------------------------------------------------------------------------- *)

let RSUA_BAND_REAL = prove
 (`!al be q n.
        &0 < al /\ &0 < be /\ &0 < q /\ &0 < n
        ==> (q / (n * n) IN real_interval[al,be] <=>
             sqrt q * inv(sqrt be) <= n /\ n <= sqrt q * inv(sqrt al))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  MP_TAC(SPEC `q:real` SQRT_POW_2) THEN
  MP_TAC(SPEC `al:real` SQRT_POW_2) THEN
  MP_TAC(SPEC `be:real` SQRT_POW_2) THEN
  MP_TAC(SPEC `q:real` SQRT_POS_LT) THEN
  MP_TAC(SPEC `al:real` SQRT_POS_LT) THEN
  MP_TAC(SPEC `be:real` SQRT_POS_LT) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  SPEC_TAC(`sqrt q`,`s:real`) THEN SPEC_TAC(`sqrt al`,`a:real`) THEN
  SPEC_TAC(`sqrt be`,`b:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_LT_MUL;
               GSYM real_div] THEN
  SUBGOAL_THEN
   `a pow 2 * n * n = (n * a) pow 2 /\ b pow 2 * n * n = (n * b) pow 2`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN
  SUBGOAL_THEN `&0 < n * a /\ &0 < n * b` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  UNDISCH_TAC `&0 < s` THEN REAL_ARITH_TAC);;

let MEASURE_MEASURABLE_O_FST = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A->real^N).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable m1 f
        ==> measure_measurable (prod_measure m1 m2) (\z. f(FST z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_measurable] THEN STRIP_TAC THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | z IN measure_carrier(prod_measure (m1:A measure_space)
                                           (m2:B measure_space)) /\
         (f:A->real^N)(FST z) IN u} =
    {x | x IN measure_carrier m1 /\ f x IN u} CROSS measure_carrier m2`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                PROD_MEASURE_CARRIER] THEN
    MESON_TAC[];
    MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
    ASM_SIMP_TAC[MEASURE_SETS_CARRIER]]);;

let PROD_RESTRICT_MEASURABLE_BOREL_SND = prove
 (`!(top1:A topology) (tq2:B topology) (m1:A measure_space)
    (m2:B measure_space) s (f:A#B->real^N).
        second_countable top1 /\ second_countable tq2 /\
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_carrier m1 = topspace top1 /\
        measure_carrier m2 = topspace tq2 /\
        (!u. open_in top1 u ==> u IN measure_sets m1) /\
        (!v. open_in tq2 v ==> v IN measure_sets m2) /\
        s IN measure_sets m2 /\
        borel_measurable_map (prod_topology top1 tq2,euclidean) f
        ==> measure_measurable (prod_measure m1 (restrict_measure m2 s)) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tq2:B topology`; `m2:B measure_space`; `s:B->bool`]
    RESTRICT_MEASURE_OPEN_IN_MEASURE_SETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`top1:A topology`; `subtopology (tq2:B topology) s`;
    `m1:A measure_space`; `restrict_measure (m2:B measure_space) s`]
   PROD_MEASURE_OPEN_IN_MEASURE_SETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_BOREL_MAP THEN
  EXISTS_TAC `prod_topology (top1:A topology) (subtopology (tq2:B topology) s)`
  THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[]);;

let PROD_RESTRICT_MEASURABLE_BOREL = prove
 (`!(top1:A topology) (tq2:B topology) (m1:A measure_space)
    (m2:B measure_space) s1 s2 (f:A#B->real^N).
        second_countable top1 /\ second_countable tq2 /\
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_carrier m1 = topspace top1 /\
        measure_carrier m2 = topspace tq2 /\
        (!u. open_in top1 u ==> u IN measure_sets m1) /\
        (!v. open_in tq2 v ==> v IN measure_sets m2) /\
        s1 IN measure_sets m1 /\ s2 IN measure_sets m2 /\
        borel_measurable_map (prod_topology top1 tq2,euclidean) f
        ==> measure_measurable
             (prod_measure (restrict_measure m1 s1) (restrict_measure m2 s2))
             f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`top1:A topology`; `m1:A measure_space`; `s1:A->bool`]
    RESTRICT_MEASURE_OPEN_IN_MEASURE_SETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC PROD_RESTRICT_MEASURABLE_BOREL_SND THEN
  MAP_EVERY EXISTS_TAC
   [`subtopology (top1:A topology) s1`; `tq2:B topology`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Integration over the scalar idele t in the fundamental domain: for a      *)
(* nonnegative integrable function gq of the Iwasawa coordinates, cut off    *)
(* by alpha |t|^2 <= |u|^2 |t'| <= beta |t|^2, the integral over the         *)
(* coordinates is integrable in t and its integral is the measure of a       *)
(* norm band of the fundamental domain times the integral of gq.             *)
(* ------------------------------------------------------------------------- *)

let RSUA_BAND =
  let xty = `:rsua_ad#rsua_ad#rsua_ad#rsua_gl` in
  let p = mk_var("p",xty) and gq = mk_var("gq",mk_fun_ty xty `:real`) in
  let z = mk_var("z",mk_type("prod",[xty; `:rsua_ad`])) in
  let qn pt = subst [pt,p]
   `(idele_norm (k:A ring)
       (FST(SND (p:rsua_ad#rsua_ad#rsua_ad#rsua_gl))) *
     idele_norm k (FST(SND p))) * idele_norm k (FST(SND(SND p)))` in
  let dn tt = subst [tt,`t:rsua_ad`]
   `idele_norm (k:A ring) t * idele_norm k t` in
  let phi pt tt = mk_binop `(/):real->real->real` (qn pt) (dn tt) in
  let bq pt tt = mk_comb(mk_comb(`(IN):real->(real->bool)->bool`,phi pt tt),
                         `real_interval[alpha,beta]`) in
  let fstz = mk_icomb(`FST:C#D->C`,z) and sndz = mk_icomb(`SND:C#D->D`,z) in
  let k' = mk_abs(z,mk_cond(bq fstz sndz,mk_comb(gq,fstz),`&0`)) in
  let sect = mk_abs(`t:rsua_ad`,
               mk_cond(bq p `t:rsua_ad`,mk_comb(gq,p),`&0`))
  and kqt = mk_abs(p,mk_cond(bq p `t:rsua_ad`,mk_comb(gq,p),`&0`)) in
  let m2 = `restrict_measure (mi:rsua_ad measure_space) dom` in
  let pm = list_mk_icomb "prod_measure" [rsua_tm_mu; m2] in
  let v1 =
   `measure_value (mi:rsua_ad measure_space)
     (dom INTER {x | ring_unit (adele_ring (k:A ring)) x /\
                     inv(sqrt beta) <= idele_norm k x /\
                     idele_norm k x <= inv(sqrt alpha)})` in
  let ing m f = list_mk_icomb "measure_real_integrable" [m; f]
  and itg m f = list_mk_icomb "measure_real_integral" [m; f] in
  let cl = list_mk_conj
   [list_mk_icomb "measure_ae"
     [m2; mk_abs(`t:rsua_ad`,ing rsua_tm_mu kqt)];
    ing m2 (mk_abs(`t:rsua_ad`,itg rsua_tm_mu kqt));
    mk_eq(itg m2 (mk_abs(`t:rsua_ad`,itg rsua_tm_mu kqt)),
          mk_binop `( * ):real->real->real` v1 (itg rsua_tm_mu gq))] in
  let hy = list_mk_conj
   [rsua_tm_hyp;
    `fundamental_domain (principal_ideles (k:A ring))
       (ring_mul (adele_ring k)) (mi:rsua_ad measure_space) dom`;
    `&0 < alpha /\ alpha < beta`; ing rsua_tm_mu gq;
    mk_forall(p,mk_binop `(<=):real->real->bool` `&0` (mk_comb(gq,p)))] in
  let stmt = mk_imp(hy,cl) in
  let it = `idele_topology (k:A ring)` in
  let pt a b = mk_icomb(mk_icomb(`prod_topology:C topology->D topology->
                                   (C#D)topology`,a),b) in
  let sd = `subtopology (idele_topology (k:A ring)) (dom:rsua_ad->bool)` in
  let tq = pt rsua_tm_tmu it and tp = pt rsua_tm_tmu sd in
  let at,t3 = match snd(strip_comb rsua_tm_tmu) with
                [a;b] -> a,b | _ -> failwith "RSUA_BAND" in
  let t2 = match snd(strip_comb t3) with
             [_;b] -> b | _ -> failwith "RSUA_BAND" in
  let nc = UNDISCH(SPEC `k:A ring` CONTINUOUS_MAP_IDELE_NORM) in
  let comp th1 th2 =
    REWRITE_RULE[o_DEF] (MATCH_MP CONTINUOUS_MAP_COMPOSE (CONJ th1 th2)) in
  let c_p = ISPECL [rsua_tm_tmu; it] CONTINUOUS_MAP_FST
  and c_t = ISPECL [rsua_tm_tmu; it] CONTINUOUS_MAP_SND
  and c_s1 = ISPECL [at; t3] CONTINUOUS_MAP_SND
  and c_u3 = ISPECL [it; t2] CONTINUOUS_MAP_FST
  and c_s2 = ISPECL [it; t2] CONTINUOUS_MAP_SND
  and c_t2 = ISPECL [it; rsua_tm_kt] CONTINUOUS_MAP_FST in
  let cnu = comp (comp (comp c_p c_s1) c_u3) nc
  and cnt' = comp (comp (comp (comp c_p c_s1) c_s2) c_t2) nc
  and cnt = comp c_t nc in
  let mulc th1 th2 =
    REWRITE_RULE[] (MATCH_MP CONTINUOUS_MAP_REAL_MUL (CONJ th1 th2)) in
  let cN = mulc (mulc cnu cnu) cnt' and cD = mulc cnt cnt in
  let philam = mk_abs(z,phi fstz sndz) in
  let clos = BETA_RULE(ISPECL
    [philam; tp; `euclideanreal`; `real_interval[alpha,beta]`]
    CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) in
  let bst = rand(rand(concl clos)) in
  let ton = REWRITE_RULE[] (BETA_RULE(ISPECL [rsua_tm_mu; m2; k']
              PROD_TONELLI))
  and fub = REWRITE_RULE[] (BETA_RULE(ISPECL [rsua_tm_mu; m2; k']
              PROD_FUBINI_POS))
  and fsw = REWRITE_RULE[] (BETA_RULE(ISPECL [rsua_tm_mu; m2; k']
              PROD_FUBINI_POS_SWAP)) in
  let k0 = mk_abs(z,mk_cond(rsua_mk_in z bst,mk_comb(gq,fstz),`&0`)) in
  let lo f = mk_icomb(mk_icomb(`(o):(D->E)->(C->D)->C->E`,
                               `lift:real->real^1`),f) in
  let car m = mk_icomb(`measure_carrier:C measure_space->C->bool`,m) in
  let sect_t = mk_forall(p,mk_imp(rsua_mk_in p (car rsua_tm_mu),
    mk_conj(ing m2 sect,
            mk_eq(itg m2 sect,
                  mk_binop `( * ):real->real->real` v1 (mk_comb(gq,p)))))) in
  let use3 a b c d =
    rsua_use_tac [] (ISPECL [a; b; c; d] PROD_MEASURE_OPEN_IN_MEASURE_SETS)
    THEN STRIP_TAC in
  prove
   (list_mk_forall(sort Term.(<) (frees stmt),stmt),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    rsua_use_tac [] (SPEC_ALL RSUA_FACTOR_FACTS) THEN STRIP_TAC THEN
    SUBGOAL_THEN `(dom:rsua_ad->bool) IN measure_sets mi` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [fundamental_domain]);
      ALL_TAC] THEN
    use3 it rsua_tm_kt `mi:rsua_ad measure_space`
         `mK:rsua_gl measure_space` THEN
    use3 it t2 `mi:rsua_ad measure_space`
         `prod_measure (mi:rsua_ad measure_space)
                       (mK:rsua_gl measure_space)` THEN
    use3 at t3 `ma:rsua_ad measure_space`
         `prod_measure (mi:rsua_ad measure_space)
            (prod_measure mi (mK:rsua_gl measure_space))` THEN
    rsua_use_tac []
     (ISPECL [it; `mi:rsua_ad measure_space`; `dom:rsua_ad->bool`]
        RESTRICT_MEASURE_OPEN_IN_MEASURE_SETS) THEN
    STRIP_TAC THEN
    use3 rsua_tm_tmu sd rsua_tm_mu m2 THEN
    SUBGOAL_THEN
     (list_mk_icomb "continuous_map"
       [mk_pair(tq,`euclideanreal`); philam])
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [tq; rand(concl cN); rand(concl cD)]
        CONTINUOUS_MAP_REAL_DIV) THEN
      REWRITE_TAC[cN; cD] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; IN_CROSS_FST_SND; REAL_ENTIRE] THEN
      ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
      GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (rsua_mk_in bst
       (mk_icomb(`measure_sets:C measure_space->(C->bool)->bool`,pm)))
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [tp; pm] BOREL_IN_IMP_MEASURE_SETS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN MATCH_MP_TAC clos THEN
      REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_REAL_INTERVAL] THEN
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o LAND_CONV)
       [CONJUNCT2 PROD_TOPOLOGY_SUBTOPOLOGY] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (list_mk_icomb "measure_measurable" [pm; lo k'])
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN EXISTS_TAC (lo k0) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [rsua_tm_mu; m2; lo gq] MEASURE_MEASURABLE_O_FST) THEN
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE] THEN
        REWRITE_TAC[o_DEF];
        X_GEN_TAC z THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[o_THM; IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < beta` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 < inv(sqrt beta) /\ inv(sqrt beta) < inv(sqrt alpha)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_INV_EQ; SQRT_POS_LT];
        MATCH_MP_TAC REAL_LT_INV2 THEN
        ASM_SIMP_TAC[SQRT_POS_LT; SQRT_MONO_LT]];
      ALL_TAC] THEN
    SUBGOAL_THEN sect_t (LABEL_TAC "sec") THENL
     [X_GEN_TAC p THEN
      rsua_use_tac [] (SPEC_ALL RSUA_HAAR_FACTS) THEN STRIP_TAC THEN
      REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS_FST_SND] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN (mk_binop `(<):real->real->bool` `&0` (qn p))
      ASSUME_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
        MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ABBREV_TAC(mk_eq(`qv:real`,qn p)) THEN
      SUBGOAL_THEN `&0 < sqrt qv` ASSUME_TAC THENL
       [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
      MP_TAC(ISPECL [`mi:rsua_ad measure_space`; `dom:rsua_ad->bool`;
                     mk_abs(`t:rsua_ad`,
                       mk_cond(mk_comb(mk_comb(
                         `(IN):real->(real->bool)->bool`,
                         mk_binop `(/):real->real->real` `qv:real`
                           (dn `t:rsua_ad`)),`real_interval[alpha,beta]`),
                         mk_comb(gq,p),`&0`))]
        MEASURE_REAL_INTEGRAL_RESTRICT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      W(fun (asl,w) -> MP_TAC(ISPECL
       [`mi:rsua_ad measure_space`; rand(lhand w);
        mk_abs(`x:rsua_ad`,mk_cond(
         `(x:rsua_ad) IN
          dom INTER {x | ring_unit (adele_ring (k:A ring)) x /\
                         sqrt qv * inv(sqrt beta) <= idele_norm k x /\
                         idele_norm k x <= sqrt qv * inv(sqrt alpha)}`,
         mk_comb(gq,p),`&0`))] MEASURE_REAL_INTEGRAL_EQ_ON)) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `t:rsua_ad` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_TAC THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
        ASM_CASES_TAC `(t:rsua_ad) IN dom` THEN ASM_REWRITE_TAC[] THEN
        AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC RSUA_BAND_REAL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL
       [`mi:rsua_ad measure_space`;
        `dom INTER {x | ring_unit (adele_ring (k:A ring)) x /\
                        sqrt qv * inv(sqrt beta) <= idele_norm k x /\
                        idele_norm k x <= sqrt qv * inv(sqrt alpha)}`;
        mk_comb(gq,p)] MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL
         [`k:A ring`; `mi:rsua_ad measure_space`; `dom:rsua_ad->bool`;
          `sqrt qv * inv(sqrt beta)`; `sqrt qv * inv(sqrt alpha)`]
         IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE) THEN
        ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_LMUL_EQ] THEN SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `mi:rsua_ad measure_space`; `dom:rsua_ad->bool`;
        `inv(sqrt beta)`; `inv(sqrt alpha)`; `sqrt qv`]
       IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_SCALE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_ACCEPT_TAC REAL_MUL_SYM;
      ALL_TAC] THEN
    SUBGOAL_THEN (el 3 (conjuncts(lhand(concl ton)))) ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 4 (conjuncts(lhand(concl ton)))) ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     (let t5 = el 5 (conjuncts(lhand(concl ton))) in
      mk_conj(t5,mk_eq(itg rsua_tm_mu (rand t5),
        mk_binop `( * ):real->real->real` v1 (itg rsua_tm_mu gq))))
    STRIP_ASSUME_TAC THENL
     [W(fun (asl,w) -> MP_TAC(ISPECL
       [rsua_tm_mu; rand(lhand w);
        mk_abs(p,mk_binop `( * ):real->real->real` v1 (mk_comb(gq,p)))]
       MEASURE_REAL_INTEGRAL_EQ_ON)) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
      ALL_TAC] THEN
    MP_TAC ton THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC fub THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC fsw THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;
(* ------------------------------------------------------------------------- *)
(* The statement of the mirabolic unfolding (the text of the interface), a   *)
(* conversion that turns a paired lambda into an ordinary one with FST and   *)
(* SND, and the statement with its three paired lambdas converted.           *)
(* ------------------------------------------------------------------------- *)

let rsua_unpair_conv tm =
  if is_abs tm || not(is_gabs tm) then failwith "rsua_unpair_conv" else
  let vs,_ = dest_gabs tm in
  let p = variant (frees tm) (mk_var("p",type_of vs)) in
  let rec tup v t =
    if is_pair v then
      let a,b = dest_pair v in
      mk_pair(tup a (mk_icomb(`FST:C#D->C`,t)),
              tup b (mk_icomb(`SND:C#D->D`,t)))
    else t in
  let tp = tup vs p in
  let th1 = GEN_BETA_CONV(mk_comb(tm,tp))
  and th2 = AP_TERM tm (REWRITE_CONV[PAIR] tp) in
  TRANS (SYM(ETA_CONV(mk_abs(p,mk_comb(tm,p)))))
        (ABS p (TRANS (SYM th2) th1));;

let rsua_tm_iface =
 `!(k:A ring) alpha beta s0 mi dom mK. number_field k /\
  is_slab_fundamental_domain k alpha beta s0 /\ haar_measure
  (unit_group(adele_ring k)) (idele_topology k) mi /\ fundamental_domain
  (principal_ideles k) (ring_mul (adele_ring k)) mi dom /\ haar_measure
  (subgroup_generated (general_linear_group (adele_ring k))
  (adelic_maximal_compact k)) (subtopology (general_linear_topology
  (adele_ring k) (adele_topology k)) (adelic_maximal_compact k)) mK ==> ?c0.
  &0 < c0 /\ !(ft:rsua_gl->real) (qr:rsua_ad#rsua_ad->real).
  borel_measurable_map ((general_linear_topology (adele_ring k)
  (adele_topology k)),euclidean) (lift o ft) /\ borel_measurable_map
  (prod_topology (adele_topology k) (adele_topology k),euclidean) (lift o
  qr) /\ (!gx. &0 <= ft gx) /\ (!p. &0 <= qr p) /\ (!(q:A^2^2) gx. q IN
  group_carrier(general_linear_group k) /\ gx IN
  group_carrier(general_linear_group(adele_ring k)) ==> ft((ring_matrix_mul
  (adele_ring k) ((ring_matrix_map (adele_map k) (q):rsua_gl)) (gx))) = ft
  gx) /\ measure_real_integrable (prod_measure (cbd_box_measure k)
  (prod_measure mi (prod_measure (restrict_measure mi dom) mK)))
  (\(x,u,t,v). ft((ring_matrix_mul (adele_ring k) ((ring_matrix_mul
  (adele_ring k) ((ring_matrix_mul (adele_ring k) ((ring_mat2
  (ring_1(adele_ring k)) (x) (ring_0(adele_ring k)) (ring_1(adele_ring
  k)):rsua_gl)) ((ring_mat2 (u) (ring_0(adele_ring k)) (ring_0(adele_ring
  k)) (u):rsua_gl)))) ((ring_mat2 (t) (ring_0(adele_ring k))
  (ring_0(adele_ring k)) (ring_1(adele_ring k)):rsua_gl)))) (v))) * qr
  (ring_mul (adele_ring k) (u) ((v)$2$1),ring_mul (adele_ring k) (u)
  ((v)$2$2)) * inv(idele_norm k (t))) ==> measure_real_integrable
  (prod_measure (restrict_measure (@m. haar_measure
  (general_linear_group(adele_ring k)) (general_linear_topology (adele_ring
  k) (adele_topology k)) m) s0) (restrict_measure mi dom)) (\(gx,t).
  ft((ring_matrix_mul (adele_ring k) ((ring_mat2 (t) (ring_0(adele_ring k))
  (ring_0(adele_ring k)) (t):rsua_gl)) (gx))) * drop(family_sum
  ((ring_carrier k CROSS ring_carrier k) DELETE (ring_0 k,ring_0 k))
  (\(a1,a2). lift(qr ((ring_mul (adele_ring k) (t) ((ring_add (adele_ring k)
  ((ring_mul (adele_ring k) ((adele_map k (a1))) (gx$1$1))) ((ring_mul
  (adele_ring k) ((adele_map k (a2))) (gx$2$1)))))), (ring_mul (adele_ring
  k) (t) ((ring_add (adele_ring k) ((ring_mul (adele_ring k) ((adele_map k
  (a1))) (gx$1$2))) ((ring_mul (adele_ring k) ((adele_map k (a2)))
  (gx$2$2))))))))))) /\ measure_real_integral (prod_measure
  (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
  (general_linear_topology (adele_ring k) (adele_topology k)) m) s0)
  (restrict_measure mi dom)) (\(gx,t). ft((ring_matrix_mul (adele_ring k)
  ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
  (t):rsua_gl)) (gx))) * drop(family_sum ((ring_carrier k CROSS ring_carrier
  k) DELETE (ring_0 k,ring_0 k)) (\(a1,a2). lift(qr ((ring_mul (adele_ring
  k) (t) ((ring_add (adele_ring k) ((ring_mul (adele_ring k) ((adele_map k
  (a1))) (gx$1$1))) ((ring_mul (adele_ring k) ((adele_map k (a2)))
  (gx$2$1)))))), (ring_mul (adele_ring k) (t) ((ring_add (adele_ring k)
  ((ring_mul (adele_ring k) ((adele_map k (a1))) (gx$1$2))) ((ring_mul
  (adele_ring k) ((adele_map k (a2))) (gx$2$2))))))))))) = c0 *
  measure_real_integral (prod_measure (cbd_box_measure k) (prod_measure mi
  (prod_measure (restrict_measure mi dom) mK))) (\(x,u,t,v).
  ft((ring_matrix_mul (adele_ring k) ((ring_matrix_mul (adele_ring k)
  ((ring_matrix_mul (adele_ring k) ((ring_mat2 (ring_1(adele_ring k)) (x)
  (ring_0(adele_ring k)) (ring_1(adele_ring k)):rsua_gl)) ((ring_mat2 (u)
  (ring_0(adele_ring k)) (ring_0(adele_ring k)) (u):rsua_gl)))) ((ring_mat2
  (t) (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
  k)):rsua_gl)))) (v))) * qr (ring_mul (adele_ring k) (u) ((v)$2$1),ring_mul
  (adele_ring k) (u) ((v)$2$2)) * inv(idele_norm k (t)))`;;

let rsua_tm_iface_u = rand(concl(DEPTH_CONV rsua_unpair_conv rsua_tm_iface));;
(* ------------------------------------------------------------------------- *)
(* For a unit idele t the function of the unfolding at the scalar matrix     *)
(* z(t) is the cut-off function of the band lemma composed with the          *)
(* scaling of u by t; so the two have the same integral.                     *)
(* ------------------------------------------------------------------------- *)

let rsua_tm_kq =
  let bcl = snd(dest_imp(snd(strip_forall(concl RSUA_BAND)))) in
  rand(snd(dest_abs(rand(el 0 (conjuncts bcl)))));;

let rsua_tm_g0 =
  let p = `p:rsua_ad#rsua_ad#rsua_ad#rsua_gl` in
  mk_abs(p,mk_cond(rsua_mk_in p rsua_tm_es,
    mk_binop `( * ):real->real->real` (rsua_beta(mk_comb(rsua_tm_wt,p)))
      (mk_comb(`hf:rsua_gl->real`,rsua_pi_at p)),`&0`));;

let RSUA_GG_SCALE =
  let xty = `:rsua_ad#rsua_ad#rsua_ad#rsua_gl` in
  let y = mk_var("y",xty) in
  let kqt = rsua_beta(vsubst [rsua_tm_g0,mk_var("gq",mk_fun_ty xty `:real`)]
              rsua_tm_kq) in
  let ggt = rsua_beta(vsubst
    [vsubst [`hf:rsua_gl->real`,`hh:rsua_gl->real`] rsua_tm_hhs,
     `hh:rsua_gl->real`] rsua_tm_gg) in
  let ing f = list_mk_icomb "measure_real_integrable" [rsua_tm_mu; f]
  and itg f = list_mk_icomb "measure_real_integral" [rsua_tm_mu; f] in
  let stmt = mk_imp(mk_conj(rsua_tm_hyp,
      `ring_unit (adele_ring (k:A ring)) (t:rsua_ad)`),
    mk_conj(mk_eq(ing ggt,ing kqt),mk_eq(itg ggt,itg kqt))) in
  let yx = mk_icomb(`FST:C#D->C`,y) in
  let ys = mk_icomb(`SND:C#D->D`,y) in
  let yu = mk_icomb(`FST:C#D->C`,ys) in
  let yss = mk_icomb(`SND:C#D->D`,ys) in
  let yt = mk_icomb(`FST:C#D->C`,yss) and yv = mk_icomb(`SND:C#D->D`,yss) in
  prove
   (list_mk_forall(sort Term.(<) (frees stmt),stmt),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    rsua_use_tac [] (SPEC_ALL RSUA_USCALE) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [rsua_tm_mu; rsua_tm_et; kqt]
      PUSHFORWARD_INTEGRAL_TRANSFER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
    rsua_use_tac [] (SPEC_ALL RSUA_HAAR_FACTS) THEN STRIP_TAC THEN
    X_GEN_TAC y THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS_FST_SND] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (rsua_mk_in yv
       `group_carrier(general_linear_group(adele_ring (k:A ring))):
        rsua_gl->bool`)
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_comb(`ring_matrix (adele_ring (k:A ring)):rsua_gl->bool`,yv))
    ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `~(idele_norm (k:A ring) t = &0)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC IDELE_NORM_POS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`adele_ring (k:A ring)`; `t:rsua_ad`; yx; yu; yt; yv]
      RSUA_PI_SCALE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; yx; yu; yt; yv] RSUA_PI_DET_NORM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL; det_norm_slab; IN_ELIM_THM;
                 IN_REAL_INTERVAL] THEN
    SUBGOAL_THEN
     (subst [mk_comb(`idele_norm (k:A ring)`,yu),`b:real`;
             mk_comb(`idele_norm (k:A ring)`,yt),`c:real`]
       `(((idele_norm (k:A ring) t * b) * (idele_norm k t * b)) * c) /
        (idele_norm k t * idele_norm k t) = (b * b) * c`)
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC(REAL_FIELD
       `~(a = &0)
        ==> (((a * b) * (a * b)) * c) / (a * a) = (b * b) * c`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RZERO]));;
(* ------------------------------------------------------------------------- *)
(* The scalar matrices depend continuously on the idele; and domination      *)
(* almost everywhere gives integrability.                                    *)
(* ------------------------------------------------------------------------- *)

let RSUA_SCALAR_CONTINUOUS = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (idele_topology k,
              general_linear_topology (adele_ring k) (adele_topology k))
             (\t:rsua_ad. ring_mat2 t (ring_0(adele_ring k))
                            (ring_0(adele_ring k)) t:rsua_gl)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\t:rsua_ad. ring_mat2 t
       (ring_mul (adele_ring (k:A ring)) t (ring_0(adele_ring k)))
       (ring_0(adele_ring k)) t:rsua_gl` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM; RING_MUL_RZERO;
                 RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t:rsua_ad. ring_mat2 t
       (ring_mul (adele_ring (k:A ring)) t (ring_0(adele_ring k)))
       (ring_0(adele_ring k)) t:rsua_gl) =
    (\z:(rsua_ad#rsua_ad)#rsua_ad.
        ring_mat2 (FST(FST z))
          (ring_mul (adele_ring k) (FST(FST z)) (SND z))
          (ring_0(adele_ring k)) (SND(FST z))) o
    (\t. (t,t),ring_0(adele_ring k))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `prod_topology
      (prod_topology (idele_topology (k:A ring)) (idele_topology k))
      (adele_topology k)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                CONTINUOUS_MAP_CONST] THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; RING_0];
    FIRST_ASSUM(MP_TAC o MATCH_MP ADELE_BOREL_COORD_CONTINUOUS) THEN
    SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY]]);;

let MEASURE_REAL_INTEGRABLE_DOMINATED_AE = prove
 (`!(m:A measure_space) (f:A->real) (h:A->real).
        measure_measurable m (lift o f) /\ measure_real_integrable m h /\
        measure_ae m (\x. &0 <= f x /\ f x <= h x)
        ==> measure_real_integrable m f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `e:A->bool = measure_carrier m DIFF n` THEN
  SUBGOAL_THEN `(e:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN MATCH_MP_TAC MEASURE_SETS_COMPL THEN
    ASM_MESON_TAC[measure_null; MEASURE_FINITE_IMP_SETS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae m (\x:A. (if x IN e then (f:A->real) x else &0) = f x) /\
    measure_ae m (\x:A. (if x IN e then (h:A->real) x else &0) = h x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[measure_ae] THEN EXISTS_TAC `n:A->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "e" THEN SIMP_TAC[IN_DIFF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `\x:A. if x IN e then (f:A->real) x else &0`;
    `f:A->real`] MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `\x:A. if x IN e then (f:A->real) x else &0`;
    `\x:A. if x IN e then (h:A->real) x else &0`]
   MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`m:A measure_space`; `\x:A. if x IN e then (h:A->real) x else &0`;
      `h:A->real`] MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_LE_REFL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(x:A) IN e` THEN EXPAND_TAC "e" THEN
    SIMP_TAC[IN_DIFF]]);;
(* ------------------------------------------------------------------------- *)
(* The core of the mirabolic unfolding with all the choices as parameters:   *)
(* from the integrability over the box and the fundamental domain in the     *)
(* Iwasawa coordinates to the integrability of the function of the           *)
(* interface on the fundamental domain of the slab times the fundamental     *)
(* domain of the ideles, with the value of the integral. First a tactic:     *)
(* a theorem whose hypotheses rewrite to T with the assumptions is added     *)
(* as an antecedent (its conclusion unchanged).                              *)
(* ------------------------------------------------------------------------- *)

let rsua_mp_tac th : tactic =
  MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC];;

let rsua_tm_ac =
  snd(strip_forall(rand(snd(dest_exists(rand(snd(strip_forall
    rsua_tm_iface_u)))))));;

let rsua_tm_rowbody =
  list_mk_conj(conjuncts(snd(strip_exists(rand(snd(strip_forall
    (concl RSUA_ROW_REPRESENTATIVES)))))));;

let rsua_tm_g0h =
  rand(concl(REDEPTH_CONV BETA_CONV
    (vsubst [rsua_tm_h,`hf:rsua_gl->real`] rsua_tm_g0)));;

let rsua_tm_v1 =
  let bcl = snd(dest_imp(snd(strip_forall(concl RSUA_BAND)))) in
  lhand(rand(el 2 (conjuncts bcl)));;

let RSUA_MIRABOLIC_CORE =
  let nf tm = rand(concl(REDEPTH_CONV BETA_CONV tm)) in
  let c1 = lhand(rand rsua_tm_ac) in
  let m0 = rand(rator c1) and phi = rand c1 in
  let m1 = lhand m0 and m2 = rand m0 in
  let ing m f = list_mk_icomb "measure_real_integrable" [m; f]
  and itg m f = list_mk_icomb "measure_real_integral" [m; f] in
  let rmul a b = mk_binop `( * ):real->real->real` a b in
  let cl = mk_conj(ing m0 phi,
    mk_eq(itg m0 phi,
          rmul (rmul `c:real` rsua_tm_v1) (itg rsua_tm_mu rsua_tm_g0h))) in
  let hy = list_mk_conj
   [rsua_tm_hyp; rsua_tm_fd;
    `is_slab_fundamental_domain (k:A ring) alpha beta s0`;
    rsua_tm_iw; rsua_tm_rowbody; rsua_tm_fq; ing rsua_tm_mu rsua_tm_g0h] in
  let stmt = mk_imp(hy,cl) in
  let labs = ["nf"; "hi"; "ha"; "hk"; "fd"; "fb"; "slab"; "cpos"; "iw";
              "rwinj"; "rwim"; "rrf"; "dec"; "uniq"; "bft"; "bqr"; "fpos";
              "qpos"; "finv"; "g0i"] in
  let swp = REWRITE_RULE[] (BETA_RULE
    (ISPECL [m1; m2; phi] PROD_MEASURE_SWAP_INTEGRAL)) in
  let m0' = rand(rator(lhand(lhand(concl swp))))
  and phi' = rand(lhand(lhand(concl swp))) in
  let w = mk_var("w",`:rsua_ad#rsua_gl`) in
  let fw = mk_icomb(`FST:C#D->C`,w) and sw = mk_icomb(`SND:C#D->D`,w) in
  let zs t = subst [t,`t:rsua_ad`]
   `ring_mat2 t (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
              (t:rsua_ad):rsua_gl` in
  let mm a b = list_mk_icomb "ring_matrix_mul"
                [`adele_ring (k:A ring)`; a; b] in
  let rn = `(rr:num->rsua_gl) n` in
  let tn' = mk_abs(w,nf(mk_comb(rsua_tm_h,mm (zs fw) (mm rn sw)))) in
  let hht = nf(vsubst [rsua_tm_h,`hh:rsua_gl->real`] rsua_tm_hhs) in
  let xty = `:rsua_ad#rsua_ad#rsua_ad#rsua_gl` in
  let kqt = nf(vsubst [rsua_tm_g0h,mk_var("gq",mk_fun_ty xty `:real`)]
               rsua_tm_kq) in
  let band = BETA_RULE(INST
    [rsua_tm_g0h,mk_var("gq",mk_fun_ty xty `:real`)]
    (SPEC_ALL RSUA_BAND)) in
  let ggs = BETA_RULE(INST [rsua_tm_h,`hf:rsua_gl->real`]
    (SPEC_ALL RSUA_GG_SCALE)) in
  let hsc = BETA_RULE(ISPECL [`k:A ring`; `t:rsua_ad`; rsua_tm_h]
    RSUA_HH_SCALE) in
  let cfx = BETA_RULE(INST [hht,`hh:rsua_gl->real`]
    (SPEC_ALL RSUA_CORE_FIXED)) in
  let hfc = BETA_RULE(SPEC_ALL RSUA_H_FACTS) in
  let jt = itg rsua_tm_mu kqt in
  let cjt = rmul `c:real` jt in
  let igg = rand(rand(snd(dest_forall(el 1 (conjuncts(rand(concl cfx))))))) in
  let gcl = subst [jt,igg] (rand(concl cfx)) in
  let gdt = mk_forall(`t:rsua_ad`,mk_imp(mk_conj
    (`(t:rsua_ad) IN dom`,ing rsua_tm_mu kqt),gcl)) in
  let tg = `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
            rsua_gl topology` in
  let gac = `group_carrier(general_linear_group(adele_ring (k:A ring))):
             rsua_gl->bool` in
  let mgf = vsubst [rsua_tm_mg,`mgv:rsua_gl measure_space`]
   `second_countable
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
       rsua_gl topology) /\
    sigma_finite_measure (mgv:rsua_gl measure_space) /\
    (!u. open_in (general_linear_topology (adele_ring k) (adele_topology k))
           u ==> u IN measure_sets mgv)` in
  let lo f = mk_icomb(mk_icomb(`(o):(D->E)->(C->D)->C->E`,
                               `lift:real->real^1`),f) in
  let cmap = mk_abs(w,mm (zs fw) (mm rn sw)) in
  let ton = REWRITE_RULE[] (BETA_RULE(ISPECL [m2; m1; tn'] PROD_TONELLI))
  and fub = REWRITE_RULE[] (BETA_RULE(ISPECL [m2; m1; tn']
              PROD_FUBINI_POS))
  and sec = REWRITE_RULE[] (BETA_RULE(ISPECL [m2; m1; tn']
              PROD_SECTION_INTEGRAL_MEASURABLE)) in
  let anlam = rand(el 5 (conjuncts(lhand(concl ton)))) in
  let flam = rand(lhand(snd(dest_forall(el 1 (conjuncts gcl))))) in
  let rmul0 tm = mk_binop `(<=):real->real->bool` `&0` tm in
  let su0 = BETA_RULE(ISPECL [m0'; mk_abs(`n:num`,tn'); `0..N`]
              MEASURE_REAL_INTEGRAL_SUM)
  and su2 = BETA_RULE(ISPECL [m2; mk_abs(`n:num`,anlam); `0..N`]
              MEASURE_REAL_INTEGRAL_SUM) in
  let snlam = rand(lhand(rand(concl su0)))
  and aslam = rand(lhand(rand(concl su2))) in
  let bb0 = rmul `c:real` (rmul rsua_tm_v1 (itg rsua_tm_mu rsua_tm_g0h)) in
  let mmc0 = REWRITE_RULE[] (BETA_RULE(ISPECL
    [m0'; mk_abs(`N:num`,snlam); bb0] MEASURE_MONOTONE_CONVERGENCE))
  and mmc2 = REWRITE_RULE[] (BETA_RULE(ISPECL
    [m2; mk_abs(`N:num`,aslam); bb0] MEASURE_MONOTONE_CONVERGENCE)) in
  let ssum = rand(rand(rand(concl su2))) in
  let cjlam = mk_abs(`t:rsua_ad`,cjt) in
  let gg0v = `gg0:rsua_ad#rsua_gl->real` in
  let phw = nf(mk_comb(phi',w)) in
  let f0 = lhand phw and famw = rand(rand(rand phw))
  and rows = rand(rator(rand(rand phw))) in
  let tnw = nf(mk_comb(tn',w)) in
  let tidt = mk_forall(`n:num`,mk_eq(tnw,
    rmul f0 (mk_comb(`drop:real^1->real`,
               nf(mk_comb(famw,`(rw:num->A#A) n`)))))) in
  let rowt = BETA_RULE(INST [rn,`rm:rsua_gl`; sw,`gx:rsua_gl`;
                             fw,`t:rsua_ad`] (SPEC_ALL RSUA_ROW_TERM)) in
  let seq2 = mk_abs(`N:num`,ssum)
  and seqf = mk_abs(`N:num`,
    mk_comb(mk_comb(`sum:(num->bool)->(num->real)->real`,`0..N`),flam)) in
  prove
   (list_mk_forall(sort Term.(<) (frees stmt),stmt),
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
      (zip labs (CONJUNCTS th))) THEN
    USE_THEN "slab" (STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
    rsua_use_tac []
     (ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsua_gl->bool`]
        GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
    DISCH_THEN(fun th -> LABEL_TAC "sg" (CONJUNCT1 th) THEN
                         ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
                         LABEL_TAC "fund" (el 4 (CONJUNCTS th))) THEN
    SUBGOAL_THEN
     (mk_forall(`n:num`,rsua_mk_in `(rr:num->rsua_gl) n` gac))
    (LABEL_TAC "rrc") THENL
     [GEN_TAC THEN USE_THEN "rrf" (MP_TAC o CONJUNCT1 o SPEC `n:num`) THEN
      USE_THEN "sg" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "nf" (LABEL_TAC "hg" o MATCH_MP RSUA_GL2_HAAR_SELECT) THEN
    USE_THEN "hg" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure] o
      el 3 o CONJUNCTS o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN mgf STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ c ==> a /\ b /\ c`) THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY];
        DISCH_TAC THEN MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC
         [`general_linear_group(adele_ring (k:A ring)):rsua_gl group`; tg] THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (rsua_mk_in `s0:rsua_gl->bool`
       (mk_icomb(`measure_sets:C measure_space->(C->bool)->bool`,
                 rsua_tm_mg)))
    ASSUME_TAC THENL
     [USE_THEN "fund" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [fundamental_domain]) THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_forall(`gx:rsua_gl`,mk_imp(`(gx:rsua_gl) IN s0`,
        rsua_mk_in `gx:rsua_gl` gac)))
    (LABEL_TAC "s0g") THENL
     [X_GEN_TAC `gx:rsua_gl` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(gx:rsua_gl) IN det_norm_slab (k:A ring) alpha beta`
      MP_TAC THENL
       [ASM_SMT_TAC[SUBSET]; SIMP_TAC[det_norm_slab; IN_ELIM_THM]];
      ALL_TAC] THEN
    rsua_use_tac [] (SPEC_ALL RSUA_FACTOR_FACTS) THEN STRIP_TAC THEN
    SUBGOAL_THEN `(dom:rsua_ad->bool) IN measure_sets mi` ASSUME_TAC THENL
     [USE_THEN "fd" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [fundamental_domain]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:rsua_ad. x IN dom ==> ring_unit (adele_ring (k:A ring)) x`
    (LABEL_TAC "du") THENL
     [X_GEN_TAC `x:rsua_ad` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:rsua_ad) IN topspace(idele_topology (k:A ring))`
      MP_TAC THENL
       [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET];
        ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_conj(mk_icomb(`sigma_finite_measure:C measure_space->bool`,m1),
              mk_icomb(`sigma_finite_measure:C measure_space->bool`,m2)))
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SIGMA_FINITE_MEASURE_RESTRICT]; ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_eq(mk_icomb(`measure_carrier:C measure_space->C->bool`,m2),
            `dom:rsua_ad->bool`))
    (LABEL_TAC "cm2") THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_eq(mk_icomb(`measure_carrier:C measure_space->C->bool`,m1),
            `s0:rsua_gl->bool`))
    (LABEL_TAC "cm1") THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
    rsua_mp_tac hfc THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hb")
      (CONJUNCTS_THEN2 (LABEL_TAC "hpos") (LABEL_TAC "hinv"))) THEN
    SUBGOAL_THEN (last(conjuncts(lhand(concl band))))
    (LABEL_TAC "g0pos") THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
      POP_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_CROSS_FST_SND]) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC IDELE_NORM_POS THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "du" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    rsua_mp_tac band THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1")
      (CONJUNCTS_THEN2 (LABEL_TAC "b2") (LABEL_TAC "b3"))) THEN
    SUBGOAL_THEN gdt (LABEL_TAC "good") THENL
     [X_GEN_TAC `t:rsua_ad` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (t:rsua_ad)`
      ASSUME_TAC THENL
       [USE_THEN "du" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      rsua_mp_tac ggs THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gi1") (LABEL_TAC "gi2")) THEN
      rsua_mp_tac hsc THEN STRIP_TAC THEN
      rsua_mp_tac cfx THEN
      USE_THEN "gi2" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_forall(`n:num`,el 2 (conjuncts(lhand(concl ton)))))
    (LABEL_TAC "tmeas") THENL
     [GEN_TAC THEN MATCH_MP_TAC PROD_RESTRICT_MEASURABLE_BOREL THEN
      MAP_EVERY EXISTS_TAC [`idele_topology (k:A ring)`; tg] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN (mk_eq(lo tn',
        mk_icomb(mk_icomb(`(o):(D->E)->(C->D)->C->E`,lo rsua_tm_h),cmap)))
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN EXISTS_TAC tg THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      SUBGOAL_THEN
       `continuous_map
         (prod_topology (idele_topology (k:A ring))
            (general_linear_topology (adele_ring k) (adele_topology k)),
          general_linear_topology (adele_ring k) (adele_topology k))
         (\w:rsua_ad#rsua_gl.
            group_mul (general_linear_group(adele_ring k))
              ((\w. ring_mat2 (FST w) (ring_0(adele_ring k))
                      (ring_0(adele_ring k)) (FST w)) w)
              ((\w. group_mul (general_linear_group(adele_ring k))
                      ((\w. (rr:num->rsua_gl) n) w) ((\w. SND w) w)) w))`
      MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
        ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING] THEN CONJ_TAC THENL
         [SUBGOAL_THEN
           `(\w:rsua_ad#rsua_gl.
               ring_mat2 (FST w) (ring_0(adele_ring (k:A ring)))
                 (ring_0(adele_ring k)) (FST w):rsua_gl) =
            (\t. ring_mat2 t (ring_0(adele_ring k))
                   (ring_0(adele_ring k)) t) o FST`
          SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
          MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
          EXISTS_TAC `idele_topology (k:A ring)` THEN
          ASM_SIMP_TAC[CONTINUOUS_MAP_FST; RSUA_SCALAR_CONTINUOUS];
          MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
          ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_CONST;
                       TOPSPACE_GENERAL_LINEAR_TOPOLOGY; CONTINUOUS_MAP_SND;
                       ETA_AX]];
        REWRITE_TAC[SV_GL_MUL]];
      ALL_TAC] THEN
    MAP_EVERY (fun tm -> UNDISCH_THEN tm (K ALL_TAC))
     [`measure_carrier (ma:rsua_ad measure_space) =
       topspace (adele_topology (k:A ring))`;
      `measure_carrier (mi:rsua_ad measure_space) =
       topspace (idele_topology (k:A ring))`;
      mk_eq(`measure_carrier (mK:rsua_gl measure_space)`,
            mk_icomb(`topspace:C topology->C->bool`,rsua_tm_kt))] THEN
    SUBGOAL_THEN
     (mk_forall(`n:num`,list_mk_conj
       [ing m2 anlam; ing m0' tn'; mk_eq(itg m0' tn',itg m2 anlam)]))
    (LABEL_TAC "tnf") THENL
     [X_GEN_TAC `n:num` THEN
      SUBGOAL_THEN (el 4 (conjuncts(lhand(concl ton)))) ASSUME_TAC THENL
       [USE_THEN "b1" (MATCH_MP_TAC o MATCH_MP
          (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
        X_GEN_TAC `t:rsua_ad` THEN
        USE_THEN "cm2" (fun th -> REWRITE_TAC[th]) THEN
        REPEAT DISCH_TAC THEN USE_THEN "good" (MP_TAC o SPEC `t:rsua_ad`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(ACCEPT_TAC o SPEC `n:num` o CONJUNCT1);
        ALL_TAC] THEN
      SUBGOAL_THEN (list_mk_icomb "measure_measurable" [m2; lo anlam])
      ASSUME_TAC THENL [rsua_mp_tac sec THEN SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN (ing m2 anlam) ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_DOMINATED_AE THEN
        EXISTS_TAC (mk_abs(`t:rsua_ad`,cjt)) THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [USE_THEN "b2" (fun th -> MP_TAC(SPEC `c:real`
            (MATCH_MP MEASURE_REAL_INTEGRAL_LMUL th))) THEN
          REWRITE_TAC[] THEN SIMP_TAC[];
          ALL_TAC] THEN
        USE_THEN "b1" (MATCH_MP_TAC o MATCH_MP
          (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
        X_GEN_TAC `t:rsua_ad` THEN
        USE_THEN "cm2" (fun th -> REWRITE_TAC[th]) THEN
        REPEAT DISCH_TAC THEN USE_THEN "good" (MP_TAC o SPEC `t:rsua_ad`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1")
          (CONJUNCTS_THEN2 (LABEL_TAC "s2") (K ALL_TAC))) THEN
        SUBGOAL_THEN
         (mk_forall(`n:num`,rmul0 (mk_comb(flam,`n:num`))))
        (LABEL_TAC "apos") THENL
         [GEN_TAC THEN REWRITE_TAC[] THEN
          MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        CONJ_TAC THENL
         [USE_THEN "apos" (MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[] THEN
          DISCH_THEN ACCEPT_TAC;
          MP_TAC(ISPECL [flam; cjt; `0..n`] SUM_POS_BOUND) THEN
          ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
          DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
          REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL] THEN
          DISCH_THEN ACCEPT_TAC];
        ALL_TAC] THEN
      rsua_mp_tac ton THEN DISCH_TAC THEN
      rsua_mp_tac fub THEN
      DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(GEN `N:num` su0) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; FORALL_AND_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "si0") (LABEL_TAC "sv0")) THEN
    MP_TAC(GEN `N:num` su2) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; FORALL_AND_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "si2") (LABEL_TAC "sv2")) THEN
    USE_THEN "b2" (fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[]
      (SPEC `c:real` (MATCH_MP MEASURE_REAL_INTEGRAL_LMUL th)))) THEN
    SUBGOAL_THEN
     (mk_forall(`N:num`,mk_binop `(<=):real->real->bool` ssum bb0))
    (LABEL_TAC "bd") THENL
     [X_GEN_TAC `N:num` THEN
      USE_THEN "sv2" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (itg m2 cjlam) THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[REAL_LE_REFL]] THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "b1" (MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
      X_GEN_TAC `t:rsua_ad` THEN
      USE_THEN "cm2" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT DISCH_TAC THEN USE_THEN "good" (MP_TAC o SPEC `t:rsua_ad`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o SPEC `N:num` o CONJUNCT1 o CONJUNCT2);
      ALL_TAC] THEN
    SUBGOAL_THEN (el 1 (conjuncts(lhand(concl mmc0)))) ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC w THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN X_GEN_TAC `N:num` THEN
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_LE_ADDR] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC mmc0 THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `gg0:rsua_ad#rsua_gl->real`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "g0ae") (LABEL_TAC "g0lim")))) THEN
    SUBGOAL_THEN (el 1 (conjuncts(lhand(concl mmc2)))) ASSUME_TAC THENL
     [USE_THEN "b1" (MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
      X_GEN_TAC `t:rsua_ad` THEN
      USE_THEN "cm2" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT DISCH_TAC THEN USE_THEN "good" (MP_TAC o SPEC `t:rsua_ad`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(LABEL_TAC "s1" o CONJUNCT1) THEN X_GEN_TAC `N:num` THEN
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_LE_ADDR] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC mmc2 THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g2:rsua_ad->real`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "g2ae") (LABEL_TAC "g2lim")))) THEN
    SUBGOAL_THEN (mk_eq(itg m0' gg0v,itg m2 `g2:rsua_ad->real`))
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
      EXISTS_TAC seq2 THEN ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_eq(itg m2 `g2:rsua_ad->real`,bb0)) ASSUME_TAC THENL
     [MP_TAC(ISPECL [m2; `g2:rsua_ad->real`; cjlam]
        MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
      ANTS_TAC THENL
       [USE_THEN "b1" (fun th1 -> USE_THEN "g2ae" (fun th2 ->
          MP_TAC(CONJ th1 th2))) THEN
        REWRITE_TAC[GSYM MEASURE_AE_AND] THEN
        DISCH_THEN(MATCH_MP_TAC o MATCH_MP
          (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
        X_GEN_TAC `t:rsua_ad` THEN
        USE_THEN "cm2" (fun th -> REWRITE_TAC[th]) THEN
        DISCH_TAC THEN STRIP_TAC THEN
        USE_THEN "good" (MP_TAC o SPEC `t:rsua_ad`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
        MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
        EXISTS_TAC seqf THEN ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (list_mk_icomb "measure_ae"
       [m0'; mk_abs(w,mk_eq(phw,mk_comb(gg0v,w)))])
    ASSUME_TAC THENL
     [USE_THEN "g0ae" (MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
      X_GEN_TAC w THEN REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS_FST_SND] THEN
      USE_THEN "cm2" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cm1" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      SUBGOAL_THEN
       (mk_conj(mk_comb(`ring_unit (adele_ring (k:A ring)):rsua_ad->bool`,fw),
                rsua_mk_in sw gac))
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "du" MATCH_MP_TAC; USE_THEN "s0g" MATCH_MP_TAC] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN tidt (LABEL_TAC "tid") THENL
       [X_GEN_TAC `n:num` THEN REWRITE_TAC[LIFT_DROP] THEN
        rsua_mp_tac rowt THEN
        USE_THEN "rrf" (fun th -> REWRITE_TAC[th]) THEN
        DISCH_THEN ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "tid" (fun th -> REWRITE_TAC[th; SUM_LMUL]) THEN
      ASM_CASES_TAC (mk_eq(f0,`&0`)) THENL
       [ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN DISCH_TAC THEN
        MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
        EXISTS_TAC `\n:num. &0` THEN
        ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; REALLIM_CONST];
        DISCH_THEN(MP_TAC o SPEC (mk_comb(`inv:real->real`,f0)) o
          MATCH_MP REALLIM_LMUL) THEN
        REWRITE_TAC[REAL_MUL_ASSOC] THEN
        SUBGOAL_THEN
         (mk_eq(rmul (mk_comb(`inv:real->real`,f0)) f0,`&1`))
        (fun th -> REWRITE_TAC[th; REAL_MUL_LID]) THENL
         [MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL
         [rows; `rw:num->A#A`; famw;
          rmul (mk_comb(`inv:real->real`,f0)) (mk_comb(gg0v,w))]
         FAMILY_SUM_REINDEX_REALLIM_POS) THEN
        ASM_REWRITE_TAC[] THEN
        ANTS_TAC THENL
         [REWRITE_TAC[LIFT_DROP] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC] THEN
        SUBGOAL_THEN
         (mk_eq(rmul f0 (mk_comb(`inv:real->real`,f0)),`&1`))
        (fun th -> REWRITE_TAC[th; REAL_MUL_LID]) THEN
        MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [m0'; phi'; gg0v]
      MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC swp THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[REAL_MUL_ASSOC]);;
(* ------------------------------------------------------------------------- *)
(* The idele norm is nonnegative on all pairs, units or not.                 *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_POS_LE = prove
 (`!(k:A ring) x. &0 <= idele_norm k x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[idele_norm] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  REWRITE_TAC[infinite_idele_norm; finite_idele_norm] THEN
  CONJ_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE_GEN THEN
  REWRITE_TAC[NORM_POS_LE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_ZPOW_LE THEN REWRITE_TAC[REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* The mirabolic unfolding (the statement of the interface): the Haar        *)
(* measure of the adeles and the integral basis are the two choices in the   *)
(* definition of cbd_box_measure, the constant is c * V1 * vol(box) with c   *)
(* the constant of the Iwasawa decomposition of the Haar measure of GL2 and  *)
(* V1 the measure of the norm band in the fundamental domain of the ideles.  *)
(* ------------------------------------------------------------------------- *)

let RS_MIRABOLIC_UNFOLD =
  let xty = `:rsua_ad#rsua_ad#rsua_ad#rsua_gl` in
  let p = mk_var("p",xty) in
  let rmul a b = mk_binop `( * ):real->real->real` a b in
  let oo g f = mk_icomb(mk_icomb(`(o):(D->E)->(C->D)->C->E`,g),f) in
  let lo f = oo `lift:real->real^1` f in
  let fst_ t = mk_icomb(`FST:C#D->C`,t)
  and snd_ t = mk_icomb(`SND:C#D->D`,t) in
  let rmt = rand(rand(concl(ISPEC `k:A ring` cbd_box_measure))) in
  let mas = lhand rmt and ws = rand(rand rmt) in
  let pv,cnd = dest_abs rsua_tm_g0h in
  let fzb = fst(snd(dest_cond cnd)) in
  let fz = mk_abs(pv,fzb) in
  let wtb,hb = dest_binop `( * ):real->real->real` fzb in
  let wtl = mk_abs(pv,wtb) and hl = mk_abs(pv,hb) in
  let tx = BETA_RULE(INST [fz,mk_var("fz",type_of fz)]
                          (SPEC_ALL RSUA_TRANSFER_X)) in
  let txh = conjuncts(lhand(concl tx)) in
  let mur = rand(rator(el 8 txh)) in
  let fi = rand(last(conjuncts(lhand rsua_tm_ac))) in
  let fib = rand(concl(BETA_CONV(mk_comb(fi,p)))) in
  let eqon = mk_forall(p,mk_imp
   (rsua_mk_in p (mk_icomb(`measure_carrier:C measure_space->C->bool`,mur)),
    mk_eq(fib,vsubst [p,pv] fzb))) in
  let eqi = BETA_RULE(ISPECL [mur; fi; fz] MEASURE_REAL_INTEGRAL_EQ_ON) in
  let vol =
    `measure_value (ma:rsua_ad measure_space) (adelic_box (k:A ring) w)` in
  let c0 = rmul (rmul `c:real` rsua_tm_v1) vol in
  let cr = SPEC_ALL RSUA_MIRABOLIC_CORE in
  let mul = BETA_RULE(ISPECL [rsua_tm_tmu; wtl; hl]
                             BOREL_MEASURABLE_MAP_LIFT_O_MUL) in
  let hl_eq = mk_eq(lo hl,oo (lo rsua_tm_h) rsua_tm_pi) in
  let nrm_eq = mk_eq(mk_abs(pv,rand wtb),
    oo (rator(rand wtb)) (mk_abs(pv,rand(rand wtb)))) in
  let x3 = fst_ p and u3 = fst_(snd_ p) and t3 = fst_(snd_(snd_ p))
  and v3 = snd_(snd_(snd_ p)) in
  let facts = list_mk_conj
   [rsua_mk_in x3 `ring_carrier(adele_ring (k:A ring))`;
    mk_comb(`ring_unit (adele_ring (k:A ring))`,t3);
    mk_comb(`ring_matrix (adele_ring (k:A ring)):rsua_gl->bool`,v3)] in
  let tg = `general_linear_topology (adele_ring (k:A ring))
              (adele_topology k):rsua_gl topology` in
  prove
   (rsua_tm_iface,
    CONV_TAC(DEPTH_CONV rsua_unpair_conv) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[cbd_box_measure] THEN
    ABBREV_TAC (mk_eq(`ma:rsua_ad measure_space`,mas)) THEN
    ABBREV_TAC (mk_eq(`w:num->A`,ws)) THEN
    SUBGOAL_THEN (el 2 (conjuncts rsua_tm_hyp)) ASSUME_TAC THENL
     [EXPAND_TAC "ma" THEN CONV_TAC SELECT_CONV THEN
      MATCH_MP_TAC ADELE_RING_HAAR_EXISTS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (rand rsua_tm_fd) ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN CONV_TAC SELECT_CONV THEN
      MATCH_MP_TAC RING_OF_INTEGERS_FREE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < alpha /\ alpha < beta` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_binop `(<):real->real->bool` `&0` rsua_tm_v1)
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `mi:rsua_ad measure_space`; `dom:rsua_ad->bool`;
        `inv(sqrt beta)`; `inv(sqrt alpha)`]
       IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [SUBGOAL_THEN `&0 < beta` ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `alpha:real` THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[REAL_LT_INV_EQ; SQRT_POS_LT];
          MATCH_MP_TAC REAL_LT_INV2 THEN
          ASM_SIMP_TAC[SQRT_POS_LT; SQRT_MONO_LT]];
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`; `ma:rsua_ad measure_space`]
      ADELIC_BOX_HAAR_MEASURE_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "vp") THEN
    SUBGOAL_THEN
     `adelic_box (k:A ring) w IN measure_sets (ma:rsua_ad measure_space) /\
      (dom:rsua_ad->bool) IN measure_sets mi`
    (CONJUNCTS_THEN2 (LABEL_TAC "bs") (LABEL_TAC "ds")) THENL
     [rsua_use_tac [] (SPEC_ALL RSUA_FACTOR_FACTS) THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`adele_topology (k:A ring)`;
                       `ma:rsua_ad measure_space`]
          BOREL_IN_IMP_MEASURE_SETS) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [fundamental_domain])];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `mi:rsua_ad measure_space`; `ma:rsua_ad measure_space`;
      `mK:rsua_gl measure_space`] RSUA_IWASAWA_PROD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` (fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN LABEL_TAC "iw" th)) THEN
    MP_TAC(ISPEC `k:A ring` RSUA_ROW_REPRESENTATIVES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `rw:num->A#A`
     (X_CHOOSE_THEN `rr:num->rsua_gl` (LABEL_TAC "rows"))) THEN
    EXISTS_TAC c0 THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`ft:rsua_gl->real`; `qr:rsua_ad#rsua_ad->real`] THEN
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "fq" (end_itlist CONJ (butlast ths)) THEN
      LABEL_TAC "int" (last ths)) THEN
    SUBGOAL_THEN (el 6 txh) (LABEL_TAC "fzb") THENL
     [rsua_use_tac [] (SPEC_ALL RSUA_MU_TOPOLOGY) THEN STRIP_TAC THEN
      MATCH_MP_TAC mul THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN CONJ_TAC THENL
         [SUBGOAL_THEN nrm_eq SUBST1_TAC THENL
           [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
          MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
          EXISTS_TAC `idele_topology (k:A ring)` THEN
          ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC CONTINUOUS_MAP_IDELE_NORM THEN ASM_REWRITE_TAC[];
          X_GEN_TAC p THEN
          REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; IN_CROSS_FST_SND] THEN
          MP_TAC(ISPEC `k:A ring` TOPSPACE_IDELE_TOPOLOGY) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
          STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
          MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]];
        SUBGOAL_THEN hl_eq SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
        EXISTS_TAC tg THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
          ASM_REWRITE_TAC[];
          rsua_mp_tac (SPEC_ALL RSUA_H_FACTS) THEN
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
        GEN_TAC THEN DISCH_TAC THEN
        REWRITE_TAC[REAL_LE_INV_EQ; IDELE_NORM_POS_LE] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 7 txh) (LABEL_TAC "fzp") THENL
     [GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_LE_INV_EQ; IDELE_NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN eqon (LABEL_TAC "eqon") THENL
     [rsua_use_tac [] (SPEC_ALL RSUA_HAAR_FACTS) THEN STRIP_TAC THEN
      X_GEN_TAC p THEN
      REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS_FST_SND] THEN
      USE_THEN "vp" (fun vp -> USE_THEN "bs" (fun bs -> USE_THEN "ds"
       (fun ds -> SIMP_TAC[MEASURE_SCALE_COMPONENTS; REAL_LT_INV_EQ;
                           RESTRICT_MEASURE; vp; bs; ds]))) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN facts STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MP_TAC(ISPECL [`ma:rsua_ad measure_space`;
                         `adelic_box (k:A ring) w`]
            MEASURE_SETS_SUBSET_CARRIER) THEN
          ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`mi:rsua_ad measure_space`; `dom:rsua_ad->bool`]
            MEASURE_SETS_SUBSET_CARRIER) THEN
          ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          FIRST_X_ASSUM(MP_TAC o SPEC v3 o GEN_REWRITE_RULE I [SUBSET]) THEN
          ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN SIMP_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; x3; u3; t3; v3]
        RSUA_PI_LOWER_ROW) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_MUL_AC];
      ALL_TAC] THEN
    rsua_mp_tac eqi THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "jeq")) THEN
    USE_THEN "int" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(LABEL_TAC "intz") THEN
    rsua_mp_tac tx THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0i") (LABEL_TAC "g0v")) THEN
    rsua_mp_tac cr THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[REAL_MUL_ASSOC]);;

remove_type_abbrev "rsua_ad";;
remove_type_abbrev "rsua_gl";;
the_interface := cbd_rs_unfold_saved_interface;;
type_invention_error := cbd_rs_unfold_saved_tie;;
