(* ========================================================================= *)
(* Adelic Poisson summation, first steps (adelic Fourier analysis).          *)
(* ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE: every adelic Schwartz-Bruhat function  *)
(* is integrable for any additive Haar measure on the adele ring of a number *)
(* field.                                                                    *)
(* ADELIC_PURE_TENSOR_INTEGRABLE_ON_BOX_INFSUM: for an enumeration R of k,   *)
(* the sum over k of the translates f(t + r) (taken where the norms are      *)
(* summable, else 0) is integrable on the adelic box, stated for the whole   *)
(* Schwartz-Bruhat space. The helpers are local AP_* lets.                   *)
(* ADELIC_PURE_TENSOR_PRINCIPAL_SUMMABLE: for an adelic pure tensor f on the *)
(* adele ring of a number field k and an injective enumeration E of k, the   *)
(* norms of f at the principal adeles of E n are summable over n (a common   *)
(* denominator d of the finite support reduces the sum to translates over    *)
(* the integers of k, which MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE        *)
(* bounds). The helpers are local APS_* lets.                                *)
(* ADELIC_BOX_REAL_INTEGRAL_MUL_ADD_PERIODIC:                                *)
(* for a measurable k-periodic function h >= 0 on                            *)
(* the adele ring of a number field k, a nonzero a in k and an adele u0, x   *)
(* -> h(a x + u0) is integrable on the adelic box exactly when h is, with    *)
(* the same integral (for any additive Haar measure). The helpers are local  *)
(* lets: copies of the ACM_* lets of ADELIC_BOX_COND_INTEGRAL_MUL_ADELE_MAP  *)
(* and two BMP_* lets (translation by u0).                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 16 theorems of this file are kept.  *)

needs "FLT/fundomain.ml";;
needs "FLT/adelic_box.ml";;
needs "FLT/adelicschwartz.ml";;
needs "FLT/adelichaar.ml";;
needs "FLT/adelicfourier.ml";;

(* ------------------------------------------------------------------------- *)
(* Integrability of adelic Schwartz-Bruhat functions.                        *)
(* ------------------------------------------------------------------------- *)

let ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE =
  let AP_MIXED_DECAY = prove
   (`!(k:A ring) g n.
       number_field k /\ mixed_schwartz k g
       ==> ?C. &0 <= C /\
               !x R. x IN ring_carrier(mixed_space_ring k) /\ &0 <= R /\
                     ((?v. v IN real_infinite_places k /\ R <= abs(FST x v)) \/
                      (?v. v IN complex_infinite_places k /\
                           R <= norm(SND x v)))
                     ==> R pow n * norm(g x) <= C`,
    REPEAT GEN_TAC THEN REWRITE_TAC[mixed_schwartz] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
     `d:(((A->real)->real)#((A->real)->complex))list->
        ((A->real)->real)#((A->real)->complex)->complex` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`[]:(((A->real)->real)#((A->real)->complex))list`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:(A->real)->real`) THEN
    SUBGOAL_THEN `FINITE(real_infinite_places (k:A ring)) /\
                  FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET];
      ALL_TAC] THEN
    EXISTS_TAC `sum (real_infinite_places (k:A ring) UNION
                     complex_infinite_places k) (\v. abs((b:(A->real)->real)
                       v))` THEN
    ASM_SIMP_TAC[SUM_POS_LE; REAL_ABS_POS; FINITE_UNION] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((b:(A->real)->real) v)` THEN
    (CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`{v:A->real}`;
        `real_infinite_places (k:A ring) UNION complex_infinite_places k`;
        `\v. abs((b:(A->real)->real) v)`] SUM_SUBSET_SIMPLE) THEN
      ASM_SIMP_TAC[FINITE_UNION; SUM_SING; REAL_ABS_POS; SING_SUBSET;
        IN_UNION]])
    THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs(FST (x:((A->real)->real)#((A->real)->complex)) v) pow n *
                  norm((g:((A->real)->real)#((A->real)->complex)->complex) x)`
                    THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(b:(A->real)->real) v` THEN
        REWRITE_TAC[REAL_ABS_LE] THEN ASM_SMT_TAC[]];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(SND (x:((A->real)->real)#((A->real)->complex)) v) pow n *
                  norm((g:((A->real)->real)#((A->real)->complex)->complex) x)`
                    THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(b:(A->real)->real) v` THEN
        REWRITE_TAC[REAL_ABS_LE] THEN ASM_SMT_TAC[]]]) in

  let AP_LINE_BOUND = prove
   (`!(f:real^1->real^2) f' b.
       (!t. (f has_vector_derivative f' t) (at t)) /\ (!t. norm(f' t) <= b)
       ==> !s t. norm(f t - f s) <= b * norm(t - s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:real^1->real^2`; `\t h. drop h % (f':real^1->real^2) t`;
                   `(:real^1)`; `b:real`] DIFFERENTIABLE_BOUND) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[GSYM has_vector_derivative];
        X_GEN_TAC `t:real^1` THEN
        MP_TAC(ISPEC `\h:real^1. drop h % (f':real^1->real^2) t` ONORM) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN BETA_TAC THEN
          REWRITE_TAC[NORM_MUL; NORM_REAL; GSYM drop] THEN
          GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]];
      DISCH_THEN(fun th -> REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC th)]) in

  let AP_MIXED_LINE = prove
   (`!(k:A ring) (d:(((A->real)->real)#((A->real)->complex))list->
                    ((A->real)->real)#((A->real)->complex)->complex) e x b.
       (!l e x. e IN ring_carrier(mixed_space_ring k) /\
                x IN ring_carrier(mixed_space_ring k)
                ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                                 (\v. FST x v + drop t * FST e v),
                               RESTRICTION (complex_infinite_places k)
                                 (\v. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
       e IN ring_carrier(mixed_space_ring k) /\
       x IN ring_carrier(mixed_space_ring k) /\
       (!z. z IN ring_carrier(mixed_space_ring k) ==> norm(d [e] z) <= b)
       ==> !t. norm(d [] (RESTRICTION (real_infinite_places k)
                            (\v. FST x v + t * FST e v),
                          RESTRICTION (complex_infinite_places k)
                            (\v. SND x v + Cx t * SND e v)) - d [] x)
               <= b * abs t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `P = \t. (RESTRICTION (real_infinite_places k)
                 (\v. FST (x:((A->real)->real)#((A->real)->complex)) v +
                      t * FST (e:((A->real)->real)#((A->real)->complex)) v),
               RESTRICTION (complex_infinite_places k)
                 (\v. SND x v + Cx t * SND e v))` THEN
    SUBGOAL_THEN `!t. (P:real->((A->real)->real)#((A->real)->complex)) t IN
                      ring_carrier(mixed_space_ring k)` ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN
      REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                    IN_ELIM_THM;
                  IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(P:real->((A->real)->real)#((A->real)->complex)) (&0) = x`
    ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN
      REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; COMPLEX_MUL_LZERO;
                  COMPLEX_ADD_RID; ETA_AX] THEN
      UNDISCH_TAC `(x:((A->real)->real)#((A->real)->complex)) IN
                   ring_carrier(mixed_space_ring k)` THEN
      SPEC_TAC(`x:((A->real)->real)#((A->real)->complex)`,
               `x:((A->real)->real)#((A->real)->complex)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
      REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                    IN_ELIM_THM;
                  IN_UNIV] THEN
      SIMP_TAC[RESTRICTION_FIXPOINT; IN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t0. ((\t. (d:(((A->real)->real)#((A->real)->complex))list->
                   ((A->real)->real)#((A->real)->complex)->complex) []
                     ((P:real->((A->real)->real)#((A->real)->complex))
                        (drop t))) has_vector_derivative
            d [e] (P(drop t0))) (at t0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `t0:real^1` THEN
      MP_TAC(ISPECL
       [`\t:real^1. t - t0`;
        `\s:real^1. (d:(((A->real)->real)#((A->real)->complex))list->
                   ((A->real)->real)#((A->real)->complex)->complex) []
                     ((P:real->((A->real)->real)#((A->real)->complex))
                           (drop t0 + drop s)):complex`;
        `vec 1:real^1`;
        `(d:(((A->real)->real)#((A->real)->complex))list->
                   ((A->real)->real)#((A->real)->complex)->complex) [e]
        ((P:real->((A->real)->real)#((A->real)->complex)) (drop t0)):complex`;
        `t0:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
      REWRITE_TAC[o_DEF; DROP_SUB; VECTOR_SUB_REFL; DROP_VEC; VECTOR_MUL_LID;
                  REAL_SUB_ADD2] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\t:real^1. t`; `vec 1:real^1`; `\t:real^1. t0:real^1`;
                       `vec 0:real^1`; `at(t0:real^1)`]
               HAS_VECTOR_DERIVATIVE_SUB) THEN
        BETA_TAC THEN
        REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST;
                    VECTOR_SUB_RZERO];
        FIRST_ASSUM(MP_TAC o SPECL
         [`[]:(((A->real)->real)#((A->real)->complex))list`;
          `e:((A->real)->real)#((A->real)->complex)`;
          `(P:real->((A->real)->real)#((A->real)->complex))(drop t0)`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC
          THEN
        ABS_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "P" THEN
        REWRITE_TAC[FST; SND; PAIR_EQ; RESTRICTION_EXTENSION] THEN
        SIMP_TAC[RESTRICTION; CX_ADD] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
        (REAL_ARITH_TAC ORELSE CONV_TAC COMPLEX_RING)];
      ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN
    MP_TAC(ISPECL
     [`\t:real^1. (d:(((A->real)->real)#((A->real)->complex))list->
                   ((A->real)->real)#((A->real)->complex)->complex) []
                     ((P:real->((A->real)->real)#((A->real)->complex))
                         (drop t)):complex`;
      `\t:real^1. (d:(((A->real)->real)#((A->real)->complex))list->
                   ((A->real)->real)#((A->real)->complex)->complex) [e]
                     ((P:real->((A->real)->real)#((A->real)->complex))
                          (drop t)):complex`; `b:real`] AP_LINE_BOUND) THEN
    BETA_TAC THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`vec 0:real^1`; `lift t`]) THEN
    ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC; VECTOR_SUB_RZERO; NORM_LIFT] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[]) in

  let AP_MIXED_STEP = prove
   (`!(k:A ring)
     (d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
       real)->complex)->complex)) B w0 w1 v.
       (!l e x. e IN ring_carrier(mixed_space_ring k) /\
                x IN ring_carrier(mixed_space_ring k)
                ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                                 (\v. FST x v + drop t * FST e v),
                               RESTRICTION (complex_infinite_places k)
                                 (\v. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
       (!l v x. x IN ring_carrier(mixed_space_ring k) /\
                (v IN real_infinite_places k \/ v IN complex_infinite_places k)
                ==> norm(d l x) <= B l v) /\
       w0 IN ring_carrier(mixed_space_ring k) /\ w1 IN
         ring_carrier(mixed_space_ring k) /\
       (v IN real_infinite_places k \/ v IN complex_infinite_places k) /\
       (!u. ~(u = v) ==> FST w1 u = FST w0 u /\ SND w1 u = SND w0 u)
       ==> norm(d [] w1 - d [] w0) <=
           B [(RESTRICTION (real_infinite_places k) (\u. if u = v then &1 else
             &0),
              RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))] v * abs(FST
                w1 v - FST w0 v) +
           B [(RESTRICTION (real_infinite_places k) (\u. &0),
              RESTRICTION (complex_infinite_places k) (\u. if u = v then Cx(&1)
                else Cx(&0)))] v * abs(Re(SND w1 v - SND w0 v)) +
           B [(RESTRICTION (real_infinite_places k) (\u. &0),
              RESTRICTION (complex_infinite_places k) (\u. if u = v then ii else
                Cx(&0)))] v * abs(Im(SND w1 v - SND w0 v))`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ABBREV_TAC `e1:((A->real)->real)#((A->real)->complex) = (RESTRICTION
      (real_infinite_places k) (\u. if u = v then &1 else &0),
              RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))` THEN
    ABBREV_TAC `e2:((A->real)->real)#((A->real)->complex) = (RESTRICTION
      (real_infinite_places k) (\u. &0),
              RESTRICTION (complex_infinite_places k) (\u. if u = v then Cx(&1)
                else Cx(&0)))` THEN
    ABBREV_TAC `e3:((A->real)->real)#((A->real)->complex) = (RESTRICTION
      (real_infinite_places k) (\u. &0),
              RESTRICTION (complex_infinite_places k) (\u. if u = v then ii else
                Cx(&0)))` THEN
    ABBREV_TAC `u1:((A->real)->real)#((A->real)->complex) = (RESTRICTION
      (real_infinite_places k) (\u. FST
        (w0:((A->real)->real)#((A->real)->complex)) u + (FST
          (w1:((A->real)->real)#((A->real)->complex)) v - FST
            (w0:((A->real)->real)#((A->real)->complex)) v) * FST
              (e1:((A->real)->real)#((A->real)->complex)) u),
    RESTRICTION (complex_infinite_places k) (\u. SND
      (w0:((A->real)->real)#((A->real)->complex)) u + Cx(FST
        (w1:((A->real)->real)#((A->real)->complex)) v - FST
          (w0:((A->real)->real)#((A->real)->complex)) v) * SND
            (e1:((A->real)->real)#((A->real)->complex)) u))` THEN
    ABBREV_TAC `u2:((A->real)->real)#((A->real)->complex) = (RESTRICTION
      (real_infinite_places k) (\u. FST
        (u1:((A->real)->real)#((A->real)->complex)) u + (Re(SND
          (w1:((A->real)->real)#((A->real)->complex)) v - SND
            (w0:((A->real)->real)#((A->real)->complex)) v)) * FST
              (e2:((A->real)->real)#((A->real)->complex)) u),
    RESTRICTION (complex_infinite_places k) (\u. SND
      (u1:((A->real)->real)#((A->real)->complex)) u + Cx(Re(SND
        (w1:((A->real)->real)#((A->real)->complex)) v - SND
          (w0:((A->real)->real)#((A->real)->complex)) v)) * SND
            (e2:((A->real)->real)#((A->real)->complex)) u))` THEN
    ABBREV_TAC `u3:((A->real)->real)#((A->real)->complex) = (RESTRICTION
      (real_infinite_places k) (\u. FST
        (u2:((A->real)->real)#((A->real)->complex)) u + (Im(SND
          (w1:((A->real)->real)#((A->real)->complex)) v - SND
            (w0:((A->real)->real)#((A->real)->complex)) v)) * FST
              (e3:((A->real)->real)#((A->real)->complex)) u),
    RESTRICTION (complex_infinite_places k) (\u. SND
      (u2:((A->real)->real)#((A->real)->complex)) u + Cx(Im(SND
        (w1:((A->real)->real)#((A->real)->complex)) v - SND
          (w0:((A->real)->real)#((A->real)->complex)) v)) * SND
            (e3:((A->real)->real)#((A->real)->complex)) u))` THEN
    SUBGOAL_THEN `(e1:((A->real)->real)#((A->real)->complex)) IN
      ring_carrier(mixed_space_ring k) /\
        (e2:((A->real)->real)#((A->real)->complex)) IN
          ring_carrier(mixed_space_ring k) /\
                  (e3:((A->real)->real)#((A->real)->complex)) IN
                    ring_carrier(mixed_space_ring k) /\
                      (u1:((A->real)->real)#((A->real)->complex)) IN
                        ring_carrier(mixed_space_ring k) /\
                  (u2:((A->real)->real)#((A->real)->complex)) IN
                    ring_carrier(mixed_space_ring k) /\
                      (u3:((A->real)->real)#((A->real)->complex)) IN
                        ring_carrier(mixed_space_ring k)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["e1";"e2";"e3";"u1";"u2";"u3"] THEN
      REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                    IN_ELIM_THM;
                  IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u3:((A->real)->real)#((A->real)->complex)) = w1`
      SUBST_ALL_TAC THENL
     [UNDISCH_TAC `(w1:((A->real)->real)#((A->real)->complex)) IN
       ring_carrier(mixed_space_ring k)` THEN
      UNDISCH_TAC `!u. ~(u = v) ==> FST
        (w1:((A->real)->real)#((A->real)->complex)) u = FST
          (w0:((A->real)->real)#((A->real)->complex)) u /\
                                    SND w1 u = SND w0 u` THEN
      MAP_EVERY EXPAND_TAC ["u3";"u2";"u1";"e1";"e2";"e3"] THEN
      SPEC_TAC(`w1:((A->real)->real)#((A->real)->complex)`,`w1:((A->real)->
        real)#((A->real)->complex)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
      REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                    IN_ELIM_THM;
                  IN_UNIV] THEN
      MAP_EVERY X_GEN_TAC [`y1:(A->real)->real`; `y2:(A->real)->complex`] THEN
      REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN SIMP_TAC[RESTRICTION] THEN
      X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
      ASM_CASES_TAC `u:A->real = v` THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_CX;
                  IM_MUL_CX; RE_II; IM_II; RE_SUB; IM_SUB] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
        real)->complex)->complex))`;
          `e1:((A->real)->real)#((A->real)->complex)`;
            `w0:((A->real)->real)#((A->real)->complex)`;
                   `(B:(((A->real)->real)#((A->real)->complex))list->(A->real)->
                     real) [e1] v`] AP_MIXED_LINE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `FST
      (w1:((A->real)->real)#((A->real)->complex)) v - FST
        (w0:((A->real)->real)#((A->real)->complex)) v`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
        real)->complex)->complex))`;
          `e2:((A->real)->real)#((A->real)->complex)`;
            `u1:((A->real)->real)#((A->real)->complex)`;
                   `(B:(((A->real)->real)#((A->real)->complex))list->(A->real)->
                     real) [e2] v`] AP_MIXED_LINE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Re(SND
      (w1:((A->real)->real)#((A->real)->complex)) v - SND
        (w0:((A->real)->real)#((A->real)->complex)) v)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
        real)->complex)->complex))`;
          `e3:((A->real)->real)#((A->real)->complex)`;
            `u2:((A->real)->real)#((A->real)->complex)`;
                   `(B:(((A->real)->real)#((A->real)->complex))list->(A->real)->
                     real) [e3] v`] AP_MIXED_LINE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Im(SND
      (w1:((A->real)->real)#((A->real)->complex)) v - SND
        (w0:((A->real)->real)#((A->real)->complex)) v)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SMT_TAC[NORM_ARITH
     `!a b c x:real^2 w y z.
        norm(a - x) <= w /\ norm(b - a) <= y /\ norm(c - b) <= z
        ==> norm(c - x) <= w + y + z`]) in

  let AP_MIXED_COORD_INDUCT = prove
   (`!(k:A ring)
     (d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
       real)->complex)->complex))
         (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
      (x1:(A->real)->real) (x2:(A->real)->complex) y1 y2.
       (!l e x. e IN ring_carrier(mixed_space_ring k) /\
                x IN ring_carrier(mixed_space_ring k)
                ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                                 (\v. FST x v + drop t * FST e v),
                               RESTRICTION (complex_infinite_places k)
                                 (\v. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
       (!l v x. x IN ring_carrier(mixed_space_ring k) /\
                (v IN real_infinite_places k \/ v IN complex_infinite_places k)
                ==> norm(d l x) <= B l v) /\
       x1 IN EXTENSIONAL(real_infinite_places k) /\ x2 IN
         EXTENSIONAL(complex_infinite_places k) /\
       y1 IN EXTENSIONAL(real_infinite_places k) /\ y2 IN
         EXTENSIONAL(complex_infinite_places k)
       ==> !s. FINITE s
               ==> s SUBSET (real_infinite_places k UNION
                 complex_infinite_places k)
               ==> norm(d [] (RESTRICTION (real_infinite_places k) (\u. if u IN
                 s then y1 u else x1 u),
           RESTRICTION (complex_infinite_places k) (\u. if u IN s then y2 u else
             x2 u)) - d [] (x1,x2)) <=
                   sum s (\v. B [(RESTRICTION (real_infinite_places k) (\u. if u
                     = v then &1 else &0),
                 RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))] v *
                   abs(y1 v - x1 v) +
               B [(RESTRICTION (real_infinite_places k) (\u. &0),
                 RESTRICTION (complex_infinite_places k) (\u. if u = v then
                   Cx(&1) else Cx(&0)))] v * abs(Re(y2 v - x2 v)) +
               B [(RESTRICTION (real_infinite_places k) (\u. &0),
                 RESTRICTION (complex_infinite_places k) (\u. if u = v then ii
                   else Cx(&0)))] v * abs(Im(y2 v - x2 v)))`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; SUM_CLAUSES; ETA_AX] THEN
      ASM_SIMP_TAC[MESON[RESTRICTION_FIXPOINT]
       `!s (f:B->C). f IN EXTENSIONAL s ==> RESTRICTION s f = f`] THEN
      REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; REAL_LE_REFL];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`v:A->real`; `s:(A->real)->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SUM_CLAUSES] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
        real)->complex)->complex))`;
          `(B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))`;
      `(RESTRICTION (real_infinite_places (k:A ring)) (\u. if u IN
        (s:(A->real)->bool) then (y1:(A->real)->real) u else x1 u),
           RESTRICTION (complex_infinite_places k) (\u. if u IN
             (s:(A->real)->bool) then (y2:(A->real)->complex) u else x2 u))`;
      `(RESTRICTION (real_infinite_places (k:A ring)) (\u. if u IN (v INSERT
        (s:(A->real)->bool)) then (y1:(A->real)->real) u else x1 u),
           RESTRICTION (complex_infinite_places k) (\u. if u IN (v INSERT
             (s:(A->real)->bool)) then (y2:(A->real)->complex) u else x2 u))`;
               `v:A->real`] AP_MIXED_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
         REAL_RING_CLAUSES;
                   COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                     IN_ELIM_THM;
                   IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
          REAL_RING_CLAUSES;
                   COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                     IN_ELIM_THM;
                   IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        ASM_REWRITE_TAC[GSYM IN_UNION];
        X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[FST; SND; RESTRICTION; IN_INSERT]];
      ALL_TAC] THEN
    REWRITE_TAC[FST; SND; RESTRICTION; IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_EXTENSIONAL]) THEN
    SUBGOAL_THEN `(if v IN real_infinite_places k then (y1:(A->real)->real) v
      else ARB) -
                  (if v IN real_infinite_places k then x1 v else ARB) = y1 v -
                    x1 v /\
                  (if v IN complex_infinite_places k then
                    (y2:(A->real)->complex) v else ARB) -
                  (if v IN complex_infinite_places k then x2 v else ARB) = y2 v
                    - x2 v`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SMT_TAC[NORM_ARITH
     `!a b c:real^2 p q. norm(c - b) <= p /\ norm(b - a) <= q
                         ==> norm(c - a) <= p + q`]) in

  let AP_MIXED_COORD = prove
   (`!(k:A ring) g.
       number_field k /\ mixed_schwartz k g
       ==> ?b1 b2 b3.
             !x y. x IN ring_carrier(mixed_space_ring k) /\ y IN
               ring_carrier(mixed_space_ring k)
                   ==> norm(g y - g x) <=
                       sum (real_infinite_places k UNION complex_infinite_places
                         k)
                        (\v. b1 v * abs(FST y v - FST x v) +
                             b2 v * abs(Re(SND y v - SND x v)) +
                             b3 v * abs(Im(SND y v - SND x v)))`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[mixed_schwartz] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
        real)->complex)->complex))` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
      FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `!l v. ?b. !x. x IN ring_carrier(mixed_space_ring k) /\
                      (v IN real_infinite_places k \/ v IN
                        complex_infinite_places k)
                      ==>
                        norm((d:((((A->real)->real)#((A->real)->complex))list->
                          ((A->real)->real)#((A->real)->complex)->complex)) l x)
                            <= b`
    MP_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:(((A->real)->real)#((A->real)->complex))list`;
       `v:A->real`] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`l:(((A->real)->real)#((A->real)->complex))list`; `0`; `v:A->real`])
          THEN
      REWRITE_TAC[real_pow; REAL_MUL_LID] THEN MESON_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC
        `(B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))`)]
          THEN
    MAP_EVERY EXISTS_TAC
     [`\v:A->real.
       (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
         [(RESTRICTION (real_infinite_places k) (\u. if u = v then &1 else &0),
                   RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))] v`;
      `\v:A->real.
        (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
          [(RESTRICTION (real_infinite_places k) (\u. &0),
                   RESTRICTION (complex_infinite_places k) (\u. if u = v then
                     Cx(&1) else Cx(&0)))] v`;
      `\v:A->real.
        (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
          [(RESTRICTION (real_infinite_places k) (\u. &0),
                   RESTRICTION (complex_infinite_places k) (\u. if u = v then ii
                     else Cx(&0)))] v`] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`x1:(A->real)->real`; `x2:(A->real)->complex`;
                         `y1:(A->real)->real`; `y2:(A->real)->complex`] THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product; IN_ELIM_THM;
                IN_UNIV] THEN
    DISCH_THEN(MAP_EVERY (ASSUME_TAC o ONCE_REWRITE_RULE[GSYM IN]) o
               CONJUNCTS) THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
        real)->complex)->complex))`;
          `(B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))`;
                   `x1:(A->real)->real`; `x2:(A->real)->complex`;
                   `y1:(A->real)->real`; `y2:(A->real)->complex`]
           AP_MIXED_COORD_INDUCT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `real_infinite_places (k:A ring) UNION complex_infinite_places k`) THEN
    ASM_REWRITE_TAC[FINITE_UNION; SUBSET_REFL] THEN
    (SUBGOAL_THEN
      `(RESTRICTION (real_infinite_places (k:A ring))
         (\u. if u IN real_infinite_places k UNION complex_infinite_places k
              then (y1:(A->real)->real) u else x1 u),
        RESTRICTION (complex_infinite_places k)
         (\u. if u IN real_infinite_places k UNION complex_infinite_places k
              then (y2:(A->real)->complex) u else x2 u)) = (y1,y2)`
      (fun th -> REWRITE_TAC[th]) THEN
     REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
     MATCH_MP_TAC(SMT[RESTRICTION_UNIQUE; IN]
      `!(s:B->bool) (f:B->C) g.
         g IN EXTENSIONAL s /\ (!x. x IN s ==> f x = g x)
         ==> RESTRICTION s f = g`) THEN
     ASM_SIMP_TAC[IN_UNION])) in

  let AP_PROJ_CONT = prove
   (`!(s:K->bool) (top:A topology) v.
       ARB IN topspace top
       ==> continuous_map (product_topology s (\v. top),top) (\z. z v)`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `(v:K) IN s` THENL
     [MP_TAC(ISPECL [`(\v:K. top:A topology)`; `s:K->bool`; `v:K`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `(\z:K->A. ARB:A)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
      REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM;
                  REWRITE_RULE[IN] IN_EXTENSIONAL] THEN
      ASM_MESON_TAC[IN]]) in

  let AP_MIXED_CONTINUOUS = prove
   (`!(k:A ring) (g:((A->real)->real)#((A->real)->complex)->complex).
       number_field k /\ mixed_schwartz k g
       ==> continuous_map (mixed_space_topology k,euclidean) g`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP AP_MIXED_COORD) THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:(A->real)->real`
     (X_CHOOSE_THEN `b2:(A->real)->real`
      (X_CHOOSE_THEN `b3:(A->real)->real` ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `FINITE(real_infinite_places(k:A ring) UNION complex_infinite_places k)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES; FINITE_UNION;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:A->real. continuous_map (mixed_space_topology k,euclideanreal)
         (\y:((A->real)->real)#((A->real)->complex). FST y v)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(\y:((A->real)->real)#((A->real)->complex). FST y v) =
                    (\z. z v) o FST` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `product_topology (real_infinite_places(k:A ring)) (\v. euclideanreal)`
         THEN
      REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_FST] THEN
      MATCH_MP_TAC AP_PROJ_CONT THEN REWRITE_TAC[TOPSPACE_EUCLIDEANREAL;
        IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:A->real. continuous_map (mixed_space_topology k,euclidean)
         (\y:((A->real)->real)#((A->real)->complex). SND y v)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(\y:((A->real)->real)#((A->real)->complex). SND y v) =
                    (\z. z v) o SND` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `product_topology (complex_infinite_places(k:A ring))
          (\v. (euclidean:(complex)topology))` THEN
      REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_SND] THEN
      MATCH_MP_TAC AP_PROJ_CONT THEN REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:A->real x:((A->real)->real)#((A->real)->complex).
        continuous_map (mixed_space_topology k,euclideanreal)
          (\y. (SND y v - SND x v)$1) /\
        continuous_map (mixed_space_topology k,euclideanreal)
          (\y. (SND y v - SND x v)$2)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN `continuous_map (mixed_space_topology k,euclidean)
         (\y:((A->real)->real)#((A->real)->complex).
            SND y v - SND (x:((A->real)->real)#((A->real)->complex)) v)`
      MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
        ALL_TAC] THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:((A->real)->real)#((A->real)->complex).
        continuous_map (mixed_space_topology k,euclideanreal)
         (\y. sum (real_infinite_places k UNION complex_infinite_places k)
               (\v. b1 v * abs(FST y v - FST x v) +
                    b2 v * abs(Re(SND y v - SND x v)) +
                    b3 v * abs(Im(SND y v - SND x v))))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[RE_DEF; IM_DEF] THEN
      REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC) THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
    REWRITE_TAC[MBALL_EUCLIDEAN; IN_BALL; TOPSPACE_INFINITE_ADELE_MIXED_SPACE]
      THEN
    X_GEN_TAC `x:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    EXISTS_TAC
     `{y | y IN ring_carrier(mixed_space_ring k) /\
           sum (real_infinite_places k UNION complex_infinite_places k)
               (\v. b1 v * abs(FST y v - FST x v) +
                    b2 v * abs(Re(SND y v - SND
                      (x:((A->real)->real)#((A->real)->complex)) v)) +
                    b3 v * abs(Im(SND y v - SND x v))) < r}` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:((A->real)->real)#((A->real)->complex)`)
       THEN
      REWRITE_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT;
                  TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
      SMT_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM; REAL_SUB_REFL; COMPLEX_SUB_REFL; RE_CX;
        IM_CX;
                      REAL_ABS_NUM; REAL_MUL_RZERO; REAL_ADD_LID; SUM_0];
      REWRITE_TAC[IN_ELIM_THM; dist] THEN
      X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN STRIP_TAC THEN
      ONCE_REWRITE_TAC[NORM_SUB] THEN POP_ASSUM MP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> b < r ==> a < r`) THEN
      ASM_SIMP_TAC[]]) in

  let AP_POW_DECAY_ARITH = prove
   (`!(M:real) a C0 C1 n.
       &0 <= M /\ &0 <= a /\ a <= C0 /\ M pow n * a <= C1 /\ &0 <= C1
       ==> (&1 + M) pow n * a <= &2 pow n * (C0 + C1)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&2 * max (&1) M) pow n * (a:real)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_MUL; GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
      ASM_CASES_TAC `(M:real) <= &1` THENL
       [ASM_SIMP_TAC[REAL_ARITH `(M:real) <= &1 ==> max (&1) M = &1`;
         REAL_POW_ONE] THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_ARITH `~((M:real) <= &1) ==> max (&1) M = M`] THEN
        ASM_REAL_ARITH_TAC]]) in

  let AP_MIXED_SUP_DECAY = prove
   (`!(k:A ring) (g:((A->real)->real)#((A->real)->complex)->complex) n.
       number_field k /\ mixed_schwartz k g
       ==> ?C. !y. y IN topspace(mixed_space_topology k)
                   ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k}
                     UNION
                                 {norm(SND y w) | w IN complex_infinite_places
                                   k}))
                       pow n * norm(g y) <= C`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
    ASM_CASES_TAC
     `real_infinite_places(k:A ring) = {} /\ complex_infinite_places k = {}`
       THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
      ASM_REWRITE_TAC[SIMPLE_IMAGE; IMAGE_CLAUSES; UNION_EMPTY] THEN
      EXISTS_TAC `(&1 + sup {}) pow n *
                  norm((g:((A->real)->real)#((A->real)->complex)->complex)
                         ((\v:A->real. ARB:real),(\v:A->real. ARB:complex)))`
                           THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`y1:(A->real)->real`; `y2:(A->real)->complex`] THEN
      ASM_REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                      cartesian_product; IN_ELIM_THM; NOT_IN_EMPTY;
                      REWRITE_RULE[IN] IN_EXTENSIONAL;
                      REWRITE_RULE[IN] NOT_IN_EMPTY] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `y1 = (\v:A->real. ARB:real) /\ y2 = (\v:A->real.
        ARB:complex)`
       (fun th -> REWRITE_TAC[th; REAL_LE_REFL]) THEN
      ASM_REWRITE_TAC[FUN_EQ_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(real_infinite_places(k:A ring)) /\ FINITE(complex_infinite_places
       k)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `g:((A->real)->real)#((A->real)->complex)->complex`; `0`]
                  AP_MIXED_DECAY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
      "d0"))) THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `g:((A->real)->real)#((A->real)->complex)->complex`; `n:num`]
                  AP_MIXED_DECAY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
      "d1"))) THEN
    EXISTS_TAC `&2 pow n * (C0 + C1:real)` THEN
    X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `{abs(FST (y:((A->real)->real)#((A->real)->complex)) v) |
                   v IN real_infinite_places (k:A ring)} UNION
                  {norm(SND y w) | w IN complex_infinite_places k}` SUP_FINITE)
                    THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_UNION; FINITE_IMAGE; EMPTY_UNION;
                   IMAGE_EQ_EMPTY];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    STRIP_TAC THEN MATCH_MP_TAC AP_POW_DECAY_ARITH THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN CONJ_TAC THENL
     [(USE_THEN "d0" (MP_TAC o SPECL
        [`y:((A->real)->real)#((A->real)->complex)`; `&0:real`]) THEN
       REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE] THEN
       ASM_SMT_TAC[]);
      (USE_THEN "d1" MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
       ASM_MESON_TAC[REAL_LE_REFL]);
      (USE_THEN "d0" (MP_TAC o SPECL
        [`y:((A->real)->real)#((A->real)->complex)`; `&0:real`]) THEN
       REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE] THEN
       ASM_SMT_TAC[]);
      (USE_THEN "d1" MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
       ASM_MESON_TAC[REAL_LE_REFL])]) in

  let AP_CINT_EQ_ON = prove
   (`!m (f:A->complex) g.
       (!x. x IN measure_carrier m ==> f x = g x) /\ measure_integrable m g
       ==> measure_integrable m f`,
    REWRITE_TAC[measure_integrable] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x. (f:A->complex) x$i`;
                   `\x. (g:A->complex) x$i`] MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ASM_SIMP_TAC[]) in

  let AP_CINT_ADD = prove
   (`!m (f:A->complex) g.
       measure_integrable m f /\ measure_integrable m g
       ==> measure_integrable m (\x. f x + g x)`,
    REWRITE_TAC[measure_integrable; VECTOR_ADD_COMPONENT] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ADD]) in

  let AP_CINT_CMUL = prove
   (`!m (f:A->complex) c.
       measure_integrable m f ==> measure_integrable m (\x. c * f x)`,
    REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; complex_mul; RE; IM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUB; MEASURE_REAL_INTEGRAL_ADD;
                 MEASURE_REAL_INTEGRAL_LMUL]) in

  let AP_PURE_TENSOR_INTEGRABLE = prove
   (`!(k:A ring) m f.
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       adelic_pure_tensor k f
       ==> measure_integrable m f`,
    REPEAT GEN_TAC THEN REWRITE_TAC[adelic_pure_tensor] THEN STRIP_TAC THEN
    MATCH_MP_TAC AP_CINT_EQ_ON THEN
    EXISTS_TAC
     `\x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool).
        (g:((A->real)->real)#((A->real)->complex)->complex)
          (mixed_space_map k (FST x)) *
        (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)(SND x)`
          THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `measure_carrier m = ring_carrier(adele_ring(k:A ring))`
       SUBST1_TAC THENL
       [ASM_SMT_TAC[haar_measure; radon_measure; TOPSPACE_ADELE_TOPOLOGY];
        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `g:((A->real)->real)#((A->real)->complex)->complex`;
                   `CARD(real_infinite_places(k:A ring)) +
                    2 * CARD(complex_infinite_places k) + 1`]
                  AP_MIXED_SUP_DECAY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
    MATCH_MP_TAC ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT THEN
    EXISTS_TAC `CARD(real_infinite_places(k:A ring)) +
                2 * CARD(complex_infinite_places k) + 1` THEN
    EXISTS_TAC `C:real` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[schwartz_bruhat]) THEN
    ASM_SIMP_TAC[AP_MIXED_CONTINUOUS] THEN ARITH_TAC) in

  prove
   (`!(k:A ring) m f.
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       f IN adelic_schwartz_bruhat k
       ==> measure_integrable m f`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
        THEN
    SPEC_TAC(`f:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`,
             `f:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`) THEN
    REWRITE_TAC[IN] THEN
    MATCH_MP_TAC(REWRITE_RULE[IN] ADELIC_SCHWARTZ_BRUHAT_INDUCT) THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[AP_PURE_TENSOR_INTEGRABLE];
      REWRITE_TAC[measure_integrable; GSYM COMPLEX_VEC_0; VEC_COMPONENT;
                  MEASURE_REAL_INTEGRAL_ZERO];
      MESON_TAC[AP_CINT_ADD];
      MESON_TAC[AP_CINT_CMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Haar measure of the adelic box and periodization over the box:            *)
(* a scaled Haar measure is Haar; some Haar                                  *)
(* measure gives the box measure 1; integrating the sum of the k-translates  *)
(* of an integrable f over the box gives the integral of f.                  *)
(* ------------------------------------------------------------------------- *)

(* A Haar measure scaled by a positive constant is a Haar measure.           *)
let HAAR_MEASURE_SCALE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (c:real).
     haar_measure G top m /\ &0 < c
     ==> haar_measure G top (measure_scale c m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((c:real) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "O") (LABEL_TAC "I")))))) THEN
  SUBGOAL_THEN
   `!s. measure_null (measure_scale c m) s <=>
        measure_null (m:A measure_space) s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[measure_null; MEASURE_SCALE_COMPONENTS; REAL_ENTIRE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:A->A) u.
      (!x. x IN measure_carrier m ==> f x IN u)
      ==> pushforward_measure f u (measure_scale c m) =
          measure_scale c (pushforward_measure f u m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; PUSHFORWARD_MEASURE] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[haar_measure] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[radon_measure] THEN
     ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "O" (MP_TAC o SPECL [`s:A->bool`; `(e:real) / c`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `c * (measure_value (m:A measure_space) s + e / c)` THEN
      ASM_SIMP_TAC[REAL_LT_LMUL; REAL_LE_REFL;
                   REAL_FIELD `~((c:real) = &0) ==> c * (a + e / c) = c * a +
                     e`];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "I" (MP_TAC o SPECL [`u:A->bool`; `(b:real) / c`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
         ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
        ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:A->bool` THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `b / c < measure_value (m:A measure_space) k` THEN
        ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC]];
    REWRITE_TAC[left_invariant_measure] THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; GROUP_MUL]]);;

(* Some Haar measure on the adeles gives the adelic box measure one.         *)
let ADELIC_BOX_HAAR_MEASURE_NORMALIZED =
  let ADB_BOUND = prove
   (`!(k:A ring) (w:num->A) (z:(A->complex)->complex) (g:A->complex).
       z IN infinite_adele_box k w /\ g IN complex_embeddings k
       ==> norm(z g) <=
           sum {i | i < extension_degree (subfield_generated k {},k) I}
               (\i. norm(g(w i)))`,
    REWRITE_TAC[infinite_adele_box; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_NORM_MUL;
                COMPLEX_NORM_CX] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC) in
  let ADB_COMPACT = prove
   (`!(k:A ring) (w:num->A).
       number_field k
       ==> ?K. compact_in (adele_topology k) K /\ adelic_box k w SUBSET K`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `R = sum (complex_embeddings (k:A ring))
       (\g. sum {i | i < extension_degree (subfield_generated k {},k) I}
                (\i. norm((g:A->complex)((w:num->A) i))))` THEN
    EXISTS_TAC
     `{z | z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
           !g. g IN complex_embeddings k ==> norm(z g) <= (R:real)} CROSS
      integral_finite_adeles(ring_of_integers (k:A ring))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN
      REPEAT DISJ2_TAC THEN REWRITE_TAC[COMPACT_IN_INFINITE_ADELE_BOX] THEN
      MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                   RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      ALL_TAC] THEN
    REWRITE_TAC[adelic_box; SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                FST; SND] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [infinite_adele_box])
         THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      EXPAND_TAC "R" THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum {i | i < extension_degree (subfield_generated (k:A ring)
                                         {},k) I}
            (\i. norm((g:A->complex)((w:num->A) i)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ADB_BOUND THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`{g:A->complex}`; `complex_embeddings (k:A ring)`;
          `\g:A->complex.
             sum {i | i < extension_degree (subfield_generated (k:A ring)
                                              {},k) I}
                 (\i. norm(g((w:num->A) i)))`] SUM_SUBSET_SIMPLE) THEN
        ASM_SIMP_TAC[SUM_SING; FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET;
                     EMPTY_SUBSET;
                     SUM_POS_LE; FINITE_NUMSEG_LT; NORM_POS_LE]]]) in
  let ADB_POS = prove
   (`!(k:A ring) (w:num->A) m.
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m
       ==> adelic_box k w IN measure_finite m /\
           &0 < measure_value m (adelic_box k w)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN `adelic_box (k:A ring) w SUBSET ring_carrier(adele_ring k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[adelic_box; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `adelic_box (k:A ring) w IN measure_finite m` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `w:num->A`] ADB_COMPACT) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[MEASURE_FINITE_SUBSET; BOREL_IN_ADELIC_BOX];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      COUNTABLE_FIELD_OF_FRACTIONS) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; COUNTABLE_RING_OF_INTEGERS]
        THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `ring_carrier (k:A ring)` COUNTABLE_AS_IMAGE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    ANTS_TAC THENL [MESON_TAC[RING_0]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `R:num->A`) THEN
    REWRITE_TAC[REAL_LT_LE; MEASURE_VALUE_POS] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    UNDISCH_TAC
     `~measure_null m (group_carrier(ring_additive_group(adele_ring
                                      (k:A ring))))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `UNIONS {left_coset (ring_additive_group(adele_ring (k:A ring)))
               (ring_neg (adele_ring k) (adele_map k ((R:num->A) n)))
               (adelic_box k w) | n IN (:num)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `n:num` THEN
      REWRITE_TAC[measure_null] THEN
      SUBGOAL_THEN
       `adele_map k ((R:num->A) n) IN ring_carrier(adele_ring (k:A ring))`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE; RING_ADDITIVE_GROUP;
                   RING_NEG];
      ALL_TAC] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET; UNIONS_GSPEC; IN_ELIM_THM;
                IN_UNIV] THEN
    X_GEN_TAC
     `x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
    THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
     `x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     ADELIC_BOX_UNIQUE_TRANSLATE) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `?n. (R:num->A) n = y` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `n:num` THEN
    REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY;
                RING_ADDITIVE_GROUP] THEN
    EXISTS_TAC `ring_neg (adele_ring k) (adele_map k ((R:num->A) n))` THEN
    EXISTS_TAC `ring_add (adele_ring k) (adele_map k ((R:num->A) n)) x` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `adele_map k (y:A) IN ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG; RING_ADD_LZERO]) in
  prove
   (`!(k:A ring) (w:num->A).
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w
       ==> ?m. haar_measure (ring_additive_group(adele_ring k))
                            (adele_topology k) m /\
               adelic_box k w IN measure_finite m /\
               measure_value m (adelic_box k w) = &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` ADELE_RING_HAAR_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC
     `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
        measure_space`) THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
     `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
        measure_space`] ADB_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC
     `measure_scale (inv(measure_value m (adelic_box (k:A ring) w))) m` THEN
    ASM_SIMP_TAC[HAAR_MEASURE_SCALE; REAL_LT_INV; MEASURE_SCALE_COMPONENTS;
                 REAL_MUL_LINV; REAL_LT_IMP_NZ]);;

(* Periodization: for an enumeration R of k and integrable f, the sum over   *)
(* xi in k of f(t + xi) (zero where not absolutely summable)                 *)
(* is integrable on the adelic box, with integral the integral of f.         *)
let ADELIC_BOX_INTEGRAL_PERIODIZATION =
  let AP_HAAR_FACTS = prove
   (`!(k:A ring) m.
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m
       ==> measure_carrier m = ring_carrier(adele_ring k) /\
           (!s. borel_in (adele_topology k) s ==> s IN measure_sets m) /\
           group_action (ring_additive_group(adele_ring k)) (measure_carrier m)
                        (ring_add (adele_ring k)) /\
           (!z. z IN group_carrier(ring_additive_group(adele_ring k))
                ==> pushforward_measure (ring_add (adele_ring k) z)
                                        (measure_carrier m) m = m)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[haar_measure; radon_measure; left_invariant_measure] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace(adele_topology(k:A ring)) = ring_carrier(adele_ring
      k)`
     SUBST_ALL_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPEC `ring_additive_group(adele_ring(k:A ring))`
      GROUP_ACTION_GROUP_TRANSLATION) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP]) in
  let AP_FD_GROUP_HYPS = prove
   (`!(k:A ring) (R:num->A).
       number_field k /\ IMAGE R (:num) = ring_carrier k /\
       (!i j. R i = R j ==> i = j)
       ==> IMAGE (adele_map k) (ring_carrier k) subgroup_of
             ring_additive_group(adele_ring k) /\
           {ring_0 (adele_ring k)} subgroup_of ring_additive_group(adele_ring k)
             /\
           {ring_0 (adele_ring k)} SUBSET IMAGE (adele_map k) (ring_carrier k)
             /\
           COUNTABLE (IMAGE (adele_map k) (ring_carrier k)) /\
           (!i. i IN from 0
                ==> ring_neg (adele_ring k) (adele_map k (R i)) IN
                    IMAGE (adele_map k) (ring_carrier k)) /\
           (!z. z IN IMAGE (adele_map k) (ring_carrier k)
                ==> ?!i. i IN from 0 /\
                         group_mul (ring_additive_group(adele_ring k))
                          (group_inv (ring_additive_group(adele_ring k))
                            (ring_neg (adele_ring k) (adele_map k (R i)))) z IN
                         {ring_0 (adele_ring k)})`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rinj"))) THEN
    MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) THEN
    SUBGOAL_THEN `(!i. (R:num->A) i IN ring_carrier k) /\
                  (!x:A. x IN ring_carrier k ==> ?i. R i = x)`
     STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (R:num->A) (:num) = ring_carrier k` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN ring_carrier k
                  ==> adele_map k x IN ring_carrier(adele_ring k)` ASSUME_TAC
                    THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
       THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_NEG) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_IMP_SUBGROUP_ADDITIVE THEN
      MP_TAC(ISPECL [`k:A ring`; `adele_ring(k:A ring)`; `adele_map(k:A ring)`]
        SUBRING_RING_IMAGE) THEN
      REWRITE_TAC[ring_image] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_SING;
                  NOT_IN_EMPTY] THEN
      SIMP_TAC[RING_0; RING_NEG_0; RING_ADD_LZERO];
      REWRITE_TAC[SUBSET; IN_SING; NOT_IN_EMPTY;
                  IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      EXISTS_TAC `ring_0 (k:A ring)` THEN ASM_REWRITE_TAC[RING_0];
      MATCH_MP_TAC COUNTABLE_IMAGE THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> lhand(concl th) = `IMAGE (R:num->A) (:num)`)) THEN
      SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE];
      REWRITE_TAC[IN_IMAGE] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      EXISTS_TAC `ring_neg k ((R:num->A) i)` THEN
      ASM_SIMP_TAC[RING_NEG];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_SING; NOT_IN_EMPTY; IN_FROM; LE_0] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_NEG_NEG] THEN
    SUBGOAL_THEN `!i. ring_add (adele_ring k) (adele_map k ((R:num->A) i))
                      (adele_map k y) = ring_0 (adele_ring k) <=>
                      ring_neg k (R i) = y`
     (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `i:num` THEN
      SUBGOAL_THEN `ring_add (adele_ring k) (adele_map k ((R:num->A) i))
                      (adele_map k y) = adele_map k (ring_add k (R i) y) /\
                    ring_0 (adele_ring k) = adele_map k (ring_0 k)`
       (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `(R:num->A) i`; `y:A`] RING_ADD_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EQ_TAC THENL
       [DISCH_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[RING_0] THEN ASM_SIMP_TAC[RING_ADD];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `?i. (R:num->A) i = ring_neg k y` (X_CHOOSE_TAC `i:num`)
       THENL
       [FIRST_ASSUM(MATCH_MP_TAC o
          check (is_exists o rand o snd o strip_forall o concl)) THEN
        ASM_SIMP_TAC[RING_NEG];
        ALL_TAC] THEN
      EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[RING_NEG_NEG];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      USE_THEN "rinj" MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `(R:num->A) i`] RING_NEG_NEG) THEN
      MP_TAC(ISPECL [`k:A ring`; `(R:num->A) j`] RING_NEG_NEG) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]) in
  let AP_FD_BOX_UNIONS = prove
   (`!(k:A ring) m (w:num->A) (R:num->A).
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w /\
       IMAGE R (:num) = ring_carrier k
       ==> fundamental_domain (IMAGE (adele_map k) (ring_carrier k))
                              (ring_add (adele_ring k)) m (adelic_box k w) /\
           UNIONS {IMAGE (ring_add (adele_ring k)
                           (group_inv (ring_additive_group(adele_ring k))
                             (ring_neg (adele_ring k) (adele_map k (R i)))))
                         (adelic_box k w) | i IN from 0} = measure_carrier m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP AP_HAAR_FACTS) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ADELIC_BOX_FUNDAMENTAL_DOMAIN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x:A. x IN ring_carrier k
                  ==> adele_map k x IN ring_carrier(adele_ring k)` ASSUME_TAC
                    THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
       THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_NEG) THEN
    SUBGOAL_THEN `!i. (R:num->A) i IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (R:num->A) (:num) = ring_carrier k` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; UNIONS_GSPEC; IN_FROM; LE_0] THEN
    ASM_SIMP_TAC[RING_NEG_NEG] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC
      `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)` THEN
    EQ_TAC THENL
     [REWRITE_TAC[adelic_box; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
      `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`]
      ADELIC_BOX_UNIQUE_TRANSLATE) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `?i. (R:num->A) i = ring_neg k y` (X_CHOOSE_TAC `i:num`) THENL
     [UNDISCH_TAC `IMAGE (R:num->A) (:num) = ring_carrier k` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_neg k (y:A)`) THEN
      ASM_SIMP_TAC[RING_NEG] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `i:num` THEN
    EXISTS_TAC `ring_add (adele_ring k) (adele_map k y)
      (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))` THEN
    ASM_SIMP_TAC[RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG; RING_ADD_LZERO]) in
  let ABI_FD_REAL_EQ = prove
   (`!(k:A ring) m (w:num->A) (R:num->A)
      (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)
         ->real).
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w /\
       IMAGE R (:num) = ring_carrier k /\ (!i j. R i = R j ==> i = j) /\
       measure_measurable m (lift o u) /\
       (!x. x IN ring_carrier(adele_ring k) ==> &0 <= u x) /\
       measure_real_integrable m u
       ==> measure_ae (restrict_measure m (adelic_box k w))
             (\x. real_summable (from 0)
                    (\n. u (ring_add (adele_ring k) (adele_map k (R n)) x))) /\
           measure_real_integrable (restrict_measure m (adelic_box k w))
             (\x. real_infsum (from 0)
                    (\n. u (ring_add (adele_ring k) (adele_map k (R n)) x))) /\
           measure_real_integral (restrict_measure m (adelic_box k w))
             (\x. real_infsum (from 0)
                    (\n. u (ring_add (adele_ring k) (adele_map k (R n)) x))) =
           measure_real_integral m u`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP AP_HAAR_FACTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `R:num->A`] AP_FD_GROUP_HYPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))measure_space`;
                   `w:num->A`; `R:num->A`] AP_FD_BOX_UNIONS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_real_integrable
                   (restrict_measure m (ring_carrier(adele_ring(k:A ring)))) u
                       /\
                  measure_real_integral
                   (restrict_measure m (ring_carrier(adele_ring(k:A ring)))) u =
                  measure_real_integral m u`
     STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        fst(dest_const(fst(strip_comb(lhand(concl th))))) = "measure_carrier"))
          THEN
      MP_TAC(ISPECL
        [`m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))measure_space`;
                     `measure_carrier(m:(((A->complex)->complex)#((A->bool)->
                       (num->A->bool)#(num->A->bool)->bool))measure_space)`;
                     `u:((A->complex)->complex)#((A->bool)->(num->A->
                       bool)#(num->A->bool)->bool)->real`]
        MEASURE_REAL_INTEGRAL_RESTRICT) THEN
      REWRITE_TAC[MEASURE_SETS_CARRIER] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL
        [`m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))measure_space`;
        `\x. if x IN measure_carrier m then
          (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
            bool)->real) x else &0`;
        `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)->real`]
        MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      SIMP_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN ring_carrier k
                  ==> adele_map k x IN ring_carrier(adele_ring k)` ASSUME_TAC
                    THENL
     [MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
      ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN
      SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. group_inv (ring_additive_group(adele_ring k))
                        (ring_neg (adele_ring k) (adele_map k ((R:num->A) n))) =
                      adele_map k (R n)` ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      MATCH_MP_TAC RING_NEG_NEG THEN FIRST_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `IMAGE (R:num->A) (:num) = ring_carrier k` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`ring_additive_group(adele_ring(k:A ring))`; `ring_add(adele_ring(k:A
       ring))`;
      `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))measure_space`;
      `IMAGE (adele_map k) (ring_carrier(k:A ring))`; `{ring_0(adele_ring(k:A
        ring))}`;
      `adelic_box (k:A ring) w`; `from 0`;
      `\i. ring_neg (adele_ring k) (adele_map k ((R:num->A) i))`]
     FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ))
       THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)->real`
      o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[]) in
  let AP_CINT_NORM_PARTS = prove
   (`!m (f:A->complex).
       measure_integrable m f
       ==> measure_measurable m f /\
           measure_real_integrable m (\x. norm(f x)) /\
           (!j. 1 <= j /\ j <= 2
                ==> measure_real_integrable m
                      (\x. inv(&2) * (abs(f x$j) + f x$j)) /\
                    measure_real_integrable m
                      (\x. inv(&2) * (abs(f x$j) - f x$j)))`,
    REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(LABEL_TAC "ci") THEN
    SUBGOAL_THEN `!j. 1 <= j /\ j <= 2
                      ==> measure_real_integrable m (\x. abs((f:A->complex)
                        x$j))`
     ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x. (f:A->complex) x$j`]
        MEASURE_REAL_INTEGRABLE_ABS_EQ) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable m (f:A->complex)` ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_2] THEN
      REPEAT STRIP_TAC THEN
      USE_THEN "ci" (MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE o
        C MP (CONJ (ASSUME `1 <= i`) (ASSUME `i <= 2`)) o SPEC `i:num`) THEN
      REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; MEASURE_REAL_INTEGRAL_ADD;
                 MEASURE_REAL_INTEGRAL_SUB] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x. norm((f:A->complex) x)`;
                   `\x. abs((f:A->complex) x$1) + abs(f x$2)`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `p ==> (p ==> q /\ r) ==> q`) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ADD; ARITH; NORM_POS_LE] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `lift o (\x. norm((f:A->complex) x)) = (\y. lift(norm y)) o
       f`
       SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_SIMP_TAC[CONTINUOUS_LIFT_NORM_COMPOSE; CONTINUOUS_AT_ID];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `(f:A->complex) x` COMPLEX_NORM_LE_RE_IM) THEN
      REWRITE_TAC[RE_DEF; IM_DEF]]) in
  let AP_SERIES_PARTS = prove
   (`!s (h:num->complex) j.
       real_summable s (\n. norm(h n)) /\ 1 <= j /\ j <= 2
       ==> summable s h /\
           real_summable s (\n. inv(&2) * (abs(h n$j) + h n$j)) /\
           real_summable s (\n. inv(&2) * (abs(h n$j) - h n$j)) /\
           infsum s h$j =
           real_infsum s (\n. inv(&2) * (abs(h n$j) + h n$j)) -
           real_infsum s (\n. inv(&2) * (abs(h n$j) - h n$j))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `summable s (h:num->complex)` ASSUME_TAC THENL
     [REWRITE_TAC[summable] THEN MATCH_MP_TAC SERIES_COMPARISON THEN
      EXISTS_TAC `\n. norm((h:num->complex) n)` THEN
      REWRITE_TAC[REAL_LE_REFL] THEN
      FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[REAL_SUMMABLE; summable]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `real_summable s (\n. inv(&2) * (abs((h:num->complex) n$j) + h n$j)) /\
      real_summable s (\n. inv(&2) * (abs(h n$j) - h n$j))`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
      EXISTS_TAC `\n. norm((h:num->complex) n)` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`(h:num->complex) n`; `j:num`] COMPONENT_LE_NORM) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `infsum s (h:num->complex)$j = real_infsum s (\n. h n$j)`
     SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
      REWRITE_TAC[REAL_SUMS; o_DEF] THEN MATCH_MP_TAC SERIES_COMPONENT THEN
      ASM_REWRITE_TAC[SUMS_INFSUM; DIMINDEX_2];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
    SUBGOAL_THEN
     `(\n. (h:num->complex) n$j) =
      (\n. inv(&2) * (abs(h n$j) + h n$j) - inv(&2) * (abs(h n$j) - h n$j))`
     SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC]
       THEN
    MATCH_MP_TAC REAL_SERIES_SUB THEN ASM_REWRITE_TAC[REAL_SUMS_INFSUM]) in
  prove
   (`!(k:A ring) m (w:num->A) (R:num->A) (f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w /\
       IMAGE R (:num) = ring_carrier k /\ (!i j. R i = R j ==> i = j) /\
       measure_integrable m f
       ==> measure_integrable (restrict_measure m (adelic_box k w))
            (\t. if real_summable (from 0)
                 (\n. norm((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                        (ring_add (adele_ring k) t (adele_map k ((R:num->A)
                            n)))))
            then infsum (from 0) (\n. f(ring_add (adele_ring k) t (adele_map k
                ((R:num->A) n))))
            else Cx(&0)) /\
           measure_integral (restrict_measure m (adelic_box k w))
            (\t. if real_summable (from 0)
                 (\n. norm((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                        (ring_add (adele_ring k) t (adele_map k ((R:num->A)
                            n)))))
            then infsum (from 0) (\n. f(ring_add (adele_ring k) t (adele_map k
                ((R:num->A) n))))
            else Cx(&0)) =
           measure_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP AP_HAAR_FACTS) THEN
    SUBGOAL_THEN `adelic_box (k:A ring) w IN measure_sets m` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP AP_CINT_NORM_PARTS) THEN
    SUBGOAL_THEN `!x:A. x IN ring_carrier k
                  ==> adele_map k x IN ring_carrier(adele_ring k)` ASSUME_TAC
    THENL
     [MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
      ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN
      SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. (R:num->A) i IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (R:num->A) (:num) = ring_carrier k` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`restrict_measure m (adelic_box (k:A ring) w)`;
      `\t. if real_summable (from 0)
                 (\n. norm((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                        (ring_add (adele_ring k) t (adele_map k ((R:num->A)
                            n)))))
            then infsum (from 0) (\n. f(ring_add (adele_ring k) t (adele_map k
                ((R:num->A) n))))
            else Cx(&0)`;
      `\t. if real_summable (from 0)
                 (\n. norm((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                        (ring_add (adele_ring k) (adele_map k ((R:num->A) n))
                            t)))
            then infsum (from 0) (\n. f(ring_add (adele_ring k) (adele_map k
                ((R:num->A) n)) t))
            else Cx(&0)`]
     MEASURE_INTEGRAL_EQ_ON)) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
            `adelic_box (k:A ring) w`]
        RESTRICT_MEASURE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])
          THEN
      REWRITE_TAC[adelic_box; IN_ELIM_THM] THEN
      X_GEN_TAC `x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
      SUBGOAL_THEN `!n. ring_add (adele_ring k) x (adele_map k ((R:num->A) n)) =
                        ring_add (adele_ring k) (adele_map k ((R:num->A) n)) x`
       (fun th -> REWRITE_TAC[th]) THEN
      GEN_TAC THEN MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    SUBGOAL_THEN
     `!j. 1 <= j /\ j <= 2
          ==> measure_real_integrable (restrict_measure m (adelic_box k w))
               (\x. (\t. if real_summable (from 0)
                 (\n. norm((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                        (ring_add (adele_ring k) (adele_map k ((R:num->A) n))
                            t)))
            then infsum (from 0) (\n. f(ring_add (adele_ring k) (adele_map k
                ((R:num->A) n)) t))
            else Cx(&0)) x$j) /\
              measure_real_integral (restrict_measure m (adelic_box k w))
               (\x. (\t. if real_summable (from 0)
                 (\n. norm((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                        (ring_add (adele_ring k) (adele_map k ((R:num->A) n))
                            t)))
            then infsum (from 0) (\n. f(ring_add (adele_ring k) (adele_map k
                ((R:num->A) n)) t))
            else Cx(&0)) x$j) =
              measure_real_integral m (\x. f x$j)`
    (ASSUME_TAC o BETA_RULE) THENL
     [X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
            `w:num->A`; `R:num->A`;
        `\x. norm((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x)`]
            ABI_FD_REAL_EQ) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[NORM_POS_LE; MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "aen") (K ALL_TAC)) THEN
      MP_TAC(ISPECL [`k:A ring`; `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
            `w:num->A`; `R:num->A`;
        `\x. inv(&2) * (abs((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x$j) + f
            x$j)`] ABI_FD_REAL_EQ) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE;
                   REAL_ARITH `!a. &0 <= inv(&2) * (abs a + a)`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
            `w:num->A`; `R:num->A`;
        `\x. inv(&2) * (abs((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x$j) - f
            x$j)`] ABI_FD_REAL_EQ) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE;
                   REAL_ARITH `!a. &0 <= inv(&2) * (abs a - a)`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_AE_EQ]
       `!m f g (c:real). measure_real_integrable m f /\
                measure_ae m (\x:B. f x = g x) /\ measure_real_integral m f = c
                ==> measure_real_integrable m (g:B->real) /\
                    measure_real_integral m g = c`) THEN
      EXISTS_TAC
       `\x. real_infsum (from 0)
            (\n. inv(&2) * (abs((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
               (ring_add (adele_ring k) (adele_map k ((R:num->A) n)) x)$j) +
                   f(ring_add (adele_ring k) (adele_map k ((R:num->A) n))
                       x)$j)) -
          real_infsum (from 0)
            (\n. inv(&2) * (abs((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
               (ring_add (adele_ring k) (adele_map k ((R:num->A) n)) x)$j) -
                   f(ring_add (adele_ring k) (adele_map k ((R:num->A) n))
                       x)$j))` THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUB];
        USE_THEN "aen" (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
            MEASURE_AE_MONO))
          THEN
        DISCH_THEN MATCH_MP_TAC THEN BETA_TAC THEN
        X_GEN_TAC `x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
            ASM_REWRITE_TAC[] THEN
        MP_TAC(BETA_RULE(ISPECL [`from 0`; `\n. (f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
            (ring_add (adele_ring k) (adele_map k ((R:num->A) n)) x)`; `j:num`]
          AP_SERIES_PARTS)) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUB] THEN
        MP_TAC(ISPECL [`m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`; `\x.
            inv(&2) * (abs((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x$j) + f
            x$j)`;
                       `\x. inv(&2) * (abs((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x$j) - f
            x$j)`] MEASURE_REAL_INTEGRAL_SUB) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN GEN_TAC THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable (restrict_measure m (adelic_box (k:A ring) w))
       (\t. if real_summable (from 0)
                 (\n. norm((f:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                        (ring_add (adele_ring k) (adele_map k ((R:num->A) n))
                            t)))
            then infsum (from 0) (\n. f(ring_add (adele_ring k) (adele_map k
                ((R:num->A) n)) t))
            else Cx(&0))`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_integral] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2]);;

(* ------------------------------------------------------------------------- *)
(* Adelic boxes: box integrals under multiplication by k (for a Haar         *)
(* measure m, a nonzero a in k and a k-periodic f, f(a * x) and f have       *)
(* the same integral for the conditional measure of m on the adelic          *)
(* box), common denominators of compactly supported functions, and the       *)
(* Haar measure of the cosets                                                *)
(* c + d * Ohat of the integral finite adeles, and locally constant          *)
(* functions with compact support as finite sums of indicators of            *)
(* such cosets.                                                              *)
(* ------------------------------------------------------------------------- *)

(* Integral of f(a * x) over the adelic box (conditional measure).           *)
let ADELIC_BOX_COND_INTEGRAL_MUL_ADELE_MAP =
  let ACM_BOX_POS = prove
   (`!(k:A ring) (w:num->A)
      (m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space).
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m
       ==> &0 < measure_value m (adelic_box k w)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!m':(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space.
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m'
        ==> adelic_box (k:A ring) w IN measure_sets m'`
    ASSUME_TAC THENL
     [REWRITE_TAC[haar_measure; radon_measure] THEN
      ASM_SMT_TAC[BOREL_IN_ADELIC_BOX];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`]
      ADELIC_BOX_HAAR_MEASURE_NORMALIZED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `m0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`;
     `m0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space`;
     `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space`]
      ADELE_RING_HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `adelic_box (k:A ring) w`) THEN
    ASM_SIMP_TAC[REAL_MUL_RID]) in
  let ACM_TILE_MEASURABLE = prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) (s:A->bool) (g:A->real).
       group_action H (measure_carrier m) act /\
       COUNTABLE(group_carrier H) /\
       (!z. z IN group_carrier H
            ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
       s IN measure_sets m /\
       (!x. x IN measure_carrier m
            ==> ?z. z IN group_carrier H /\ act z x IN s) /\
       (!z x. z IN group_carrier H /\ x IN measure_carrier m
              ==> g(act z x) = g x) /\
       measure_measurable (restrict_measure m s) (lift o g)
       ==> measure_measurable m (lift o g)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "push") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
    ASM_SIMP_TAC[measure_measurable; RESTRICT_MEASURE; IN_ELIM_THM; o_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `u:real^1->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:real^1->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!z t. z IN group_carrier H /\ t IN measure_sets m
            ==> {x | x IN measure_carrier m /\ (act:B->A->A) z x IN t} IN
                measure_sets m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "push" (MP_TAC o SPEC `z:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o BETA_RULE o AP_TERM `\mm:A measure_space. measure_sets
          mm`)
      THEN
      SUBGOAL_THEN `!x. x IN measure_carrier m
                        ==> (act:B->A->A) z x IN measure_carrier m`
      ASSUME_TAC THENL [ASM_SMT_TAC[group_action]; ALL_TAC] THEN
      ASM_SIMP_TAC[PUSHFORWARD_MEASURE] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `t:A->bool`) THEN
      ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x:A | x IN measure_carrier m /\ lift(g x) IN u} =
      UNIONS (IMAGE (\z. {x | x IN measure_carrier m /\
                              (act:B->A->A) z x IN
                              {y | y IN s /\ lift(g y) IN u}})
                    (group_carrier H))`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIONS_IMAGE; EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
    ASM_SIMP_TAC[COUNTABLE_IMAGE; SUBSET; FORALL_IN_IMAGE]) in
  let ACM_FD_REAL = prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) s t (f:A->real).
         group_action H (measure_carrier m) act /\
         COUNTABLE(group_carrier H) /\
         (!z. z IN group_carrier H
              ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
         fundamental_domain (group_carrier H) act m s /\
         fundamental_domain (group_carrier H) act m t /\
         measure_measurable m (lift o f) /\
         (!z x. z IN group_carrier H /\ x IN measure_carrier m
                ==> f(act z x) = f x)
         ==> (measure_real_integrable (restrict_measure m s) f <=>
              measure_real_integrable (restrict_measure m t) f) /\
             measure_real_integral (restrict_measure m s) f =
             measure_real_integral (restrict_measure m t) f`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
     `s:A->bool`; `t:A->bool`; `\x:A. max (--(f:A->real) x) (&0)`]
     FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
   MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
     `s:A->bool`; `t:A->bool`; `\x:A. max ((f:A->real) x) (&0)`]
     FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
   ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
                MEASURE_MEASURABLE_REAL_CONST; ETA_AX;
                REAL_ARITH `&0 <= max (x:real) (&0)`] THEN
   DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
   DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
   SUBGOAL_THEN
    `!e. e IN measure_sets m
         ==> ((measure_real_integrable (restrict_measure m e) (f:A->real) <=>
               measure_real_integrable (restrict_measure m e)
                 (\x. max (f x) (&0)) /\
               measure_real_integrable (restrict_measure m e)
                 (\x. max (--f x) (&0))) /\
              (measure_real_integrable (restrict_measure m e) f
               ==> measure_real_integral (restrict_measure m e) f =
                   measure_real_integral (restrict_measure m e)
                     (\x. max (f x) (&0)) -
                   measure_real_integral (restrict_measure m e)
                     (\x. max (--f x) (&0))))`
   ASSUME_TAC THENL
    [X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN
     SUBGOAL_THEN
       `measure_measurable (restrict_measure m e) (lift o (f:A->real))`
     ASSUME_TAC THENL
      [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT;
                    MEASURE_MEASURABLE_REAL_CASES_ZERO];
       ALL_TAC] THEN
     MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `f:A->real`]
       MEASURE_REAL_INTEGRAL_POSNEG) THEN
     MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `f:A->real`;
       `\x:A. max ((f:A->real) x) (&0)`; `\x:A. max (--(f:A->real) x) (&0)`]
       MEASURE_REAL_INTEGRAL_DIFF_POS) THEN
     ASM_REWRITE_TAC[REAL_ARITH `&0 <= max (x:real) (&0)`;
       REAL_ARITH `x:real = max x (&0) - max (--x) (&0)`] THEN
     SMT_TAC[];
     ALL_TAC] THEN
   SUBGOAL_THEN
     `(s:A->bool) IN measure_sets m /\ (t:A->bool) IN measure_sets m`
   STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
   SUBGOAL_THEN
    `measure_real_integrable (restrict_measure m s) (f:A->real) <=>
     measure_real_integrable (restrict_measure m t) f`
   ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   ASM_CASES_TAC
     `measure_real_integrable (restrict_measure m t) (f:A->real)` THENL
    [ASM_SMT_TAC[]; ASM_REWRITE_TAC[measure_real_integral]]) in
  let ACM_REAL = prove
   (`!(k:A ring) (w:num->A) (m:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) measure_space)
           (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
               (num->A->bool)->bool))->real) (a:A).
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w /\
       (!q x. q IN ring_carrier k /\ x IN ring_carrier(adele_ring k)
              ==> g(ring_add (adele_ring k) (adele_map k q) x) = g x) /\
       a IN ring_carrier k /\ ~(a = ring_0 k)
       ==> (measure_real_integrable (restrict_measure m (adelic_box k w))
              (\x. g(ring_mul (adele_ring k) (adele_map k a) x)) <=>
            measure_real_integrable (restrict_measure m (adelic_box k w)) g) /\
           measure_real_integral (restrict_measure m (adelic_box k w))
              (\x. g(ring_mul (adele_ring k) (adele_map k a) x)) =
           measure_real_integral (restrict_measure m (adelic_box k w)) g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier m = ring_carrier(adele_ring(k:A ring)) /\
      (!s. borel_in (adele_topology k) s ==> s IN measure_sets m) /\
      group_action (ring_additive_group(adele_ring k)) (measure_carrier m)
                   (ring_add (adele_ring k)) /\
      (!z. z IN group_carrier(ring_additive_group(adele_ring k))
           ==> pushforward_measure (ring_add (adele_ring k) z)
                                   (measure_carrier m) m = m)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `haar_measure (ring_additive_group(adele_ring(k:A ring)))
                     (adele_topology k) (m:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                             measure_space)` THEN
      REWRITE_TAC[haar_measure; radon_measure; left_invariant_measure] THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `topspace(adele_topology(k:A ring)) = ring_carrier(adele_ring k)`
       SUBST_ALL_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
      MP_TAC(ISPEC `ring_additive_group(adele_ring(k:A ring))`
        GROUP_ACTION_GROUP_TRANSLATION) THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    SUBGOAL_THEN `!y:A. y IN ring_carrier k
                  ==> adele_map k y IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (adele_map k) (ring_carrier k) subgroup_of
      ring_additive_group(adele_ring(k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBRING_IMP_SUBGROUP_ADDITIVE THEN
      MP_TAC(ISPECL [`k:A ring`; `adele_ring(k:A ring)`; `adele_map(k:A ring)`]
        SUBRING_RING_IMAGE) THEN
      REWRITE_TAC[ring_image] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `H = subgroup_generated (ring_additive_group(adele_ring(k:A ring)))
            (IMAGE (adele_map k) (ring_carrier k))` THEN
    SUBGOAL_THEN
     `group_carrier H = IMAGE (adele_map(k:A ring)) (ring_carrier k)`
    ASSUME_TAC THENL
     [EXPAND_TAC "H" THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_action H (measure_carrier(m:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) measure_space))
                   (ring_add (adele_ring(k:A ring)))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "H" THEN
      MP_TAC(ISPECL [`ring_additive_group(adele_ring(k:A ring))`;
                     `IMAGE (adele_map(k:A ring)) (ring_carrier k)`]
        GROUP_ACTION_SUBGROUP_TRANSLATION) THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `COUNTABLE(group_carrier(H:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) group))` ASSUME_TAC
            THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
        COUNTABLE_FIELD_OF_FRACTIONS) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; COUNTABLE_RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier H
          ==> pushforward_measure (ring_add (adele_ring k) z)
                (measure_carrier m) (m:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                        measure_space) = m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(z:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))) IN group_carrier H` THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `pushforward_measure (ring_mul (adele_ring k) (adele_map k a))
        (measure_carrier m) (m:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) measure_space) =
                m`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ADELE_RING_MEASURE_PRESERVING_MUL_ADELE_MAP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN measure_carrier m
          ==> ring_mul (adele_ring k) (adele_map k a) x IN
              measure_carrier(m:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                      measure_space)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z x. z IN group_carrier H /\ x IN measure_carrier m
            ==> g(ring_mul (adele_ring k) (adele_map k a)
                   (ring_add (adele_ring k) z x)) =
                (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))->real)(ring_mul (adele_ring k)
                        (adele_map k a) x)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `q:A` THEN DISCH_TAC THEN X_GEN_TAC `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_ADD_LDISTRIB] THEN
      SUBGOAL_THEN
       `ring_mul (adele_ring k) (adele_map k a) (adele_map k q) =
        adele_map k (ring_mul k a q:A)` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN measure_carrier(m:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) measure_space)
          ==> ?z. z IN group_carrier H /\
                  ring_add (adele_ring k) z x IN adelic_box (k:A ring) w`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[EXISTS_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `w:num->A`; `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
        ADELIC_BOX_UNIQUE_TRANSLATE) THEN
      ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `fundamental_domain (group_carrier H) (ring_add (adele_ring k))
        (m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) measure_space) (adelic_box k w) /\
      fundamental_domain (group_carrier H) (ring_add (adele_ring k)) m
        {x | x IN ring_carrier(adele_ring k) /\
             ring_mul (adele_ring k) (adele_map k a) x IN adelic_box k w}`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC ADELIC_BOX_FUNDAMENTAL_DOMAIN;
        MATCH_MP_TAC ADELIC_BOX_PREIMAGE_MUL_FUNDAMENTAL_DOMAIN] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `adelic_box (k:A ring) w IN measure_sets(m:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) measure_space) /\
      {x | x IN ring_carrier(adele_ring k) /\
           ring_mul (adele_ring k) (adele_map k a) x IN adelic_box k w} IN
      measure_sets m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(measure_real_integrable
        (restrict_measure m
          {x | x IN ring_carrier(adele_ring k) /\
               ring_mul (adele_ring k) (adele_map k a) x IN adelic_box k w})
        (\x. g(ring_mul (adele_ring k) (adele_map k a) x)) <=>
       measure_real_integrable (restrict_measure m (adelic_box (k:A ring) w))
         (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))->real)) /\
      measure_real_integral
        (restrict_measure m
          {x | x IN ring_carrier(adele_ring k) /\
               ring_mul (adele_ring k) (adele_map k a) x IN adelic_box k w})
        (\x. g(ring_mul (adele_ring k) (adele_map k a) x)) =
      measure_real_integral (restrict_measure m (adelic_box k w)) g`
    (LABEL_TAC "push") THENL
     [ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
      MP_TAC(ISPECL [`ring_mul (adele_ring k) (adele_map k (a:A))`;
                     `measure_carrier(m:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                             measure_space)`;
                     `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)) measure_space`;
                     `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)). if y IN adelic_box (k:A ring) w
                             then (g:(((A->complex)->complex)#
                                 ((A->bool)->(num->A->bool)#
                                     (num->A->bool)->bool))->real) y else &0`]
        MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
      ASM_SIMP_TAC[o_THM; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_CASES_TAC `measure_measurable m (lift o (g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->real))` THENL
     [MP_TAC(ISPECL [`H:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)) group`; `ring_add (adele_ring(k:A ring))`;
        `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) measure_space`; `adelic_box (k:A ring) w`;
        `{x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) | x IN ring_carrier(adele_ring(k:A ring)) /\
              ring_mul (adele_ring k) (adele_map k (a:A)) x IN
              adelic_box k (w:num->A)}`;
        `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)). (g:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))->real)(ring_mul (adele_ring(k:A
                        ring))
                                       (adele_map k (a:A)) x)`]
        ACM_FD_REAL) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        MP_TAC(ISPECL [`ring_mul (adele_ring k) (adele_map k (a:A))`;
                       `measure_carrier(m:(((A->complex)->complex)#
                           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                               measure_space)`;
                       `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                           (num->A->bool)->bool)) measure_space`; `lift o
                               (g:(((A->complex)->complex)#
                                   ((A->bool)->(num->A->bool)#
                                       (num->A->bool)->bool))->real)`]
          MEASURE_MEASURABLE_PUSHFORWARD) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[o_DEF];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REMOVE_THEN "push" (fun th' ->
        REWRITE_TAC[th; th']));
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~measure_real_integrable (restrict_measure m (adelic_box (k:A ring) w))
         (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))->real) /\
      ~measure_real_integrable (restrict_measure m (adelic_box k w))
         (\x. g(ring_mul (adele_ring k) (adele_map k a) x))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP
        MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN DISCH_TAC THEN
      UNDISCH_TAC `~measure_measurable m (lift o (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->real))` THEN
      REWRITE_TAC[] THENL
       [MATCH_MP_TAC(ISPECL [`H:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) group`; `ring_add
               (adele_ring(k:A ring))`]
          ACM_TILE_MEASURABLE) THEN
        EXISTS_TAC `adelic_box (k:A ring) w` THEN
        REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`ring_mul (adele_ring k) (adele_map k (a:A))`;
                       `measure_carrier(m:(((A->complex)->complex)#
                           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                               measure_space)`;
                       `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                           (num->A->bool)->bool)) measure_space`; `lift o
                               (g:(((A->complex)->complex)#
                                   ((A->bool)->(num->A->bool)#
                                       (num->A->bool)->bool))->real)`]
          MEASURE_MEASURABLE_PUSHFORWARD) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        SUBGOAL_THEN
         `(lift o (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))->real)) o ring_mul (adele_ring k) (adele_map
                 k (a:A)) =
          lift o (\x. g(ring_mul (adele_ring k) (adele_map k a) x))`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC(ISPECL [`H:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) group`; `ring_add
                (adele_ring(k:A ring))`]
          ACM_TILE_MEASURABLE) THEN
        EXISTS_TAC `adelic_box (k:A ring) w` THEN
        REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        ASM_MESON_TAC[]];
      ASM_REWRITE_TAC[measure_real_integral]]) in
  let ACM_SCALE_RESTRICT = prove
   (`!(m:A measure_space) (s:A->bool) (c:real).
       &0 < c /\ s IN measure_sets m
       ==> measure_scale c (restrict_measure m s) =
           restrict_measure (measure_scale c m) s`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
    SUBGOAL_THEN `(s:A->bool) IN measure_sets(measure_scale c m)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; RESTRICT_MEASURE] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:A->bool` THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO]) in
  prove
   (`!(k:A ring) (m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space) (w:num->A)
     (f:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)->real^N) (a:A).
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w /\
       (!q x. q IN ring_carrier k /\ x IN ring_carrier(adele_ring k)
              ==> f(ring_add (adele_ring k) (adele_map k q) x) = f x) /\
       a IN ring_carrier k /\ ~(a = ring_0 k)
       ==> measure_integral
             (measure_scale (inv(measure_value m (adelic_box k w)))
                            (restrict_measure m (adelic_box k w)))
             (\x. f(ring_mul (adele_ring k) (adele_map k a) x)) =
           measure_integral
             (measure_scale (inv(measure_value m (adelic_box k w)))
                            (restrict_measure m (adelic_box k w))) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `c = inv(measure_value (m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) measure_space)
            (adelic_box k w))` THEN
    SUBGOAL_THEN `&0 < (c:real)` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN MATCH_MP_TAC REAL_LT_INV THEN
      MATCH_MP_TAC ACM_BOX_POS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `adelic_box (k:A ring) w IN
        measure_sets(m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) measure_space)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `haar_measure (ring_additive_group(adele_ring(k:A ring)))
                     (adele_topology k) (m:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                             measure_space)` THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN
      ASM_SMT_TAC[BOREL_IN_ADELIC_BOX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `haar_measure (ring_additive_group(adele_ring(k:A ring))) (adele_topology
         k)
        (measure_scale c (m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)) measure_space))`
    ASSUME_TAC THENL [ASM_MESON_TAC[HAAR_MEASURE_SCALE]; ALL_TAC] THEN
    ASM_SIMP_TAC[ACM_SCALE_RESTRICT] THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> (measure_real_integrable
                (restrict_measure (measure_scale c m) (adelic_box k w))
                (\x. (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))->real^N)(ring_mul (adele_ring k)
                        (adele_map k a) x)$i)
               <=> measure_real_integrable
                (restrict_measure (measure_scale c (m:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                        measure_space))
                   (adelic_box (k:A ring) w))
                (\x. f x$i)) /\
              measure_real_integral
                (restrict_measure (measure_scale c m) (adelic_box k w))
                (\x. f(ring_mul (adele_ring k) (adele_map k a) x)$i) =
              measure_real_integral
                (restrict_measure (measure_scale c m) (adelic_box k w))
                (\x. f x$i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
                     `measure_scale c (m:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                             measure_space)`;
                     `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)). (f:(((A->complex)->complex)#
                             ((A->bool)->(num->A->bool)#
                                 (num->A->bool)->bool))->real^N) x$i`; `a:A`]
                                     ACM_REAL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[measure_integral; measure_integrable] THEN
    SUBGOAL_THEN
     `(!i. 1 <= i /\ i <= dimindex(:N)
           ==> measure_real_integrable
                (restrict_measure (measure_scale c m) (adelic_box k w))
                (\x. (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))->real^N)(ring_mul (adele_ring k)
                        (adele_map k a) x)$i))
      <=> (!i. 1 <= i /\ i <= dimindex(:N)
               ==> measure_real_integrable
                    (restrict_measure (measure_scale c
                        (m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                            (num->A->bool)->bool)) measure_space))
                       (adelic_box (k:A ring) w))
                    (\x. f x$i))`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_SIMP_TAC[]);;

(* A function on the finite adeles with compact support has a common         *)
(* denominator d in the ring of integers for the points of k where it        *)
(* does not vanish.                                                          *)
let FINITE_ADELE_COMPACT_SUPPORT_DENOMINATOR = prove
 (`!(k:A ring) (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
     number_field k /\
     compact_in (finite_adele_topology(ring_of_integers k))
      (finite_adele_topology(ring_of_integers k) closure_of
       {x | x IN topspace(finite_adele_topology(ring_of_integers k)) /\
            ~(h x = Cx(&0))})
     ==> ?d. d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
             !q. q IN ring_carrier k /\
                 ~(h(finite_adele_map (ring_of_integers k,k) I q) = Cx(&0))
                 ==> ring_mul k d q IN ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
    `finite_adele_topology(ring_of_integers(k:A ring)) closure_of
     {x | x IN topspace(finite_adele_topology(ring_of_integers k)) /\
          ~((h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x =
            Cx(&0))}`] FINITE_ADELE_COMPACT_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers k,k) I (q:A) IN
    ring_carrier(finite_adele_ring(ring_of_integers k))` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
       THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `finite_adele_map (ring_of_integers k,k) I (q:A)`) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`finite_adele_topology(ring_of_integers(k:A ring))`;
      `{x | x IN topspace(finite_adele_topology(ring_of_integers k)) /\
            ~((h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x =
                Cx(&0))}`] CLOSURE_OF_SUBSET) THEN
    REWRITE_TAC[SUBSET_RESTRICT] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_FINITE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  REWRITE_TAC[I_THM] THEN
  FIRST_X_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)])
      THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `ring_mul k (d:A) q`] FINITE_ADELE_MAP_INTEGRAL) THEN
  ASM_SIMP_TAC[RING_MUL; IMAGE_I]);;

(* The Haar measure of a principal coset c + d * Ohat of the integral        *)
(* finite adeles (d a nonzero integer of k, c in k) times the absolute       *)
(* norm of the ideal (d) is the measure of Ohat.                             *)
let FINITE_ADELE_PRINCIPAL_COSET_MEASURE =
  let PCM_TOPRING_MUL_HOMEO = prove
   (`!(r:A ring) topo a.
          topological_ring r topo /\ ring_unit r a
          ==> homeomorphic_map (topo,topo) (ring_mul r a)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    EXISTS_TAC `ring_mul r (ring_inv r a):A->A` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!b:A. b IN ring_carrier r ==> continuous_map (topo,topo) (ring_mul r b)`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (topo:A topology) topo` THEN ASM_REWRITE_TAC[]
          THEN
      REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
      ALL_TAC] THEN
    REWRITE_TAC[homeomorphic_maps] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
                 RING_MUL_LID]) in
  let PCM_OPEN_SUBGROUP = prove
   (`!(k:A ring) (d:A).
       number_field k /\ d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0
           k)
       ==> ring_unit (finite_adele_ring(ring_of_integers k))
            (finite_adele_map (ring_of_integers k,k) I d) /\
           IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I d))
                 (integral_finite_adeles(ring_of_integers k))
           subgroup_of ring_additive_group(finite_adele_ring(ring_of_integers
               k)) /\
           open_in (finite_adele_topology(ring_of_integers k))
            (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) I d))
                   (integral_finite_adeles(ring_of_integers k)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (k:A ring) d` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `topological_ring (finite_adele_ring(ring_of_integers k))
                    (finite_adele_topology(ring_of_integers(k:A ring)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING]; ALL_TAC]
        THEN
    SUBGOAL_THEN `integral_finite_adeles(ring_of_integers(k:A ring)) SUBSET
                  ring_carrier(finite_adele_ring(ring_of_integers k))`
    ASSUME_TAC THENL
     [SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of]; ALL_TAC] THEN
    MP_TAC(SPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
        THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP SUBRING_IMP_SUBGROUP_ADDITIVE) THEN
    ABBREV_TAC `R = finite_adele_ring(ring_of_integers(k:A ring))` THEN
    ABBREV_TAC `a = finite_adele_map (ring_of_integers k,k) I (d:A)` THEN
    SUBGOAL_THEN `ring_unit R (a:(A->bool)->(num->A->bool)#
        (num->A->bool)->bool)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_unit] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
          THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `finite_adele_map (ring_of_integers k,k) I (ring_inv k (d:A))`
          THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `finite_adele_map (ring_of_integers k,k) I
                   (ring_mul k (d:A) (ring_inv k d))` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "a" THEN ASM_SIMP_TAC[RING_INV];
        ASM_SIMP_TAC[RING_MUL_RINV]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier R`
    ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `ring_additive_group R:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)group` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[RING_MUL; RING_MUL_RZERO; RING_MUL_RNEG; RING_ADD_LDISTRIB];
      MP_TAC(ISPECL
       [`ring_mul R (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `finite_adele_topology(ring_of_integers(k:A ring))`;
        `finite_adele_topology(ring_of_integers(k:A ring))`;
        `integral_finite_adeles(ring_of_integers(k:A ring))`]
       HOMEOMORPHIC_MAP_OPENNESS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC PCM_TOPRING_MUL_HOMEO THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY]];
        DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES]]]) in
  let PCM_COSET_IFF = prove
   (`!(k:A ring) (d:A) (x:A) (y:A).
       number_field k /\ d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0
           k) /\
       x IN ring_carrier(ring_of_integers k) /\
       y IN ring_carrier(ring_of_integers k)
       ==> (finite_adele_map (ring_of_integers k,k) I y IN
            IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                        (finite_adele_map (ring_of_integers k,k) I x)
                        (ring_mul (finite_adele_ring(ring_of_integers k))
                          (finite_adele_map (ring_of_integers k,k) I d) z))
                  (integral_finite_adeles(ring_of_integers k)) <=>
            ring_coset (ring_of_integers k)
              (ideal_generated (ring_of_integers k) {d}) x =
            ring_coset (ring_of_integers k)
              (ideal_generated (ring_of_integers k) {d}) y)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k /\
                  (d:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`; `x:A`;
                   `d:A`; `y:A`] FINITE_ADELE_MAP_IN_INTEGRAL_COSET) THEN
    ASM_REWRITE_TAC[I_THM; RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED;
                 IDEAL_GENERATED_SING_ALT; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    SUBGOAL_THEN
     `!a:A. a IN ring_carrier(ring_of_integers k)
            ==> a IN ring_carrier k /\
                ring_neg k a IN ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
        MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `a:A`] RING_NEG) THEN
        REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_neg k (a:A)` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    ASM_REWRITE_TAC[] THEN
    RING_TAC) in
  let PCM_COSET_MEASURE = prove
   (`!(k:A ring)
      (m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)
      (d:A) (c:A).
       number_field k /\
       haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) m /\
       d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
       c IN ring_carrier k
       ==> IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                       (finite_adele_map (ring_of_integers k,k) I c)
                       (ring_mul (finite_adele_ring(ring_of_integers k))
                         (finite_adele_map (ring_of_integers k,k) I d) z))
                 (integral_finite_adeles(ring_of_integers k)) =
           left_coset (ring_additive_group(finite_adele_ring(ring_of_integers
               k)))
            (finite_adele_map (ring_of_integers k,k) I c)
            (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) I d))
                   (integral_finite_adeles(ring_of_integers k))) /\
           left_coset (ring_additive_group(finite_adele_ring(ring_of_integers
               k)))
            (finite_adele_map (ring_of_integers k,k) I c)
            (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) I d))
                   (integral_finite_adeles(ring_of_integers k))) IN
           measure_sets m /\
           measure_value m
            (left_coset (ring_additive_group(finite_adele_ring(ring_of_integers
                k)))
              (finite_adele_map (ring_of_integers k,k) I c)
              (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                       (finite_adele_map (ring_of_integers k,k) I d))
                     (integral_finite_adeles(ring_of_integers k)))) =
           measure_value m
            (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) I d))
                   (integral_finite_adeles(ring_of_integers k)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `d:A`] PCM_OPEN_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP; GSYM IMAGE_o;
                  o_DEF];
      ALL_TAC] THEN
    MATCH_MP_TAC HAAR_MEASURE_LEFT_COSET THEN
    EXISTS_TAC `finite_adele_topology(ring_of_integers(k:A ring))` THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[]) in
  let PCM_DENSE_COSET = prove
   (`!(G:A group) (topo:A topology) (h:A->bool) (s:A->bool) (y:A).
       topological_group G topo /\ h subgroup_of G /\ open_in topo h /\
       s SUBSET group_carrier G /\ y IN topo closure_of s
       ==> ?x. x IN s /\ y IN left_coset G x h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_CLOSURE_OF]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `topspace topo = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `left_coset G (y:A) h`) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[IN_LEFT_COSET_SELF; OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G /\ (y:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `left_coset G (x:A) h = left_coset G y h` SUBST1_TAC THENL
     [ASM_SIMP_TAC[LEFT_COSETS_EQ] THEN
      REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
      EXISTS_TAC `x:A` THEN ASM_SIMP_TAC[IN_LEFT_COSET_SELF];
      ASM_SIMP_TAC[IN_LEFT_COSET_SELF]]) in
  let PCM_INDEX_GEN = prove
   (`!(G:A group) (topo:A topology) (m:A measure_space) (H:A->bool) (K:A->bool)
      (Q:B->bool) (f:B->A).
       haar_measure G topo m /\ K subgroup_of G /\ open_in topo K /\
       H IN measure_finite m /\ FINITE Q /\
       (!X. X IN Q ==> f X IN group_carrier G /\ left_coset G (f X) K SUBSET H)
           /\
       (!X Y. X IN Q /\ Y IN Q /\ f Y IN left_coset G (f X) K ==> X = Y) /\
       (!y. y IN H ==> ?X. X IN Q /\ y IN left_coset G (f X) K)
       ==> measure_value m H = &(CARD Q) * measure_value m K`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `H = UNIONS (IMAGE (\X. left_coset G ((f:B->A) X) K) Q)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\X. left_coset G ((f:B->A) X) K`;
                   `Q:B->bool`] MEASURE_VALUE_FINITE_DISJOINT_UNIONS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `X:B` THEN DISCH_TAC THEN
        MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `H:A->bool` THEN
        ASM_SIMP_TAC[] THEN ASM_MESON_TAC[HAAR_MEASURE_LEFT_COSET];
        MAP_EVERY X_GEN_TAC [`X:B`; `Y:B`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(f:B->A) X IN group_carrier G /\ f Y IN group_carrier G`
        STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[DISJOINT_LEFT_COSETS] THEN DISCH_TAC THEN
        ASM_MESON_TAC[IN_LEFT_COSET_SELF]];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    TRANS_TAC EQ_TRANS `sum Q (\X:B. measure_value m (K:A->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `X:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_MESON_TAC[HAAR_MEASURE_LEFT_COSET];
      ASM_SIMP_TAC[SUM_CONST]]) in
  let PCM_REP = prove
   (`!(r:A ring) (j:A->bool) (X:A->bool).
       ring_ideal r j /\ X IN ring_carrier(quotient_ring r j)
       ==> (@x. x IN ring_carrier r /\ ring_coset r j x = X) IN ring_carrier r
           /\
           ring_coset r j (@x. x IN ring_carrier r /\ ring_coset r j x = X) =
               X`,
    REPEAT GEN_TAC THEN SIMP_TAC[QUOTIENT_RING_CARRIER; IMP_CONJ] THEN
    DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]) in
  let PCM_QUOT = prove
   (`!(k:A ring) (d:A) (rep:(A->bool)->A).
       number_field k /\ d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0
           k) /\
       (!X. X IN ring_carrier(quotient_ring (ring_of_integers k)
                               (ideal_generated (ring_of_integers k) {d}))
            ==> rep X IN ring_carrier(ring_of_integers k) /\
                ring_coset (ring_of_integers k)
                  (ideal_generated (ring_of_integers k) {d}) (rep X) = X)
       ==> (!X. X IN ring_carrier(quotient_ring (ring_of_integers k)
                                   (ideal_generated (ring_of_integers k) {d}))
                ==> finite_adele_map (ring_of_integers k,k) I (rep X) IN
                    group_carrier
                     (ring_additive_group(finite_adele_ring(ring_of_integers
                         k))) /\
                    left_coset
                     (ring_additive_group(finite_adele_ring(ring_of_integers
                         k)))
                     (finite_adele_map (ring_of_integers k,k) I (rep X))
                     (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                              (finite_adele_map (ring_of_integers k,k) I d))
                            (integral_finite_adeles(ring_of_integers k))) SUBSET
                    integral_finite_adeles(ring_of_integers k)) /\
           (!X Y. X IN ring_carrier(quotient_ring (ring_of_integers k)
                                     (ideal_generated (ring_of_integers k) {d}))
                                         /\
                  Y IN ring_carrier(quotient_ring (ring_of_integers k)
                                     (ideal_generated (ring_of_integers k) {d}))
                                         /\
                  finite_adele_map (ring_of_integers k,k) I (rep Y) IN
                  left_coset
                   (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                   (finite_adele_map (ring_of_integers k,k) I (rep X))
                   (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                            (finite_adele_map (ring_of_integers k,k) I d))
                          (integral_finite_adeles(ring_of_integers k)))
                  ==> X = Y) /\
           (!y. y IN integral_finite_adeles(ring_of_integers k)
                ==> ?X. X IN ring_carrier(quotient_ring (ring_of_integers k)
                                   (ideal_generated (ring_of_integers k) {d}))
                                       /\
                        y IN
                        left_coset
                         (ring_additive_group
                           (finite_adele_ring(ring_of_integers k)))
                         (finite_adele_map (ring_of_integers k,k) I (rep X))
                         (IMAGE (ring_mul (finite_adele_ring(ring_of_integers
                             k))
                                  (finite_adele_map (ring_of_integers k,k) I d))
                                (integral_finite_adeles(ring_of_integers k))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `d:A`] PCM_OPEN_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier(ring_of_integers k)
            ==> x IN ring_carrier k /\
                finite_adele_map (ring_of_integers k,k) I x IN
                integral_finite_adeles(ring_of_integers k) /\
                finite_adele_map (ring_of_integers k,k) I x IN
                ring_carrier(finite_adele_ring(ring_of_integers k))`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; IMAGE_I] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `X:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `rep (X:A->bool) IN ring_carrier(ring_of_integers(k:A ring))`
      ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `finite_adele_map (ring_of_integers k,k) I (rep (X:A->bool)) IN
        integral_finite_adeles(ring_of_integers k) /\
        finite_adele_map (ring_of_integers k,k) I (d:A) IN
        integral_finite_adeles(ring_of_integers k)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP; GSYM IMAGE_o;
                  o_DEF] THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      MP_TAC(SPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
          THEN
      REWRITE_TAC[subring_of] THEN ASM_MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`X:A->bool`; `Y:A->bool`] THEN
      REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP; GSYM IMAGE_o;
                  o_DEF] THEN
      ASM_SIMP_TAC[PCM_COSET_IFF];
      ALL_TAC] THEN
    X_GEN_TAC `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I (d:A)))
             (integral_finite_adeles(ring_of_integers k))`;
      `IMAGE (finite_adele_map (ring_of_integers k,k) I o I)
             (ring_carrier(ring_of_integers(k:A ring)))`;
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] PCM_DENSE_COSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPEC `ring_of_integers(k:A ring)`
          TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
        ASM_SIMP_TAC[TOPOLOGICAL_RING_ADDITIVE_GROUP];
        ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; I_THM;
            RING_ADDITIVE_GROUP];
        ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_CLOSURE]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_IN_IMAGE; o_THM; I_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `X = ring_coset (ring_of_integers k)
                     (ideal_generated (ring_of_integers k) {d}) (x:A)` THEN
    SUBGOAL_THEN
     `X IN ring_carrier(quotient_ring (ring_of_integers k)
                         (ideal_generated (ring_of_integers k) {d:A}))`
    ASSUME_TAC THENL
     [EXPAND_TAC "X" THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `X:A->bool` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `rep (X:A->bool) IN ring_carrier(ring_of_integers(k:A ring)) /\
                  ring_coset (ring_of_integers k)
                    (ideal_generated (ring_of_integers k) {d}) (rep X) = X`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `left_coset (ring_additive_group(finite_adele_ring(ring_of_integers k)))
       (finite_adele_map (ring_of_integers k,k:A ring) I (rep (X:A->bool)))
       (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                (finite_adele_map (ring_of_integers k,k) I d))
              (integral_finite_adeles(ring_of_integers k))) =
      left_coset (ring_additive_group(finite_adele_ring(ring_of_integers k)))
       (finite_adele_map (ring_of_integers k,k) I (x:A))
       (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                (finite_adele_map (ring_of_integers k,k) I d))
              (integral_finite_adeles(ring_of_integers k)))`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) LEFT_COSETS_EQ w)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADDITIVE_GROUP]; DISCH_THEN SUBST1_TAC]
        THEN
    REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    EXISTS_TAC `finite_adele_map (ring_of_integers k,k) I (x:A)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP; GSYM IMAGE_o;
                  o_DEF] THEN
      ASM_SIMP_TAC[PCM_COSET_IFF];
      MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_SIMP_TAC[RING_ADDITIVE_GROUP]])
          in
  prove
   (`!(k:A ring)
      (m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)
      (d:A) (c:A).
       number_field k /\
       haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) m /\
       d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
       c IN ring_carrier k
       ==> &(ideal_norm (ring_of_integers k)
              (ideal_generated (ring_of_integers k) {d})) *
           measure_value m
            (IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                         (finite_adele_map (ring_of_integers k,k) I c)
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                           (finite_adele_map (ring_of_integers k,k) I d) z))
                   (integral_finite_adeles(ring_of_integers k))) =
           measure_value m (integral_finite_adeles(ring_of_integers k))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `d:A`] PCM_OPEN_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`k:A ring`;
      `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
      `d:A`; `c:A`] PCM_COSET_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT2(CONJUNCT2 th)])
        THEN
    REWRITE_TAC[ideal_norm] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC PCM_INDEX_GEN THEN
    MAP_EVERY EXISTS_TAC
     [`ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `\X. finite_adele_map (ring_of_integers k,k) I
            (@x. x IN ring_carrier(ring_of_integers k) /\
                 ring_coset (ring_of_integers k)
                  (ideal_generated (ring_of_integers k) {d}) x = (X:A->bool))`]
                      THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `d:A`;
      `\X. @x. x IN ring_carrier(ring_of_integers k) /\
               ring_coset (ring_of_integers k)
                (ideal_generated (ring_of_integers k) {d}) x = (X:A->bool)`]
     PCM_QUOT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC PCM_REP THEN ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[BETA_RULE th]) THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        FIRST_ASSUM(ACCEPT_TAC o MATCH_MP
            RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS)];
      MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_SING; EXTENSION; IN_ELIM_THM; IN_SING] THEN
      DISCH_THEN(MP_TAC o SPEC `d:A`) THEN
      ASM_REWRITE_TAC[RING_DIVIDES_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Finite-adele characters: an additive character of the finite adeles is    *)
(* trivial on N! times the integral adeles for some N; the dual set of a     *)
(* global additive character is compact and open; the Fourier transform of a *)
(* Schwartz-Bruhat function on the finite adeles is Schwartz-Bruhat.         *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_CHARACTER_TRIVIAL_FACT_INTEGRAL =
  let AP_ADH_FA_RING_OF_NUM = prove
     (`!(r:A ring) m.
            ring_of_num (finite_adele_ring r) m =
            RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
             (\P. ring_of_num (fraction_ring(adic_completion_ring r P)) m)`,
      GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ring_of_num; FINITE_ADELE_RING] THEN BETA_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN BETA_TAC THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]) in
  let AP_ADH_FACT_IN_IDEAL_POW = prove
     (`!(r:A ring) P N.
            ring_ideal r P /\ FINITE(ring_carrier(quotient_ring r P))
            ==> ?m. !n. m <= n ==> ring_of_num r (FACT n) IN ideal_pow r P N`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `quotient_ring r (P:A->bool)` RING_CHAR_FINITE) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `c = ring_char(quotient_ring r (P:A->bool))` THEN DISCH_TAC
          THEN
      EXISTS_TAC `c EXP N` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`n:num`; `c EXP N`] DIVIDES_FACT) THEN
      ASM_SIMP_TAC[LE_1; EXP_EQ_0] THEN
      REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC)
          THEN
      SUBGOAL_THEN
       `!m p. ring_of_num r (m EXP p) = ring_pow r (ring_of_num (r:A ring) m) p`
      ASSUME_TAC THENL
       [GEN_TAC THEN INDUCT_TAC THEN
        ASM_REWRITE_TAC[EXP; ring_pow; RING_OF_NUM_1; RING_OF_NUM_MUL];
        ASM_REWRITE_TAC[RING_OF_NUM_MUL]] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_OF_NUM; RING_POW_IN_IDEAL_POW;
                   GSYM RING_CHAR_QUOTIENT_RING_DIVIDES; DIVIDES_REFL]) in
  let AP_ADH_ADIC_COMPONENT = prove
     (`!(r:A ring) P N m b.
            ring_ideal r P /\ ring_of_num r m IN ideal_pow r P N /\
            b IN ring_carrier(adic_completion_ring r P)
            ==> ring_sub (fraction_ring(adic_completion_ring r P))
                 (ring_0 (fraction_ring(adic_completion_ring r P)))
                 (ring_mul (fraction_ring(adic_completion_ring r P))
                   (ring_of_num (fraction_ring(adic_completion_ring r P)) m)
                   (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a} b))
                IN IMAGE (ring_fractionate (adic_completion_ring r P)
                            {a | ring_regular (adic_completion_ring r P) a})
                         (ideal_pow (adic_completion_ring r P)
                           (ideal_generated (adic_completion_ring r P)
                             (IMAGE (adic_completion_ring_map r P) P)) N)`,
      REPEAT STRIP_TAC THEN
      ABBREV_TAC `s = adic_completion_ring (r:A ring) P` THEN
      ABBREV_TAC `f = ring_fractionate (s:(num->A->bool) ring) {a |
          ring_regular s
          a}` THEN
      SUBGOAL_THEN `ring_homomorphism (s,fraction_ring s)
                      (f:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)`
       (fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
         [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
          RING_HOMOMORPHISM_RING_OF_NUM]) THENL
       [EXPAND_TAC "f" THEN REWRITE_TAC[fraction_ring] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN
        REWRITE_TAC[RING_MULTSYS_REGULAR];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_homomorphism (r,s) (adic_completion_ring_map r
          (P:A->bool))`
       (fun th -> ASSUME_TAC th THEN
                  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)) THENL
       [EXPAND_TAC "s" THEN MATCH_MP_TAC
           RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `IMAGE (adic_completion_ring_map r P) (P:A->bool) SUBSET
          ring_carrier s`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]
           o
          check (is_comb o concl)) THEN
        MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_of_num s m IN ideal_pow s (ideal_generated s
                      (IMAGE (adic_completion_ring_map r P) (P:A->bool))) N`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `s:(num->A->bool) ring`;
          `adic_completion_ring_map r (P:A->bool)`; `P:A->bool`;
          `ideal_generated s (IMAGE (adic_completion_ring_map r P)
              (P:A->bool))`;
          `N:num`] IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
         [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
          MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
          DISCH_THEN(MP_TAC o SPEC `ring_of_num r m:A`) THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_sub s (ring_0 s) (ring_mul s (ring_of_num s m)
          (b:num->A->bool))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_0; RING_MUL; RING_OF_NUM];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; IN_RING_IDEAL_0] THEN
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
            ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]]) in
  let AP_ADH_NBHD_COMPONENT = prove
     (`!(r:A ring) P w.
            dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
            FINITE(ring_carrier(quotient_ring r P)) /\
            open_in (adic_completion_field_topology r P) w /\
            ring_0 (fraction_ring (adic_completion_ring r P)) IN w
            ==> ?m. !n a. m <= n /\
                          a IN IMAGE (ring_fractionate (adic_completion_ring r
                              P)
                                       {a | ring_regular (adic_completion_ring r
                                           P) a})
                                     (ring_carrier(adic_completion_ring r P))
                          ==> ring_mul (fraction_ring (adic_completion_ring r
                              P))
                               (ring_of_num (fraction_ring
                              (adic_completion_ring r
                                   P))
                                 (FACT n)) a IN w`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
        `w:((num->A->bool)#(num->A->bool)->bool)->bool`;
        `ring_0 (fraction_ring (adic_completion_ring (r:A ring) P))`]
       ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `N:num`]
          AP_ADH_FACT_IN_IDEAL_POW) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `a:(num->A->bool)#(num->A->bool)->bool`]
          THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b:num->A->bool` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))
           THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `N:num`) THEN REWRITE_TAC[LE_REFL] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_NUM; fraction_ring] THEN
        MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN
        ASM_REWRITE_TAC[RING_MULTSYS_REGULAR];
        MATCH_MP_TAC AP_ADH_ADIC_COMPONENT THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]]) in
  let AP_ADH_NBHD = prove
     (`!k:A ring. number_field k
       ==> !v. open_in (finite_adele_topology (ring_of_integers k)) v /\
               ring_0 (finite_adele_ring (ring_of_integers k)) IN v
               ==> ?n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                        (ring_of_num (finite_adele_ring (ring_of_integers k))
                                     (FACT n)))
                       (integral_finite_adeles (ring_of_integers k)) SUBSET v`,
      X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
      X_GEN_TAC `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))` ASSUME_TAC
          THENL
       [ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o
        SPEC `ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))` o
        GEN_REWRITE_RULE I [MATCH_MP OPEN_IN_FINITE_ADELE_TOPOLOGY
          (ASSUME `dedekind_domain (ring_of_integers (k:A ring))`)]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN
        `w:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "open") (CONJUNCTS_THEN2 (LABEL_TAC "fin")
         (CONJUNCTS_THEN2 (LABEL_TAC "zero" o BETA_RULE o
            REWRITE_RULE[FINITE_ADELE_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                         IN_ELIM_THM])
          (LABEL_TAC "sub"))))) THEN
      SUBGOAL_THEN
       `!P. ?m. prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 (ring_of_integers (k:A ring))})
                ==> !n a. m <= n /\
                      a IN IMAGE
                       (ring_fractionate (adic_completion_ring (ring_of_integers
                           k) P)
                        {a | ring_regular (adic_completion_ring
                            (ring_of_integers
                            k) P) a})
                       (ring_carrier(adic_completion_ring (ring_of_integers k)
                           P))
                      ==> ring_mul
                           (fraction_ring (adic_completion_ring
                              (ring_of_integers
                               k) P))
                           (ring_of_num
                             (fraction_ring (adic_completion_ring
                                 (ring_of_integers k) P))
                             (FACT n)) a IN w P`
      MP_TAC THENL
       [X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
        STRIP_TAC THEN MATCH_MP_TAC AP_ADH_NBHD_COMPONENT THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
        REWRITE_TAC[SKOLEM_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `M:(A->bool)->num` (LABEL_TAC "M"))] THEN
      SUBGOAL_THEN
       `?a. !P. prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 (ring_of_integers (k:A ring))}) /\
                ~(w P = IMAGE
                         (ring_fractionate (adic_completion_ring
                             (ring_of_integers
                             k) P)
                          {a | ring_regular (adic_completion_ring
                              (ring_of_integers k) P) a})
                         (ring_carrier (adic_completion_ring (ring_of_integers
                             k)
                             P)))
                ==> (M:(A->bool)->num) P <= a`
      (X_CHOOSE_THEN `n:num` (LABEL_TAC "bd")) THENL
       [REMOVE_THEN "fin" (MP_TAC o MATCH_MP (ISPEC `M:(A->bool)->num`
           FINITE_IMAGE)) THEN
        REWRITE_TAC[num_FINITE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `n:num` THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM]
          THEN
      DISCH_THEN(LABEL_TAC "x" o CONJUNCT2) THEN
      REMOVE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[FINITE_ADELE_RING; AP_ADH_FA_RING_OF_NUM] THEN BETA_TAC THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN BETA_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN BETA_TAC THEN
      REMOVE_THEN "x" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      ASM_CASES_TAC
       `w (P:A->bool) =
        IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers (k:A
            ring)) P)
                {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
                    a})
              (ring_carrier (adic_completion_ring (ring_of_integers k) P))`
                  THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
        ASM_SIMP_TAC[SUBRING_ADIC_COMPLETION_INTEGERS; IN_SUBRING_NUM];
        REMOVE_THEN "M" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        REMOVE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let AP_ADH_TOPRING_MUL_HOMEO = prove
     (`!(r:A ring) top a.
            topological_ring r top /\ ring_unit r a
            ==> homeomorphic_map (top,top) (ring_mul r a)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
      EXISTS_TAC `ring_mul r (ring_inv r a):A->A` THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!b:A. b IN ring_carrier r ==> continuous_map (top,top) (ring_mul r b)`
      ASSUME_TAC THENL
       [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `prod_topology (top:A topology) top` THEN ASM_REWRITE_TAC[]
            THEN
        REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
        ALL_TAC] THEN
      REWRITE_TAC[homeomorphic_maps] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
                   RING_MUL_LID]) in
  let AP_ADH_MUL_IMAGE_OCS = prove
     (`!(r:A ring) top s c. topological_ring r top /\ ring_unit r c /\
         s subring_of r /\ open_in top s /\ compact_in top s
         ==> IMAGE (ring_mul r c) s subgroup_of ring_additive_group r /\
             open_in top (IMAGE (ring_mul r c) s) /\
             compact_in top (IMAGE (ring_mul r c) s)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `homeomorphic_map (top,top) (ring_mul (r:A ring) c)`
      ASSUME_TAC THENL [ASM_MESON_TAC[AP_ADH_TOPRING_MUL_HOMEO]; ALL_TAC] THEN
      SUBGOAL_THEN `(s:A->bool) SUBSET topspace top` ASSUME_TAC THENL
       [ASM_MESON_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[HOMEOMORPHIC_MAP_OPENNESS; HOMEOMORPHIC_MAP_COMPACTNESS] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `ring_additive_group (r:A ring)` THEN
      ASM_SIMP_TAC[SUBRING_IMP_SUBGROUP_ADDITIVE] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_MUL_RNEG; RING_MUL_RZERO])
          in
  let AP_ADH_FA_NUM_UNIT = prove
     (`!(k:A ring) n. number_field k /\ ~(n = 0)
         ==> ring_unit (finite_adele_ring (ring_of_integers k))
                       (ring_of_num (finite_adele_ring (ring_of_integers k))
                           n)`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD; RING_OF_NUM;
                   RING_OF_NUM_EQ_0] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO]) in
  let UNIT_GROUP_COMPLEX_RING = prove
   (`group_carrier(unit_group complex_ring) = {z | ~(z = Cx(&0))} /\
     group_id(unit_group complex_ring) = Cx(&1) /\
     group_inv(unit_group complex_ring) = inv /\
     group_mul(unit_group complex_ring) = ( * )`,
    REWRITE_TAC[UNIT_GROUP; COMPLEX_RING_INV; COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV]) in
  let AP_NO_SMALL_SUBGROUPS = prove
   (`!(h:complex->bool).
          h subgroup_of unit_group complex_ring /\
          (!z. z IN h ==> norm(z - Cx(&1)) < &1)
          ==> h = {Cx(&1)}`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP_COMPLEX_RING; SUBSET;
                                IN_ELIM_THM]) THEN
    SUBGOAL_THEN `!(z:complex) n. z IN h ==> z pow n IN h` ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow]; ALL_TAC] THEN
    SUBGOAL_THEN `!z:complex. z IN h ==> ~(&1 < norm z)` ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`norm(z:complex)`; `&2:real`] REAL_ARCH_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
      SUBGOAL_THEN `norm((z:complex) pow n - Cx(&1)) < &1` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`(z:complex) pow n`; `Cx(&1)`] NORM_TRIANGLE_SUB) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX; COMPLEX_NORM_POW; REAL_ABS_NUM] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!z:complex. z IN h ==> norm z = &1` ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(&1 < norm(z:complex)) /\ ~(&1 < norm(inv z))` MP_TAC
      THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_INV] THEN
      SUBGOAL_THEN `&0 < norm(z:complex)` MP_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
      SPEC_TAC(`norm(z:complex)`,`a:real`) THEN
      MESON_TAC[REAL_INV_1_LT; REAL_LT_TOTAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w:complex. norm w = &1
                  ==> norm(w pow 2 - Cx(&1)) pow 2 =
                      norm(w - Cx(&1)) pow 2 * (&4 - norm(w - Cx(&1)) pow 2)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `\x:real. x pow 2`) THEN
      REWRITE_TAC[COMPLEX_SQNORM; COMPLEX_POW_2; RE_SUB; IM_SUB; RE_CX; IM_CX;
                  complex_mul; RE; IM] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `z:complex` THEN
    EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN ASM_CASES_TAC `z = Cx(&1)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!j. &3 pow j * norm((z:complex) - Cx(&1)) pow 2 <=
          norm(z pow (2 EXP j) - Cx(&1)) pow 2`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[real_pow; EXP; COMPLEX_POW_1; REAL_MUL_LID; REAL_LE_REFL];
        ALL_TAC] THEN
      SUBGOAL_THEN `2 EXP SUC j = 2 EXP j * 2` SUBST1_TAC THENL
       [REWRITE_TAC[EXP] THEN ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
      SUBGOAL_THEN `((z:complex) pow (2 EXP j)) IN h` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `norm(((z:complex) pow (2 EXP j)) pow 2 - Cx(&1)) pow 2 =
        norm(z pow (2 EXP j) - Cx(&1)) pow 2 *
        (&4 - norm(z pow (2 EXP j) - Cx(&1)) pow 2)`
      SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `norm((z:complex) pow (2 EXP j) - Cx(&1)) < &1` ASSUME_TAC
      THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[real_pow; GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `!a e:real. a <= e /\ &0 <= e * (&1 - e) ==> &3 * a <= e * (&4 - e)`)
           THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_LE_POW_2; REAL_SUB_LE] THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm((z:complex) - Cx(&1)) pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_SUB_0];
      ALL_TAC] THEN
    MP_TAC(SPECL [`&3:real`; `inv(norm((z:complex) - Cx(&1)) pow 2)`]
      REAL_ARCH_POW) THEN
    REWRITE_TAC[REAL_ARITH `&1 < (&3:real)`] THEN
    DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    SUBGOAL_THEN `norm((z:complex) pow (2 EXP j) - Cx(&1)) < &1` ASSUME_TAC
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`2`; `norm((z:complex) pow (2 EXP j) - Cx(&1))`]
      REAL_POW_1_LE) THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE] THEN
    MP_TAC(SPECL [`inv(norm((z:complex) - Cx(&1)) pow 2)`; `(&3:real) pow j`;
                  `norm((z:complex) - Cx(&1)) pow 2`] REAL_LT_RMUL) THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC) in
  prove
   (`!(k:A ring) f.
       number_field k /\
       (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
              y IN ring_carrier (finite_adele_ring (ring_of_integers k))
              ==> f(ring_add (finite_adele_ring (ring_of_integers k)) x y) =
                  f x * f y) /\
       f(ring_0 (finite_adele_ring (ring_of_integers k))) = Cx(&1) /\
       continuous_map (finite_adele_topology (ring_of_integers k),euclidean) f
       ==> ?N. !x. x IN IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                           (ring_of_num (finite_adele_ring (ring_of_integers k))
                             (FACT N)))
                          (integral_finite_adeles (ring_of_integers k))
                   ==> f x = Cx(&1)`,
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` AP_ADH_NBHD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{x | x IN topspace(finite_adele_topology (ring_of_integers (k:A ring))) /\
           (f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x IN
           ball(Cx(&1),&1)}`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `euclidean:complex topology` THEN
        ASM_REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL];
        ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; IN_ELIM_THM; RING_0;
                     CENTRE_IN_BALL; REAL_LT_01]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
    ABBREV_TAC
     `G = IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
            (ring_of_num (finite_adele_ring (ring_of_integers k)) (FACT N)))
            (integral_finite_adeles (ring_of_integers k))` THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `integral_finite_adeles (ring_of_integers (k:A ring))`;
      `ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                   (FACT N)`] AP_ADH_MUL_IMAGE_OCS) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; AP_ADH_FA_NUM_UNIT;
      FACT_NZ; INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
      COMPACT_IN_INTEGRAL_FINITE_ADELES;
      RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    UNDISCH_TAC `G SUBSET {x | x IN topspace(finite_adele_topology
       (ring_of_integers (k:A ring))) /\
       (f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x IN
       ball(Cx(&1),&1)}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_BALL; dist] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `IMAGE (f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                     ->complex) G` AP_NO_SMALL_SUBGROUPS) THEN
    ANTS_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_SING] THEN MESON_TAC[]] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [ALL_TAC;
      REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_MESON_TAC[]]
          THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP_COMPLEX_RING; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM; FORALL_IN_IMAGE_2] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      DISCH_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`) THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_NORM_CX; REAL_ABS_NUM;
                      REAL_LT_REFL];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_neg (finite_adele_ring (ring_of_integers (k:A ring)))
                           x` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `x IN ring_carrier (finite_adele_ring (ring_of_integers
                      (k:A ring)))` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC]
                          THEN
      MATCH_MP_TAC(COMPLEX_FIELD `a * b = Cx(&1) ==> inv a = b`) THEN
      SUBGOAL_THEN
       `(f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
        (ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
          (ring_neg (finite_adele_ring (ring_of_integers k)) x) x) =
        f(ring_neg (finite_adele_ring (ring_of_integers k)) x) * f x`
      MP_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD_LNEG] THEN CONV_TAC COMPLEX_RING;
      MAP_EVERY X_GEN_TAC
       [`x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
      STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
                           x y` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `x IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring))) /\
        y IN ring_carrier (finite_adele_ring (ring_of_integers k))`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]]]);;

let FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN =
  let AP_ADH_TOPRING_MUL_HOMEO = prove
     (`!(r:A ring) top a.
            topological_ring r top /\ ring_unit r a
            ==> homeomorphic_map (top,top) (ring_mul r a)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
      EXISTS_TAC `ring_mul r (ring_inv r a):A->A` THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!b:A. b IN ring_carrier r ==> continuous_map (top,top) (ring_mul r b)`
      ASSUME_TAC THENL
       [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `prod_topology (top:A topology) top` THEN ASM_REWRITE_TAC[]
            THEN
        REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
        ALL_TAC] THEN
      REWRITE_TAC[homeomorphic_maps] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
                   RING_MUL_LID]) in
  let AP_ADH_MUL_IMAGE_OCS = prove
     (`!(r:A ring) top s c. topological_ring r top /\ ring_unit r c /\
         s subring_of r /\ open_in top s /\ compact_in top s
         ==> IMAGE (ring_mul r c) s subgroup_of ring_additive_group r /\
             open_in top (IMAGE (ring_mul r c) s) /\
             compact_in top (IMAGE (ring_mul r c) s)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `homeomorphic_map (top,top) (ring_mul (r:A ring) c)`
      ASSUME_TAC THENL [ASM_MESON_TAC[AP_ADH_TOPRING_MUL_HOMEO]; ALL_TAC] THEN
      SUBGOAL_THEN `(s:A->bool) SUBSET topspace top` ASSUME_TAC THENL
       [ASM_MESON_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[HOMEOMORPHIC_MAP_OPENNESS; HOMEOMORPHIC_MAP_COMPACTNESS] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `ring_additive_group (r:A ring)` THEN
      ASM_SIMP_TAC[SUBRING_IMP_SUBGROUP_ADDITIVE] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_MUL_RNEG; RING_MUL_RZERO])
          in
  let AP_ADH_FA_NUM_UNIT = prove
     (`!(k:A ring) n. number_field k /\ ~(n = 0)
         ==> ring_unit (finite_adele_ring (ring_of_integers k))
                       (ring_of_num (finite_adele_ring (ring_of_integers k))
                           n)`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD; RING_OF_NUM;
                   RING_OF_NUM_EQ_0] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO]) in
  let AP_RING_ID4 = RING_RULE
   `ring_mul (r:B ring) e ei = ring_1 r
    ==> ring_sub r a (ring_mul r e q) = ring_mul r e (ring_sub r (ring_mul r ei
        a) q)` in
  let AP_FA_FACT_COSET = prove
   (`!(k:A ring) N a.
       number_field k /\ a IN ring_carrier (finite_adele_ring (ring_of_integers
           k))
       ==> ?q. q IN ring_carrier k /\
               ring_sub (finite_adele_ring (ring_of_integers k)) a
                 (finite_adele_map (ring_of_integers k,k) I q) IN
               IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                       (ring_of_num (finite_adele_ring (ring_of_integers k))
                         (FACT N)))
                     (integral_finite_adeles (ring_of_integers k))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier k
          ==> finite_adele_map (ring_of_integers k,k) I x IN
              ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `e = ring_of_num (k:A ring) (FACT N)` THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier k /\ ~(e = ring_0 k)` STRIP_ASSUME_TAC
        THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      SIMP_TAC[DIVIDES_ZERO; FACT_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (e:A) (ring_inv k e) = ring_1 k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring (ring_of_integers k))
        (finite_adele_map (ring_of_integers k,k) I e)
        (finite_adele_map (ring_of_integers k,k) I (ring_inv k e)) =
      ring_1 (finite_adele_ring (ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `finite_adele_map (ring_of_integers k,k) I (ring_mul k (e:A) (ring_inv k
           e))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[RING_INV];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`;
      `ring_mul (finite_adele_ring (ring_of_integers k))
         (finite_adele_map (ring_of_integers k,k) I (ring_inv k (e:A))) a`]
      FINITE_ADELE_APPROXIMATION) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul k (e:A) q` THEN
    ASM_SIMP_TAC[RING_MUL; IN_IMAGE] THEN
    EXISTS_TAC
     `ring_sub (finite_adele_ring (ring_of_integers k))
       (ring_mul (finite_adele_ring (ring_of_integers k))
         (finite_adele_map (ring_of_integers k,k) I (ring_inv k (e:A))) a)
       (finite_adele_map (ring_of_integers k,k) I q)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] AP_RING_ID4) THEN
    ASM_SIMP_TAC[RING_INV]) in
  let AP_DUAL_FINITE_PART =
    let CONTINUOUS_MAP_SECTION = prove
     (`!top1 top2 top3 (f:A#B->C) c.
         continuous_map(prod_topology top1 top2,top3) f /\ c IN topspace top1
         ==> continuous_map(top2,top3) (\a. f(c,a))`,
      (* Multivariate/metric.ml *)
      ACCEPT_TAC CONTINUOUS_MAP_SECTION) in
    let TOPSPACE_IA = prove
     (`!(l:B ring). topspace(infinite_adele_topology l) =
                    ring_carrier(infinite_adele_ring l)`,
      GEN_TAC THEN REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY]
          THEN
      MATCH_MP_TAC(SET_RULE
       `(t:((B->complex)->complex)->bool) SUBSET s ==> s INTER t = t`) THEN
      REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
                  INFINITE_ADELE_RING] THEN
      SET_TAC[]) in
    prove
   (`!(k:A ring) psi.
       number_field k /\
       (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
              ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
       psi(ring_0(adele_ring k)) = Cx(&1) /\
       continuous_map (adele_topology k,euclidean) psi
       ==> (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
                  y IN ring_carrier (finite_adele_ring (ring_of_integers k))
                  ==> psi(ring_0(infinite_adele_ring k),
                          ring_add (finite_adele_ring (ring_of_integers k)) x
                              y) =
                      psi(ring_0(infinite_adele_ring k),x) *
                      psi(ring_0(infinite_adele_ring k),y)) /\
           psi(ring_0(infinite_adele_ring k),
               ring_0 (finite_adele_ring (ring_of_integers k))) = Cx(&1) /\
           continuous_map (finite_adele_topology (ring_of_integers k),euclidean)
             (\a. psi(ring_0(infinite_adele_ring k),a))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FORALL_PAIR_THM; adele_ring; PROD_RING;
        IN_CROSS]) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV)
       [GSYM(MATCH_MP RING_ADD_LZERO (ISPEC `infinite_adele_ring (k:A ring)`
           RING_0))] THEN
      ASM_SIMP_TAC[RING_0];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_SECTION THEN
      EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
      ASM_REWRITE_TAC[GSYM adele_topology; TOPSPACE_IA; RING_0]]) in
  let AP_OPEN_IN_ADD_STABLE = prove
   (`!(r:A ring) top d u.
       topological_ring r top /\ d SUBSET ring_carrier r /\
       open_in top u /\ ring_0 r IN u /\
       (!x y. x IN d /\ y IN u ==> ring_add r x y IN d)
       ==> open_in top d`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXISTS_TAC `{y:A | y IN topspace top /\ ring_sub r y x IN u}` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map (top,top) (\y. ring_sub r y (x:A))` ASSUME_TAC
        THENL
     [SUBGOAL_THEN `(\y. ring_sub r y (x:A)) =
                    (\z. ring_add r (FST z) (SND z)) o (\y. y,ring_neg r x)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; ring_sub; FST; SND]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND;
          CONTINUOUS_MAP_ID;
                      CONTINUOUS_MAP_CONST] THEN
      ASM_SIMP_TAC[RING_NEG];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB_REFL];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_add r x (ring_sub r y x) IN (d:A->bool)` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC[RING_RULE `ring_add (r:A ring) x (ring_sub r y x) = y`]]])
            in
  let AP_DUAL_OPEN_FA = prove
   (`!(k:A ring) (f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
       number_field k /\
       (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers
           (k:A ring))) /\ y IN ring_carrier (finite_adele_ring
               (ring_of_integers (k:A ring)))
              ==> f(ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
                  x y) = f x * f y) /\
       f(ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))) = Cx(&1) /\
       continuous_map (finite_adele_topology (ring_of_integers k),euclidean) f
       ==> open_in (finite_adele_topology (ring_of_integers k))
            {w | w IN ring_carrier (finite_adele_ring (ring_of_integers
                (k:A ring))) /\
                 !z. z IN (integral_finite_adeles (ring_of_integers
                     (k:A ring))) ==> f(ring_mul (finite_adele_ring
                         (ring_of_integers (k:A ring))) w z) = Cx(&1)}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
      FINITE_ADELE_CHARACTER_TRIVIAL_FACT_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MP_TAC(ISPECL [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
        `finite_adele_topology(ring_of_integers(k:A ring))`;
            `(integral_finite_adeles (ring_of_integers (k:A ring)))`;
                `(ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                    (FACT N))`]
      AP_ADH_MUL_IMAGE_OCS) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; AP_ADH_FA_NUM_UNIT;
      FACT_NZ; INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
      COMPACT_IN_INTEGRAL_FINITE_ADELES;
      RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
        THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y z. y IN IMAGE (ring_mul (finite_adele_ring
        (ring_of_integers (k:A ring))) (ring_of_num (finite_adele_ring
            (ring_of_integers (k:A ring))) (FACT N))) (integral_finite_adeles
                (ring_of_integers (k:A ring))) /\ z IN (integral_finite_adeles
                    (ring_of_integers (k:A ring)))
                        ==> ring_mul (finite_adele_ring (ring_of_integers
                            (k:A ring))) y z IN IMAGE (ring_mul
                              (finite_adele_ring (ring_of_integers (k:A ring)))
                              (ring_of_num (finite_adele_ring (ring_of_integers
                              (k:A ring))) (FACT N))) (integral_finite_adeles
                              (ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
          DISCH_TAC THEN X_GEN_TAC
              `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC
                  THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_mul (finite_adele_ring
          (ring_of_integers (k:A ring))) u z` THEN
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC
          THEN
      REWRITE_TAC[RING_OF_NUM] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC AP_OPEN_IN_ADD_STABLE THEN
    EXISTS_TAC `(finite_adele_ring (ring_of_integers (k:A ring)))` THEN
        EXISTS_TAC `IMAGE (ring_mul (finite_adele_ring (ring_of_integers
            (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers
                (k:A ring))) (FACT N))) (integral_finite_adeles
                    (ring_of_integers (k:A ring)))` THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
                 RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
            ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD] THEN X_GEN_TAC
        `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
            ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_MUL; COMPLEX_MUL_LID]) in
  let AP_DUAL_CLOSED_FA = prove
   (`!(k:A ring) (f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
       number_field k /\ continuous_map ((finite_adele_topology
           (ring_of_integers (k:A ring))),euclidean) f
       ==> closed_in (finite_adele_topology (ring_of_integers (k:A ring)))
            {w | w IN ring_carrier (finite_adele_ring (ring_of_integers
                (k:A ring))) /\
                 !z. z IN (integral_finite_adeles (ring_of_integers
                     (k:A ring))) ==> f(ring_mul (finite_adele_ring
                         (ring_of_integers (k:A ring))) w z) = Cx(&1)}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `topological_ring (finite_adele_ring (ring_of_integers
        (k:A ring))) (finite_adele_topology (ring_of_integers (k:A ring)))`
            MP_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
                   RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]; ALL_TAC] THEN
    REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
        THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!z. z IN (integral_finite_adeles (ring_of_integers
        (k:A ring))) ==> continuous_map ((finite_adele_topology
            (ring_of_integers (k:A ring))),euclidean) (\w.
                (f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                    (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
                        w z))`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
         DISCH_TAC THEN
      SUBGOAL_THEN `(\w.
          (f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
              (ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) w z))
                  =
                    (f:((A->bool)->(num->A->bool)#
                        (num->A->bool)->bool)->complex) o (\p. ring_mul
                            (finite_adele_ring (ring_of_integers (k:A ring)))
                              (FST p) (SND p)) o
                              (\w:(A->bool)->(num->A->bool)#
                              (num->A->bool)->bool. w,z)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; FST; SND]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
          `(finite_adele_topology (ring_of_integers (k:A ring)))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `prod_topology
          (finite_adele_topology (ring_of_integers (k:A ring)))
              (finite_adele_topology (ring_of_integers (k:A ring)))` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND;
          CONTINUOUS_MAP_ID;
                      CONTINUOUS_MAP_CONST] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{w | w IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))
         /\ !z. z IN (integral_finite_adeles (ring_of_integers (k:A ring))) ==>
             f(ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) w z)
                 = Cx(&1)} =
      INTERS (IMAGE (\z. {w | w IN topspace (finite_adele_topology
          (ring_of_integers (k:A ring))) /\ f(ring_mul (finite_adele_ring
              (ring_of_integers (k:A ring))) w z) IN {Cx(&1)}})
              (integral_finite_adeles (ring_of_integers (k:A ring))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[INTERS_IMAGE; EXTENSION; IN_ELIM_THM; IN_SING;
                  NOT_IN_EMPTY] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC
          `w:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      EQ_TAC THENL
       [MESON_TAC[];
        DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC
          `ring_1 (finite_adele_ring (ring_of_integers (k:A ring)))`) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_INTERS THEN CONJ_TAC THENL
     [REWRITE_TAC[IMAGE_EQ_EMPTY] THEN ASM SET_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC
          `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC
              THEN BETA_TAC THEN
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclidean:complex topology` THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GSYM CLOSED_IN; CLOSED_SING]]) in
  let AP_TRACE_INTEGER = prove
   (`!(k:A ring) x.
       number_field k /\ x IN ring_carrier k /\
       integer(sum (complex_embeddings k) (\g. Re(g x)))
       ==> algebra_trace (subfield_generated k {},k) I x IN
           ring_carrier(ring_of_integers k)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `tx = algebra_trace (subfield_generated (k:A ring) {},k) (I:A->A)
         x` THEN
    SUBGOAL_THEN `tx IN ring_carrier(subfield_generated (k:A ring) {})`
    ASSUME_TAC THENL
     [EXPAND_TAC "tx" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]; ALL_TAC]
         THEN
    SUBGOAL_THEN `(tx:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]; ALL_TAC]
         THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
    MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`]
        COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`; `x:A`]
      NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`; `tx:A`]
      COMPLEX_EMBEDDINGS_PRIME_SUBFIELD_REAL) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN REWRITE_TAC[real] THEN DISCH_TAC
        THEN
    SUBGOAL_THEN
     `Re((g0:A->complex) tx) = sum (complex_embeddings (k:A ring)) (\g. Re(g
         x))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RE_VSUM; FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
    ABBREV_TAC `t = sum (complex_embeddings (k:A ring)) (\g. Re(g x))` THEN
    SUBGOAL_THEN `(tx:A) = ring_of_int (k:A ring) (int_of_real t)` SUBST1_TAC
        THENL
     [SUBGOAL_THEN `(g0:A->complex) tx = g0(ring_of_int k (int_of_real t))`
      MP_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g0:A->complex`]
          RING_HOMOMORPHISM_RING_OF_INT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[COMPLEX_RING_OF_INT; COMPLEX_EQ; RE_CX; IM_CX] THEN
        ASM_SMT_TAC[int_tybij];
        ASM_SMT_TAC[RING_OF_INT]];
      REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS]]) in
  let AP_DUAL_CODIFF = prove
   (`!(k:A ring) psi r.
       number_field k /\
       (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
              ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
       (!a. a IN ring_carrier k ==> psi(adele_map k a) = Cx(&1)) /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                =
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
       r IN ring_carrier k /\
       (!z. z IN (integral_finite_adeles (ring_of_integers (k:A ring)))
            ==> psi(ring_0(infinite_adele_ring k),ring_mul (finite_adele_ring
                (ring_of_integers (k:A ring))) (finite_adele_map
                    (ring_of_integers (k:A ring),k) (I:A->A) r) z) = Cx(&1))
       ==> r IN number_field_codifferent (subfield_generated k {},k) I`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[NUMBER_FIELD_CODIFFERENT_PRIME_SUBFIELD; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC AP_TRACE_INTEGER THEN ASM_SIMP_TAC[RING_MUL] THEN
    ABBREV_TAC `x = ring_mul k r (s:A)` THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,infinite_adele_ring k)
                    (infinite_adele_map (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP]; ALL_TAC] THEN
    SUBGOAL_THEN `infinite_adele_map k (x:A) IN
        ring_carrier(infinite_adele_ring k) /\
                  finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A) x
                      IN ring_carrier (finite_adele_ring (ring_of_integers
                          (k:A ring))) /\ finite_adele_map (ring_of_integers
                              (k:A ring),k) (I:A->A) r IN ring_carrier
                              (finite_adele_ring (ring_of_integers (k:A ring)))`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
         THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A) s
        IN (integral_finite_adeles (ring_of_integers (k:A ring)))` ASSUME_TAC
            THENL
     [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `s:A`]
        FINITE_ADELE_MAP_INTEGRAL) THEN
      ASM_REWRITE_TAC[IMAGE_I];
      ALL_TAC] THEN
    SUBGOAL_THEN `psi(ring_0(infinite_adele_ring k),finite_adele_map
        (ring_of_integers (k:A ring),k) (I:A->A) x) = Cx(&1)` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN
      MP_TAC(ISPECL [`k:A ring`; `(finite_adele_ring (ring_of_integers
          (k:A ring)))`; `finite_adele_map (ring_of_integers (k:A ring),k)
              (I:A->A)`] RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "x" THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(r:A) IN ring_carrier k`) (ASSUME `(s:A) IN ring_carrier
            k`))]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `psi(infinite_adele_map k (x:A),ring_0 (finite_adele_ring
        (ring_of_integers (k:A ring)))) = Cx(&1)` MP_TAC THENL
     [SUBGOAL_THEN `psi(adele_map k (x:A)) = Cx(&1)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[adele_map] THEN
      SUBGOAL_THEN
       `(infinite_adele_map k (x:A),finite_adele_map (ring_of_integers
           (k:A ring),k) (I:A->A) x) =
        ring_add (adele_ring k) (infinite_adele_map k x,ring_0
            (finite_adele_ring (ring_of_integers (k:A ring))))
                                (ring_0(infinite_adele_ring k),finite_adele_map
                              (ring_of_integers (k:A ring),k) (I:A->A) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[adele_ring; PROD_RING; RING_ADD_RZERO; RING_ADD_LZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(infinite_adele_map k (x:A),ring_0 (finite_adele_ring (ring_of_integers
           (k:A ring)))) IN ring_carrier(adele_ring k) /\
        (ring_0(infinite_adele_ring k),finite_adele_map (ring_of_integers
            (k:A ring),k) (I:A->A) x) IN ring_carrier(adele_ring k)`
      STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `sum (complex_embeddings k) (\g. Re(infinite_adele_map k (x:A)
        g)) =
                  sum (complex_embeddings k) (\g. Re(g x))` SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[infinite_adele_map; RESTRICTION];
      ALL_TAC] THEN
    REWRITE_TAC[CEXP_EQ_1] THEN
    REWRITE_TAC[complex_mul; RE; IM; RE_CX; IM_CX; RE_II; IM_II] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `sum (complex_embeddings (k:A ring)) (\g. Re(g x)) = n`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MP_TAC PI_NZ THEN CONV_TAC REAL_RING) in
  let AP_DUAL_BOUNDED = prove
   (`!(k:A ring) psi.
       number_field k /\
       (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
              ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
       psi(ring_0(adele_ring k)) = Cx(&1) /\
       continuous_map (adele_topology k,euclidean) psi /\
       (!a. a IN ring_carrier k ==> psi(adele_map k a) = Cx(&1)) /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                =
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g)))))
       ==> ?c. ring_unit (finite_adele_ring (ring_of_integers (k:A ring))) c /\
               {w | w IN ring_carrier (finite_adele_ring (ring_of_integers
                   (k:A ring))) /\
                    !z. z IN (integral_finite_adeles (ring_of_integers
                        (k:A ring))) ==> psi(ring_0(infinite_adele_ring
                            (k:A ring)),ring_mul (finite_adele_ring
                              (ring_of_integers (k:A ring))) w z) = Cx(&1)}
               SUBSET IMAGE (ring_mul (finite_adele_ring (ring_of_integers
                   (k:A ring))) c) (integral_finite_adeles (ring_of_integers
                       (k:A ring)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->complex`] AP_DUAL_FINITE_PART) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `\a.
        (psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->complex)(ring_0(infinite_adele_ring
                (k:A ring)),a)`]
      FINITE_ADELE_CHARACTER_TRIVIAL_FACT_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "N"))
        THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
        `I:A->A`]
      NUMBER_FIELD_CODIFFERENT_FRACTIONAL) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; NUMBER_FIELD_IMP_FIELD;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED); I_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "D")))) THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
         `I:A->A`]
        RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; I_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    SUBGOAL_THEN `(integral_finite_adeles (ring_of_integers (k:A ring))) SUBSET
        ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
            ASSUME_TAC THENL
     [MP_TAC(ISPEC `ring_of_integers (k:A ring)`
         INTEGRAL_FINITE_ADELES_SUBRING) THEN
      SIMP_TAC[subring_of];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET]) THEN
    SUBGOAL_THEN `ring_unit (finite_adele_ring (ring_of_integers (k:A ring)))
        ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d)`
            ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    EXISTS_TAC `ring_inv (finite_adele_ring (ring_of_integers (k:A ring)))
        ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d)` THEN
            ASM_SIMP_TAC[RING_UNIT_INV] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC
        `w:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "W")) THEN
    EXISTS_TAC `ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
        ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d) w` THEN
            CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`;
        `w:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] AP_FA_FACT_COSET)
            THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
          STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `(u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
            ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN (integral_finite_adeles (ring_of_integers (k:A ring)))
          ==> psi(ring_0(infinite_adele_ring (k:A ring)),ring_mul
              (finite_adele_ring (ring_of_integers (k:A ring))) (ring_sub
                  (finite_adele_ring (ring_of_integers (k:A ring))) w
                      ((finite_adele_map (ring_of_integers (k:A ring),k)
                          (I:A->A)) q0)) z) = Cx(&1)`
    (LABEL_TAC "S") THENL
     [X_GEN_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
         DISCH_TAC THEN
      SUBGOAL_THEN `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
          ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
              ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "N" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) u
          z` THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_NUM] THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN (integral_finite_adeles (ring_of_integers (k:A ring))) ==>
         psi(ring_0(infinite_adele_ring (k:A ring)),ring_mul (finite_adele_ring
             (ring_of_integers (k:A ring))) ((finite_adele_map
                 (ring_of_integers (k:A ring),k) (I:A->A)) q0) z) = Cx(&1)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
         DISCH_TAC THEN
      SUBGOAL_THEN `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
          ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
              ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `psi(ring_0(infinite_adele_ring (k:A ring)),ring_mul
          (finite_adele_ring (ring_of_integers (k:A ring))) w z) = Cx(&1)`
              MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) w z =
        ring_add (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
            (finite_adele_ring (ring_of_integers (k:A ring)))
                ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A))
                    q0) z)
          (ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) (ring_sub
              (finite_adele_ring (ring_of_integers (k:A ring))) w
                  ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A))
                      q0)) z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r (w:B) j z. w IN ring_carrier r /\ j IN ring_carrier r /\
                        z IN ring_carrier r
            ==> ring_mul r w z =
                ring_add r (ring_mul r j z) (ring_mul r (ring_sub r w j) z)`)
                    THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_OF_NUM; COMPLEX_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
        `psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->complex`; `q0:A`] AP_DUAL_CODIFF) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul (k:A ring) d q0 IN ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL
     [USE_THEN "D" (MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
         ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d) w =
      ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
          ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A))
              (ring_mul k d q0))
        (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
            ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d)
          (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
              (ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                  (FACT N)) u))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(finite_adele_ring (ring_of_integers
         (k:A ring)))`; `(finite_adele_map (ring_of_integers (k:A ring),k)
             (I:A->A))`] RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC(RING_RULE
       `!r (w:B) j e m. w IN ring_carrier r /\ j IN ring_carrier r /\
                        e IN ring_carrier r /\ m IN ring_carrier r /\
                        ring_sub r w j = m
          ==> ring_mul r e w =
              ring_add r (ring_mul r e j) (ring_mul r e m)`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_ADD THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING] THEN
    ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; RING_MUL; IMAGE_I] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBRING; FINITE_ADELE_MAP_INTEGRAL;
                 IMAGE_I] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBRING; IN_SUBRING_NUM]) in
  prove
   (`!(k:A ring) psi.
       number_field k /\
       adelic_additive_character k psi /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                =
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g)))))
       ==> open_in (finite_adele_topology (ring_of_integers k))
            {w | w IN ring_carrier (finite_adele_ring (ring_of_integers
                (k:A ring))) /\
                 !z. z IN (integral_finite_adeles (ring_of_integers
                     (k:A ring))) ==> psi(ring_0(infinite_adele_ring
                         (k:A ring)),ring_mul (finite_adele_ring
                             (ring_of_integers (k:A ring))) w z) = Cx(&1)} /\
           compact_in (finite_adele_topology (ring_of_integers k))
            {w | w IN ring_carrier (finite_adele_ring (ring_of_integers
                (k:A ring))) /\
                 !z. z IN (integral_finite_adeles (ring_of_integers
                     (k:A ring))) ==> psi(ring_0(infinite_adele_ring
                         (k:A ring)),ring_mul (finite_adele_ring
                             (ring_of_integers (k:A ring))) w z) = Cx(&1)}`,
    REWRITE_TAC[adelic_additive_character] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->complex`] AP_DUAL_FINITE_PART) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `\a.
        (psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->complex)(ring_0(infinite_adele_ring
                (k:A ring)),a)`] AP_DUAL_OPEN_FA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `\a.
        (psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->complex)(ring_0(infinite_adele_ring
                (k:A ring)),a)`] AP_DUAL_CLOSED_FA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->complex`] AP_DUAL_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
        `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC)
            THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `IMAGE (ring_mul (finite_adele_ring (ring_of_integers
        (k:A ring))) c) (integral_finite_adeles (ring_of_integers (k:A ring)))`
            THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
         `finite_adele_topology(ring_of_integers(k:A ring))`;
      `(integral_finite_adeles (ring_of_integers (k:A ring)))`;
          `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
              AP_ADH_MUL_IMAGE_OCS) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
      INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
      COMPACT_IN_INTEGRAL_FINITE_ADELES;
      RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]);;

let FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM =
  let AP_ADH_FA_RING_OF_NUM = prove
     (`!(r:A ring) m.
            ring_of_num (finite_adele_ring r) m =
            RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
             (\P. ring_of_num (fraction_ring(adic_completion_ring r P)) m)`,
      GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ring_of_num; FINITE_ADELE_RING] THEN BETA_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN BETA_TAC THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]) in
  let AP_ADH_FACT_IN_IDEAL_POW = prove
     (`!(r:A ring) P N.
            ring_ideal r P /\ FINITE(ring_carrier(quotient_ring r P))
            ==> ?m. !n. m <= n ==> ring_of_num r (FACT n) IN ideal_pow r P N`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `quotient_ring r (P:A->bool)` RING_CHAR_FINITE) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `c = ring_char(quotient_ring r (P:A->bool))` THEN DISCH_TAC
          THEN
      EXISTS_TAC `c EXP N` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`n:num`; `c EXP N`] DIVIDES_FACT) THEN
      ASM_SIMP_TAC[LE_1; EXP_EQ_0] THEN
      REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC)
          THEN
      SUBGOAL_THEN
       `!m p. ring_of_num r (m EXP p) = ring_pow r (ring_of_num (r:A ring) m) p`
      ASSUME_TAC THENL
       [GEN_TAC THEN INDUCT_TAC THEN
        ASM_REWRITE_TAC[EXP; ring_pow; RING_OF_NUM_1; RING_OF_NUM_MUL];
        ASM_REWRITE_TAC[RING_OF_NUM_MUL]] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_OF_NUM; RING_POW_IN_IDEAL_POW;
                   GSYM RING_CHAR_QUOTIENT_RING_DIVIDES; DIVIDES_REFL]) in
  let AP_ADH_ADIC_COMPONENT = prove
     (`!(r:A ring) P N m b.
            ring_ideal r P /\ ring_of_num r m IN ideal_pow r P N /\
            b IN ring_carrier(adic_completion_ring r P)
            ==> ring_sub (fraction_ring(adic_completion_ring r P))
                 (ring_0 (fraction_ring(adic_completion_ring r P)))
                 (ring_mul (fraction_ring(adic_completion_ring r P))
                   (ring_of_num (fraction_ring(adic_completion_ring r P)) m)
                   (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a} b))
                IN IMAGE (ring_fractionate (adic_completion_ring r P)
                            {a | ring_regular (adic_completion_ring r P) a})
                         (ideal_pow (adic_completion_ring r P)
                           (ideal_generated (adic_completion_ring r P)
                             (IMAGE (adic_completion_ring_map r P) P)) N)`,
      REPEAT STRIP_TAC THEN
      ABBREV_TAC `s = adic_completion_ring (r:A ring) P` THEN
      ABBREV_TAC `f = ring_fractionate (s:(num->A->bool) ring) {a |
          ring_regular s
          a}` THEN
      SUBGOAL_THEN `ring_homomorphism (s,fraction_ring s)
                      (f:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)`
       (fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
         [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
          RING_HOMOMORPHISM_RING_OF_NUM]) THENL
       [EXPAND_TAC "f" THEN REWRITE_TAC[fraction_ring] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN
        REWRITE_TAC[RING_MULTSYS_REGULAR];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_homomorphism (r,s) (adic_completion_ring_map r
          (P:A->bool))`
       (fun th -> ASSUME_TAC th THEN
                  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)) THENL
       [EXPAND_TAC "s" THEN MATCH_MP_TAC
           RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `IMAGE (adic_completion_ring_map r P) (P:A->bool) SUBSET
          ring_carrier s`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]
           o
          check (is_comb o concl)) THEN
        MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_of_num s m IN ideal_pow s (ideal_generated s
                      (IMAGE (adic_completion_ring_map r P) (P:A->bool))) N`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `s:(num->A->bool) ring`;
          `adic_completion_ring_map r (P:A->bool)`; `P:A->bool`;
          `ideal_generated s (IMAGE (adic_completion_ring_map r P)
              (P:A->bool))`;
          `N:num`] IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
         [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
          MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
          DISCH_THEN(MP_TAC o SPEC `ring_of_num r m:A`) THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_sub s (ring_0 s) (ring_mul s (ring_of_num s m)
          (b:num->A->bool))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_0; RING_MUL; RING_OF_NUM];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; IN_RING_IDEAL_0] THEN
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
            ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]]) in
  let AP_ADH_NBHD_COMPONENT = prove
     (`!(r:A ring) P w.
            dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
            FINITE(ring_carrier(quotient_ring r P)) /\
            open_in (adic_completion_field_topology r P) w /\
            ring_0 (fraction_ring (adic_completion_ring r P)) IN w
            ==> ?m. !n a. m <= n /\
                          a IN IMAGE (ring_fractionate (adic_completion_ring r
                              P)
                                       {a | ring_regular (adic_completion_ring r
                                           P) a})
                                     (ring_carrier(adic_completion_ring r P))
                          ==> ring_mul (fraction_ring (adic_completion_ring r
                              P))
                               (ring_of_num (fraction_ring
                              (adic_completion_ring r
                                   P))
                                 (FACT n)) a IN w`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
        `w:((num->A->bool)#(num->A->bool)->bool)->bool`;
        `ring_0 (fraction_ring (adic_completion_ring (r:A ring) P))`]
       ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `N:num`]
          AP_ADH_FACT_IN_IDEAL_POW) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `a:(num->A->bool)#(num->A->bool)->bool`]
          THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b:num->A->bool` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))
           THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `N:num`) THEN REWRITE_TAC[LE_REFL] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_NUM; fraction_ring] THEN
        MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN
        ASM_REWRITE_TAC[RING_MULTSYS_REGULAR];
        MATCH_MP_TAC AP_ADH_ADIC_COMPONENT THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]]) in
  let AP_ADH_NBHD = prove
     (`!k:A ring. number_field k
       ==> !v. open_in (finite_adele_topology (ring_of_integers k)) v /\
               ring_0 (finite_adele_ring (ring_of_integers k)) IN v
               ==> ?n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                        (ring_of_num (finite_adele_ring (ring_of_integers k))
                                     (FACT n)))
                       (integral_finite_adeles (ring_of_integers k)) SUBSET v`,
      X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
      X_GEN_TAC `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))` ASSUME_TAC
          THENL
       [ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o
        SPEC `ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))` o
        GEN_REWRITE_RULE I [MATCH_MP OPEN_IN_FINITE_ADELE_TOPOLOGY
          (ASSUME `dedekind_domain (ring_of_integers (k:A ring))`)]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN
        `w:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "open") (CONJUNCTS_THEN2 (LABEL_TAC "fin")
         (CONJUNCTS_THEN2 (LABEL_TAC "zero" o BETA_RULE o
            REWRITE_RULE[FINITE_ADELE_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                         IN_ELIM_THM])
          (LABEL_TAC "sub"))))) THEN
      SUBGOAL_THEN
       `!P. ?m. prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 (ring_of_integers (k:A ring))})
                ==> !n a. m <= n /\
                      a IN IMAGE
                       (ring_fractionate (adic_completion_ring (ring_of_integers
                           k) P)
                        {a | ring_regular (adic_completion_ring
                            (ring_of_integers
                            k) P) a})
                       (ring_carrier(adic_completion_ring (ring_of_integers k)
                           P))
                      ==> ring_mul
                           (fraction_ring (adic_completion_ring
                              (ring_of_integers
                               k) P))
                           (ring_of_num
                             (fraction_ring (adic_completion_ring
                                 (ring_of_integers k) P))
                             (FACT n)) a IN w P`
      MP_TAC THENL
       [X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
        STRIP_TAC THEN MATCH_MP_TAC AP_ADH_NBHD_COMPONENT THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
        REWRITE_TAC[SKOLEM_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `M:(A->bool)->num` (LABEL_TAC "M"))] THEN
      SUBGOAL_THEN
       `?a. !P. prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 (ring_of_integers (k:A ring))}) /\
                ~(w P = IMAGE
                         (ring_fractionate (adic_completion_ring
                             (ring_of_integers
                             k) P)
                          {a | ring_regular (adic_completion_ring
                              (ring_of_integers k) P) a})
                         (ring_carrier (adic_completion_ring (ring_of_integers
                             k)
                             P)))
                ==> (M:(A->bool)->num) P <= a`
      (X_CHOOSE_THEN `n:num` (LABEL_TAC "bd")) THENL
       [REMOVE_THEN "fin" (MP_TAC o MATCH_MP (ISPEC `M:(A->bool)->num`
           FINITE_IMAGE)) THEN
        REWRITE_TAC[num_FINITE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `n:num` THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM]
          THEN
      DISCH_THEN(LABEL_TAC "x" o CONJUNCT2) THEN
      REMOVE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[FINITE_ADELE_RING; AP_ADH_FA_RING_OF_NUM] THEN BETA_TAC THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN BETA_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN BETA_TAC THEN
      REMOVE_THEN "x" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      ASM_CASES_TAC
       `w (P:A->bool) =
        IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers (k:A
            ring)) P)
                {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
                    a})
              (ring_carrier (adic_completion_ring (ring_of_integers k) P))`
                  THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
        ASM_SIMP_TAC[SUBRING_ADIC_COMPLETION_INTEGERS; IN_SUBRING_NUM];
        REMOVE_THEN "M" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        REMOVE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let AP_ADH_TOPRING_MUL_HOMEO = prove
     (`!(r:A ring) top a.
            topological_ring r top /\ ring_unit r a
            ==> homeomorphic_map (top,top) (ring_mul r a)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
      EXISTS_TAC `ring_mul r (ring_inv r a):A->A` THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!b:A. b IN ring_carrier r ==> continuous_map (top,top) (ring_mul r b)`
      ASSUME_TAC THENL
       [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `prod_topology (top:A topology) top` THEN ASM_REWRITE_TAC[]
            THEN
        REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
        ALL_TAC] THEN
      REWRITE_TAC[homeomorphic_maps] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
                   RING_MUL_LID]) in
  let AP_ADH_FACT_SUC_IMAGE = prove
     (`!(r:A ring) s n. s subring_of r
         ==> IMAGE (ring_mul r (ring_of_num r (FACT(SUC n)))) s SUBSET
             IMAGE (ring_mul r (ring_of_num r (FACT n))) s`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
      EXISTS_TAC `ring_mul r (ring_of_num r (SUC n)) (x:A)` THEN CONJ_TAC THENL
       [REWRITE_TAC[FACT; RING_OF_NUM_MUL] THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_NUM] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
        REWRITE_TAC[RING_OF_NUM];
        ASM_MESON_TAC[subring_of; IN_SUBRING_NUM]]) in
  let AP_ADH_MUL_IMAGE_OCS = prove
     (`!(r:A ring) top s c. topological_ring r top /\ ring_unit r c /\
         s subring_of r /\ open_in top s /\ compact_in top s
         ==> IMAGE (ring_mul r c) s subgroup_of ring_additive_group r /\
             open_in top (IMAGE (ring_mul r c) s) /\
             compact_in top (IMAGE (ring_mul r c) s)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `homeomorphic_map (top,top) (ring_mul (r:A ring) c)`
      ASSUME_TAC THENL [ASM_MESON_TAC[AP_ADH_TOPRING_MUL_HOMEO]; ALL_TAC] THEN
      SUBGOAL_THEN `(s:A->bool) SUBSET topspace top` ASSUME_TAC THENL
       [ASM_MESON_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[HOMEOMORPHIC_MAP_OPENNESS; HOMEOMORPHIC_MAP_COMPACTNESS] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `ring_additive_group (r:A ring)` THEN
      ASM_SIMP_TAC[SUBRING_IMP_SUBGROUP_ADDITIVE] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_MUL_RNEG; RING_MUL_RZERO])
          in
  let AP_ADH_FA_NUM_UNIT = prove
     (`!(k:A ring) n. number_field k /\ ~(n = 0)
         ==> ring_unit (finite_adele_ring (ring_of_integers k))
                       (ring_of_num (finite_adele_ring (ring_of_integers k))
                           n)`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD; RING_OF_NUM;
                   RING_OF_NUM_EQ_0] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO]) in
  let AP_RING_ID1 = RING_RULE `ring_add (r:B ring) x (ring_sub r b x) = b` in
  let AP_RING_ID2 = RING_RULE
    `ring_sub (r:B ring) b c = ring_add r (ring_sub r b a) (ring_sub r a c)` in
  let AP_RING_ID3 = RING_RULE
    `ring_sub (r:B ring) x y = ring_neg r (ring_sub r y x)` in
  let AP_FA_G_MONO = prove
   (`!(k:A ring) m n.
       m <= n
       ==> IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                   (ring_of_num (finite_adele_ring (ring_of_integers k))
                     (FACT n)))
                 (integral_finite_adeles (ring_of_integers k)) SUBSET
           IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                   (ring_of_num (finite_adele_ring (ring_of_integers k))
                     (FACT m)))
                 (integral_finite_adeles (ring_of_integers k))`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[LE_EXISTS; LEFT_IMP_EXISTS_THM] THEN
    ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN REWRITE_TAC[FORALL_UNWIND_THM2] THEN
    INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; SUBSET_REFL] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
             (ring_of_num (finite_adele_ring (ring_of_integers k))
               (FACT(m + d))))
            (integral_finite_adeles (ring_of_integers (k:A ring)))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC AP_ADH_FACT_SUC_IMAGE THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING]) in
  let AP_SB_UNIFORM_GENERIC = prove
   (`!(R:B ring) top (G:num->B->bool) (h:B->complex).
       topological_ring R top /\
       (!n. G n SUBSET ring_carrier R /\ ring_0 R IN G n /\
            (!x. x IN G n ==> ring_neg R x IN G n) /\
            (!x y. x IN G n /\ y IN G n ==> ring_add R x y IN G n) /\
            open_in top (G n)) /\
       (!m n. m <= n ==> G n SUBSET G m) /\
       (!v. open_in top v /\ ring_0 R IN v ==> ?n. G n SUBSET v) /\
       (!s. open_in top {x | x IN ring_carrier R /\ h x IN s}) /\
       compact_in top
        (top closure_of {x | x IN ring_carrier R /\ ~(h x = Cx(&0))})
       ==> ?N. !x y. x IN ring_carrier R /\ y IN ring_carrier R /\
                     ring_sub R y x IN G N ==> h y = h x`,
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ABBREV_TAC
     `K = top closure_of {x:B | x IN ring_carrier R /\ ~(h x = Cx(&0))}` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `topspace top = ring_carrier(R:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN K ==> x IN ring_carrier R` ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN REWRITE_TAC[GSYM SUBSET] THEN
      ASM_SMT_TAC[CLOSURE_OF_SUBSET_TOPSPACE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. a IN ring_carrier R
          ==> ?n. !z. z IN (G:num->B->bool) n ==> h(ring_add R a z) =
              (h:B->complex) a`
    MP_TAC THENL
     [X_GEN_TAC `a:B` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `{z | z IN ring_carrier R /\
             ring_add R a z IN
             {x | x IN ring_carrier R /\ (h:B->complex) x IN {h a}}}`) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ISPECL [`\z:B. ring_add R (a:B) z`; `top:B topology`;
                         `top:B topology`;
                         `{x | x IN ring_carrier R /\ (h:B->complex) x IN {h
                             a}}`]
            OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
          MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN
          ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
          REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
          ASM_SIMP_TAC[RING_0; RING_ADD_RZERO]];
        MATCH_MP_TAC MONO_EXISTS THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN MESON_TAC[]];
      DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      DISCH_THEN(X_CHOOSE_TAC `n:B->num`)] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
    DISCH_THEN(MP_TAC o SPEC
     `IMAGE (\a. {y | y IN ring_carrier R /\
                      ring_sub R y a IN (G:num->B->bool)(n a)}) K`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(a:B) IN ring_carrier R` ASSUME_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`\y:B. ring_sub R y (a:B)`; `top:B topology`;
                       `top:B topology`; `(G:num->B->bool)(n(a:B))`]
          OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
        REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `a:B` THEN DISCH_TAC THEN EXISTS_TAC `a:B` THEN
        SUBGOAL_THEN `(a:B) IN ring_carrier R` ASSUME_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_SUB_REFL]];
      DISCH_THEN(X_CHOOSE_THEN `V:(B->bool)->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL
     [`\a. {y | y IN ring_carrier R /\ ring_sub R y a IN (G:num->B->bool)(n
         a)}`;
      `K:B->bool`; `V:(B->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `fs:B->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPEC `IMAGE (n:B->num) fs` num_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    EXISTS_TAC `N:num` THEN
    SUBGOAL_THEN
     `!a b. a IN K /\ b IN ring_carrier R /\
            ring_sub R b a IN (G:num->B->bool) N ==> (h:B->complex) b = h a`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `?c. c IN fs /\ ring_sub R a c IN (G:num->B->bool)(n c)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `K SUBSET UNIONS (IMAGE (\a. {y | y IN ring_carrier R /\
            ring_sub R y a IN (G:num->B->bool)(n a)}) fs)` THEN
        REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `a:B`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(c:B) IN ring_carrier R /\ (a:B) IN ring_carrier R`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `fs SUBSET (K:B->bool)` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub R b c IN (G:num->B->bool)(n(c:B))` ASSUME_TAC THENL
       [MP_TAC(INST [`R:B ring`,`r:B ring`] AP_RING_ID2) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o SPEC `n(c:B):num`) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(G:num->B->bool) N SUBSET G(n(c:B))` MP_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_add R c (ring_sub R a c) = (a:B) /\
                    ring_add R c (ring_sub R b c) = (b:B)`
      (fun th -> MP_TAC th) THENL
       [CONJ_TAC THEN MATCH_MP_TAC(GEN_ALL AP_RING_ID1) THEN ASM_REWRITE_TAC[];
        DISCH_THEN(CONJUNCTS_THEN2 (fun th1 -> SUBST1_TAC(SYM th1))
                    (fun th2 -> SUBST1_TAC(SYM th2)))] THEN
      FIRST_ASSUM(MP_TAC o SPEC `ring_sub R b (c:B)` o
        C MATCH_MP (ASSUME `(c:B) IN ring_carrier R`)) THEN
      FIRST_ASSUM(MP_TAC o SPEC `ring_sub R a (c:B)` o
        C MATCH_MP (ASSUME `(c:B) IN ring_carrier R`)) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `(x:B) IN K` THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(y:B) IN K` THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]
         THEN
      MP_TAC(INST [`R:B ring`,`r:B ring`] AP_RING_ID3) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o SPEC `N:num`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:B->complex) x = Cx(&0) /\ h y = Cx(&0)`
      (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`top:B topology`;
                   `{x:B | x IN ring_carrier R /\ ~(h x = Cx(&0))}`]
      CLOSURE_OF_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET_RESTRICT] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `x:B` th) THEN MP_TAC(SPEC `y:B` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]) in
  let AP_FA_SB_UNIFORM = prove
   (`!(k:A ring) h.
       number_field k /\
       schwartz_bruhat (finite_adele_topology (ring_of_integers k)) h
       ==> ?N. !x y.
            x IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
            y IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
            ring_sub (finite_adele_ring (ring_of_integers k)) y x IN
            IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                    (ring_of_num (finite_adele_ring (ring_of_integers k))
                      (FACT N)))
                  (integral_finite_adeles (ring_of_integers k))
            ==> h y = h x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [schwartz_bruhat]) THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `\n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
             (ring_of_num (finite_adele_ring (ring_of_integers k)) (FACT n)))
            (integral_finite_adeles (ring_of_integers k))`]
     AP_SB_UNIFORM_GENERIC)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`finite_adele_ring(ring_of_integers(k:A ring))`;
        `finite_adele_topology(ring_of_integers(k:A ring))`;
        `integral_finite_adeles (ring_of_integers (k:A ring))`;
        `ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                     (FACT n)`] AP_ADH_MUL_IMAGE_OCS) THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; AP_ADH_FA_NUM_UNIT;
        FACT_NZ; INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
        COMPACT_IN_INTEGRAL_FINITE_ADELES;
        RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
      REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      MESON_TAC[AP_FA_G_MONO];
      MATCH_MP_TAC AP_ADH_NBHD THEN ASM_REWRITE_TAC[]]) in
  let AP_RING_ID4 = RING_RULE
   `ring_mul (r:B ring) e ei = ring_1 r
    ==> ring_sub r a (ring_mul r e q) = ring_mul r e (ring_sub r (ring_mul r ei
        a) q)` in
  let AP_FA_FACT_COSET = prove
   (`!(k:A ring) N a.
       number_field k /\ a IN ring_carrier (finite_adele_ring (ring_of_integers
           k))
       ==> ?q. q IN ring_carrier k /\
               ring_sub (finite_adele_ring (ring_of_integers k)) a
                 (finite_adele_map (ring_of_integers k,k) I q) IN
               IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                       (ring_of_num (finite_adele_ring (ring_of_integers k))
                         (FACT N)))
                     (integral_finite_adeles (ring_of_integers k))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier k
          ==> finite_adele_map (ring_of_integers k,k) I x IN
              ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `e = ring_of_num (k:A ring) (FACT N)` THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier k /\ ~(e = ring_0 k)` STRIP_ASSUME_TAC
        THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      SIMP_TAC[DIVIDES_ZERO; FACT_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (e:A) (ring_inv k e) = ring_1 k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring (ring_of_integers k))
        (finite_adele_map (ring_of_integers k,k) I e)
        (finite_adele_map (ring_of_integers k,k) I (ring_inv k e)) =
      ring_1 (finite_adele_ring (ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `finite_adele_map (ring_of_integers k,k) I (ring_mul k (e:A) (ring_inv k
           e))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[RING_INV];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`;
      `ring_mul (finite_adele_ring (ring_of_integers k))
         (finite_adele_map (ring_of_integers k,k) I (ring_inv k (e:A))) a`]
      FINITE_ADELE_APPROXIMATION) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul k (e:A) q` THEN
    ASM_SIMP_TAC[RING_MUL; IN_IMAGE] THEN
    EXISTS_TAC
     `ring_sub (finite_adele_ring (ring_of_integers k))
       (ring_mul (finite_adele_ring (ring_of_integers k))
         (finite_adele_map (ring_of_integers k,k) I (ring_inv k (e:A))) a)
       (finite_adele_map (ring_of_integers k,k) I q)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] AP_RING_ID4) THEN
    ASM_SIMP_TAC[RING_INV]) in
  let AP_RING_ID5 = RING_RULE `ring_sub (r:B ring) (ring_add r a b) a = b` in
  let AP_COSET_IMAGE = prove
   (`!(r:B ring) s a u y.
       s SUBSET ring_carrier r /\ a IN ring_carrier r /\ u IN ring_carrier r
       ==> (y IN IMAGE (\z. ring_add r a (ring_mul r u z)) s <=>
            y IN ring_carrier r /\ ring_sub r y a IN IMAGE (ring_mul r u) s)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(z:B) IN ring_carrier r` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; GEN_ALL AP_RING_ID5] THEN
      EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC(GEN_ALL AP_RING_ID1) THEN
      ASM_REWRITE_TAC[]]) in
  let AP_RING_ID6 = RING_RULE
   `ring_sub (r:B ring) z b =
    ring_add r (ring_sub r z a) (ring_add r (ring_sub r y b) (ring_neg r
        (ring_sub r y a)))` in
  let AP_COSET_SAME = prove
   (`!(r:B ring) G a b y.
       (!x. x IN G ==> ring_neg r x IN G) /\
       (!x y. x IN G /\ y IN G ==> ring_add r x y IN G) /\
       a IN ring_carrier r /\ b IN ring_carrier r /\ y IN ring_carrier r /\
       ring_sub r y a IN G /\ ring_sub r y b IN G
       ==> !z. z IN ring_carrier r ==> (ring_sub r z a IN G <=> ring_sub r z b
           IN G)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(INST [`r:B ring`,`r:B ring`] AP_RING_ID6);
      MP_TAC(INST [`a:B`,`b:B`; `b:B`,`a:B`] AP_RING_ID6)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]) in
  let AP_VSUM_COSET = prove
   (`!(C:Q->B->bool) (s:Q->bool) (h:B->complex) (j:Q->B) x.
       FINITE s /\
       (!p q. p IN s /\ q IN s /\ C p = C q ==> p = q) /\
       (!p q. p IN s /\ q IN s /\ x IN C p /\ x IN C q ==> C p = C q) /\
       (!q. q IN s /\ x IN C q ==> h x = h (j q)) /\
       (~(?q. q IN s /\ x IN C q) ==> h x = Cx(&0))
       ==> h x = vsum s (\q. h (j q) * (if x IN C q then Cx(&1) else Cx(&0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `?q:Q. q IN s /\ (x:B) IN C q` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `q0:Q` STRIP_ASSUME_TAC) THEN
      TRANS_TAC EQ_TRANS
       `vsum s (\q:Q. if q = q0 then (h:B->complex)(j q0) else vec 0)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[VSUM_DELTA] THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:Q` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN ASM_CASES_TAC `q:Q = q0` THENL
         [ASM_REWRITE_TAC[COMPLEX_MUL_RID];
          SUBGOAL_THEN `~((x:B) IN C(q:Q))`
            (fun th -> ASM_REWRITE_TAC[th; COMPLEX_MUL_RZERO; COMPLEX_VEC_0])
                THEN
          DISCH_TAC THEN UNDISCH_TAC `~(q:Q = q0)` THEN REWRITE_TAC[] THEN
          ASM_MESON_TAC[]]];
      TRANS_TAC EQ_TRANS `Cx(&0)` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
        MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `q:Q` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_VEC_0] THEN
        SUBGOAL_THEN `~((x:B) IN C(q:Q))`
          (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
        ASM_MESON_TAC[]]]) in
  let AP_SB_COSET_SUM_GENERIC = prove
   (`!(R:B ring) top (G:B->bool) (h:B->complex) (Q:Q->bool) (j:Q->B).
       topological_ring R top /\
       G SUBSET ring_carrier R /\ (!x. x IN G ==> ring_neg R x IN G) /\
       (!x y. x IN G /\ y IN G ==> ring_add R x y IN G) /\ open_in top G /\
       (!x y. x IN ring_carrier R /\ y IN ring_carrier R /\
              ring_sub R y x IN G ==> h y = h x) /\
       compact_in top
        (top closure_of {x | x IN ring_carrier R /\ ~(h x = Cx(&0))}) /\
       (!q. q IN Q ==> j q IN ring_carrier R) /\
       (!a. a IN ring_carrier R ==> ?q. q IN Q /\ ring_sub R a (j q) IN G)
       ==> ?s. FINITE s /\ s SUBSET Q /\
               !x. x IN ring_carrier R
                   ==> h x = vsum s (\q. h (j q) *
                         (if x IN {y | y IN ring_carrier R /\ ring_sub R y (j
                             q) IN G}
                          then Cx(&1) else Cx(&0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = ring_carrier(R:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
    DISCH_THEN(MP_TAC o SPEC
     `IMAGE (\q. {y | y IN ring_carrier R /\ ring_sub R y ((j:Q->B) q) IN G})
         Q`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:Q` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`\y:B. ring_sub R y ((j:Q->B) q)`; `top:B topology`;
                       `top:B topology`; `G:B->bool`]
          OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
        REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `a:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(a:B) IN ring_carrier R` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`top:B topology`;
            `{x:B | x IN ring_carrier R /\ ~(h x = Cx(&0))}`]
            CLOSURE_OF_SUBSET_TOPSPACE) THEN
          ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        UNDISCH_TAC
         `!a:B. a IN ring_carrier R ==> ?q:Q. q IN Q /\ ring_sub R a (j q) IN
             G` THEN
        DISCH_THEN(MP_TAC o SPEC `a:B`) THEN ASM_REWRITE_TAC[] THEN
            MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `V:(B->bool)->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL
     [`\q. {y | y IN ring_carrier R /\ ring_sub R y ((j:Q->B) q) IN G}`;
      `Q:Q->bool`; `V:(B->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:Q->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [`\q. {y | y IN ring_carrier R /\ ring_sub R y ((j:Q->B) q) IN G}`;
      `t:Q->bool`] IMAGE_INJECTIVE_IMAGE_OF_SUBSET) THEN
    DISCH_THEN(X_CHOOSE_THEN `s:Q->bool` (STRIP_ASSUME_TAC o BETA_RULE)) THEN
    SUBGOAL_THEN `FINITE(s:Q->bool) /\ s SUBSET Q` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:Q->bool`;
        MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `t:Q->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!q. q IN s ==> (j:Q->B) q IN ring_carrier R` ASSUME_TAC THENL
     [X_GEN_TAC `q:Q` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(s:Q->bool) SUBSET Q` THEN UNDISCH_TAC `(q:Q) IN s` THEN
      SET_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `s:Q->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`\q. {y | y IN ring_carrier R /\ ring_sub R y ((j:Q->B) q) IN G}`]
     AP_VSUM_COSET)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `G:B->bool`; `(j:Q->B) p`; `(j:Q->B) q`;
                     `x:B`] AP_COSET_SAME) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:B`
          THEN
      ASM_CASES_TAC `(z:B) IN ring_carrier R` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN
      ONCE_REWRITE_TAC[TAUT `(~p ==> q) <=> (~q ==> p)`] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(x:B) IN top closure_of {x | x IN ring_carrier R /\ ~(h x = Cx(&0))}`
      MP_TAC THENL
       [MP_TAC(ISPECL [`top:B topology`;
          `{x:B | x IN ring_carrier R /\ ~(h x = Cx(&0))}`] CLOSURE_OF_SUBSET)
              THEN
        ASM_REWRITE_TAC[SUBSET_RESTRICT] THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      UNDISCH_TAC
       `top closure_of {x:B | x IN ring_carrier R /\ ~(h x = Cx(&0))} SUBSET
        UNIONS (IMAGE (\q. {y | y IN ring_carrier R /\
                                ring_sub R y ((j:Q->B) q) IN G}) t)` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]) in
  prove
   (`!(k:A ring) (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
       number_field k /\
       schwartz_bruhat (finite_adele_topology (ring_of_integers k)) h
       ==> ?d s c.
            d IN ring_carrier (ring_of_integers k) /\
            ~(d = ring_0 (ring_of_integers k)) /\
            FINITE s /\ s SUBSET ring_carrier k /\
            !x. x IN ring_carrier (finite_adele_ring (ring_of_integers k))
                ==> h x =
                    vsum s (\q. c q *
                      (if x IN
                          IMAGE (\z. ring_add (finite_adele_ring
                              (ring_of_integers k))
                                      (finite_adele_map (ring_of_integers k,k)
                              I q)
                                      (ring_mul (finite_adele_ring
                              (ring_of_integers k))
                                        (finite_adele_map (ring_of_integers
                              k,k) I d) z))
                                (integral_finite_adeles (ring_of_integers k))
                       then Cx(&1) else Cx(&0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [schwartz_bruhat]) THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier k
          ==> finite_adele_map (ring_of_integers k,k) I x IN
              ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
         THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_finite_adeles (ring_of_integers k) SUBSET
      ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL
     [SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP AP_FA_SB_UNIFORM o
      CONJ (ASSUME `number_field (k:A ring)`)) THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `integral_finite_adeles (ring_of_integers (k:A ring))`;
      `ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                   (FACT N)`] AP_ADH_MUL_IMAGE_OCS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; AP_ADH_FA_NUM_UNIT;
        FACT_NZ; INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
        COMPACT_IN_INTEGRAL_FINITE_ADELES;
        RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      ALL_TAC] THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_of_num (ring_of_integers k) (FACT N) = ring_of_num k (FACT N) /\
      ring_0 (ring_of_integers k) = ring_0 (k:A ring)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_monomorphism])
         THEN
      DISCH_THEN(fun th ->
        MP_TAC(SPEC `FACT N` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)) THEN
        MP_TAC(GEN_REWRITE_RULE I [ring_homomorphism] th)) THEN
      REWRITE_TAC[I_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num k (FACT N) = ring_0 (k:A ring))` ASSUME_TAC
        THENL
     [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      SIMP_TAC[DIVIDES_ZERO; FACT_NZ];
      ALL_TAC] THEN
    EXISTS_TAC `ring_of_num (ring_of_integers k) (FACT N):A` THEN
    REWRITE_TAC[RING_OF_NUM] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
               (ring_of_num (finite_adele_ring (ring_of_integers k)) (FACT N)))
             (integral_finite_adeles (ring_of_integers k))`;
      `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `ring_carrier (k:A ring)`;
      `finite_adele_map (ring_of_integers k,k) (I:A->A)`]
     AP_SB_COSET_SUM_GENERIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC AP_FA_FACT_COSET THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
      EXISTS_TAC `\q.
          (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                      (finite_adele_map (ring_of_integers k,k) I q)` THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`)]) THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`finite_adele_ring(ring_of_integers(k:A ring))`;
        `integral_finite_adeles (ring_of_integers (k:A ring))`;
        `finite_adele_map (ring_of_integers k,k) I (q:A)`;
        `ring_of_num (finite_adele_ring (ring_of_integers (k:A ring))) (FACT
            N)`;
        `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] AP_COSET_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM] THEN FIRST_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `(s:A->bool) SUBSET ring_carrier k` THEN
        UNDISCH_TAC `(q:A) IN s` THEN SET_TAC[];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM]]]);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT =
  let AP_ADH_TOPRING_MUL_HOMEO = prove
     (`!(r:A ring) top a.
            topological_ring r top /\ ring_unit r a
            ==> homeomorphic_map (top,top) (ring_mul r a)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
      EXISTS_TAC `ring_mul r (ring_inv r a):A->A` THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!b:A. b IN ring_carrier r ==> continuous_map (top,top) (ring_mul r b)`
      ASSUME_TAC THENL
       [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `prod_topology (top:A topology) top` THEN ASM_REWRITE_TAC[]
            THEN
        REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
        ALL_TAC] THEN
      REWRITE_TAC[homeomorphic_maps] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
                   RING_MUL_LID]) in
  let AP_ADH_MUL_IMAGE_OCS = prove
     (`!(r:A ring) top s c. topological_ring r top /\ ring_unit r c /\
         s subring_of r /\ open_in top s /\ compact_in top s
         ==> IMAGE (ring_mul r c) s subgroup_of ring_additive_group r /\
             open_in top (IMAGE (ring_mul r c) s) /\
             compact_in top (IMAGE (ring_mul r c) s)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `homeomorphic_map (top,top) (ring_mul (r:A ring) c)`
      ASSUME_TAC THENL [ASM_MESON_TAC[AP_ADH_TOPRING_MUL_HOMEO]; ALL_TAC] THEN
      SUBGOAL_THEN `(s:A->bool) SUBSET topspace top` ASSUME_TAC THENL
       [ASM_MESON_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[HOMEOMORPHIC_MAP_OPENNESS; HOMEOMORPHIC_MAP_COMPACTNESS] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `ring_additive_group (r:A ring)` THEN
      ASM_SIMP_TAC[SUBRING_IMP_SUBGROUP_ADDITIVE] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_MUL_RNEG; RING_MUL_RZERO])
          in
  let AP_ADH_FA_NUM_UNIT = prove
     (`!(k:A ring) n. number_field k /\ ~(n = 0)
         ==> ring_unit (finite_adele_ring (ring_of_integers k))
                       (ring_of_num (finite_adele_ring (ring_of_integers k))
                           n)`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD; RING_OF_NUM;
                   RING_OF_NUM_EQ_0] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO]) in
  let AP_RING_ID1 = RING_RULE `ring_add (r:B ring) x (ring_sub r b x) = b` in
  let AP_RING_ID5 = RING_RULE `ring_sub (r:B ring) (ring_add r a b) a = b` in
  let AP_COSET_IMAGE = prove
   (`!(r:B ring) s a u y.
       s SUBSET ring_carrier r /\ a IN ring_carrier r /\ u IN ring_carrier r
       ==> (y IN IMAGE (\z. ring_add r a (ring_mul r u z)) s <=>
            y IN ring_carrier r /\ ring_sub r y a IN IMAGE (ring_mul r u) s)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(z:B) IN ring_carrier r` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; GEN_ALL AP_RING_ID5] THEN
      EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC(GEN_ALL AP_RING_ID1) THEN
      ASM_REWRITE_TAC[]]) in
  let AP_DUAL_FINITE_PART =
    let CONTINUOUS_MAP_SECTION = prove
     (`!top1 top2 top3 (f:A#B->C) c.
         continuous_map(prod_topology top1 top2,top3) f /\ c IN topspace top1
         ==> continuous_map(top2,top3) (\a. f(c,a))`,
      (* Multivariate/metric.ml *)
      ACCEPT_TAC CONTINUOUS_MAP_SECTION) in
    let TOPSPACE_IA = prove
     (`!(l:B ring). topspace(infinite_adele_topology l) =
                    ring_carrier(infinite_adele_ring l)`,
      GEN_TAC THEN REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY]
          THEN
      MATCH_MP_TAC(SET_RULE
       `(t:((B->complex)->complex)->bool) SUBSET s ==> s INTER t = t`) THEN
      REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
                  INFINITE_ADELE_RING] THEN
      SET_TAC[]) in
    prove
   (`!(k:A ring) psi.
       number_field k /\
       (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
              ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
       psi(ring_0(adele_ring k)) = Cx(&1) /\
       continuous_map (adele_topology k,euclidean) psi
       ==> (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
                  y IN ring_carrier (finite_adele_ring (ring_of_integers k))
                  ==> psi(ring_0(infinite_adele_ring k),
                          ring_add (finite_adele_ring (ring_of_integers k)) x
                              y) =
                      psi(ring_0(infinite_adele_ring k),x) *
                      psi(ring_0(infinite_adele_ring k),y)) /\
           psi(ring_0(infinite_adele_ring k),
               ring_0 (finite_adele_ring (ring_of_integers k))) = Cx(&1) /\
           continuous_map (finite_adele_topology (ring_of_integers k),euclidean)
             (\a. psi(ring_0(infinite_adele_ring k),a))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FORALL_PAIR_THM; adele_ring; PROD_RING;
        IN_CROSS]) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV)
       [GSYM(MATCH_MP RING_ADD_LZERO (ISPEC `infinite_adele_ring (k:A ring)`
           RING_0))] THEN
      ASM_SIMP_TAC[RING_0];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_SECTION THEN
      EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
      ASM_REWRITE_TAC[GSYM adele_topology; TOPSPACE_IA; RING_0]]) in
  let AP_OPEN_IN_ADD_STABLE = prove
   (`!(r:A ring) top d u.
       topological_ring r top /\ d SUBSET ring_carrier r /\
       open_in top u /\ ring_0 r IN u /\
       (!x y. x IN d /\ y IN u ==> ring_add r x y IN d)
       ==> open_in top d`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXISTS_TAC `{y:A | y IN topspace top /\ ring_sub r y x IN u}` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map (top,top) (\y. ring_sub r y (x:A))` ASSUME_TAC
        THENL
     [SUBGOAL_THEN `(\y. ring_sub r y (x:A)) =
                    (\z. ring_add r (FST z) (SND z)) o (\y. y,ring_neg r x)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; ring_sub; FST; SND]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND;
          CONTINUOUS_MAP_ID;
                      CONTINUOUS_MAP_CONST] THEN
      ASM_SIMP_TAC[RING_NEG];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB_REFL];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_add r x (ring_sub r y x) IN (d:A->bool)` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC[RING_RULE `ring_add (r:A ring) x (ring_sub r y x) = y`]]])
            in
  let AP_SB_INVARIANT_ZERO =
    let AP_SB_LMUL = prove
     (`!m (f:A->complex) a.
            measure_integral m (\x. a * f x) = a * measure_integral m f`,
      REPEAT GEN_TAC THEN
      ASM_CASES_TAC `measure_integrable m (f:A->complex)` THENL
       [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]; ALL_TAC] THEN
      ASM_CASES_TAC `a = Cx(&0)` THENL
       [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `~measure_integrable m (\x:A. a * f x)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL [`m:A measure_space`;
                     `\x:A. (a:complex) * (f:A->complex) x`;
                     `inv a:complex`]
          MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
        ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                     ETA_AX];
        ASM_REWRITE_TAC[measure_integral] THEN
        REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]) in

    let AP_SB_TRANSLATE = prove
     (`!G (m:A measure_space) a (h:A->real^N).
            left_invariant_measure G m /\ a IN group_carrier G
            ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
                 measure_integrable m h) /\
                measure_integral m (\x. h(group_mul G a x)) =
                measure_integral m h`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!i. (measure_real_integrable m (\x. (h:A->real^N)(group_mul G a x)$i)
           <=>
             measure_real_integrable m (\x. h x$i)) /\
            measure_real_integral m (\x. h(group_mul G a x)$i) =
            measure_real_integral m (\x. h x$i)`
      ASSUME_TAC THENL
       [GEN_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                       `\x. (h:A->real^N) x$i`]
               LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[measure_integrable; measure_integral]]) in
    prove
     (`!G (m:A measure_space) a c (g:A->complex).
         left_invariant_measure G m /\ a IN group_carrier G /\
         (!v. v IN group_carrier G ==> g(group_mul G a v) = c * g v) /\
         ~(c = Cx(&1))
         ==> measure_integral m g = Cx(&0)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [left_invariant_measure]) THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `g:A->complex`]
        AP_SB_TRANSLATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN
       `!i. (measure_real_integrable m (\x. (g:A->complex)(group_mul G a x)$i)
           <=>
             measure_real_integrable m (\x. (c * g x)$i)) /\
            measure_real_integral m (\x. g(group_mul G a x)$i) =
            measure_real_integral m (\x. (c * g x)$i)`
      ASSUME_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_integral m (\x. (g:A->complex)(group_mul G a x)) =
        measure_integral m (\x. c * g x)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[measure_integrable; measure_integral]; ALL_TAC] THEN
      REWRITE_TAC[AP_SB_LMUL] THEN
      UNDISCH_TAC `~(c = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD) in
  let AP_SB_SUPPORT_ZERO = prove
   (`!(k:A ring) m
       (f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
           (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) u w.
       number_field k /\
       haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
           (k:A ring))))
                    (finite_adele_topology (ring_of_integers k)) m /\
       (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers
           (k:A ring))) /\ y IN ring_carrier (finite_adele_ring
               (ring_of_integers (k:A ring)))
              ==> f(ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
                  x y) = f x * f y) /\
       f(ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))) = Cx(&1) /\
       u IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring))) /\ w
           IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring))) /\
       (!x z. x IN ring_carrier (finite_adele_ring (ring_of_integers
           (k:A ring))) /\ z IN (integral_finite_adeles (ring_of_integers
               (k:A ring)))
              ==> h(ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
                  (ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) u
                      z) x) = h x) /\
       ~(!z. z IN (integral_finite_adeles (ring_of_integers (k:A ring))) ==>
           f(ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
               (ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) u w)
                   z) = Cx(&1))
       ==> measure_integral m (\v. f(ring_neg (finite_adele_ring
           (ring_of_integers (k:A ring))) (ring_mul (finite_adele_ring
               (ring_of_integers (k:A ring))) v w)) * h v) =
           Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `z0:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC)
            THEN
    SUBGOAL_THEN `(z0:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
            ASSUME_TAC THENL
     [MP_TAC(ISPEC `ring_of_integers (k:A ring)`
         INTEGRAL_FINITE_ADELES_SUBRING) THEN
      REWRITE_TAC[subring_of; SUBSET] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    MATCH_MP_TAC AP_SB_INVARIANT_ZERO THEN
    MAP_EVERY EXISTS_TAC
     [`ring_additive_group (finite_adele_ring (ring_of_integers (k:A ring)))`;
         `ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) u z0`;
      `f(ring_neg (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
          (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
              (finite_adele_ring (ring_of_integers (k:A ring))) u z0)
                  w)):complex`] THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_MUL] THEN CONJ_TAC THENL
     [X_GEN_TAC `v:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
         DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_neg (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
           (finite_adele_ring (ring_of_integers (k:A ring))) (ring_add
               (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
                   (finite_adele_ring (ring_of_integers (k:A ring))) u z0) v)
                       w) =
        ring_add (finite_adele_ring (ring_of_integers (k:A ring))) (ring_neg
            (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
                (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
                    (finite_adele_ring (ring_of_integers (k:A ring))) u z0) w))
                      (ring_neg (finite_adele_ring (ring_of_integers
                          (k:A ring))) (ring_mul (finite_adele_ring
                              (ring_of_integers (k:A ring))) v w))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r (a:B) v w. a IN ring_carrier r /\ v IN ring_carrier r /\
                        w IN ring_carrier r
            ==> ring_neg r (ring_mul r (ring_add r a v) w) =
                ring_add r (ring_neg r (ring_mul r a w))
                           (ring_neg r (ring_mul r v w))`) THEN
        ASM_SIMP_TAC[RING_MUL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_neg (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_mul (finite_adele_ring (ring_of_integers
              (k:A ring))) (ring_mul (finite_adele_ring (ring_of_integers
                  (k:A ring))) u z0) w)`;
                     `ring_neg (finite_adele_ring (ring_of_integers
                         (k:A ring))) (ring_mul (finite_adele_ring
                             (ring_of_integers (k:A ring))) v w)`]
        (ASSUME `!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers
            (k:A ring))) /\ y IN ring_carrier (finite_adele_ring
                (ring_of_integers (k:A ring)))
                       ==> f(ring_add (finite_adele_ring (ring_of_integers
                           (k:A ring))) x y):complex = f x * f y`)) THEN
      ASM_SIMP_TAC[RING_NEG; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_AC];
      DISCH_TAC THEN
      UNDISCH_TAC
       `~(f(ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
           (ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) u w) z0)
               = Cx(&1))` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
           (finite_adele_ring (ring_of_integers (k:A ring))) u w) z0 = ring_mul
               (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
                   (finite_adele_ring (ring_of_integers (k:A ring))) u z0) w`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r (u:B) w z. u IN ring_carrier r /\ w IN ring_carrier r /\
                        z IN ring_carrier r
            ==> ring_mul r (ring_mul r u w) z = ring_mul r (ring_mul r u z) w`)
                THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_neg (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_mul (finite_adele_ring (ring_of_integers
              (k:A ring))) (ring_mul (finite_adele_ring (ring_of_integers
                  (k:A ring))) u z0) w)`;
                     `ring_mul (finite_adele_ring (ring_of_integers
                         (k:A ring))) (ring_mul (finite_adele_ring
                             (ring_of_integers (k:A ring))) u z0) w`]
        (ASSUME `!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers
            (k:A ring))) /\ y IN ring_carrier (finite_adele_ring
                (ring_of_integers (k:A ring)))
                       ==> f(ring_add (finite_adele_ring (ring_of_integers
                           (k:A ring))) x y):complex = f x * f y`)) THEN
      ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_ADD_LNEG; COMPLEX_MUL_LID]]) in
  let AP_OPEN_FINITE_MUL_PREIMAGE = prove
   (`!(r:B ring) top.
       topological_ring r top
       ==> !t. FINITE t
               ==> !v. t SUBSET ring_carrier r /\ open_in top v
                       ==> open_in top {u | u IN ring_carrier r /\
                                            !a. a IN t ==> ring_mul r a u IN
                              v}`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[topological_ring]) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; SET_RULE `{u:B | u IN s} = s`] THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      REWRITE_TAC[OPEN_IN_TOPSPACE];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:B`; `t:B->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{u | u IN ring_carrier (r:B ring) /\
           !b. b IN a INSERT t ==> ring_mul r b u IN v} =
      {u | u IN topspace (top:B topology) /\ ring_mul r a u IN v} INTER
      {u | u IN ring_carrier r /\ !b. b IN t ==> ring_mul r b u IN v}`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; IN_INSERT] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]]
        THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `top:B topology` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:B ring`; `top:B topology`; `top:B topology`;
                   `\x:B. (a:B)`; `\x:B. x`] CONTINUOUS_MAP_RING_MUL) THEN
    BETA_TAC THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID; ETA_AX]) in
  let AP_COSET_SUM_INVARIANT = prove
   (`!(r:B ring) G (h:B->complex) (j:Q->B) s c u x z.
       G SUBSET ring_carrier r /\
       (!x y. x IN G /\ y IN G ==> ring_add r x y IN G) /\
       (!x. x IN G ==> ring_neg r x IN G) /\
       u IN ring_carrier r /\ (!q. q IN s ==> j q IN ring_carrier r) /\
       (!x. x IN ring_carrier r
            ==> h x = vsum s (\q. c q *
                       (if x IN IMAGE (\z. ring_add r (j q) (ring_mul r u z)) G
                        then Cx(&1) else Cx(&0)))) /\
       x IN ring_carrier r /\ z IN G
       ==> h(ring_add r (ring_mul r u z) x) = h x`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ASSUME `G SUBSET ring_carrier (r:B ring)`) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_add r (ring_mul r u z) x IN ring_carrier (r:B ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `q:Q` THEN DISCH_TAC THEN BETA_TAC THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[AP_COSET_IMAGE] THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_add r y (ring_neg r (z:B))` THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      MATCH_MP_TAC(RING_RULE
       `!r (u:B) z x a y.
          u IN ring_carrier r /\ z IN ring_carrier r /\ x IN ring_carrier r /\
          a IN ring_carrier r /\ y IN ring_carrier r
          ==> ring_sub r (ring_add r (ring_mul r u z) x) a = ring_mul r u y
              ==> ring_sub r x a = ring_mul r u (ring_add r y (ring_neg r z))`)
                  THEN
      ASM_SIMP_TAC[];
      EXISTS_TAC `ring_add r (z:B) y` THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      MATCH_MP_TAC(RING_RULE
       `!r (u:B) z x a y.
          u IN ring_carrier r /\ z IN ring_carrier r /\ x IN ring_carrier r /\
          a IN ring_carrier r /\ y IN ring_carrier r
          ==> ring_sub r x a = ring_mul r u y
              ==> ring_sub r (ring_add r (ring_mul r u z) x) a =
                  ring_mul r u (ring_add r z y)`) THEN
      ASM_SIMP_TAC[]]) in
  let AP_COSET_SUM_SUPPORT = prove
   (`!(r:B ring) G (h:B->complex) (j:Q->B) s c u x.
       (!x. x IN ring_carrier r
            ==> h x = vsum s (\q. c q *
                       (if x IN IMAGE (\z. ring_add r (j q) (ring_mul r u z)) G
                        then Cx(&1) else Cx(&0)))) /\
       x IN ring_carrier r /\
       ~(?q z. q IN s /\ z IN G /\ x = ring_add r (j q) (ring_mul r u z))
       ==> h x = Cx(&0)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `q:Q` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[]; REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]]) in
  let AP_MEASURE_INTEGRAL_EQ_ON = prove
   (`!m (f:A->real^N) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_integral m f = measure_integral m g`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. (measure_real_integrable m (\x. (f:A->real^N) x$i) <=>
           measure_real_integrable m (\x. (g:A->real^N) x$i)) /\
          measure_real_integral m (\x. f x$i) =
          measure_real_integral m (\x. g x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[measure_integrable; measure_integral]]) in
  let AP_SB_LOCAL_GENERIC = prove
   (`!(r:B ring) G V (f:B->complex) (h:B->complex) (j:Q->B) s c u
      (m:B measure_space) x y.
       measure_carrier m = ring_carrier r /\
       G SUBSET ring_carrier r /\ V SUBSET ring_carrier r /\
       (!x y. x IN V /\ y IN V ==> ring_add r x y IN V) /\
       (!x. x IN V ==> ring_neg r x IN V) /\
       (!z x. z IN G /\ x IN V ==> ring_mul r z x IN V) /\
       (!x y. x IN ring_carrier r /\ y IN ring_carrier r
              ==> f(ring_add r x y) = f x * f y) /\
       (!x. x IN V ==> f x = Cx(&1)) /\
       u IN ring_carrier r /\ (!q. q IN s ==> j q IN ring_carrier r) /\
       (!x. x IN ring_carrier r
            ==> h x = vsum s (\q. c q *
                       (if x IN IMAGE (\z. ring_add r (j q) (ring_mul r u z)) G
                        then Cx(&1) else Cx(&0)))) /\
       x IN ring_carrier r /\ y IN ring_carrier r /\
       ring_mul r u y IN V /\ (!q. q IN s ==> ring_mul r (j q) y IN V)
       ==> measure_integral m
            (\v. f(ring_neg r (ring_mul r v (ring_add r x y))) * h v) =
           measure_integral m (\v. f(ring_neg r (ring_mul r v x)) * h v)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ASSUME `G SUBSET ring_carrier (r:B ring)`) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    MP_TAC(ASSUME `V SUBSET ring_carrier (r:B ring)`) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    MATCH_MP_TAC AP_MEASURE_INTEGRAL_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:B` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_CASES_TAC `(h:B->complex) v = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    MP_TAC(ISPECL [`r:B ring`; `G:B->bool`; `h:B->complex`; `j:Q->B`;
                   `s:Q->bool`; `c:Q->complex`; `u:B`; `v:B`]
      AP_COSET_SUM_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:Q` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `ring_mul r v y IN (V:B->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul r v y =
        ring_add r (ring_mul r ((j:Q->B) q) y) (ring_mul r z (ring_mul r u y))`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(RING_RULE
         `!r (a:B) u z y.
            a IN ring_carrier r /\ u IN ring_carrier r /\
            z IN ring_carrier r /\ y IN ring_carrier r
            ==> ring_mul r (ring_add r a (ring_mul r u z)) y =
                ring_add r (ring_mul r a y) (ring_mul r z (ring_mul r u y))`)
                    THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_neg (r:B ring) (ring_mul r v (ring_add r x y)) =
      ring_add r (ring_neg r (ring_mul r v x)) (ring_neg r (ring_mul r v y))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r (v:B) x y.
          v IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r
          ==> ring_neg r (ring_mul r v (ring_add r x y)) =
              ring_add r (ring_neg r (ring_mul r v x))
                         (ring_neg r (ring_mul r v y))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->complex)(ring_neg r (ring_mul r v y)) = Cx(&1)`
    ASSUME_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC]
        THEN
    TRANS_TAC EQ_TRANS
     `(f:B->complex)(ring_neg r (ring_mul r v x)) *
      f(ring_neg r (ring_mul r v y))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_MUL];
      ASM_REWRITE_TAC[COMPLEX_MUL_RID]]) in
  let AP_SB_FA_LOCAL = prove
   (`!(k:A ring) m
       (f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
           (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) d s c.
       number_field k /\
       haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
           (k:A ring))))
                    (finite_adele_topology (ring_of_integers k)) m /\
       (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers
           (k:A ring))) /\ y IN ring_carrier (finite_adele_ring
               (ring_of_integers (k:A ring)))
              ==> f(ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
                  x y) = f x * f y) /\
       f(ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))) = Cx(&1) /\
       continuous_map (finite_adele_topology (ring_of_integers k),euclidean) f
           /\
       d IN ring_carrier (ring_of_integers k) /\
       FINITE s /\ s SUBSET ring_carrier k /\
       (!x. x IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))
            ==> h x =
                vsum s (\q. c q *
                  (if x IN IMAGE (\z. ring_add (finite_adele_ring
                      (ring_of_integers (k:A ring))) ((finite_adele_map
                          (ring_of_integers (k:A ring),k) (I:A->A)) q)
                                       (ring_mul (finite_adele_ring
                              (ring_of_integers (k:A ring))) ((finite_adele_map
                              (ring_of_integers (k:A ring),k) (I:A->A)) d) z))
                              (integral_finite_adeles (ring_of_integers
                              (k:A ring)))
                   then Cx(&1) else Cx(&0))))
       ==> ?U. open_in (finite_adele_topology (ring_of_integers k)) U /\
               ring_0 (finite_adele_ring (ring_of_integers (k:A ring))) IN U /\
               !x y. x IN ring_carrier (finite_adele_ring (ring_of_integers
                   (k:A ring))) /\ y IN U
                     ==> measure_integral m
                          (\v. f(ring_neg (finite_adele_ring (ring_of_integers
                              (k:A ring))) (ring_mul (finite_adele_ring
                              (ring_of_integers (k:A ring))) v (ring_add
                              (finite_adele_ring (ring_of_integers (k:A ring)))
                              x y))) *
                               h v) =
                         measure_integral m
                          (\v. f(ring_neg (finite_adele_ring (ring_of_integers
                              (k:A ring))) (ring_mul (finite_adele_ring
                              (ring_of_integers (k:A ring))) v x)) * h v)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
      FINITE_ADELE_CHARACTER_TRIVIAL_FACT_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ASSUME `s SUBSET ring_carrier (k:A ring)`) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
        THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
    MP_TAC(ASSUME `(integral_finite_adeles (ring_of_integers (k:A ring)))
        SUBSET ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`)
            THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
         `finite_adele_topology(ring_of_integers(k:A ring))`;
      `(integral_finite_adeles (ring_of_integers (k:A ring)))`; `ring_of_num
          (finite_adele_ring (ring_of_integers (k:A ring))) (FACT N)`]
              AP_ADH_MUL_IMAGE_OCS) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
      INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
      COMPACT_IN_INTEGRAL_FINITE_ADELES; AP_ADH_FA_NUM_UNIT; FACT_NZ;
      RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z x. z IN (integral_finite_adeles (ring_of_integers (k:A ring))) /\
            x IN IMAGE (ring_mul (finite_adele_ring (ring_of_integers
                (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers
                    (k:A ring))) (FACT N))) (integral_finite_adeles
                        (ring_of_integers (k:A ring)))
            ==> ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) z x
                IN
                IMAGE (ring_mul (finite_adele_ring (ring_of_integers
                    (k:A ring))) (ring_of_num (finite_adele_ring
                        (ring_of_integers (k:A ring))) (FACT N)))
                            (integral_finite_adeles (ring_of_integers
                              (k:A ring)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
          DISCH_TAC THEN X_GEN_TAC
              `w:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) z
          w` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!r (z:B) n w. z IN ring_carrier r /\ n IN ring_carrier r /\
                      w IN ring_carrier r
                      ==> ring_mul r z (ring_mul r n w) =
                          ring_mul r n (ring_mul r z w)`) THEN
      ASM_SIMP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_ADDITIVE_GROUP]) THEN
    SUBGOAL_THEN
     `topological_ring (finite_adele_ring (ring_of_integers (k:A ring)))
         (finite_adele_topology (ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING];
        ALL_TAC] THEN
    EXISTS_TAC
     `{y | y IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))
         /\
           !a. a IN ((finite_adele_map (ring_of_integers (k:A ring),k)
               (I:A->A)) d) INSERT IMAGE ((finite_adele_map (ring_of_integers
                   (k:A ring),k) (I:A->A))) s
               ==> ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) a
                   y IN
                   IMAGE (ring_mul (finite_adele_ring (ring_of_integers
                       (k:A ring))) (ring_of_num (finite_adele_ring
                           (ring_of_integers (k:A ring))) (FACT N)))
                              (integral_finite_adeles (ring_of_integers
                              (k:A ring)))}` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
           `finite_adele_topology(ring_of_integers(k:A ring))`]
       AP_OPEN_FINITE_MUL_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `((finite_adele_map (ring_of_integers
          (k:A ring),k) (I:A->A)) d) INSERT IMAGE ((finite_adele_map
              (ring_of_integers (k:A ring),k) (I:A->A))) s`) THEN
      ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE];
      REWRITE_TAC[IN_ELIM_THM; RING_0] THEN X_GEN_TAC
          `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_INSERT; IN_IMAGE]) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
           ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d) y IN
          IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
              (ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                  (FACT N))) (integral_finite_adeles (ring_of_integers
                      (k:A ring))) /\
        !q. q IN s
            ==> ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
                ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) q)
                    y IN
                IMAGE (ring_mul (finite_adele_ring (ring_of_integers
                    (k:A ring))) (ring_of_num (finite_adele_ring
                        (ring_of_integers (k:A ring))) (FACT N)))
                            (integral_finite_adeles (ring_of_integers
                              (k:A ring)))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT];
          X_GEN_TAC `q:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          REWRITE_TAC[IN_INSERT] THEN DISJ2_TAC THEN
          MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MATCH_MP_TAC(INST_TYPE [`:A`,`:Q`] AP_SB_LOCAL_GENERIC) THEN
      MAP_EVERY EXISTS_TAC
       [`(integral_finite_adeles (ring_of_integers (k:A ring)))`; `IMAGE
           (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
               (ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                   (FACT N))) (integral_finite_adeles (ring_of_integers
                       (k:A ring)))`;
        `(finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A))`;
            `s:A->bool`; `c:A->complex`; `(finite_adele_map (ring_of_integers
                (k:A ring),k) (I:A->A)) d`] THEN
      ASM_SIMP_TAC[]]) in
  let AP_SB_FA_SUPPORT = prove
   (`!(k:A ring) m psi
       (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) d s c.
       number_field k /\
       haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
           (k:A ring))))
                    (finite_adele_topology (ring_of_integers k)) m /\
       (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
              ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
       psi(ring_0(adele_ring k)) = Cx(&1) /\
       continuous_map (adele_topology k,euclidean) psi /\
       (!a. a IN ring_carrier k ==> psi(adele_map k a) = Cx(&1)) /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                =
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
       d IN ring_carrier (ring_of_integers k) /\
       ~(d = ring_0 (ring_of_integers k)) /\ s SUBSET ring_carrier k /\
       (!x. x IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))
            ==> h x =
                vsum s (\q. c q *
                  (if x IN IMAGE (\z. ring_add (finite_adele_ring
                      (ring_of_integers (k:A ring))) ((finite_adele_map
                          (ring_of_integers (k:A ring),k) (I:A->A)) q)
                                       (ring_mul (finite_adele_ring
                              (ring_of_integers (k:A ring))) ((finite_adele_map
                              (ring_of_integers (k:A ring),k) (I:A->A)) d) z))
                              (integral_finite_adeles (ring_of_integers
                              (k:A ring)))
                   then Cx(&1) else Cx(&0))))
       ==> compact_in (finite_adele_topology (ring_of_integers k))
            (finite_adele_topology (ring_of_integers k) closure_of
             {w | w IN topspace (finite_adele_topology (ring_of_integers k)) /\
                  ~(measure_integral m
                     (\v. psi(ring_0(infinite_adele_ring (k:A ring)),ring_neg
                         (finite_adele_ring (ring_of_integers (k:A ring)))
                             (ring_mul (finite_adele_ring (ring_of_integers
                              (k:A ring))) v w)) * h v) =
                    Cx(&0))})`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->complex`] AP_DUAL_FINITE_PART) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->complex`]
      FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN) THEN
    ASM_REWRITE_TAC[adelic_additive_character] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ASSUME `s SUBSET ring_carrier (k:A ring)`) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
        THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
    MP_TAC(ASSUME `(integral_finite_adeles (ring_of_integers (k:A ring)))
        SUBSET ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`)
            THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (finite_adele_ring (ring_of_integers (k:A ring)))
        ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d)`
            ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD] THEN
      UNDISCH_TAC `~(d = ring_0 (ring_of_integers (k:A ring)))` THEN
      REWRITE_TAC[ring_of_integers; SUBRING_GENERATED];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN
     `topspace (finite_adele_topology (ring_of_integers (k:A ring))) =
      ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `ring_of_integers (k:A ring)`
        TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
      ASM_SIMP_TAC[topological_ring];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x z. x IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))
         /\ z IN (integral_finite_adeles (ring_of_integers (k:A ring)))
            ==> (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                (ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
                    (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
                        ((finite_adele_map (ring_of_integers (k:A ring),k)
                            (I:A->A)) d) z) x) =
                h x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(INST_TYPE [`:A`,`:Q`] AP_COSET_SUM_INVARIANT) THEN
      MAP_EVERY EXISTS_TAC [`(integral_finite_adeles (ring_of_integers
          (k:A ring)))`; `(finite_adele_map (ring_of_integers (k:A ring),k)
              (I:A->A))`; `s:A->bool`; `c:A->complex`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `compact_in (finite_adele_topology (ring_of_integers
        (k:A ring))) (IMAGE (ring_mul (finite_adele_ring (ring_of_integers
            (k:A ring))) (ring_inv (finite_adele_ring (ring_of_integers
                (k:A ring))) ((finite_adele_map (ring_of_integers (k:A ring),k)
                    (I:A->A)) d))) {w | w IN ring_carrier (finite_adele_ring
                        (ring_of_integers (k:A ring))) /\ !z. z IN
                            (integral_finite_adeles (ring_of_integers
                              (k:A ring))) ==> psi(ring_0(infinite_adele_ring
                              (k:A ring)),ring_mul (finite_adele_ring
                              (ring_of_integers (k:A ring))) w z) = Cx(&1)})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))` THEN
          ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
      MATCH_MP_TAC AP_ADH_TOPRING_MUL_HOMEO THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; RING_UNIT_INV;
        RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `IMAGE (ring_mul (finite_adele_ring (ring_of_integers
        (k:A ring))) (ring_inv (finite_adele_ring (ring_of_integers
            (k:A ring))) ((finite_adele_map (ring_of_integers (k:A ring),k)
                (I:A->A)) d))) {w | w IN ring_carrier (finite_adele_ring
                    (ring_of_integers (k:A ring))) /\ !z. z IN
                        (integral_finite_adeles (ring_of_integers (k:A ring)))
                            ==> psi(ring_0(infinite_adele_ring
                              (k:A ring)),ring_mul (finite_adele_ring
                              (ring_of_integers (k:A ring))) w z) = Cx(&1)}`
                              THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `w:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z. z IN (integral_finite_adeles (ring_of_integers (k:A ring)))
          ==> psi(ring_0(infinite_adele_ring (k:A ring)),ring_mul
              (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
                  (finite_adele_ring (ring_of_integers (k:A ring)))
                      ((finite_adele_map (ring_of_integers (k:A ring),k)
                          (I:A->A)) d) w) z) = Cx(&1)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`;
         `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool) measure_space`;
                     `\a. (psi:((A->complex)->complex)#((A->bool)->
                         (num->A->bool)#(num->A->bool)->bool)->complex)(ring_0
                             (infinite_adele_ring (k:A ring)),a)`;
                              `h:((A->bool)->(num->A->bool)#
                              (num->A->bool)->bool)->complex`;
                     `(finite_adele_map (ring_of_integers (k:A ring),k)
                         (I:A->A)) d`;
                             `w:(A->bool)->(num->A->bool)#
                              (num->A->bool)->bool`] AP_SB_SUPPORT_ZERO) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
        ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d) w` THEN
            CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_LID];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL]]) in
  prove
   (`!(k:A ring) m psi
       (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
       number_field k /\
       haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
           (k:A ring))))
                    (finite_adele_topology (ring_of_integers k)) m /\
       adelic_additive_character k psi /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                =
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
       schwartz_bruhat (finite_adele_topology (ring_of_integers k)) h
       ==> schwartz_bruhat (finite_adele_topology (ring_of_integers k))
            (\w. measure_integral m
                  (\v. psi(ring_0(infinite_adele_ring (k:A ring)),ring_neg
                      (finite_adele_ring (ring_of_integers (k:A ring)))
                          (ring_mul (finite_adele_ring (ring_of_integers
                              (k:A ring))) v w)) * h v))`,
    REWRITE_TAC[adelic_additive_character] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
            FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `s:A->bool`
      (X_CHOOSE_THEN `c:A->complex` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`k:A ring`;
        `psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->complex`] AP_DUAL_FINITE_PART) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `topspace (finite_adele_topology (ring_of_integers (k:A ring))) =
      ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `ring_of_integers (k:A ring)`
        TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
      ASM_SIMP_TAC[topological_ring];
      ALL_TAC] THEN
    REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:complex->bool` THEN
      MP_TAC(ISPECL [`k:A ring`;
          `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool) measure_space`;
                     `\a. (psi:((A->complex)->complex)#((A->bool)->
                         (num->A->bool)#(num->A->bool)->bool)->complex)(ring_0
                             (infinite_adele_ring (k:A ring)),a)`;
                              `h:((A->bool)->(num->A->bool)#
                              (num->A->bool)->bool)->complex`;
                     `d:A`; `s:A->bool`; `c:A->complex`] AP_SB_FA_LOCAL) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN
          `U:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
              STRIP_ASSUME_TAC) THEN
      MP_TAC(MATCH_MP OPEN_IN_SUBSET (ASSUME
       `open_in (finite_adele_topology (ring_of_integers (k:A ring)))
                (U:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)`))
                    THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
      MATCH_MP_TAC AP_OPEN_IN_ADD_STABLE THEN
      MAP_EVERY EXISTS_TAC [`(finite_adele_ring (ring_of_integers
          (k:A ring)))`;
              `U:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`] THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; SUBSET; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD];
      BETA_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
          `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool) measure_space`;
              `psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->complex`;
                     `h:((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)->complex`; `d:A`; `s:A->bool`;
                             `c:A->complex`]
        AP_SB_FA_SUPPORT) THEN
      ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fourier inversion on the finite adeles: the Fourier transform of the      *)
(* indicator of a principal coset, the double dual of the integral adeles,   *)
(* the measure of the dual set (norm of the different), and Fourier          *)
(* inversion for Schwartz-Bruhat functions.                                  *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_FOURIER_INDICATOR_PRINCIPAL_COSET =
  prove
   (`!(k:A ring) m psi a d w.
         number_field k /\
         haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers
             k)))
                      (finite_adele_topology(ring_of_integers k)) m /\
         (!x y. x IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
                y IN ring_carrier(finite_adele_ring(ring_of_integers k))
                ==> psi(ring_add (finite_adele_ring(ring_of_integers k)) x y) =
                    psi x * psi y) /\
         a IN ring_carrier k /\ d IN ring_carrier k /\
         w IN ring_carrier(finite_adele_ring(ring_of_integers k))
         ==> measure_integral m
              (\v. psi(ring_neg (finite_adele_ring(ring_of_integers k))
                        (ring_mul (finite_adele_ring(ring_of_integers k)) v w))
                            *
                   (if v IN IMAGE (\z. ring_add
                             (finite_adele_ring(ring_of_integers k))
                             (finite_adele_map (ring_of_integers k,k) I a)
                             (ring_mul (finite_adele_ring(ring_of_integers k))
                                (finite_adele_map (ring_of_integers k,k) I d)
                              z))
                            (integral_finite_adeles(ring_of_integers k))
                    then Cx(&1) else Cx(&0))) =
             psi(ring_neg (finite_adele_ring(ring_of_integers k))
                   (ring_mul (finite_adele_ring(ring_of_integers k))
                      (finite_adele_map (ring_of_integers k,k) I a) w)) *
             Cx(measure_value m
                 (IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                              (finite_adele_map (ring_of_integers k,k) I a)
                              (ring_mul (finite_adele_ring(ring_of_integers k))
                                 (finite_adele_map (ring_of_integers k,k) I d)
                              z))
                        (integral_finite_adeles(ring_of_integers k)))) *
             (if !z. z IN integral_finite_adeles(ring_of_integers k)
                     ==> psi(ring_mul (finite_adele_ring(ring_of_integers k))
                              (ring_mul (finite_adele_ring(ring_of_integers k))
                                 (finite_adele_map (ring_of_integers k,k) I d)
                              w)
                              z) = Cx(&1)
              then Cx(&1) else Cx(&0))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC
     ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY THEN
    ASM_SIMP_TAC[]);;
