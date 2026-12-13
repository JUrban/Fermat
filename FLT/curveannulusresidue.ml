(* ========================================================================= *)
(* Residues of units on an annulus with a regular prolongation: a unit of    *)
(* order 0 on the annulus whose residue has order 0 at the attached place x  *)
(* evaluates at every place of the annulus to a unit of v whose residue is   *)
(* the value at x of its residue. The file needs FLT/curveattached.ml and    *)
(* (for the linear disjointness) FLT/curvebcplaces.ml.                       *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 6 theorems of this file are kept.    *)

needs "FLT/curveattached.ml";;
needs "FLT/curvebcplaces.ml";;

(* ------------------------------------------------------------------------- *)
(* Integer rings of two attached places differ (a cross unit)                *)
(* ------------------------------------------------------------------------- *)

(* An annulus (dom,t,q) with q nonzero over an algebraically closed k has    *)
(* places P1, P2 of dom with eval_P1 t = e and eval_P2 t = e * e for some    *)
(* nonzero non-unit e of v (from a cube root of q). It serves the next two   *)
(* theorems.                                                                 *)
let CURVE_ANNULUS_PARAM_EVAL_SQUARE_EXISTS = prove
 (`!k l (h:A->B) v dom t q.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     valuation_subring k v /\ curve_annulus (k,l) h v (dom,t,q) /\
     ~(q = ring_0 k)
     ==> ?e P1 P2. e IN v /\ ~(e = ring_0 k) /\ ~(ring_inv k e IN v) /\
                   P1 IN dom /\ P2 IN dom /\
                   curve_eval (k,l) h P1 t = e /\
                   curve_eval (k,l) h P2 t = ring_mul k e e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve_annulus]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier k /\ ~(ring_inv k q IN v)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A`; `3`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                  ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `q = ring_mul k d (ring_mul k d (d:A))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv k (d:A) IN v)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_inv k q IN (v:A->bool))` THEN
    ASM_SIMP_TAC[RING_INV_MUL; RING_MUL; IN_SUBRING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:A) IN v /\ ~(d = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `d:A = ring_0 k` THENL
     [UNDISCH_TAC `~(q:A = ring_0 k)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_0];
      ASM_SMT_TAC[valuation_subring]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv k (ring_mul k d d) IN (v:A->bool))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_inv k (d:A) IN v)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_inv k d = ring_mul k d (ring_mul k (ring_inv k d) (ring_inv k
       (d:A)))`
    SUBST1_TAC THENL
     [MP_TAC(prove
       (`!k (d:A). field k /\ d IN ring_carrier k /\ ~(d = ring_0 k)
                   ==> ring_inv k d =
                       ring_mul k d (ring_mul k (ring_inv k d) (ring_inv k d))`,
        REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
      ASM_SMT_TAC[];
      UNDISCH_TAC `ring_inv k (ring_mul k d d) IN (v:A->bool)` THEN
      ASM_SIMP_TAC[RING_INV_MUL; IN_SUBRING_MUL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `d:A` th) THEN
                          MP_TAC(SPEC `ring_mul k d (d:A)` th)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_MUL; FIELD_MUL_EQ_0] THEN EXISTS_TAC `d:A` THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `P2:B->bool` o CONJUNCT1 o
             REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_mul k d (d:A)` THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `P1:B->bool` o CONJUNCT1 o
             REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  MAP_EVERY EXISTS_TAC [`d:A`; `P1:B->bool`; `P2:B->bool`] THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Residues of an integral function at the two ends of an annulus            *)
(* ------------------------------------------------------------------------- *)

(* Form (rank-one): k algebraically closed with                              *)
(* principal divisors, an absolute value mu with a IN v <=> mu a <= &1; the  *)
(* annulus (dom,t,q), q nonzero, and (dom,t',q) with t' * t = h q; component *)
(* charts (fa,sa) (wa,ra) and (fb,sb) (wb,rb) with places xa, xb of degree 1 *)
(* at which (dom,t,q) and (dom,t',q) are attached; f IN wa, f IN wb of order *)
(* >= 0 on dom. Then ord_xa(ra f) >= 0 and ord_xb(rb f) >= 0 when the        *)
(* residues are nonzero, and the two values at xa and xb have a common lift: *)
(* a IN v with sa a = eval_xa(ra f) and sb a = eval_xb(rb f). Proof: the     *)
(* band &0 < mu q /\ log mu q < log mu(eval_P t) < 0 on dom (ANO_LT1,        *)
(* ANO_LOGT); the one-sided step ANO_ONESIDED (for f nonzero with ra f       *)
(* nonzero: &0 <= ord_xa(ra f), and the case split on rb f) from the scaling *)
(* by a constant (ANO_SCALE), ANO_WIDE (from the helper                      *)
(* CURVE_ANNULUS_PARAM_EVAL_SQUARE_EXISTS) and SUM_ORD_LOG_ABV with          *)
(* ANO_ARITH; ANO_FIN closes the integer case split.                         *)
let CURVE_ANNULUS_ATTACHED_ORD_RESIDUE_NONNEG_EVAL_EQ =
  let ANO_WIDE = prove
   (`!k l (h:A->B) v (mu:A->real) dom t q.
       field_extension (k,l) h /\ algebraically_closed_field k /\
       valuation_subring k v /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k)
       ==> ?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                   ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2
                     t))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `dom:(B->bool)->bool`; `t:B`; `q:A`]
                     CURVE_ANNULUS_PARAM_EVAL_SQUARE_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A` (X_CHOOSE_THEN `P1:B->bool`
      (X_CHOOSE_THEN `P2:B->bool` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`P1:B->bool`; `P2:B->bool`] THEN ASM_REWRITE_TAC[]
      THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier k /\ field k` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET; field_extension];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    SUBGOAL_THEN `&0 < (mu:A->real) e /\ ~(mu e = &1)` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~(ring_inv k (e:A) IN v)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_inv k (e:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_INV] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      MP_TAC(SPEC `(mu:A->real) e`
        (REAL_RING `!x:real. x = x * x ==> x = &0 \/ x = &1`)) THEN
      REAL_ARITH_TAC]) in
  let ANO_LSG = prove
   (`!x y:real. y < &0
        ==> (&0 < x * y <=> x < &0) /\ (x * y = &0 <=> x = &0) /\
            (x * y < &0 <=> &0 < x)`,
    REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(x:real) * y < &0 <=> &0 < --x * y`] THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_MUL_POS_LT] THEN ASM_REAL_ARITH_TAC) in
  let ANO_ARITH = prove
   (`!(Y:X->bool) (E:X->int) (lam:X->real) (L:real) (gam:real) (a:int) (b:int).
       FINITE Y /\ (!z. z IN Y ==> &1 <= E z /\ L < lam z /\ lam z < &0) /\
       isum Y E = a + b /\
       sum Y (\z. real_of_int(E z) * lam z) = gam + real_of_int b * L /\
       L < &0 /\ gam <= &0
       ==> &0 <= a /\ (gam < &0 ==> &1 <= a) /\
           (gam = &0 ==> (&1 <= a /\ &1 <= b) \/ (a = &0 /\ b = &0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (a:int) /\ ((gam:real) < &0 ==> &0 < a) /\
                  (gam = &0 ==> (&0 < a /\ &0 < (b:int)) \/ (a = &0 /\ b = &0))`
    MP_TAC THENL
     [ALL_TAC; SMT_TAC[INT_ARITH `&0 < x:int ==> &1 <= x`]] THEN
    REWRITE_TAC[int_lt; int_le; int_eq; int_of_num_th] THEN
    SUBGOAL_THEN `real_of_int a + real_of_int b =
                  sum Y (\z. real_of_int((E:X->int) z))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM int_isum; GSYM int_add_th] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z. z IN Y ==> &0 < real_of_int((E:X->int) z) /\
                                 (L:real) < lam z /\ lam z < &0` ASSUME_TAC
                                   THENL
     [X_GEN_TAC `z:X` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:X`) THEN
      ASM_REWRITE_TAC[int_le; int_of_num_th] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`real_of_int b`; `L:real`] ANO_LSG) THEN
    MP_TAC(SPECL [`real_of_int a`; `L:real`] ANO_LSG) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_CASES_TAC `Y:X->bool = {}` THENL
     [UNDISCH_TAC `sum Y (\z. real_of_int((E:X->int) z) * lam z) =
                   gam + real_of_int b * L` THEN
      UNDISCH_TAC `real_of_int a + real_of_int b =
                   sum Y (\z. real_of_int((E:X->int) z))` THEN
      ASM_REWRITE_TAC[SUM_CLAUSES] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `sum Y (\z. real_of_int((E:X->int) z) * lam z) <
                  sum Y (\z:X. &0)` MP_TAC THENL
     [MATCH_MP_TAC SUM_LT_ALL THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:X` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:X`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`real_of_int((E:X->int) z)`; `(lam:X->real) z`]
        ANO_LSG) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUM_0] THEN DISCH_TAC] THEN
    SUBGOAL_THEN `sum Y (\z. L * real_of_int((E:X->int) z)) <
                  sum Y (\z. real_of_int((E:X->int) z) * lam z)` MP_TAC THENL
     [MATCH_MP_TAC SUM_LT_ALL THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:X` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:X`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`real_of_int((E:X->int) z)`; `(lam:X->real) z - L`]
        REAL_LT_MUL) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[SUM_LMUL] THEN DISCH_TAC] THEN
    UNDISCH_TAC `real_of_int a + real_of_int b =
                 sum Y (\z. real_of_int((E:X->int) z))` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REAL_ARITH_TAC) in
  let ANO_SCALE = prove
   (`!k l (h:A->B) v (mu:A->real) (fb:D ring) (sb:A->D) wb (rb:B->D) f.
       field_extension (k,l) h /\ valuation_subring k v /\ absolute_value k mu
         /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       regular_prolongation (k,l) h v (fb,sb) (wb,rb) /\
       f IN wb /\ ~(f = ring_0 l)
       ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
               ring_mul l (h c) f IN wb /\
               ~(rb(ring_mul l (h c) f) = ring_0 fb) /\
               &1 <= mu c /\ (rb f = ring_0 fb ==> &1 < mu c) /\
               (~(rb f = ring_0 fb) ==> mu c = &1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_prolongation])
      THEN
    SUBGOAL_THEN `field k /\ field l /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `(wb:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:D ring`;
                   `sb:A->D`; `wb:B->bool`; `rb:B->D`;
                   `ring_mul l ((h:A->B) c) f`] REGULAR_PROLONGATION_NONZERO)
                     THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x:B. x IN wb ==> (~((rb:B->D) x = ring_0 fb) <=>
                         ~(x = ring_0 l) /\ ring_inv l x IN wb)` (LABEL_TAC "K")
    THENL [ASM_SIMP_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l (ring_mul l ((h:A->B) c) f) IN wb` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(ring_mul l ((h:A->B) c) f = ring_0 l)` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ ~(h c = ring_0 l) /\
                  h(ring_inv k c) = ring_inv l (h c) /\
                  ring_inv k c IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      CONJ_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~(ring_mul l ((h:A->B) c) f = ring_0 l)` THEN
        ASM_SIMP_TAC[RING_MUL_LZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_INV)
        THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (mu:A->real) c /\ mu(ring_inv k c) = inv(mu c) /\
                  ((h:A->B) c IN wb <=> mu c <= &1) /\
                  (ring_inv l (h c) IN wb <=> inv(mu c) <= &1)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[ABSOLUTE_VALUE_INV]; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
        check (fun th -> free_in `ring_inv k (c:A)` (concl th))) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l (ring_inv l ((h:A->B) c)) (ring_mul l (h c) f) = f
      /\
                  ring_mul l (ring_mul l (h c) f) (ring_inv l f) = h c`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV; RING_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= (mu:A->real) c` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `wb:B->bool`; `(h:A->B) c`; `f:B`]
        VALUATION_SUBRING_MAXIMAL_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_NOT_LE] THEN MATCH_MP_TAC REAL_INV_1_LT THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(mu:A->real) c = &1` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `wb:B->bool`; `ring_inv l ((h:A->B) c)`;
                     `ring_mul l ((h:A->B) c) f`] VALUATION_SUBRING_UNIT_MUL)
                       THEN
      ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT; REAL_INV_1; REAL_LE_REFL] THEN
      REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL [`l:B ring`; `(h:A->B) c`] FIELD_MUL_RINV) THEN
        ASM_SIMP_TAC[RING_MUL_RZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
        ASM_SMT_TAC[]];
      DISCH_TAC THEN
      SUBGOAL_THEN `ring_inv l (f:B) IN wb` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(h:A->B) c IN wb <=> (mu:A->real) c <= &1` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC
       `ring_mul l (ring_mul l ((h:A->B) c) f) (ring_inv l f) = h c` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`l:B ring`; `wb:B->bool`; `ring_mul l ((h:A->B) c) f`;
                     `ring_inv l (f:B)`] VALUATION_SUBRING_UNIT_MUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`l:B ring`; `f:B`] FIELD_MUL_RINV) THEN
        ASM_SIMP_TAC[RING_MUL_RZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
        SIMP_TAC[]]]) in
  let ANO_LT1 = prove
   (`!k (v:A->bool) (mu:A->real) m.
       field k /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       m IN ring_carrier k /\ ~(m = ring_0 k) /\ m IN v /\
       ~(ring_inv k m IN v)
       ==> &0 < mu m /\ mu m < &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `m:A`] ABSOLUTE_VALUE_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(mu:A->real) m <= &1 /\ ~(mu (ring_inv k m) <= &1) /\ &0 < mu m`
    MP_TAC THENL
     [ASM_MESON_TAC[RING_INV; ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(mu:A->real) m = &1` THEN
    ASM_REWRITE_TAC[REAL_INV_1; REAL_LE_REFL] THEN
    UNDISCH_TAC `~((mu:A->real) m = &1)` THEN REAL_ARITH_TAC) in
  let ANO_LOGT = prove
   (`!k l (h:A->B) v (mu:A->real) dom t q.
       field_extension (k,l) h /\ valuation_subring k v /\ absolute_value k mu
         /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k)
       ==> &0 < mu q /\
           !P. P IN dom
               ==> log(mu q) < log(mu(curve_eval (k,l) h P t)) /\
                   log(mu(curve_eval (k,l) h P t)) < &0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    SUBGOAL_THEN `&0 < (mu:A->real) q` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                      (dom:(B->bool)->bool,t:B,q:A)` THEN
      REWRITE_TAC[curve_annulus] THEN
      ASM_SMT_TAC[valuation_subring; subring_of; SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B) IN (v:A->bool) /\
      ~(curve_eval (k,l) h P t = ring_0 k) /\
      ~(ring_inv k (curve_eval (k,l) h P t) IN v) /\
      ?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
          q = ring_mul k (curve_eval (k,l) h P t) m`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                    (dom:(B->bool)->bool,t:B,q:A)` THEN
      REWRITE_TAC[curve_annulus] THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[RING_MUL_RZERO; valuation_subring; subring_of; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B) IN ring_carrier k /\
      (m:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~((m:A) = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((q:A) = ring_0 k)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`; `m:A`] ANO_LT1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `&0 < (mu:A->real)(curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`;
                   `curve_eval (k,l) (h:A->B) P (t:B)`] ANO_LT1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(q:A) = ring_mul k (curve_eval (k,l) (h:A->B) P (t:B)) m`
       THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
      ASM_SIMP_TAC[LOG_MUL] THEN
      MATCH_MP_TAC(REAL_ARITH `y < &0 ==> x + y < x:real`) THEN
      MP_TAC(SPECL [`(mu:A->real) m`; `&1:real`] LOG_MONO_LT) THEN
      ASM_REWRITE_TAC[LOG_1; REAL_LT_01];
      MP_TAC(SPECL [`(mu:A->real)(curve_eval (k,l) (h:A->B) P (t:B))`;
        `&1:real`]
        LOG_MONO_LT) THEN
      ASM_REWRITE_TAC[LOG_1; REAL_LT_01]]) in
  let ANO_ONESIDED = prove
   (`!k l (h:A->B) v (mu:A->real) dom t q t'
     (fa:C ring) (sa:A->C) wa (ra:B->C) cdoma nodesa pma xa
     (fb:D ring) (sb:A->D) wb (rb:B->D) cdomb nodesb pmb xb f.
       field_extension (k,l) h /\ algebraically_closed_field k /\
       valuation_subring k v /\ curve_has_principal_divisors (k,l) h /\
       absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\
       curve_annulus (k,l) h v (dom,t',q) /\
       ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
       component_chart (k,l) h v (fa,sa) (wa,ra) (cdoma,nodesa,pma) /\
       curve_annulus_attached (k,l) h v (dom,t,q) (fa,sa) (wa,ra)
                              (cdoma,nodesa,pma) xa /\
       component_chart (k,l) h v (fb,sb) (wb,rb) (cdomb,nodesb,pmb) /\
       curve_annulus_attached (k,l) h v (dom,t',q) (fb,sb) (wb,rb)
                              (cdomb,nodesb,pmb) xb /\
       f IN wa /\ f IN wb /\ (!P. P IN dom ==> &0 <= curve_ord l P f) /\
       ~(f = ring_0 l) /\ ~(ra f = ring_0 fa)
       ==> &0 <= curve_ord fa xa (ra f) /\
           (rb f = ring_0 fb ==> &1 <= curve_ord fa xa (ra f)) /\
           (~(rb f = ring_0 fb)
            ==> (&1 <= curve_ord fa xa (ra f) /\
                 &1 <= curve_ord fb xb (rb f)) \/
                (curve_ord fa xa (ra f) = &0 /\ curve_ord fb xb (rb f) = &0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field k /\ field l /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `regular_prolongation (k,l) (h:A->B) v (fb:D ring,sb) (wb,rb)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:D ring,sb) (wb,rb)
                     (cdomb,nodesb,pmb)` THEN
      REWRITE_TAC[component_chart] THEN SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `valuation_subring l (wb:B->bool)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
      SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(wb:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `mu:A->real`; `dom:(B->bool)->bool`; `t:B`; `q:A`] ANO_WIDE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `mu:A->real`; `dom:(B->bool)->bool`; `t:B`; `q:A`] ANO_LOGT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `log((mu:A->real) q) < &0` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LT_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:A. c IN ring_carrier (k:A ring) /\ ~(c = ring_0 k) /\
            ring_mul (l:B ring) (ring_inv l ((h:A->B) c)) (f:B) IN
            (wb:B->bool) /\
            ~((rb:B->D) (ring_mul l (ring_inv l (h c)) f) = ring_0 fb) /\
            log((mu:A->real) c) <= &0
            ==> &0 <= curve_ord (fa:C ring) (xa:C->bool) ((ra:B->C) f) /\
                (log(mu c) < &0 ==> &1 <= curve_ord fa xa (ra f)) /\
                (log(mu c) = &0
                 ==> (&1 <= curve_ord fa xa (ra f) /\
                      &1 <= curve_ord fb xb
                              (rb (ring_mul l (ring_inv l (h c)) f))) \/
                     (curve_ord fa xa (ra f) = &0 /\
                      curve_ord fb (xb:D->bool)
                        (rb (ring_mul l (ring_inv l (h c)) f)) = &0))`
    (LABEL_TAC "claim") THENL
     [GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `mu:A->real`; `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`;
        `fa:C ring`; `sa:A->C`; `wa:B->bool`; `ra:B->C`;
        `cdoma:(B->bool)->bool`; `nodesa:(C->bool)->bool`;
        `pma:(B->bool)->(C->bool)`; `xa:C->bool`;
        `fb:D ring`; `sb:A->D`; `wb:B->bool`; `rb:B->D`;
        `cdomb:(B->bool)->bool`; `nodesb:(D->bool)->bool`;
        `pmb:(B->bool)->(D->bool)`; `xb:D->bool`; `f:B`; `c:A`]
        CURVE_ANNULUS_ATTACHED_SUM_ORD_LOG_ABV) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`{P:B->bool | P IN (dom:(B->bool)->bool) /\
                      ~(curve_ord (l:B ring) P (f:B) = &0)}`;
        `\P:B->bool. curve_ord (l:B ring) P (f:B)`;
        `\P:B->bool. log((mu:A->real)
                       (curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B)))`;
        `log((mu:A->real) q)`; `log((mu:A->real) c)`;
        `curve_ord (fa:C ring) (xa:C->bool) ((ra:B->C) f)`;
        `curve_ord (fb:D ring) (xb:D->bool)
           ((rb:B->D) (ring_mul (l:B ring) (ring_inv l ((h:A->B) c)) f))`]
       ANO_ARITH) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:B->bool` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[INT_ARITH `!x:int. &0 <= x /\ ~(x = &0) ==> &1 <= x`];
        SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(rb:B->D) f = ring_0 fb` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `mu:A->real`; `fb:D ring`; `sb:A->D`; `wb:B->bool`; `rb:B->D`;
        `f:B`] ANO_SCALE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_inv k (c:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_INV]; ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_inv k (c:A) = ring_0 k)` ASSUME_TAC THENL
       [ASM_SMT_TAC[FIELD_INV_EQ_0]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv l ((h:A->B)(ring_inv k c)) = h c` ASSUME_TAC
      THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `ring_inv k (c:A)`) THEN
        ASM_SIMP_TAC[FIELD_UNIT; RING_INV_INV] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `log((mu:A->real)(ring_inv k c)) < &0` ASSUME_TAC THENL
       [ASM_SIMP_TAC[ABSOLUTE_VALUE_INV] THEN
        SUBGOAL_THEN `&0 < (mu:A->real) c` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[LOG_INV] THEN
        MP_TAC(SPEC `(mu:A->real) c` LOG_POS_LT) THEN ASM_REWRITE_TAC[] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "claim" (MP_TAC o SPEC `ring_inv k (c:A)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[]];
      USE_THEN "claim" (MP_TAC o SPEC `ring_1 k:A`) THEN
      SUBGOAL_THEN `ring_inv l ((h:A->B)(ring_1 k)) = ring_1 l` SUBST1_TAC
      THENL
       [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
        REWRITE_TAC[RING_INV_1];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_1; FIELD_NONTRIVIAL; ABSOLUTE_VALUE_1;
                   LOG_1; REAL_LE_REFL; REAL_LT_REFL]]) in
  let ANO_FIN = prove
   (`!Z (oa:int) (ob:int).
       ~(&0 < oa) /\ &0 <= oa /\ (Z ==> &1 <= oa) /\
       (~Z ==> (&1 <= oa /\ &1 <= ob) \/ (oa = &0 /\ ob = &0)) /\
       (Z \/ &1 <= ob)
       ==> F`,
    REPEAT GEN_TAC THEN ASM_CASES_TAC `Z:bool` THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC) in
  prove
   (`!k l (h:A->B) v (mu:A->real) dom t q dom' t' q'
      (fa:C ring) (sa:A->C) wa (ra:B->C) cdoma nodesa pma xa
      (fb:D ring) (sb:A->D) wb (rb:B->D) cdomb nodesb pmb xb f.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        valuation_subring k v /\ curve_has_principal_divisors (k,l) h /\
        absolute_value k mu /\
        (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
        curve_annulus (k,l) h v (dom,t,q) /\
        curve_annulus (k,l) h v (dom',t',q') /\
        dom' = dom /\ q' = q /\ ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
        component_chart (k,l) h v (fa,sa) (wa,ra) (cdoma,nodesa,pma) /\
        curve_place_degree (subfield_generated fa (IMAGE sa v),fa) I xa = 1 /\
        curve_annulus_attached (k,l) h v (dom,t,q) (fa,sa) (wa,ra)
                               (cdoma,nodesa,pma) xa /\
        component_chart (k,l) h v (fb,sb) (wb,rb) (cdomb,nodesb,pmb) /\
        curve_place_degree (subfield_generated fb (IMAGE sb v),fb) I xb = 1 /\
        curve_annulus_attached (k,l) h v (dom',t',q') (fb,sb) (wb,rb)
                               (cdomb,nodesb,pmb) xb /\
        f IN wa /\ f IN wb /\ (!P. P IN dom ==> &0 <= curve_ord l P f)
        ==> (~(ra f = ring_0 fa) ==> &0 <= curve_ord fa xa (ra f)) /\
            (~(rb f = ring_0 fb) ==> &0 <= curve_ord fb xb (rb f)) /\
            ?a. a IN v /\
                sa a = curve_eval (subfield_generated fa (IMAGE sa v),fa) I
                                  xa (ra f) /\
                sb a = curve_eval (subfield_generated fb (IMAGE sb v),fb) I
                                  xb (rb f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check ((=) `dom':(B->bool)->bool` o lhs o concl)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check ((=) `q':A` o lhs o concl)) THEN
    SUBGOAL_THEN `field k /\ field l /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `regular_prolongation (k,l) (h:A->B) v (fa:C ring,sa) (wa,ra)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fa:C ring,sa) (wa,ra)
                     (cdoma,nodesa,pma)` THEN
      REWRITE_TAC[component_chart] THEN SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `regular_prolongation (k,l) (h:A->B) v (fb:D ring,sb) (wb,rb)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:D ring,sb) (wb,rb)
                     (cdomb,nodesb,pmb)` THEN
      REWRITE_TAC[component_chart] THEN SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fa (IMAGE (sa:A->C) v),fa) I
        (xa:C->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(xa:C->bool) IN nodesa` ASSUME_TAC THENL
       [UNDISCH_TAC `curve_annulus_attached (k,l) (h:A->B) v (dom,t,q)
          (fa:C ring,sa) (wa,ra) (cdoma,nodesa,pma) (xa:C->bool)` THEN
        REWRITE_TAC[curve_annulus_attached] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
        ALL_TAC] THEN
      UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fa:C ring,sa) (wa,ra)
                     (cdoma,nodesa,pma)` THEN
      REWRITE_TAC[component_chart] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o funpow 3 CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (sb:A->D) v),fb) I
        (xb:D->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(xb:D->bool) IN nodesb` ASSUME_TAC THENL
       [UNDISCH_TAC `curve_annulus_attached (k,l) (h:A->B) v (dom,t',q)
          (fb:D ring,sb) (wb,rb) (cdomb,nodesb,pmb) (xb:D->bool)` THEN
        REWRITE_TAC[curve_annulus_attached] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
        ALL_TAC] THEN
      UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:D ring,sb) (wb,rb)
                     (cdomb,nodesb,pmb)` THEN
      REWRITE_TAC[component_chart] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o funpow 3 CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field (fa:C ring) /\ field (fb:D ring)` STRIP_ASSUME_TAC
    THENL
     [UNDISCH_TAC
       `curve_place (subfield_generated fa (IMAGE (sa:A->C) v),fa) I
          (xa:C->bool)` THEN
      UNDISCH_TAC
       `curve_place (subfield_generated fb (IMAGE (sb:A->D) v),fb) I
          (xb:D->bool)` THEN
      REWRITE_TAC[curve_place; valuation_subring] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `field_extension (subfield_generated fa (IMAGE (sa:A->C) v),fa) I /\
      field_extension (subfield_generated fb (IMAGE (sb:A->D) v),fb) I`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated fa (IMAGE (sa:A->C) v)) = IMAGE sa v /\
      ring_carrier(subfield_generated fb (IMAGE (sb:A->D) v)) = IMAGE sb v`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REGULAR_PROLONGATION_RESIDUE_FIELD_CARRIER THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `valuation_subring l (wa:B->bool) /\
                  valuation_subring l (wb:B->bool)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fa:C ring,sa)
                     (wa,ra)` THEN
      UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb:D ring,sb)
                     (wb,rb)` THEN
      REWRITE_TAC[regular_prolongation] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(ra:B->C)(ring_0 l) = ring_0 fa /\
                  (rb:B->D)(ring_0 l) = ring_0 fb` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fa:C ring,sa)
                     (wa,ra)` THEN
      UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb:D ring,sb)
                     (wb,rb)` THEN
      REWRITE_TAC[regular_prolongation] THEN
      ASM_SMT_TAC[valuation_subring; subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:B) IN ring_carrier l /\ (t':B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `curve_annulus (k,l) (h:A->B) v
                     (dom:(B->bool)->bool,t:B,q:A)` THEN
      UNDISCH_TAC `curve_annulus (k,l) (h:A->B) v
                     (dom:(B->bool)->bool,t':B,q:A)` THEN
      REWRITE_TAC[curve_annulus] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l (t:B) t' = (h:A->B) q` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `~((ra:B->C) f = ring_0 fa) ==> &0 <= curve_ord fa xa (ra f)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `mu:A->real`; `dom:(B->bool)->bool`; `t:B`; `q:A`; `t':B`;
        `fa:C ring`; `sa:A->C`; `wa:B->bool`; `ra:B->C`;
        `cdoma:(B->bool)->bool`; `nodesa:(C->bool)->bool`;
        `pma:(B->bool)->(C->bool)`; `xa:C->bool`;
        `fb:D ring`; `sb:A->D`; `wb:B->bool`; `rb:B->D`;
        `cdomb:(B->bool)->bool`; `nodesb:(D->bool)->bool`;
        `pmb:(B->bool)->(D->bool)`; `xb:D->bool`; `f:B`] ANO_ONESIDED) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~((ra:B->C) f = ring_0 fa)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((rb:B->D) f = ring_0 fb) ==> &0 <= curve_ord fb xb (rb f)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `mu:A->real`; `dom:(B->bool)->bool`; `t':B`; `q:A`; `t:B`;
        `fb:D ring`; `sb:A->D`; `wb:B->bool`; `rb:B->D`;
        `cdomb:(B->bool)->bool`; `nodesb:(D->bool)->bool`;
        `pmb:(B->bool)->(D->bool)`; `xb:D->bool`;
        `fa:C ring`; `sa:A->C`; `wa:B->bool`; `ra:B->C`;
        `cdoma:(B->bool)->bool`; `nodesa:(C->bool)->bool`;
        `pma:(B->bool)->(C->bool)`; `xa:C->bool`; `f:B`] ANO_ONESIDED) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~((rb:B->D) f = ring_0 fb)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `?bt:A. bt IN v /\
             sb bt = curve_eval (subfield_generated fb (IMAGE (sb:A->D) v),fb)
                       I xb ((rb:B->D) f)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated fb (IMAGE (sb:A->D) v)`; `fb:D ring`;
        `I:D->D`; `xb:D->bool`; `(rb:B->D) f`] CURVE_EVAL_IN_CARRIER) THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `bt:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(bt:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fa:C ring`;
      `sa:A->C`; `wa:B->bool`; `ra:B->C`] REGULAR_PROLONGATION_MUL_FACTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:D ring`;
      `sb:A->D`; `wb:B->bool`; `rb:B->D`] REGULAR_PROLONGATION_MUL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fa:C ring`;
      `sa:A->C`; `wa:B->bool`; `ra:B->C`; `f:B`; `(h:A->B) bt`]
      REGULAR_PROLONGATION_SUB) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:D ring`;
      `sb:A->D`; `wb:B->bool`; `rb:B->D`; `f:B`; `(h:A->B) bt`]
      REGULAR_PROLONGATION_SUB) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) bt IN ring_carrier l /\
                  (ra:B->C) f IN ring_carrier fa /\
                  (sa:A->C) bt IN ring_carrier fa /\
                  (rb:B->D) f IN ring_carrier fb /\
                  (sb:A->D) bt IN ring_carrier fb`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(sa:A->C) bt IN ring_carrier(subfield_generated fa (IMAGE sa v)) /\
      (sb:A->D) bt IN ring_carrier(subfield_generated fb (IMAGE sb v))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(ra:B->C) f = (sa:A->C) bt` THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`subfield_generated fa (IMAGE (sa:A->C) v)`; `fa:C ring`;
        `I:C->C`; `xa:C->bool`; `(sa:A->C) bt`] CURVE_EVAL_CONST) THEN
      ASM_SIMP_TAC[I_THM];
      ALL_TAC] THEN
    ASM_CASES_TAC `ring_sub l f ((h:A->B) bt) = ring_0 l` THENL
     [UNDISCH_TAC `~((ra:B->C) f = (sa:A->C) bt)` THEN
      SUBGOAL_THEN `f = (h:A->B) bt` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_SUB_EQ_0]; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REFUTE_THEN ASSUME_TAC THEN
    SUBGOAL_THEN
     `~(&0 < curve_ord fa xa (ring_sub fa ((ra:B->C) f) ((sa:A->C) bt)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated fa (IMAGE (sa:A->C) v)`; `fa:C ring`;
        `I:C->C`; `xa:C->bool`; `(ra:B->C) f`; `(sa:A->C) bt`]
        CURVE_EVAL_EQ_CONST) THEN
      ASM_REWRITE_TAC[I_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(rb:B->D) f IN xb` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated fb (IMAGE (sb:A->D) v)`; `fb:D ring`;
        `I:D->D`; `xb:D->bool`; `(rb:B->D) f`]
        CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_CASES_TAC `(rb:B->D) f = ring_0 fb` THEN
      ASM_SIMP_TAC[CURVE_ORD_0; INT_LE_REFL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o
      check ((=) `(sb:A->D) bt` o lhs o concl)) THEN
    SUBGOAL_THEN
     `ring_sub fb ((rb:B->D) f) ((sb:A->D) bt) = ring_0 fb \/
      &1 <= curve_ord fb xb (ring_sub fb (rb f) (sb bt))`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `(rb:B->D) f = (sb:A->D) bt` THENL
       [DISJ1_TAC THEN ASM_SMT_TAC[RING_SUB_REFL];
        MP_TAC(ISPECL [`subfield_generated fb (IMAGE (sb:A->D) v)`; `fb:D ring`;
          `I:D->D`; `xb:D->bool`; `(rb:B->D) f`; `(sb:A->D) bt`]
          CURVE_EVAL_EQ_CONST) THEN
        ASM_REWRITE_TAC[I_THM] THEN
        DISCH_TAC THEN DISJ2_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. P IN dom ==> &0 <= curve_ord l P (ring_sub l f ((h:A->B) bt))`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
       [UNDISCH_TAC `curve_annulus (k,l) (h:A->B) v
                       (dom:(B->bool)->bool,t:B,q:A)` THEN
        REWRITE_TAC[curve_annulus] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(P:B->bool) subring_of l /\ (h:A->B) bt IN P`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `curve_place (k,l) (h:A->B) P` THEN
        REWRITE_TAC[curve_place; valuation_subring] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(f:B) IN P` ASSUME_TAC THENL
       [ASM_SMT_TAC[CURVE_PLACE_IN_IFF_ORD_NONNEG]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub l f ((h:A->B) bt) IN P` ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
      ASM_SMT_TAC[CURVE_PLACE_IN_IFF_ORD_NONNEG; RING_SUB];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `mu:A->real`; `dom:(B->bool)->bool`; `t:B`; `q:A`; `t':B`;
      `fa:C ring`; `sa:A->C`; `wa:B->bool`; `ra:B->C`;
      `cdoma:(B->bool)->bool`; `nodesa:(C->bool)->bool`;
      `pma:(B->bool)->(C->bool)`; `xa:C->bool`;
      `fb:D ring`; `sb:A->D`; `wb:B->bool`; `rb:B->D`;
      `cdomb:(B->bool)->bool`; `nodesb:(D->bool)->bool`;
      `pmb:(B->bool)->(D->bool)`; `xb:D->bool`;
      `ring_sub l f ((h:A->B) bt)`] ANO_ONESIDED) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC ANO_FIN THEN
    MAP_EVERY EXISTS_TAC
     [`ring_sub fb ((rb:B->D) f) ((sb:A->D) bt) = ring_0 fb`;
      `curve_ord fa xa (ring_sub fa ((ra:B->C) f) ((sa:A->C) bt))`;
      `curve_ord fb xb (ring_sub fb ((rb:B->D) f) ((sb:A->D) bt))`] THEN
    ASM_REWRITE_TAC[]);;
