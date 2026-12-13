(* ========================================================================= *)
(* Function fields of the modular curves X_0(N) as curves.                   *)
(*                                                                           *)
(* Statements about x0_function_field_full of FLT/modcurve_x0.ml and         *)
(* modular_jq of FLT/modcurve_jq.ml: X0_FULL_SUBFIELD,                       *)
(* X0_FULL_FIELD_EXTENSION, X0_FULL_MODULAR_JQ,                              *)
(* X0_FULL_JQ_TRANSCENDENTAL, X0_FULL_ONE, MODULAR_JQ_JINV_SUMS,             *)
(* X0_QEXPAND_MODPOLY_ROOT, X0_QEXPAND_MODPOLY_MINIMAL,                      *)
(* X0_FULL_FINITE_OVER_JQ, X0_FULL_SEPARABLE_OVER_JQ,                        *)
(* X0_FULL_DEGREE_GE, X0_FULL_CURVE_OVER, X0_FULL_FINITELY_GENERATED,        *)
(* X0_FULL_CANONICAL_DIVISOR.                                                *)
(*                                                                           *)
(* The needs lines load the curve theory first (FLT/curvecurve.ml,           *)
(* FLT/curvekahler.ml), then the modular-curve and modular-form files.       *)
(* ========================================================================= *)

needs "FLT/curvecurve.ml";;
needs "FLT/curvekahler.ml";;
needs "FLT/curvecomplex.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/mf_modpolymin.ml";;
needs "FLT/mf_jexpansion.ml";;
needs "FLT/mf_etaunit.ml";;
needs "FLT/mf_dedpsi.ml";;

let X0_FULL_SUBFIELD = prove
 (`!(k:A ring) n.
        field k
        ==> field(x0_function_field_full k n) /\
            ring_carrier(x0_function_field_full k n) subfield_of
            laurent_field k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(r:(((1->num)->A)#((1->num)->A)->bool)ring) s.
        field r ==> ring_carrier(subfield_generated r s) subfield_of r`
   (fun th -> ASM_SIMP_TAC[th; x0_function_field_full;
                           FIELD_SUBFIELD_GENERATED]) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated
     (r:(((1->num)->A)#((1->num)->A)->bool)ring) s) subring_of r`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED] THEN COND_CASES_TAC THEN
    REWRITE_TAC[CARRIER_SUBRING_OF] THEN
    MATCH_MP_TAC SUBRING_OF_INTERS THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[subfield_of];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[subfield_of] THEN
  SUBGOAL_THEN
   `subring_generated r
     (ring_carrier(subfield_generated
       (r:(((1->num)->A)#((1->num)->A)->bool)ring) s)) =
    subfield_generated r s`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RINGS_EQ; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; SUBFIELD_GENERATED];
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]]);;

let X0_FULL_FIELD_EXTENSION = prove
 (`!(k:A ring) n.
        field k
        ==> field_extension (k,x0_function_field_full k n) (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[field_extension; X0_FULL_SUBFIELD] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP MC_X0_FULL_GENS) THEN
  DISCH_THEN(ASSUME_TAC o
    MATCH_MP SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET) THEN
  REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (k,laurent_field k) (laurent_const (k:A ring))` THEN
    REWRITE_TAC[ring_homomorphism; x0_function_field_full;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(ACCEPT_TAC o MATCH_MP
     (SET_RULE `(s:B->bool) UNION t SUBSET u ==> s SUBSET u`));
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c:A. c IN ring_carrier k
            ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
     (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_SIMP_TAC[]]);;

let X0_FULL_MODULAR_JQ = prove
 (`!(k:A ring) n.
        field k ==> modular_jq k IN ring_carrier(x0_function_field_full k n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP MC_X0_FULL_GENS) THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET) THEN
  REWRITE_TAC[GSYM x0_function_field_full] THEN
  MATCH_MP_TAC(SET_RULE `(x:B) IN t ==> s UNION t SUBSET u ==> x IN u`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `1:num` THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ; ARITH_EQ;
               NUMBER_RULE `!n:num. 1 divides n`]);;

let X0_FULL_JQ_TRANSCENDENTAL = prove
 (`!(k:A ring) n.
        field k
        ==> transcendental_over (k,x0_function_field_full k n)
                                (laurent_const k) (modular_jq k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_SIMP_TAC[transcendental_over; X0_FULL_MODULAR_JQ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[CONTRAPOS_THM] THEN
  SUBGOAL_THEN
   `subring_generated (laurent_field k)
     (ring_carrier(x0_function_field_full (k:A ring) n)) =
    x0_function_field_full k n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `n:num`] X0_FULL_SUBFIELD) THEN
    ASM_REWRITE_TAC[subfield_of] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RINGS_EQ; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; x0_function_field_full;
                SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,x0_function_field_full k n)
                      (laurent_const (k:A ring)) /\
    ring_0(x0_function_field_full k n) = ring_0(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
    ASM_SIMP_TAC[field_extension; ring_monomorphism] THEN
    REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[algebraic_over] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_JQ] THEN
  EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `laurent_field(k:A ring)`;
    `ring_carrier(x0_function_field_full (k:A ring) n)`;
    `laurent_const(k:A ring)`; `(:1)`; `(\v:1. modular_jq(k:A ring))`;
    `p:(1->num)->A`] POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
  ASM_SIMP_TAC[X0_FULL_MODULAR_JQ] THEN MESON_TAC[]);;

let X0_FULL_ONE = prove
 (`!(k:A ring).
        field k
        ==> x0_function_field_full k 1 =
            subfield_generated (laurent_field k)
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x0_function_field_full] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `{x | ?d:num. ~(d = 0) /\ d divides 1 /\
                 x = laurent_qexpand k d (modular_jq (k:A ring))} =
    {modular_jq k}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING;
                NUMBER_RULE `!d:num. d divides 1 <=> d = 1`] THEN
    X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ];
      DISCH_TAC THEN EXISTS_TAC `1:num` THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ; ARITH_EQ]];
    SET_TAC[]]);;


let MODULAR_JQ_JINV_SUMS = prove
 (`!z. z IN upper_halfplane
       ==> ((\m. Cx(real_of_int(coeff m modular_jnum)) * nome (&1) z pow m)
            sums (nome (&1) z * klein_j z)) (from 0)`,
  (SUBGOAL_THEN `!(f:num->int) (m:num). real_of_int(isum (0..m) f) =
                  sum (0..m) (\i. real_of_int(f i))` ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ISUM_CLAUSES_NUMSEG; SUM_CLAUSES_NUMSEG; LE_0; int_add_th];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!(p:(1->num)->int) (q:(1->num)->int).
      (\n. real_of_int(coeff n
         (ring_mul (powser_ring integer_ring (:1)) p q))) =
      rpowser_mul (\n. real_of_int(coeff n p)) (\n. real_of_int(coeff n q))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; rpowser_mul; POWSER_RING; COEFF_POLY_MUL;
                    INTEGER_RING_SUM; INTEGER_RING; int_mul_th];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(\n. real_of_int(coeff n (ring_1 (powser_ring integer_ring (:1))))) =
    (\n. if n = 0 then &1 else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; POWSER_RING; COEFF_POLY_1; INTEGER_RING] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[int_of_num_th];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!(p:(1->num)->int) (k:num).
      (\n. real_of_int(coeff n
         (ring_pow (powser_ring integer_ring (:1)) p k))) =
      rpowser_pow (\n. real_of_int(coeff n p)) k`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; rpowser_pow];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(\n. real_of_int(coeff n (\m:1->num.
       ring_product (powser_ring integer_ring (:1)) (1..m one)
        (\j. ring_sub (powser_ring integer_ring (:1))
              (ring_1 (powser_ring integer_ring (:1)))
              (ring_pow (powser_ring integer_ring (:1))
                 (poly_var integer_ring one) j)) m))) = dedekind_eta_unit`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!N. (\n. real_of_int(coeff n
        (ring_product (powser_ring integer_ring (:1)) (1..N)
          (\j. ring_sub (powser_ring integer_ring (:1))
                (ring_1 (powser_ring integer_ring (:1)))
                (ring_pow (powser_ring integer_ring (:1))
                   (poly_var integer_ring one) j))))) = eta_partial N`
    MP_TAC THENL
     [INDUCT_TAC THENL
       [ASM_REWRITE_TAC[RING_PRODUCT_CLAUSES_NUMSEG; ARITH_EQ; eta_partial];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RING_PRODUCT_CLAUSES_NUMSEG; LRW_POWSER1_CARRIER;
        INTEGER_RING; IN_UNIV;
         ARITH_RULE `!n:num. 1 <= SUC n`; eta_partial] THEN
      AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; POWSER_RING_CLAUSES; COEFF_POLY_SUB;
                  COEFF_POLY_1; COEFF_POLY_VARPOW; INTEGER_RING] THEN
      REWRITE_TAC[ring_sub; INTEGER_RING] THEN
      X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THEN
      ASM_REWRITE_TAC[ARITH_RULE `!n:num. (0 = SUC n) <=> F`] THEN
      TRY COND_CASES_TAC THEN
      REWRITE_TAC[INT_NEG_0; INT_ADD_LID; INT_ADD_RID; int_neg_th;
                  int_of_num_th];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[FUN_EQ_THM; dedekind_eta_unit] THEN
      X_GEN_TAC `n:num` THEN MP_TAC(AP_THM (SPEC `n:num` th) `n:num`)) THEN
    REWRITE_TAC[COEFF];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(\n. real_of_int(coeff n (\m:1->num. if m one = 0 then (&1:int)
          else &240 * &(nsum {d | d divides m one} (\d. d EXP 3))))) =
    (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COEFF; divisor_sum] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[int_mul_th; int_of_num_th];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!a:num->real. rpowser_pow a 3 =
                   rpowser_mul a (rpowser_mul a a)`
  ASSUME_TAC THENL
   [REWRITE_TAC[num_CONV `3`; num_CONV `2`; rpowser_pow; RPOWSER_POW_1];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rpowser_mul (\n. real_of_int(coeff n modular_jnum))
      (rpowser_pow dedekind_eta_unit 24) =
    rpowser_mul (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n))
     (rpowser_mul (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n))
                  (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (powser_ring integer_ring (:1)) modular_jnum
       (ring_pow (powser_ring integer_ring (:1))
        (\m:1->num.
          ring_product (powser_ring integer_ring (:1)) (1..m one)
           (\j. ring_sub (powser_ring integer_ring (:1))
                 (ring_1 (powser_ring integer_ring (:1)))
                 (ring_pow (powser_ring integer_ring (:1))
                    (poly_var integer_ring one) j)) m) 24) =
      ring_pow (powser_ring integer_ring (:1))
       (\m:1->num. if m one = 0 then (&1:int)
          else &240 * &(nsum {d | d divides m one} (\d. d EXP 3))) 3`
    MP_TAC THENL
     [SUBGOAL_THEN
       `!x:(1->num)->int. x IN ring_carrier(powser_ring integer_ring (:1))`
      ASSUME_TAC THENL
       [REWRITE_TAC[LRW_POWSER1_CARRIER; INTEGER_RING; IN_UNIV]; ALL_TAC] THEN
      REWRITE_TAC[modular_jnum] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      W(fun (_,w) -> SUBGOAL_THEN
        (mk_comb(`ring_unit (powser_ring integer_ring (:1))`, rand(lhand w)))
        ASSUME_TAC) THENL
       [MATCH_MP_TAC RING_UNIT_POW THEN
        ASM_REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
        REWRITE_TAC[NUMSEG_CLAUSES; ARITH_EQ; RING_PRODUCT_CLAUSES;
                    POWSER_RING_CLAUSES; poly_1; poly_const; monomial_1;
                    RING_UNIT_1];
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM
      `\p:(1->num)->int. (\n. real_of_int(coeff n p))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!(x:num->real) (y:num->real) (d:num->real).
      d 0 = &1 /\ rpowser_mul x d = rpowser_mul y d ==> x = y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; rpowser_mul] THEN
    STRIP_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o
      check (is_eq o snd o dest_forall o concl)) THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
      (SPEC `n:num` num_CASES) THEN
    ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; SUB_REFL; REAL_MUL_RID] THEN
    MATCH_MP_TAC(REAL_ARITH `!(a:real) (b:real) (u:real) (v:real).
      a = b ==> a + u = b + v ==> u = v`) THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(i:num) <= (k:num)` THEN ARITH_TAC;
    ALL_TAC]) THEN
  (MP_TAC QJ_INTEGRAL THEN REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN
   `rpowser_mul c (rpowser_pow dedekind_eta_unit 24) =
    rpowser_mul (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n))
     (rpowser_mul (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n))
                  (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n)))`
  ASSUME_TAC THENL
   [ABBREV_TAC `e =
    (\n. if n = 0 then (&1:real) else &240 * &(divisor_sum 3 n))`
     THEN
    SUBGOAL_THEN
     `!(f:complex->complex) (g:complex->complex) (a:num->real) (b:num->real).
        qexp1 f /\ qexp1 g /\ qcoefficient (&1) f = (\n. Cx(a n)) /\
        qcoefficient (&1) g = (\n. Cx(b n))
        ==> qexp1 (\z. f z * g z) /\
            qcoefficient (&1) (\z. f z * g z) = (\n. Cx(rpowser_mul a b n))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`] QEXP1_MUL) THEN
      ASM_REWRITE_TAC[rpowser_mul; GSYM CX_MUL; VSUM_CX];
      ALL_TAC] THEN
    MP_TAC(SPEC `24` QEXP1_ETA_UNIT_POW) THEN REWRITE_TAC[ARITH] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `qexp1 (eisenstein_e 4) /\
        qcoefficient (&1) (eisenstein_e 4) = (\n. Cx(e n))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN
      SIMP_TAC[QEXP1_EISNORM; ARITH; FUN_EQ_THM; QCOEFF_E4_SIGMA];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qexp1 (\z. nome (&1) z * klein_j z) /\
      qcoefficient (&1) (\z. nome (&1) z * klein_j z) = (\n. Cx(c n))`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[QEXP1_QJ; FUN_EQ_THM]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o ISPECL
                [`eisenstein_e 4`; `eisenstein_e 4`; `e:num->real`;
                                 `e:num->real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; BETA_TAC THEN STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o ISPECL
                [`eisenstein_e 4`; `\z. eisenstein_e 4 z * eisenstein_e 4 z`;
                                 `e:num->real`; `rpowser_mul e e`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; BETA_TAC THEN STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o ISPECL [`\z. nome (&1) z * klein_j z`;
       `\z. cexp(ldelta(nome (&1) z)) pow 24`; `c:num->real`;
       `rpowser_pow dedekind_eta_unit 24`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; BETA_TAC THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (\z. (nome (&1) z * klein_j z) *
                       cexp(ldelta(nome (&1) z)) pow 24) =
      qcoefficient (&1)
          (\z. eisenstein_e 4 z * eisenstein_e 4 z * eisenstein_e 4 z)`
    MP_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[klein_j; MODULAR_DISCRIMINANT_LDELTA; CEXP_N] THEN
      MP_TAC(SPECL [`&1:real`; `z:complex`] NOME_NZ) THEN
      MP_TAC(SPEC `ldelta(nome (&1) z)` CEXP_NZ) THEN CONV_TAC COMPLEX_FIELD;
      ASM_REWRITE_TAC[FUN_EQ_THM; CX_INJ]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `c = (\n. real_of_int(coeff n modular_jnum))` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `rpowser_pow dedekind_eta_unit 24` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `1` QCOEFF_DELTA_ETA) THEN
    REWRITE_TAC[QCOEFF_DELTA_0_1; ARITH; CX_INJ] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC]) THEN
  (MP_TAC QEXP1_QJ THEN REWRITE_TAC[qexp1] THEN ASM_REWRITE_TAC[]));;

let X0_QEXPAND_MODPOLY_ROOT =
  let x0q_car = prove
 (`!(s:(1->num)->complex). s IN ring_carrier(powser_ring complex_ring (:1))`,
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; SUBSET_UNIV;
              COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE] THEN
  MESON_TAC[FINITE_SUBSET; FINITE_1; SUBSET_UNIV]) in
  let x0q_tail =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (can (term_match []
    `eventually (P:complex->bool) (at (Cx(&0)))`) o concl))) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `u:complex` THEN BETA_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[complex_div;
    COMPLEX_MUL_ASSOC] in
  let x0q_pre th =
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:(1->num)->complex` (X_CHOOSE_THEN `m:num`
    (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC))))
   (X_CHOOSE_THEN `s':(1->num)->complex` (X_CHOOSE_THEN `m':num`
    (X_CHOOSE_THEN `c':real` (X_CHOOSE_THEN `r':real` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`s:(1->num)->complex`; `s':(1->num)->complex`; `m:num`;
    `m':num`;
    `c:real`; `c':real`; `r:real`; `r':real`] th) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:(1->num)->complex` (X_CHOOSE_THEN `c2:real`
   (X_CHOOSE_THEN `r2:real` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`s2:(1->num)->complex`; `m + m':num`; `c2:real`;
    `r2:real`] THEN
  ASM_REWRITE_TAC[] THEN x0q_tail in
  let x0q_rep = `\(x:((1->num)->complex)#((1->num)->complex)->bool)
  (f:complex->complex).
  ?(s:(1->num)->complex) (m:num) (c:real) (r:real).
   s IN ring_carrier(powser_ring complex_ring (:1)) /\ &0 < r /\
   (!n. norm(coeff n s) <= c * r pow n) /\
   x = ring_div (laurent_field complex_ring) (laurent_embed complex_ring s)
        (ring_pow (laurent_field complex_ring) (laurent_t complex_ring) m) /\
   eventually (\u. infsum (from 0) (\n. coeff n s * u pow n) / u pow m = f u)
     (at (Cx(&0)))` in
  let x0q_r a b = rhs(concl((RATOR_CONV BETA_CONV THENC BETA_CONV THENC
    DEPTH_CONV BETA_CONV)
  (mk_comb(mk_comb(x0q_rep,a),b)))) in
  let x0q_mk op fop =
  let x = `x:((1->num)->complex)#((1->num)->complex)->bool`
  and y = `y:((1->num)->complex)#((1->num)->complex)->bool`
  and f = `f:complex->complex` and g = `g:complex->complex` in
  list_mk_forall([x;y;f;g], mk_imp(mk_conj(x0q_r x f, x0q_r y g),
    x0q_r (list_mk_comb(op,[x;y])) (mk_abs(`u:complex`,
       list_mk_comb(fop,[mk_comb(f,`u:complex`); mk_comb(g,`u:complex`)]))))) in
  let x0q_add = prove
 (x0q_mk `ring_add (laurent_field complex_ring)`
   `(+):complex->complex->complex`,
  x0q_pre COMPLEX_LAURENT_CONVERGENT_ADD) in
  let x0q_mul = prove
 (x0q_mk `ring_mul (laurent_field complex_ring)` `( *
   ):complex->complex->complex`,
  x0q_pre COMPLEX_LAURENT_CONVERGENT_MUL) in
  let x0q_const = prove
 (mk_forall(`a:complex`, x0q_r `laurent_const complex_ring a` `\u:complex.
   (a:complex)`),
  GEN_TAC THEN MAP_EVERY EXISTS_TAC
   [`poly_const complex_ring (a:complex):(1->num)->complex`; `0`;
     `norm(a:complex)`; `&1:real`] THEN
  REWRITE_TAC[x0q_car; REAL_LT_01; REAL_POW_ONE; REAL_MUL_RID; COEFF_POLY_CONST;
              complex_pow; COMPLEX_DIV_1] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_LE_REFL; COMPLEX_RING_CLAUSES; COMPLEX_NORM_0;
      NORM_POS_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_pow; laurent_const] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_DIV_1 THEN MESON_TAC[LRF_EMBED; FIELD_COMPLEX_RING;
      x0q_car];
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `u:complex` THEN BETA_TAC THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  SUBGOAL_THEN `{0} INTER from 0 = {0}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM; LE_0] THEN MESON_TAC[];
     ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. (if n = 0 then a else ring_0 complex_ring) * (u:complex)
    pow n`;
                 `{0}`; `from 0`] SERIES_FINITE_SUPPORT) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING; VSUM_SING; BETA_THM; IN_FROM; LE_0] THEN
  SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_MUL_LZERO; COMPLEX_VEC_0; complex_pow;
    COMPLEX_MUL_RID]) in
  let x0q_in = prove
 (mk_forall(`x:((1->num)->complex)#((1->num)->complex)->bool`,
   mk_forall(`f:complex->complex`,
   mk_imp(x0q_r `x:((1->num)->complex)#((1->num)->complex)->bool`
     `f:complex->complex`,
          `x IN ring_carrier(laurent_field complex_ring)`))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[RING_DIV; RING_POW; LRF_EMBED; FIELD_COMPLEX_RING; x0q_car;
    laurent_t]) in
  let x0q_pow = prove
 (let x = `x:((1->num)->complex)#((1->num)->complex)->bool` and f =
   `f:complex->complex` in
  list_mk_forall([x; f], mk_imp(x0q_r x f, mk_forall(`k:num`,
    x0q_r `ring_pow (laurent_field complex_ring) x k` `\u:complex.
      (f:complex->complex) u pow k`))),
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `laurent_const complex_ring (Cx(&1)) = ring_1 (laurent_field
     complex_ring)`
     ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING)) THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(SPEC `Cx(&1)` x0q_const) THEN ASM_REWRITE_TAC[ring_pow; complex_pow];
    MP_TAC(BETA_RULE(ISPECL [`x:((1->num)->complex)#((1->num)->complex)->bool`;
      `ring_pow (laurent_field complex_ring) x k`; `f:complex->complex`;
      `\u:complex. (f:complex->complex) u pow k`] x0q_mul)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_pow; complex_pow]]) in
  let x0q_x = `x:num->((1->num)->complex)#((1->num)->complex)->bool`
and x0q_f = `f:num->complex->complex` in
  let x0q_sum_goal = list_mk_forall([x0q_x; x0q_f; `n:num`],
  mk_imp(mk_forall(`i:num`, mk_imp(`(i:num) <= (n:num)`,
     x0q_r `(x:num->((1->num)->complex)#((1->num)->complex)->bool) (i:num)`
           `(f:num->complex->complex) (i:num)`)),
   x0q_r `ring_sum (laurent_field complex_ring) (0..(n:num))
            (x:num->((1->num)->complex)#((1->num)->complex)->bool)`
         `\u:complex. vsum (0..(n:num)) (\i:num. (f:num->complex->complex) i
           u)`)) in
  let x0q_sum = prove(x0q_sum_goal,
((GEN_TAC THEN GEN_TAC THEN INDUCT_TAC)) THENL
[((DISCH_TAC) THEN
(((SUBGOAL_THEN (x0q_r `(x:num->((1->num)->complex)#((1->num)->complex)->bool)
  0`
       `(f:num->complex->complex) 0`) ASSUME_TAC THENL
  [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL]; ALL_TAC])) THEN
(((FIRST_ASSUM(ASSUME_TAC o MATCH_MP x0q_in))) THEN
(((ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; VSUM_CLAUSES_NUMSEG] THEN BETA_TAC
  THEN
      ASM_REWRITE_TAC[]))))));
(((DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)))) THEN
(((ANTS_TAC THENL
  [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE];
    DISCH_TAC])) THEN
(((SUBGOAL_THEN (x0q_r `(x:num->((1->num)->complex)#((1->num)->complex)->bool)
  (SUC n)`
       `(f:num->complex->complex) (SUC n)`) ASSUME_TAC THENL
  [FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL]; ALL_TAC]))
    THEN
(((SUBGOAL_THEN `(x:num->((1->num)->complex)#((1->num)->complex)->bool) (SUC n)
  IN
        ring_carrier (laurent_field complex_ring)` ASSUME_TAC THENL
  [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP x0q_in); ALL_TAC])) THEN
(((ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; VSUM_CLAUSES_NUMSEG; LE_0] THEN
  BETA_TAC)) THEN
(((MP_TAC(BETA_RULE(ISPECL
   [`ring_sum (laurent_field complex_ring) (0..n)
       (x:num->((1->num)->complex)#((1->num)->complex)->bool)`;
    `(x:num->((1->num)->complex)#((1->num)->complex)->bool) (SUC n)`;
    `\u:complex. vsum (0..n) (\i:num. (f:num->complex->complex) i u)`;
    `(f:num->complex->complex) (SUC n)`] x0q_add)) THEN
      ASM_REWRITE_TAC[]))))))))]) in
  let x0q_J = `\u:complex. infsum (from 0)
   (\n:num. coeff n (\m:1->num. Cx(real_of_int(modular_jnum m))) * u pow n) / u
     pow 1` in
  let x0q_jq = prove((x0q_r `modular_jq complex_ring` x0q_J),
((SUBGOAL_THEN `?b:real. &0 < b /\ !n:num.
        norm(Cx(real_of_int(coeff n modular_jnum)) * nome (&1) ii pow n) <= b`
      STRIP_ASSUME_TAC THENL
  [MP_TAC(SPEC `ii` MODULAR_JQ_JINV_SUMS) THEN ANTS_TAC THENL
    [REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_II; REAL_LT_01]; ALL_TAC]
    THEN
   DISCH_THEN(MP_TAC o MATCH_MP SERIES_TERMS_TOZERO) THEN
   DISCH_THEN(MP_TAC o MATCH_MP CONVERGENT_IMP_BOUNDED) THEN
   REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_UNIV] THEN BETA_TAC THEN
   REWRITE_TAC[IN_UNIV] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC])) THEN
(((MAP_EVERY EXISTS_TAC [`\m:1->num. Cx(real_of_int(modular_jnum m))`; `1`;
  `b:real`;
       `inv(norm(nome (&1) ii))`])) THEN
(((REWRITE_TAC[x0q_car; EVENTUALLY_TRUE; REAL_LT_INV_EQ; COMPLEX_NORM_NZ;
  NOME_NZ])) THEN
((CONJ_TAC) THENL
[(((X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[coeff; COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_POW_INV] THEN
        BETA_TAC)) THEN
(((MP_TAC(SPECL [`&1:real`; `ii`] NOME_NZ) THEN REWRITE_TAC[GSYM
  COMPLEX_NORM_NZ] THEN
      DISCH_TAC THEN ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ;
        REAL_POW_LT]))));
(((MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
      REWRITE_TAC[FIELD_COMPLEX_RING])) THEN
(((MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN REWRITE_TAC[FIELD_COMPLEX_RING]
  THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[])) THEN
(((CONJ_TAC THENL [MESON_TAC[RING_DIV; RING_POW; LRF_EMBED; FIELD_COMPLEX_RING;
  x0q_car; laurent_t];
      ALL_TAC])) THEN
(((ASM_SIMP_TAC[LAURENT_COEFF_REP; FIELD_COMPLEX_RING; x0q_car;
  COMPLEX_RING_OF_INT] THEN
      REWRITE_TAC[coeff] THEN BETA_TAC THEN REWRITE_TAC[]))))))])))) in
  let x0q_Sd = `\m:1->num. if (d:num) divides m one
   then Cx(real_of_int(modular_jnum (\v:1. m one DIV d))) else Cx(&0)` in
  let x0q_qexp = prove((mk_forall(`d:num`, mk_imp(`~((d:num) = 0)`,
   x0q_r `laurent_qexpand complex_ring (d:num) (modular_jq complex_ring)`
         (mk_abs(`u:complex`, mk_comb(x0q_J, `(u:complex) pow (d:num)`)))))),
((GEN_TAC THEN DISCH_TAC)) THEN
(((SUBGOAL_THEN `?b:real. &0 < b /\ !n:num.
        norm(Cx(real_of_int(coeff n modular_jnum)) * nome (&1) ii pow n) <= b`
      STRIP_ASSUME_TAC THENL
  [MP_TAC(SPEC `ii` MODULAR_JQ_JINV_SUMS) THEN ANTS_TAC THENL
    [REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_II; REAL_LT_01]; ALL_TAC]
    THEN
   DISCH_THEN(MP_TAC o MATCH_MP SERIES_TERMS_TOZERO) THEN
   DISCH_THEN(MP_TAC o MATCH_MP CONVERGENT_IMP_BOUNDED) THEN
   REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_UNIV] THEN BETA_TAC THEN
   REWRITE_TAC[IN_UNIV] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC])) THEN
(((SUBGOAL_THEN `&0 < norm(nome (&1:real) ii) /\ norm(nome (&1:real) ii) < &1`
      STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[COMPLEX_NORM_NZ; NOME_NZ] THEN
   MP_TAC(ISPECL [`&1:real`; `ii`] QNOME_IN_BALL) THEN
   REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_II; REAL_LT_01; IN_BALL; GSYM
               COMPLEX_VEC_0;
     DIST_0];
   ALL_TAC])) THEN
(((SUBGOAL_THEN `!k:num. norm(Cx(real_of_int(modular_jnum (\v:1. k)))) <=
        b * inv(norm(nome (&1:real) ii)) pow k` ASSUME_TAC THENL
  [X_GEN_TAC `k:num` THEN FIRST_ASSUM(MP_TAC o SPEC `k:num`) THEN
   REWRITE_TAC[coeff; COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_POW_INV] THEN
     BETA_TAC THEN
   ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ; REAL_POW_LT]; ALL_TAC])) THEN
(((MAP_EVERY EXISTS_TAC [x0q_Sd; `d:num`; `b:real`; `inv(norm(nome (&1:real)
  ii))`])) THEN
(((REWRITE_TAC[x0q_car; REAL_LT_INV_EQ; COMPLEX_NORM_NZ; NOME_NZ])) THEN
((CONJ_TAC) THENL
[(((X_GEN_TAC `n:num` THEN REWRITE_TAC[coeff] THEN BETA_TAC THEN COND_CASES_TAC
  THENL
  [MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `b * inv(norm(nome (&1:real) ii)) pow (n DIV d)` THEN
     ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
   MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[DIV_LE] THEN
   MATCH_MP_TAC REAL_INV_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
   REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN
   ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_POW_LE THEN
   REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE]])));
((CONJ_TAC) THENL
[(((MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
      REWRITE_TAC[FIELD_COMPLEX_RING])) THEN
(((MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN REWRITE_TAC[FIELD_COMPLEX_RING]
  THEN STRIP_TAC)) THEN
(((MP_TAC(ISPECL [`complex_ring`; `d:num`; `modular_jq complex_ring`]
  LAURENT_QEXPAND) THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[])) THEN
(((CONJ_TAC THENL [SMT_TAC[RING_DIV; RING_POW; LRF_EMBED; FIELD_COMPLEX_RING;
  x0q_car; laurent_t];
      ALL_TAC])) THEN
(((ASM_SIMP_TAC[LAURENT_COEFF_REP; FIELD_COMPLEX_RING; x0q_car;
  COMPLEX_RING_OF_INT;
        COMPLEX_RING_CLAUSES] THEN REWRITE_TAC[coeff] THEN BETA_TAC)) THEN
(((MATCH_MP_TAC(MESON[INT_ARITH `!i d:int. (i + d) - d = i`]
        `!P d:int. (!j. P (j - d)) ==> !i:int. P i`) THEN EXISTS_TAC `&d:int`
          THEN BETA_TAC THEN
      X_GEN_TAC `j:int` THEN REWRITE_TAC[INT_SUB_ADD] THEN
      REWRITE_TAC[INTEGER_RULE `!d j:int. d divides (j - d) <=> d divides j`]))
        THEN
(((ASM_CASES_TAC `&d divides (j:int)` THEN ASM_REWRITE_TAC[])) THENL
[(((FIRST_X_ASSUM(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o
  REWRITE_RULE[int_divides]) THEN
      REWRITE_TAC[INT_RING `!d k:int. d * k - d = d * (k - &1)`] THEN
      ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; INT_SUB_ADD])) THEN
(((ASM_CASES_TAC `&0 <= (k:int)` THEN ASM_REWRITE_TAC[])) THENL
[(((FIRST_ASSUM(fun th -> SUBST1_TAC(SYM(MATCH_MP INT_OF_NUM_OF_INT th))) THEN
      ASM_SIMP_TAC[INT_OF_NUM_MUL; NUM_OF_INT_OF_NUM; INT_POS; DIV_MULT;
                   NUMBER_RULE `!d t:num. d divides d * t`])));
(((SUBGOAL_THEN `~(&0 <= &d * (k:int))` (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC(INT_ARITH `&0:int < &(d:num) * --(k:int) ==> ~(&0 <= &d *
        k)`) THEN
      MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN
        ASM_INT_ARITH_TAC)))]));
(((ASM_CASES_TAC `&0 <= (j:int)` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~((d:num) divides num_of_int j)` (fun th -> REWRITE_TAC[th])
        THEN
      ASM_SIMP_TAC[num_divides; INT_OF_NUM_OF_INT])))])))))));
(((MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `u:complex` THEN BETA_TAC THEN
      REWRITE_TAC[COMPLEX_POW_1] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[infsum] THEN AP_TERM_TAC THEN ABS_TAC)) THEN
(((MP_TAC(BETA_RULE(ISPECL
   [`\n:num. coeff n (\m:1->num. Cx(real_of_int(modular_jnum m))) * ((u:complex)
     pow d) pow n`;
    `l:complex`; `d:num`] SUMS_DILATE)) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC
     THEN
   REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[coeff] THEN
     BETA_TAC)) THEN
(((COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
      REWRITE_TAC[COMPLEX_POW_POW] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]))
        THEN
(((CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]))))))])])))))))
  in
  let x0q_dgoal =
  let x = `x:((1->num)->complex)#((1->num)->complex)->bool`
  and y = `y:((1->num)->complex)#((1->num)->complex)->bool`
  and f = `f:complex->complex` and g = `g:complex->complex` in
  list_mk_forall([`d:num`; x; y; f; g], mk_imp(mk_conj(x0q_r x f, x0q_r y g),
   x0q_r
    `ring_sum (laurent_field complex_ring) (0..CARD(hnf_prim d))
      (\r. ring_mul (laurent_field complex_ring)
            (ring_sum (laurent_field complex_ring) (0..d * CARD(hnf_prim d))
              (\s. ring_mul (laurent_field complex_ring)
                    (laurent_const complex_ring (modular_polynomial d r s))
                    (ring_pow (laurent_field complex_ring)
                       (x:((1->num)->complex)#((1->num)->complex)->bool) s)))
            (ring_pow (laurent_field complex_ring)
               (y:((1->num)->complex)#((1->num)->complex)->bool) r))`
    `\u:complex. vsum (0..CARD(hnf_prim d))
       (\r. vsum (0..d * CARD(hnf_prim d))
              (\s. modular_polynomial d r s * (f:complex->complex) u pow s) *
            (g:complex->complex) u pow r)`)) in
  let x0q_dgen = prove(x0q_dgoal,
(REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
((MATCH_MP_TAC x0q_sum THEN BETA_TAC THEN X_GEN_TAC `r:num` THEN DISCH_TAC) THEN
((MATCH_MP_TAC x0q_mul THEN CONJ_TAC) THENL
[((MATCH_MP_TAC x0q_sum THEN BETA_TAC THEN X_GEN_TAC `s:num` THEN DISCH_TAC)
  THEN
((MATCH_MP_TAC x0q_mul THEN CONJ_TAC) THENL
[((MATCH_ACCEPT_TAC x0q_const));
((FIRST_ASSUM(MATCH_ACCEPT_TAC o SPEC `s:num` o MATCH_MP x0q_pow)))]));
((FIRST_ASSUM(MATCH_ACCEPT_TAC o SPEC `r:num` o MATCH_MP x0q_pow)))]))) in
  let x0q_rootrep =
  let th = ISPECL [`d:num`; `modular_jq complex_ring`;
                   `laurent_qexpand complex_ring d (modular_jq complex_ring)`;
                   x0q_J; mk_abs(`u:complex`, mk_comb(x0q_J, `(u:complex) pow
                     d`))] x0q_dgen in
  let bth = CONV_RULE (DEPTH_CONV BETA_CONV) th
  and ath = CONV_RULE (DEPTH_CONV BETA_CONV)
              (CONJ x0q_jq (UNDISCH(SPEC `d:num` x0q_qexp))) in
  GEN `d:num` (DISCH `~(d = 0)` (MP bth ath)) in
  let x0q_Jat t = rhs(concl(BETA_CONV(mk_comb(x0q_J, t)))) in
  let x0q_jz =
  prove((mk_forall(`z:complex`, mk_imp(`(z:complex) IN upper_halfplane`,
            mk_eq(x0q_Jat `nome (&1) (z:complex)`, `klein_j(z:complex)`)))),
(X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:complex` MODULAR_JQ_JINV_SUMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INFSUM_UNIQUE) THEN REWRITE_TAC[coeff] THEN
    BETA_TAC THEN
  DISCH_THEN SUBST1_TAC) THEN
((MP_TAC(SPECL [`&1:real`; `z:complex`] NOME_NZ) THEN CONV_TAC
  COMPLEX_FIELD))) in
  let x0q_jzd = prove((list_mk_forall([`z:complex`; `d:num`],
   mk_imp(`(z:complex) IN upper_halfplane /\ ~((d:num) = 0)`,
          mk_eq(x0q_Jat `nome (&1) (z:complex) pow
                (d:num)`, `klein_j(Cx(&(d:num))
            * (z:complex))`)))),
(REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `Cx(&(d:num)) * (z:complex)` x0q_jz) THEN
    REWRITE_TAC[QNOME_1_CMUL_NUM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_CX] THEN DISCH_TAC THEN
  MATCH_MP_TAC
    REAL_LT_MUL THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ])) in
prove
 (`!d. ~(d = 0)
       ==> ring_sum (laurent_field complex_ring) (0..CARD(hnf_prim d))
            (\r. ring_mul (laurent_field complex_ring)
                  (ring_sum (laurent_field complex_ring)
                    (0..d * CARD(hnf_prim d))
                    (\s. ring_mul (laurent_field complex_ring)
                          (laurent_const complex_ring
                            (modular_polynomial d r s))
                          (ring_pow (laurent_field complex_ring)
                            (modular_jq complex_ring) s)))
                  (ring_pow (laurent_field complex_ring)
                    (laurent_qexpand complex_ring d (modular_jq complex_ring))
                    r)) =
           ring_0 (laurent_field complex_ring)`,
(X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MP_TAC(UNDISCH(SPEC `d:num` x0q_rootrep)) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(1->num)->complex` (X_CHOOSE_THEN `m:num`
    (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl))) THEN
((SUBGOAL_THEN `s:(1->num)->complex = poly_0 complex_ring` SUBST1_TAC THENL
  [ALL_TAC; REWRITE_TAC[CONJUNCT1(CONJUNCT2(MATCH_MP LRF_EMBED
    FIELD_COMPLEX_RING)); ring_div] THEN
   MATCH_MP_TAC RING_MUL_LZERO THEN REWRITE_TAC[RING_INV]]) THENL
[((MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(1->num)->complex`; `m:num`; `c:real`; `r:real`]
    HAS_MEROMORPHIC_ORDER_COMPLEX_LAURENT_DIV_POW) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO)) THEN
((FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(strip_comb(concl th)) =
      `eventually:(complex->bool)->(complex)net->bool`)) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND; EVENTUALLY_AT]) THEN
((DISCH_THEN(X_CHOOSE_THEN `e:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `Cx(min ((e:real) / &2) (&1 /
      &2))`)))) THEN
((ANTS_TAC THENL
  [REWRITE_TAC[dist; GSYM CX_SUB; COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC]) THEN
((DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN REWRITE_TAC[CONJUNCT1 th]))
  THEN
((SUBGOAL_THEN `?z:complex. z IN upper_halfplane /\
  Cx(min ((e:real) / &2) (&1 / &2)) =
  nome (&1) z`
   (X_CHOOSE_THEN `z:complex` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THENL
  [EXISTS_TAC `mf_qlog (&1) (Cx(min ((e:real) / &2) (&1 / &2)))` THEN CONJ_TAC
    THENL
    [MATCH_MP_TAC QLOG_UHP; CONV_TAC SYM_CONV THEN MATCH_MP_TAC QNOME_QLOG] THEN
   REWRITE_TAC[IN_BALL; dist; GSYM CX_SUB; COMPLEX_NORM_CX; CX_INJ; REAL_LT_01]
     THEN ASM_REAL_ARITH_TAC;
   ALL_TAC]) THEN
((ASM_SIMP_TAC[x0q_jz; x0q_jzd; CARD_HNF_PRIM_DEDEKIND_PSI]) THEN
((MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(UNDISCH(SPEC `d:num` JINV_MUL_DEGREE)))) THEN
  ASM_REWRITE_TAC[])))))))));
((MATCH_MP_TAC RING_INV THEN
  MESON_TAC[RING_POW; LRF_EMBED; FIELD_COMPLEX_RING; x0q_car; laurent_t]))]));;

let X0_QEXPAND_MODPOLY_MINIMAL =
  let x0q_car = prove
 (`!(s:(1->num)->complex). s IN ring_carrier(powser_ring complex_ring (:1))`,
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; SUBSET_UNIV;
              COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE] THEN
  MESON_TAC[FINITE_SUBSET; FINITE_1; SUBSET_UNIV]) in
  let x0q_tail =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (can (term_match []
    `eventually (P:complex->bool) (at (Cx(&0)))`) o concl))) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `u:complex` THEN BETA_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[complex_div;
    COMPLEX_MUL_ASSOC] in
  let x0q_pre th =
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:(1->num)->complex` (X_CHOOSE_THEN `m:num`
    (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC))))
   (X_CHOOSE_THEN `s':(1->num)->complex` (X_CHOOSE_THEN `m':num`
    (X_CHOOSE_THEN `c':real` (X_CHOOSE_THEN `r':real` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`s:(1->num)->complex`; `s':(1->num)->complex`; `m:num`;
    `m':num`;
    `c:real`; `c':real`; `r:real`; `r':real`] th) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:(1->num)->complex` (X_CHOOSE_THEN `c2:real`
   (X_CHOOSE_THEN `r2:real` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`s2:(1->num)->complex`; `m + m':num`; `c2:real`;
    `r2:real`] THEN
  ASM_REWRITE_TAC[] THEN x0q_tail in
  let x0q_rep = `\(x:((1->num)->complex)#((1->num)->complex)->bool)
  (f:complex->complex).
  ?(s:(1->num)->complex) (m:num) (c:real) (r:real).
   s IN ring_carrier(powser_ring complex_ring (:1)) /\ &0 < r /\
   (!n. norm(coeff n s) <= c * r pow n) /\
   x = ring_div (laurent_field complex_ring) (laurent_embed complex_ring s)
        (ring_pow (laurent_field complex_ring) (laurent_t complex_ring) m) /\
   eventually (\u. infsum (from 0) (\n. coeff n s * u pow n) / u pow m = f u)
     (at (Cx(&0)))` in
  let x0q_r a b = rhs(concl((RATOR_CONV BETA_CONV THENC BETA_CONV THENC
    DEPTH_CONV BETA_CONV)
  (mk_comb(mk_comb(x0q_rep,a),b)))) in
  let x0q_mk op fop =
  let x = `x:((1->num)->complex)#((1->num)->complex)->bool`
  and y = `y:((1->num)->complex)#((1->num)->complex)->bool`
  and f = `f:complex->complex` and g = `g:complex->complex` in
  list_mk_forall([x;y;f;g], mk_imp(mk_conj(x0q_r x f, x0q_r y g),
    x0q_r (list_mk_comb(op,[x;y])) (mk_abs(`u:complex`,
       list_mk_comb(fop,[mk_comb(f,`u:complex`); mk_comb(g,`u:complex`)]))))) in
  let x0q_add = prove
 (x0q_mk `ring_add (laurent_field complex_ring)`
   `(+):complex->complex->complex`,
  x0q_pre COMPLEX_LAURENT_CONVERGENT_ADD) in
  let x0q_mul = prove
 (x0q_mk `ring_mul (laurent_field complex_ring)` `( *
   ):complex->complex->complex`,
  x0q_pre COMPLEX_LAURENT_CONVERGENT_MUL) in
  let x0q_const = prove
 (mk_forall(`a:complex`, x0q_r `laurent_const complex_ring a` `\u:complex.
   (a:complex)`),
  GEN_TAC THEN MAP_EVERY EXISTS_TAC
   [`poly_const complex_ring (a:complex):(1->num)->complex`; `0`;
     `norm(a:complex)`; `&1:real`] THEN
  REWRITE_TAC[x0q_car; REAL_LT_01; REAL_POW_ONE; REAL_MUL_RID; COEFF_POLY_CONST;
              complex_pow; COMPLEX_DIV_1] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_LE_REFL; COMPLEX_RING_CLAUSES; COMPLEX_NORM_0;
      NORM_POS_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_pow; laurent_const] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_DIV_1 THEN MESON_TAC[LRF_EMBED; FIELD_COMPLEX_RING;
      x0q_car];
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `u:complex` THEN BETA_TAC THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  SUBGOAL_THEN `{0} INTER from 0 = {0}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM; LE_0] THEN MESON_TAC[];
     ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. (if n = 0 then a else ring_0 complex_ring) * (u:complex)
    pow n`;
                 `{0}`; `from 0`] SERIES_FINITE_SUPPORT) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING; VSUM_SING; BETA_THM; IN_FROM; LE_0] THEN
  SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_MUL_LZERO; COMPLEX_VEC_0; complex_pow;
    COMPLEX_MUL_RID]) in
  let x0q_in = prove
 (mk_forall(`x:((1->num)->complex)#((1->num)->complex)->bool`,
   mk_forall(`f:complex->complex`,
   mk_imp(x0q_r `x:((1->num)->complex)#((1->num)->complex)->bool`
     `f:complex->complex`,
          `x IN ring_carrier(laurent_field complex_ring)`))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[RING_DIV; RING_POW; LRF_EMBED; FIELD_COMPLEX_RING; x0q_car;
    laurent_t]) in
  let x0q_pow = prove
 (let x = `x:((1->num)->complex)#((1->num)->complex)->bool` and f =
   `f:complex->complex` in
  list_mk_forall([x; f], mk_imp(x0q_r x f, mk_forall(`k:num`,
    x0q_r `ring_pow (laurent_field complex_ring) x k` `\u:complex.
      (f:complex->complex) u pow k`))),
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `laurent_const complex_ring (Cx(&1)) = ring_1 (laurent_field
     complex_ring)`
     ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING)) THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(SPEC `Cx(&1)` x0q_const) THEN ASM_REWRITE_TAC[ring_pow; complex_pow];
    MP_TAC(BETA_RULE(ISPECL [`x:((1->num)->complex)#((1->num)->complex)->bool`;
      `ring_pow (laurent_field complex_ring) x k`; `f:complex->complex`;
      `\u:complex. (f:complex->complex) u pow k`] x0q_mul)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_pow; complex_pow]]) in
  let x0q_x = `x:num->((1->num)->complex)#((1->num)->complex)->bool`
and x0q_f = `f:num->complex->complex` in
  let x0q_sum_goal = list_mk_forall([x0q_x; x0q_f; `n:num`],
  mk_imp(mk_forall(`i:num`, mk_imp(`(i:num) <= (n:num)`,
     x0q_r `(x:num->((1->num)->complex)#((1->num)->complex)->bool) (i:num)`
           `(f:num->complex->complex) (i:num)`)),
   x0q_r `ring_sum (laurent_field complex_ring) (0..(n:num))
            (x:num->((1->num)->complex)#((1->num)->complex)->bool)`
         `\u:complex. vsum (0..(n:num)) (\i:num. (f:num->complex->complex) i
           u)`)) in
  let x0q_sum = prove(x0q_sum_goal,
((GEN_TAC THEN GEN_TAC THEN INDUCT_TAC)) THENL
[((DISCH_TAC) THEN
(((SUBGOAL_THEN (x0q_r `(x:num->((1->num)->complex)#((1->num)->complex)->bool)
  0`
       `(f:num->complex->complex) 0`) ASSUME_TAC THENL
  [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL]; ALL_TAC])) THEN
(((FIRST_ASSUM(ASSUME_TAC o MATCH_MP x0q_in))) THEN
(((ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; VSUM_CLAUSES_NUMSEG] THEN BETA_TAC
  THEN
      ASM_REWRITE_TAC[]))))));
(((DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)))) THEN
(((ANTS_TAC THENL
  [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE];
    DISCH_TAC])) THEN
(((SUBGOAL_THEN (x0q_r `(x:num->((1->num)->complex)#((1->num)->complex)->bool)
  (SUC n)`
       `(f:num->complex->complex) (SUC n)`) ASSUME_TAC THENL
  [FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL]; ALL_TAC]))
    THEN
(((SUBGOAL_THEN `(x:num->((1->num)->complex)#((1->num)->complex)->bool) (SUC n)
  IN
        ring_carrier (laurent_field complex_ring)` ASSUME_TAC THENL
  [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP x0q_in); ALL_TAC])) THEN
(((ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; VSUM_CLAUSES_NUMSEG; LE_0] THEN
  BETA_TAC)) THEN
(((MP_TAC(BETA_RULE(ISPECL
   [`ring_sum (laurent_field complex_ring) (0..n)
       (x:num->((1->num)->complex)#((1->num)->complex)->bool)`;
    `(x:num->((1->num)->complex)#((1->num)->complex)->bool) (SUC n)`;
    `\u:complex. vsum (0..n) (\i:num. (f:num->complex->complex) i u)`;
    `(f:num->complex->complex) (SUC n)`] x0q_add)) THEN
      ASM_REWRITE_TAC[]))))))))]) in
  let x0q_J = `\u:complex. infsum (from 0)
   (\n:num. coeff n (\m:1->num. Cx(real_of_int(modular_jnum m))) * u pow n) / u
     pow 1` in
  let x0q_jq = prove((x0q_r `modular_jq complex_ring` x0q_J),
((SUBGOAL_THEN `?b:real. &0 < b /\ !n:num.
        norm(Cx(real_of_int(coeff n modular_jnum)) * nome (&1) ii pow n) <= b`
      STRIP_ASSUME_TAC THENL
  [MP_TAC(SPEC `ii` MODULAR_JQ_JINV_SUMS) THEN ANTS_TAC THENL
    [REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_II; REAL_LT_01]; ALL_TAC]
    THEN
   DISCH_THEN(MP_TAC o MATCH_MP SERIES_TERMS_TOZERO) THEN
   DISCH_THEN(MP_TAC o MATCH_MP CONVERGENT_IMP_BOUNDED) THEN
   REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_UNIV] THEN BETA_TAC THEN
   REWRITE_TAC[IN_UNIV] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC])) THEN
(((MAP_EVERY EXISTS_TAC [`\m:1->num. Cx(real_of_int(modular_jnum m))`; `1`;
  `b:real`;
       `inv(norm(nome (&1) ii))`])) THEN
(((REWRITE_TAC[x0q_car; EVENTUALLY_TRUE; REAL_LT_INV_EQ; COMPLEX_NORM_NZ;
  NOME_NZ])) THEN
((CONJ_TAC) THENL
[(((X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[coeff; COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_POW_INV] THEN
        BETA_TAC)) THEN
(((MP_TAC(SPECL [`&1:real`; `ii`] NOME_NZ) THEN REWRITE_TAC[GSYM
  COMPLEX_NORM_NZ] THEN
      DISCH_TAC THEN ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ;
        REAL_POW_LT]))));
(((MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
      REWRITE_TAC[FIELD_COMPLEX_RING])) THEN
(((MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN REWRITE_TAC[FIELD_COMPLEX_RING]
  THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[])) THEN
(((CONJ_TAC THENL [MESON_TAC[RING_DIV; RING_POW; LRF_EMBED; FIELD_COMPLEX_RING;
  x0q_car; laurent_t];
      ALL_TAC])) THEN
(((ASM_SIMP_TAC[LAURENT_COEFF_REP; FIELD_COMPLEX_RING; x0q_car;
  COMPLEX_RING_OF_INT] THEN
      REWRITE_TAC[coeff] THEN BETA_TAC THEN REWRITE_TAC[]))))))])))) in
  let x0q_Sd = `\m:1->num. if (d:num) divides m one
   then Cx(real_of_int(modular_jnum (\v:1. m one DIV d))) else Cx(&0)` in
  let x0q_qexp = prove((mk_forall(`d:num`, mk_imp(`~((d:num) = 0)`,
   x0q_r `laurent_qexpand complex_ring (d:num) (modular_jq complex_ring)`
         (mk_abs(`u:complex`, mk_comb(x0q_J, `(u:complex) pow (d:num)`)))))),
((GEN_TAC THEN DISCH_TAC)) THEN
(((SUBGOAL_THEN `?b:real. &0 < b /\ !n:num.
        norm(Cx(real_of_int(coeff n modular_jnum)) * nome (&1) ii pow n) <= b`
      STRIP_ASSUME_TAC THENL
  [MP_TAC(SPEC `ii` MODULAR_JQ_JINV_SUMS) THEN ANTS_TAC THENL
    [REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_II; REAL_LT_01]; ALL_TAC]
    THEN
   DISCH_THEN(MP_TAC o MATCH_MP SERIES_TERMS_TOZERO) THEN
   DISCH_THEN(MP_TAC o MATCH_MP CONVERGENT_IMP_BOUNDED) THEN
   REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_UNIV] THEN BETA_TAC THEN
   REWRITE_TAC[IN_UNIV] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC])) THEN
(((SUBGOAL_THEN `&0 < norm(nome (&1:real) ii) /\ norm(nome (&1:real) ii) < &1`
      STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[COMPLEX_NORM_NZ; NOME_NZ] THEN
   MP_TAC(ISPECL [`&1:real`; `ii`] QNOME_IN_BALL) THEN
   REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_II; REAL_LT_01; IN_BALL; GSYM
               COMPLEX_VEC_0;
     DIST_0];
   ALL_TAC])) THEN
(((SUBGOAL_THEN `!k:num. norm(Cx(real_of_int(modular_jnum (\v:1. k)))) <=
        b * inv(norm(nome (&1:real) ii)) pow k` ASSUME_TAC THENL
  [X_GEN_TAC `k:num` THEN FIRST_ASSUM(MP_TAC o SPEC `k:num`) THEN
   REWRITE_TAC[coeff; COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_POW_INV] THEN
     BETA_TAC THEN
   ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ; REAL_POW_LT]; ALL_TAC])) THEN
(((MAP_EVERY EXISTS_TAC [x0q_Sd; `d:num`; `b:real`; `inv(norm(nome (&1:real)
  ii))`])) THEN
(((REWRITE_TAC[x0q_car; REAL_LT_INV_EQ; COMPLEX_NORM_NZ; NOME_NZ])) THEN
((CONJ_TAC) THENL
[(((X_GEN_TAC `n:num` THEN REWRITE_TAC[coeff] THEN BETA_TAC THEN COND_CASES_TAC
  THENL
  [MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `b * inv(norm(nome (&1:real) ii)) pow (n DIV d)` THEN
     ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
   MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[DIV_LE] THEN
   MATCH_MP_TAC REAL_INV_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
   REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN
   ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_POW_LE THEN
   REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE]])));
((CONJ_TAC) THENL
[(((MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
      REWRITE_TAC[FIELD_COMPLEX_RING])) THEN
(((MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN REWRITE_TAC[FIELD_COMPLEX_RING]
  THEN STRIP_TAC)) THEN
(((MP_TAC(ISPECL [`complex_ring`; `d:num`; `modular_jq complex_ring`]
  LAURENT_QEXPAND) THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[])) THEN
(((CONJ_TAC THENL [SMT_TAC[RING_DIV; RING_POW; LRF_EMBED; FIELD_COMPLEX_RING;
  x0q_car; laurent_t];
      ALL_TAC])) THEN
(((ASM_SIMP_TAC[LAURENT_COEFF_REP; FIELD_COMPLEX_RING; x0q_car;
  COMPLEX_RING_OF_INT;
        COMPLEX_RING_CLAUSES] THEN REWRITE_TAC[coeff] THEN BETA_TAC)) THEN
(((MATCH_MP_TAC(MESON[INT_ARITH `!i d:int. (i + d) - d = i`]
        `!P d:int. (!j. P (j - d)) ==> !i:int. P i`) THEN EXISTS_TAC `&d:int`
          THEN BETA_TAC THEN
      X_GEN_TAC `j:int` THEN REWRITE_TAC[INT_SUB_ADD] THEN
      REWRITE_TAC[INTEGER_RULE `!d j:int. d divides (j - d) <=> d divides j`]))
        THEN
(((ASM_CASES_TAC `&d divides (j:int)` THEN ASM_REWRITE_TAC[])) THENL
[(((FIRST_X_ASSUM(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o
  REWRITE_RULE[int_divides]) THEN
      REWRITE_TAC[INT_RING `!d k:int. d * k - d = d * (k - &1)`] THEN
      ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; INT_SUB_ADD])) THEN
(((ASM_CASES_TAC `&0 <= (k:int)` THEN ASM_REWRITE_TAC[])) THENL
[(((FIRST_ASSUM(fun th -> SUBST1_TAC(SYM(MATCH_MP INT_OF_NUM_OF_INT th))) THEN
      ASM_SIMP_TAC[INT_OF_NUM_MUL; NUM_OF_INT_OF_NUM; INT_POS; DIV_MULT;
                   NUMBER_RULE `!d t:num. d divides d * t`])));
(((SUBGOAL_THEN `~(&0 <= &d * (k:int))` (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC(INT_ARITH `&0:int < &(d:num) * --(k:int) ==> ~(&0 <= &d *
        k)`) THEN
      MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN
        ASM_INT_ARITH_TAC)))]));
(((ASM_CASES_TAC `&0 <= (j:int)` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~((d:num) divides num_of_int j)` (fun th -> REWRITE_TAC[th])
        THEN
      ASM_SIMP_TAC[num_divides; INT_OF_NUM_OF_INT])))])))))));
(((MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `u:complex` THEN BETA_TAC THEN
      REWRITE_TAC[COMPLEX_POW_1] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[infsum] THEN AP_TERM_TAC THEN ABS_TAC)) THEN
(((MP_TAC(BETA_RULE(ISPECL
   [`\n:num. coeff n (\m:1->num. Cx(real_of_int(modular_jnum m))) * ((u:complex)
     pow d) pow n`;
    `l:complex`; `d:num`] SUMS_DILATE)) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC
     THEN
   REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[coeff] THEN
     BETA_TAC)) THEN
(((COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
      REWRITE_TAC[COMPLEX_POW_POW] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]))
        THEN
(((CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]))))))])])))))))
  in
  let x0q_Jat t = rhs(concl(BETA_CONV(mk_comb(x0q_J, t)))) in
  let x0q_jz =
  prove((mk_forall(`z:complex`, mk_imp(`(z:complex) IN upper_halfplane`,
            mk_eq(x0q_Jat `nome (&1) (z:complex)`, `klein_j(z:complex)`)))),
(X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:complex` MODULAR_JQ_JINV_SUMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INFSUM_UNIQUE) THEN REWRITE_TAC[coeff] THEN
    BETA_TAC THEN
  DISCH_THEN SUBST1_TAC) THEN
((MP_TAC(SPECL [`&1:real`; `z:complex`] NOME_NZ) THEN CONV_TAC
  COMPLEX_FIELD))) in
  let x0q_jzd = prove((list_mk_forall([`z:complex`; `d:num`],
   mk_imp(`(z:complex) IN upper_halfplane /\ ~((d:num) = 0)`,
          mk_eq(x0q_Jat `nome (&1) (z:complex) pow
                (d:num)`, `klein_j(Cx(&(d:num))
            * (z:complex))`)))),
(REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `Cx(&(d:num)) * (z:complex)` x0q_jz) THEN
    REWRITE_TAC[QNOME_1_CMUL_NUM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_CX] THEN DISCH_TAC THEN
  MATCH_MP_TAC
    REAL_LT_MUL THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ])) in
  let x0q_d2goal =
  let x = `x:((1->num)->complex)#((1->num)->complex)->bool`
  and y = `y:((1->num)->complex)#((1->num)->complex)->bool`
  and f = `f:complex->complex` and g = `g:complex->complex` in
  list_mk_forall([`m:num`; `p:num`; `c:num->num->complex`; x; y; f; g],
   mk_imp(mk_conj(x0q_r x f, x0q_r y g),
   x0q_r
    `ring_sum (laurent_field complex_ring) (0..m)
      (\r. ring_mul (laurent_field complex_ring)
            (ring_sum (laurent_field complex_ring) (0..p)
              (\s. ring_mul (laurent_field complex_ring)
                    (laurent_const complex_ring ((c:num->num->complex) r s))
                    (ring_pow (laurent_field complex_ring)
                       (x:((1->num)->complex)#((1->num)->complex)->bool) s)))
            (ring_pow (laurent_field complex_ring)
               (y:((1->num)->complex)#((1->num)->complex)->bool) r))`
    `\u:complex. vsum (0..m)
       (\r. vsum (0..p) (\s. (c:num->num->complex) r s * (f:complex->complex) u
         pow s) *
            (g:complex->complex) u pow r)`)) in
  let x0q_dgen2 = prove(x0q_d2goal,
(REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
((MATCH_MP_TAC x0q_sum THEN BETA_TAC THEN X_GEN_TAC `r:num` THEN DISCH_TAC) THEN
((MATCH_MP_TAC x0q_mul THEN CONJ_TAC) THENL
[((MATCH_MP_TAC x0q_sum THEN BETA_TAC THEN X_GEN_TAC `s:num` THEN DISCH_TAC)
  THEN
((MATCH_MP_TAC x0q_mul THEN CONJ_TAC) THENL
[((MATCH_ACCEPT_TAC x0q_const));
((FIRST_ASSUM(MATCH_ACCEPT_TAC o SPEC `s:num` o MATCH_MP x0q_pow)))]));
((FIRST_ASSUM(MATCH_ACCEPT_TAC o SPEC `r:num` o MATCH_MP x0q_pow)))]))) in
  let x0q_rootrep2 =
  let th = ISPECL [`m:num`; `p:num`; `c:num->num->complex`; `modular_jq
    complex_ring`;
                   `laurent_qexpand complex_ring d (modular_jq complex_ring)`;
                   x0q_J; mk_abs(`u:complex`, mk_comb(x0q_J, `(u:complex) pow
                     d`))] x0q_dgen2 in
  let bth = CONV_RULE (DEPTH_CONV BETA_CONV) th
  and ath = CONV_RULE (DEPTH_CONV BETA_CONV)
              (CONJ x0q_jq (UNDISCH(SPEC `d:num` x0q_qexp))) in
  GENL [`d:num`; `m:num`; `p:num`; `c:num->num->complex`] (DISCH `~(d = 0)` (MP
    bth ath)) in
  let x0q_hol = prove
 (`!(d:num) (m:num) (p:num) (c:num->num->complex). ~(d = 0) ==>
     (\z. vsum (0..m)
      (\r. vsum (0..p) (\s. c r s * klein_j z pow s) * klein_j (Cx
       (&d) * z) pow r))
     holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. klein_j(Cx(&(d:num)) * z)) holomorphic_on
      upper_halfplane` ASSUME_TAC
    THENL
  [SUBGOAL_THEN `(\z. klein_j(Cx(&(d:num)) * z)) = klein_j o (\z. Cx(&d) * z)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
   MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
   EXISTS_TAC `upper_halfplane` THEN
   REWRITE_TAC[HOLOMORPHIC_ON_KLEIN_J; IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
   CONJ_TAC THENL
   [SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
    (* ASM_ARITH_TAC goal: 0 < d, d : num *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC];
   ALL_TAC] THEN
  MP_TAC(ISPECL
         [`\(r:num) z. vsum (0..(p:num)) (\s. (c:num->num->complex) r s *
    klein_j z pow s) *
                   klein_j (Cx (&(d:num)) * z) pow
                       r`; `upper_halfplane`; `0..(m:num)`]
                     HOLOMORPHIC_ON_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
  [MP_TAC(ISPECL
          [`\(s:num) z. (c:num->num->complex) r s *
           klein_j z pow s`; `upper_halfplane`;
    `0..(p:num)`]
     HOLOMORPHIC_ON_VSUM) THEN
   REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
   X_GEN_TAC `j:num` THEN DISCH_TAC THEN
   MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
   MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN REWRITE_TAC[ETA_AX;
     HOLOMORPHIC_ON_KLEIN_J];
   MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[]]) in
  let x0q_ballsub = prove
 (`!c0:real. &0 < c0
  ==> ball(ii * Cx(c0 + &1),&1) SUBSET upper_halfplane /\ ii * Cx(c0 +
   &1) IN upper_halfplane`,
  (* REAL_ARITH_TAC goals: c0, Im w, Re(..), norm(..) : real *)
  REPEAT STRIP_TAC THENL
  [REWRITE_TAC[SUBSET; IN_BALL; IN_UPPER_HALFPLANE] THEN
   X_GEN_TAC `w:complex` THEN
    DISCH_TAC THEN
   MP_TAC(SPEC `ii * Cx(c0 + &1) - w` COMPLEX_NORM_GE_RE_IM) THEN
   MAP_EVERY UNDISCH_TAC [`&0 < (c0:real)`; `dist(ii * Cx(c0 + &1),w:complex) <
     &1`] THEN
   REWRITE_TAC[dist; IM_SUB; IM_MUL_II; RE_CX] THEN REAL_ARITH_TAC;
   REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN
   UNDISCH_TAC `&0 < (c0:real)` THEN
     REAL_ARITH_TAC]) in
prove
 (`!d m p (c:num->num->complex).
        ~(d = 0) /\ m < dedekind_psi d /\
        ring_sum (laurent_field complex_ring) (0..m)
         (\r. ring_mul (laurent_field complex_ring)
               (ring_sum (laurent_field complex_ring) (0..p)
                 (\s. ring_mul (laurent_field complex_ring)
                       (laurent_const complex_ring (c r s))
                       (ring_pow (laurent_field complex_ring)
                         (modular_jq complex_ring) s)))
               (ring_pow (laurent_field complex_ring)
                 (laurent_qexpand complex_ring d (modular_jq complex_ring))
                 r)) =
        ring_0 (laurent_field complex_ring)
        ==> !r s. r <= m /\ s <= p ==> c r s = Cx(&0)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
     MP_TAC(ISPECL [`d:num`; `m:num`; `p:num`; `c:num->num->complex`]
       MODULAR_POLYNOMIAL_MINIMAL) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC) THEN
  (MP_TAC(SPECL [`d:num`; `m:num`; `p:num`; `c:num->num->complex`] x0q_rootrep2)
    THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `s:(1->num)->complex` (X_CHOOSE_THEN `n0:num`
       (X_CHOOSE_THEN `b:real` (X_CHOOSE_THEN `rr:real` STRIP_ASSUME_TAC))))
         THEN
     FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
       lhs(concl th) = `ring_0 (laurent_field complex_ring)`))) THEN
  (SUBGOAL_THEN `ring_div (laurent_field complex_ring)
        (laurent_embed complex_ring (poly_0 complex_ring))
        (ring_pow (laurent_field complex_ring) (laurent_t complex_ring) n0) =
        ring_0 (laurent_field complex_ring)` ASSUME_TAC THENL
     [REWRITE_TAC[CONJUNCT1(CONJUNCT2(MATCH_MP LRF_EMBED FIELD_COMPLEX_RING));
       ring_div] THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN MATCH_MP_TAC RING_INV THEN
      REWRITE_TAC[MATCH_MP LRF_T_POW FIELD_COMPLEX_RING]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!n:num. coeff n (s:(1->num)->complex) = Cx(&0)` ASSUME_TAC
    THENL
     [X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`complex_ring`; `s:(1->num)->complex`; `n0:num`; `&n -
        &n0:int`] LAURENT_COEFF_REP) THEN
      MP_TAC(ISPECL [`complex_ring`; `poly_0 complex_ring:(1->num)->complex`;
        `n0:num`; `&n - &n0:int`]
        LAURENT_COEFF_REP) THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING; x0q_car; INT_SUB_ADD; INT_POS;
        NUM_OF_INT_OF_NUM] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[coeff; poly_0] THEN BETA_TAC THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
      REWRITE_TAC[poly_const] THEN BETA_TAC THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES; COND_ID] THEN NO_TAC; ALL_TAC]) THEN
  (FIRST_X_ASSUM(MP_TAC o check (fun th ->
       fst(strip_comb(concl th)) =
         `eventually:(complex->bool)->(complex)net->bool`)) THEN
     ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN REWRITE_TAC[GSYM COMPLEX_VEC_0]
       THEN
     REWRITE_TAC[INFSUM_0] THEN REWRITE_TAC[COMPLEX_VEC_0; complex_div;
       COMPLEX_MUL_LZERO; EVENTUALLY_AT] THEN
     DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)) THEN
  (MP_TAC(ISPECL [`&1:real`; `e:real`] QNOME_SMALL) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
     DISCH_THEN(X_CHOOSE_THEN `c0:real` STRIP_ASSUME_TAC) THEN
     SUBGOAL_THEN `!w:complex. w IN ball(ii * Cx(c0 + &1),&1) ==>
        vsum (0..(m:num)) (\r. vsum (0..(p:num)) (\s. (c:num->num->complex) r s
          * klein_j w pow s) *
          klein_j (Cx (&(d:num)) * w) pow r) = Cx (&0)`
     ASSUME_TAC THENL
     [X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_BALL] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c0:real) < Im(w:complex)` ASSUME_TAC THENL
      [MP_TAC(SPEC `ii * Cx(c0 + &1) - w` COMPLEX_NORM_GE_RE_IM) THEN
       UNDISCH_TAC `dist(ii * Cx(c0 + &1),w:complex) < &1` THEN
       REWRITE_TAC[dist; IM_SUB; IM_MUL_II; RE_CX] THEN REAL_ARITH_TAC;
       ALL_TAC] THEN
      SUBGOAL_THEN `(w:complex) IN upper_halfplane` ASSUME_TAC THENL
      [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
       MAP_EVERY UNDISCH_TAC [`&0 < (c0:real)`;
        `(c0:real) < Im(w:complex)`] THEN
       REAL_ARITH_TAC;
       ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `nome (&1) w` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `dist:complex#complex->real`)) (concl th))) THEN
      REWRITE_TAC[dist; COMPLEX_SUB_RZERO; COMPLEX_NORM_NZ; NOME_NZ] THEN
      ANTS_TAC THENL
      [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
         can (find_term ((=) `nome:real->complex->complex`)) (concl th))) THEN
       ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN NO_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REWRITE_RULE[complex_div] x0q_jz; REWRITE_RULE[complex_div]
        x0q_jzd] THEN NO_TAC;
      ALL_TAC]) THEN
  (FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `dist:complex#complex->real`)) (concl th))) THEN
     FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP x0q_ballsub o check (fun th ->
       concl th = `&0 < (c0:real)`)) THEN
     SUBGOAL_THEN `(\z. vsum (0..(m:num)) (\r. vsum (0..(p:num)) (\s.
       (c:num->num->complex) r s * klein_j z pow s) *
         klein_j (Cx (&(d:num)) * z) pow r)) holomorphic_on
             upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC x0q_hol THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
     MP_TAC(ISPECL [`\z. vsum (0..(m:num)) (\r. vsum (0..(p:num)) (\s.
       (c:num->num->complex) r s * klein_j z pow s) *
         klein_j (Cx (&(d:num)) * z) pow r)`; `upper_halfplane`;
         `ball(ii * Cx(c0 + &1),&1)`;
           `ii * Cx(c0 + &1)`]
       ANALYTIC_CONTINUATION) THEN
     REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
     DISCH_THEN MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[LIMPT_BALL; CENTRE_IN_CBALL; REAL_LT_01; REAL_POS] THEN
       NO_TAC));;

let X0_FULL_FINITE_OVER_JQ =
  let x0f_ins_gen = prove
   (`!(r:A ring) (a:A) (t:A->bool).
          t SUBSET ring_carrier r /\ a IN ring_carrier(subfield_generated r t)
          ==> subfield_generated (subfield_generated r t) (a INSERT t) =
              subfield_generated r t`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(a:A) INSERT t`; `t:A->bool`]
      SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INSERT_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
      ASM_MESON_TAC[SUBFIELD_GENERATED_INC];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `t:A->bool`] SUBFIELD_GENERATED_INSERT)
      THEN
    ASM_SIMP_TAC[SET_RULE `(a:A) IN s ==> a INSERT s = s`;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MESON_TAC[]) in
  let x0f_b_fin = prove
   (`!n:num. ~(n = 0)
         ==> FINITE {x:((1->num)->complex)#((1->num)->complex)->bool | ?d:num.
           ~(d = 0) /\ d divides n /\
                           x = laurent_qexpand complex_ring d (modular_jq
                             complex_ring)}`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\d:num. laurent_qexpand complex_ring d (modular_jq
      complex_ring))
                      {d:num | d divides n}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DIVISORS] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]) in
  let x0f_b_sub = prove
   (`!n:num. {x:((1->num)->complex)#((1->num)->complex)->bool | ?d:num. ~(d = 0)
     /\ d divides n /\
                      x = laurent_qexpand complex_ring d (modular_jq
                        complex_ring)}
             SUBSET ring_carrier(x0_function_field_full complex_ring n)`,
    GEN_TAC THEN MP_TAC(ISPECL [`complex_ring`; `n:num`] MC_X0_FULL_GENS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; x0_function_field_full] THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC
      `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_UNION]) in
  let x0f_gen_eq = prove
   (`!n:num. subfield_generated (x0_function_field_full complex_ring n)
              ((modular_jq complex_ring INSERT
                IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))
                  UNION
               {x:((1->num)->complex)#((1->num)->complex)->bool | ?d:num. ~(d =
                 0) /\ d divides n /\
                      x = laurent_qexpand complex_ring d (modular_jq
                        complex_ring)}) =
             x0_function_field_full complex_ring n`,
    GEN_TAC THEN REWRITE_TAC[INSERT_UNION_EQ] THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_MODULAR_JQ) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] MC_X0_FULL_GENS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; x0_function_field_full] THEN
    REPEAT DISCH_TAC THEN MATCH_MP_TAC x0f_ins_gen THEN ASM_REWRITE_TAC[]) in
  let x0f_sgops = tl (CONJUNCTS SUBFIELD_GENERATED) in
  let x0f_lead = prove
   (`!d:num. ~(d = 0)
       ==> ring_sum (laurent_field complex_ring) (0..d * CARD(hnf_prim d))
            (\s:num. ring_mul (laurent_field complex_ring)
                   (laurent_const complex_ring (modular_polynomial d
                     (CARD(hnf_prim d)) s))
                   (ring_pow (laurent_field complex_ring) (modular_jq
                     complex_ring) s)) =
           ring_1 (laurent_field complex_ring)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP MODULAR_POLYNOMIAL
      th)]) THEN
    MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN REWRITE_TAC[FIELD_COMPLEX_RING]
      THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_const complex_ring (Cx(&1)) = ring_1 (laurent_field complex_ring)
       /\
      laurent_const complex_ring (Cx(&0)) = ring_0 (laurent_field complex_ring)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_RING_CLAUSES] THEN
      SMT_TAC[LAURENT_CONST_1; LAURENT_CONST; RING_HOMOMORPHISM_0;
        FIELD_COMPLEX_RING];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum (laurent_field complex_ring) (0..d * CARD(hnf_prim d))
       (\s:num. if s = 0 then ring_1 (laurent_field complex_ring)
                else ring_0 (laurent_field complex_ring))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num` THEN DISCH_TAC THEN
       BETA_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[ring_pow] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_1; RING_POW];
      REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_1]]) in
  let x0f_s0_sub = prove
   (`!n:num. (modular_jq complex_ring INSERT
              IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))
             SUBSET ring_carrier(x0_function_field_full complex_ring n)`,
    GEN_TAC THEN REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
     [SIMP_TAC[X0_FULL_MODULAR_JQ; FIELD_COMPLEX_RING];
      MP_TAC(ISPECL [`complex_ring`; `n:num`] MC_X0_FULL_GENS) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; x0_function_field_full] THEN DISCH_TAC
        THEN
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC
        `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
        ASM_REWRITE_TAC[IN_UNION]]) in
  let x0f_ksum2 = prove
   (`!(r:A ring) (t:A->bool) (u:A->bool) (f:num->A) (m:num).
          (!i. f i IN ring_carrier(subfield_generated (subfield_generated r t)
            u))
          ==> ring_sum r (0..m) f IN
              ring_carrier(subfield_generated (subfield_generated r t) u)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!i:num. (f:num->A) i IN ring_carrier(subfield_generated r t)`
      ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN FIRST_ASSUM(MP_TAC o SPEC `i:num`) THEN
      MP_TAC(ISPECL [`subfield_generated r t:A ring`; `u:A->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sum r (0..m) (f:num->A) =
                  ring_sum (subfield_generated (subfield_generated r t) u)
                    (0..m) f`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_SUBFIELD_GENERATED; FINITE_NUMSEG];
       REWRITE_TAC[RING_SUM]]) in
  let x0f_kmul2 = prove
   (`!(r:A ring) (t:A->bool) (u:A->bool) (x:A) (y:A).
          x IN ring_carrier(subfield_generated (subfield_generated r t) u) /\
          y IN ring_carrier(subfield_generated (subfield_generated r t) u)
          ==> ring_mul r x y IN
              ring_carrier(subfield_generated (subfield_generated r t) u)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (subfield_generated r t) u:A ring`;
      `x:A`; `y:A`] RING_MUL) THEN
    REWRITE_TAC x0f_sgops THEN MESON_TAC[]) in
  let x0f_kpow2 = prove
   (`!(r:A ring) (t:A->bool) (u:A->bool) (x:A) (k:num).
          x IN ring_carrier(subfield_generated (subfield_generated r t) u)
          ==> ring_pow r x k IN
              ring_carrier(subfield_generated (subfield_generated r t) u)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (subfield_generated r t) u:A ring`;
      `x:A`; `k:num`] RING_POW) THEN
    REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN MESON_TAC[]) in
  let x0f_coef_k = prove
   (`!n d i:num.
       ring_sum (laurent_field complex_ring) (0..d * CARD(hnf_prim d))
        (\s:num. ring_mul (laurent_field complex_ring)
               (laurent_const complex_ring (modular_polynomial d i s))
               (ring_pow (laurent_field complex_ring) (modular_jq complex_ring)
                 s))
       IN ring_carrier
           (subfield_generated (x0_function_field_full complex_ring n)
             (modular_jq complex_ring INSERT
              IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))`,
    REPEAT GEN_TAC THEN MP_TAC(SPEC `n:num` x0f_s0_sub) THEN
    REWRITE_TAC[x0_function_field_full] THEN DISCH_TAC THEN
    MATCH_MP_TAC x0f_ksum2 THEN X_GEN_TAC `s:num` THEN BETA_TAC THEN
    MATCH_MP_TAC x0f_kmul2 THEN CONJ_TAC THEN TRY(MATCH_MP_TAC x0f_kpow2) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      MESON_TAC[]) in
  let x0f_p0 = prove
   (`!(r:A ring) (j:num). coeff j (ring_0(poly_ring r (:1))) = ring_0 r`,
    REWRITE_TAC[POLY_RING; poly_0; COEFF_POLY_CONST; COND_ID]) in
  let x0f_alg_crit0 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (a:num->A) (x:B) (N:num).
       ring_homomorphism(k,l) h /\ x IN ring_carrier l /\
       (!i. a i IN ring_carrier k) /\ ~(a N = ring_0 k) /\
       ring_sum l (0..N) (\i. ring_mul l (h(a i)) (ring_pow l x i)) = ring_0 l
       ==> algebraic_over (k,l) h x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[algebraic_over] THEN
      ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `p = ring_sum (poly_ring k (:1)) {t:num | t < N + 1}
       (\t. ring_mul (poly_ring k (:1)) (poly_const k ((a:num->A) t))
              (ring_pow (poly_ring k (:1)) (poly_var k one) t))` THEN
    SUBGOAL_THEN `!j:num. coeff j (p:(1->num)->A) = if j < N + 1 then a j else
      ring_0 k`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "p" THEN MATCH_MP_TAC COEFF_RING_SUM_MONOMIALS
       THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` ASSUME_TAC
      THENL
     [EXPAND_TAC "p" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg k (p:(1->num)->A) = N` ASSUME_TAC THENL
     [MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN ASM_REWRITE_TAC[ARITH_RULE `(N:num) <
       N + 1`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
        UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
        SIMP_TAC[POLY_RING; IN_ELIM_THM];
        ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `coeff (N:num) :((1->num)->A)->A`) THEN
      ASM_REWRITE_TAC[x0f_p0; ARITH_RULE `(N:num) < N + 1`];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(\v:1. (x:B))`;
        `p:(1->num)->A`]
        POLY_EXTEND_UNIVARIATE) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_sum l (0..N) (\i. ring_mul l ((h:A->B)(a i)) (ring_pow l
        (x:B) i))` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_NUMSEG] THEN
      STRIP_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `(i:num) <= N ==> i < N + 1`]]) in
  let x0f_hom = prove
   (`!(l:A ring) (s:A->bool). field l ==> ring_homomorphism(subfield_generated l
     s,l) I`,
    REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`l:A ring`; `s:A->bool`]
      FIELD_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[field_extension] THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]) in
  let x0f_kmul1 = prove
   (`!(r:A ring) (t:A->bool) (x:A) (y:A).
          x IN ring_carrier(subfield_generated r t) /\ y IN
            ring_carrier(subfield_generated r t)
          ==> ring_mul r x y IN ring_carrier(subfield_generated r t)`,
    REPEAT GEN_TAC THEN MP_TAC(ISPECL [`subfield_generated r t:A ring`; `x:A`;
      `y:A`] RING_MUL) THEN
    REWRITE_TAC x0f_sgops THEN MESON_TAC[]) in
  let x0f_kpow1 = prove
   (`!(r:A ring) (t:A->bool) (x:A) (k:num).
          x IN ring_carrier(subfield_generated r t)
          ==> ring_pow r x k IN ring_carrier(subfield_generated r t)`,
    REPEAT GEN_TAC THEN MP_TAC(ISPECL [`subfield_generated r t:A ring`; `x:A`;
      `k:num`] RING_POW) THEN
    REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN MESON_TAC[]) in
  let x0f_down = prove
   (`!(r:A ring) (t:A->bool) (u:A->bool) (x:A).
          x IN ring_carrier(subfield_generated (subfield_generated r t) u)
          ==> x IN ring_carrier(subfield_generated r t)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`subfield_generated r t:A ring`; `u:A->bool`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[]) in
  let x0f_root_l = prove
   (`!n d:num. ~(d = 0) /\ d divides n
       ==> ring_sum (x0_function_field_full complex_ring n) (0..CARD(hnf_prim
         d))
            (\i:num. ring_mul (x0_function_field_full complex_ring n)
               (ring_sum (laurent_field complex_ring) (0..d * CARD(hnf_prim d))
                 (\s:num. ring_mul (laurent_field complex_ring)
                    (laurent_const complex_ring (modular_polynomial d i s))
                    (ring_pow (laurent_field complex_ring) (modular_jq
                      complex_ring) s)))
               (ring_pow (x0_function_field_full complex_ring n)
                 (laurent_qexpand complex_ring d (modular_jq complex_ring)) i))
                   =
           ring_0 (x0_function_field_full complex_ring n)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `n:num` x0f_coef_k) THEN MP_TAC(SPEC `n:num` x0f_b_sub) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `laurent_qexpand complex_ring d (modular_jq
      complex_ring)`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC(x0_function_field_full :: RING_POW_SUBFIELD_GENERATED ::
      x0f_sgops) THEN
    REPEAT DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUBFIELD_GENERATED o lhand o
      snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       BETA_TAC THEN
      MATCH_MP_TAC x0f_kmul1 THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP x0f_down o SPECL [`d:num`;
         `i:num`]);
        MATCH_MP_TAC x0f_kpow1 THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC X0_QEXPAND_MODPOLY_ROOT THEN ASM_REWRITE_TAC[]) in
  let x0f_alg_gen = prove
   (`!n d:num. ~(d = 0) /\ d divides n
       ==> algebraic_over
            (subfield_generated (x0_function_field_full complex_ring n)
              (modular_jq complex_ring INSERT
               IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
             x0_function_field_full complex_ring n) I
            (laurent_qexpand complex_ring d (modular_jq complex_ring))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC x0f_alg_crit0 THEN
    EXISTS_TAC `\i:num. ring_sum (laurent_field complex_ring) (0..d *
      CARD(hnf_prim d))
                 (\s:num. ring_mul (laurent_field complex_ring)
                    (laurent_const complex_ring (modular_polynomial d i s))
                    (ring_pow (laurent_field complex_ring) (modular_jq
                      complex_ring) s))` THEN
    EXISTS_TAC `CARD(hnf_prim d)` THEN
    BETA_TAC THEN REWRITE_TAC[I_THM; x0f_coef_k] THEN ASM_SIMP_TAC[x0f_root_l;
      x0f_lead] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC x0f_hom THEN SIMP_TAC[X0_FULL_SUBFIELD; FIELD_COMPLEX_RING];
      MP_TAC(SPEC `n:num` x0f_b_sub) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        ASM_MESON_TAC[];
      REWRITE_TAC(x0_function_field_full :: x0f_sgops) THEN MATCH_MP_TAC
        FIELD_NONTRIVIAL THEN
      SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]]) in
  let x0f_alg_all = prove
   (`!(l:A ring) (s0:A->bool) (b:A->bool).
          field l /\ subfield_generated l (s0 UNION b) = l /\
          (!x. x IN b ==> algebraic_over (subfield_generated l s0,l) I x)
          ==> !x. x IN ring_carrier l ==> algebraic_over (subfield_generated l
            s0,l) I x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (s0:A->bool)`; `l:A ring`;
      `b:A->bool`]
      ALGEBRAIC_OVER_SUBFIELD_GENERATED_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I;
      SUBFIELD_GENERATED_UNION_LEFT]) in
  prove
   (`!n. ~(n = 0)
          ==> finite_extension
               (subfield_generated (x0_function_field_full complex_ring n)
                 (modular_jq complex_ring INSERT
                  IMAGE (laurent_const complex_ring) (ring_carrier
                    complex_ring)),
                x0_function_field_full complex_ring n) I`,
    (GEN_TAC THEN DISCH_TAC THEN
      REWRITE_TAC[FINITE_EQ_FINITELY_GENERATED_ALGEBRAIC_EXTENSION] THEN
        CONJ_TAC) THENL
    [(REWRITE_TAC[finitely_generated_extension;
      FIELD_EXTENSION_SUBFIELD_GENERATED;
                  IMAGE_I; SUBFIELD_GENERATED_UNION_LEFT] THEN
      CONJ_TAC THENL
       [MESON_TAC[X0_FULL_SUBFIELD; FIELD_COMPLEX_RING];
        EXISTS_TAC `{x:((1->num)->complex)#((1->num)->complex)->bool | ?d:num.
          ~(d = 0) /\ d divides (n:num) /\
                          x = laurent_qexpand complex_ring d (modular_jq
                            complex_ring)}` THEN
        ASM_SIMP_TAC[x0f_b_fin; x0f_b_sub; x0f_gen_eq]]);
     (REWRITE_TAC[algebraic_extension; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      SUBGOAL_THEN `field (x0_function_field_full complex_ring n)` ASSUME_TAC
        THENL
       [SIMP_TAC[X0_FULL_SUBFIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC x0f_alg_all THEN
      EXISTS_TAC `{x:((1->num)->complex)#((1->num)->complex)->bool | ?d:num. ~(d
        = 0) /\ d divides (n:num) /\
                        x = laurent_qexpand complex_ring d (modular_jq
                          complex_ring)}` THEN
      ASM_REWRITE_TAC[x0f_gen_eq; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[x0f_alg_gen])]);;

let X0_FULL_SEPARABLE_OVER_JQ =
  let x0s_char0 = prove
   (`ring_char (laurent_field complex_ring) = 0`,
    MP_TAC(ISPECL [`complex_ring`; `laurent_field complex_ring`; `laurent_const
      complex_ring`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 complex_ring`) THEN
      SIMP_TAC[RING_1; LAURENT_CONST_1; FIELD_COMPLEX_RING] THEN
      MESON_TAC[FIELD_NONTRIVIAL; LAURENT_FIELD; FIELD_COMPLEX_RING];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
      REWRITE_TAC[RING_CHAR_COMPLEX_RING] THEN MESON_TAC[]]) in
  let x0s_charL = prove
   (`!n:num. ring_char (x0_function_field_full complex_ring n) = 0`,
    REWRITE_TAC[x0_function_field_full; RING_CHAR_SUBFIELD_GENERATED;
      x0s_char0]) in
  prove
   (`!n. ~(n = 0)
          ==> separable_extension
               (subfield_generated (x0_function_field_full complex_ring n)
                 (modular_jq complex_ring INSERT
                  IMAGE (laurent_const complex_ring) (ring_carrier
                    complex_ring)),
                x0_function_field_full complex_ring n) I`,
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC
      PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
      CONJ_TAC THENL
       [W(MP_TAC o PART_MATCH (lhand o rand) PERFECT_FIELD_CHAR_0 o snd) THEN
        REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED; x0s_charL] THEN DISCH_THEN
          SUBST1_TAC THEN
        MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN SIMP_TAC[X0_FULL_SUBFIELD;
          FIELD_COMPLEX_RING];
        MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
          ASM_SIMP_TAC[X0_FULL_FINITE_OVER_JQ]]);;

let X0_FULL_DEGREE_GE =
  let x0d_phihom = prove
   (`ring_homomorphism (poly_ring complex_ring (:1),laurent_field complex_ring)
       (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
         complex_ring)
                    (\v:1. modular_jq complex_ring))`,
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    SIMP_TAC[LAURENT_CONST; MODULAR_JQ; FIELD_COMPLEX_RING]) in
  let x0d_r0sub = prove
   (`IMAGE (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
     complex_ring)
                        (\v:1. modular_jq complex_ring))
           (ring_carrier (poly_ring complex_ring (:1))) subring_of laurent_field
             complex_ring`,
    MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `poly_ring
      complex_ring (:1)` THEN
    REWRITE_TAC[x0d_phihom; CARRIER_SUBRING_OF]) in
  let x0d_b_sub = prove
   (`!n:num. {x:((1->num)->complex)#((1->num)->complex)->bool | ?d:num. ~(d = 0)
     /\ d divides n /\
                      x = laurent_qexpand complex_ring d (modular_jq
                        complex_ring)}
             SUBSET ring_carrier(x0_function_field_full complex_ring n)`,
    GEN_TAC THEN MP_TAC(ISPECL [`complex_ring`; `n:num`] MC_X0_FULL_GENS) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; x0_function_field_full] THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC
      `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_UNION]) in
  let x0d_hom = prove
   (`!(l:A ring) (s:A->bool). field l ==> ring_homomorphism(subfield_generated l
     s,l) I`,
    REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`l:A ring`; `s:A->bool`]
      FIELD_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[field_extension] THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]) in
  let x0d_sgops = tl (CONJUNCTS SUBFIELD_GENERATED) in
  let x0d_van = prove
   (`!n:num. ~(n = 0)
      ==> (minimal_polynomial ((subfield_generated (x0_function_field_full
        complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
        complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
        complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
        complex_ring))) IN ring_carrier (poly_ring (subfield_generated
        (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
        IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))) (:1))
        /\ monic (subfield_generated (x0_function_field_full complex_ring n)
        (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
        (ring_carrier complex_ring))) (minimal_polynomial ((subfield_generated
        (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
        IMAGE (laurent_const complex_ring) (ring_carrier
        complex_ring))),(x0_function_field_full complex_ring n)) I
        (laurent_qexpand complex_ring n (modular_jq complex_ring))) /\
          ring_sum (laurent_field complex_ring) (0..poly_deg (subfield_generated
            (x0_function_field_full complex_ring n) (modular_jq complex_ring
            INSERT IMAGE (laurent_const complex_ring) (ring_carrier
            complex_ring))) (minimal_polynomial ((subfield_generated
            (x0_function_field_full complex_ring n) (modular_jq complex_ring
            INSERT IMAGE (laurent_const complex_ring) (ring_carrier
            complex_ring))),(x0_function_field_full complex_ring n)) I
            (laurent_qexpand complex_ring n (modular_jq complex_ring))))
            (\i:num. ring_mul (laurent_field complex_ring) (coeff i
            (minimal_polynomial ((subfield_generated (x0_function_field_full
            complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
            complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
            complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
            complex_ring)))) (ring_pow (laurent_field complex_ring)
            (laurent_qexpand complex_ring n (modular_jq complex_ring)) i)) =
          ring_0 (laurent_field complex_ring)`,
    GEN_TAC THEN DISCH_TAC THEN ASSUME_TAC FIELD_COMPLEX_RING THEN
    SUBGOAL_THEN `field (x0_function_field_full complex_ring n)` ASSUME_TAC
      THENL [ASM_SIMP_TAC[X0_FULL_SUBFIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `field (laurent_field complex_ring)` ASSUME_TAC THENL
      [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `(laurent_qexpand complex_ring n (modular_jq complex_ring)) IN
      ring_carrier (x0_function_field_full complex_ring n)` ASSUME_TAC THENL
     [MP_TAC(SPEC `n:num` x0d_b_sub) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
        ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `field_extension ((subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
      complex_ring n)) I` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `algebraic_over ((subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
      complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
      complex_ring))` ASSUME_TAC THENL
     [MP_TAC(SPEC `n:num` X0_FULL_FINITE_OVER_JQ) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
      REWRITE_TAC[algebraic_extension] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)
        THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(minimal_polynomial ((subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier
      complex_ring))),(x0_function_field_full complex_ring n)) I
      (laurent_qexpand complex_ring n (modular_jq complex_ring))) IN
      ring_carrier (poly_ring (subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))) (:1))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_MONIC] THEN
    SUBGOAL_THEN `ring_homomorphism ((subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
      complex_ring n)) I` ASSUME_TAC THENL [ASM_SIMP_TAC[x0d_hom]; ALL_TAC] THEN
    SUBGOAL_THEN `!i:num. coeff i (minimal_polynomial ((subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier
      complex_ring))),(x0_function_field_full complex_ring n)) I
      (laurent_qexpand complex_ring n (modular_jq complex_ring))) IN
      ring_carrier (subfield_generated (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
      (ring_carrier complex_ring)))` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN MATCH_MP_TAC
       RING_POLYNOMIAL_IMP_POWERSERIES THEN
      UNDISCH_TAC `(minimal_polynomial ((subfield_generated
        (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
        IMAGE (laurent_const complex_ring) (ring_carrier
        complex_ring))),(x0_function_field_full complex_ring n)) I
        (laurent_qexpand complex_ring n (modular_jq complex_ring))) IN
        ring_carrier (poly_ring (subfield_generated (x0_function_field_full
        complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
        complex_ring) (ring_carrier complex_ring))) (:1))` THEN
      REWRITE_TAC[POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier (subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))) SUBSET ring_carrier
      (x0_function_field_full complex_ring n)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism ((subfield_generated
       (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier
       complex_ring))),(x0_function_field_full complex_ring n)) I` THEN
       SIMP_TAC[ring_homomorphism; IMAGE_I]; ALL_TAC] THEN
    SUBGOAL_THEN `!i:num. ring_mul (x0_function_field_full complex_ring n)
      (coeff i (minimal_polynomial ((subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
      complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
      complex_ring)))) (ring_pow (x0_function_field_full complex_ring n)
      (laurent_qexpand complex_ring n (modular_jq complex_ring)) i) IN
      ring_carrier (x0_function_field_full complex_ring n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN
      UNDISCH_TAC `ring_carrier (subfield_generated (x0_function_field_full
        complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
        complex_ring) (ring_carrier complex_ring))) SUBSET ring_carrier
        (x0_function_field_full complex_ring n)` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_extend ((subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
      complex_ring n)) I (\v:1. (laurent_qexpand complex_ring n (modular_jq
      complex_ring))) (minimal_polynomial ((subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier
      complex_ring))),(x0_function_field_full complex_ring n)) I
      (laurent_qexpand complex_ring n (modular_jq complex_ring))) = ring_0
      (x0_function_field_full complex_ring n)` MP_TAC THENL
     [ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_VANISHES]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_EXTEND_UNIVARIATE; I_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE([x0_function_field_full;
      RING_POW_SUBFIELD_GENERATED] @ x0d_sgops)) THEN
    REWRITE_TAC([x0_function_field_full; RING_POW_SUBFIELD_GENERATED] @
      x0d_sgops) THEN
    ASM_SIMP_TAC[RING_SUM_SUBFIELD_GENERATED; FINITE_NUMSEG]) in
  let x0d_cin = prove
   (`!n:num. ~(n = 0) ==> (!i:num. coeff i (minimal_polynomial
     ((subfield_generated (x0_function_field_full complex_ring n) (modular_jq
     complex_ring INSERT IMAGE (laurent_const complex_ring) (ring_carrier
     complex_ring))),(x0_function_field_full complex_ring n)) I (laurent_qexpand
     complex_ring n (modular_jq complex_ring))) IN ring_carrier (laurent_field
     complex_ring)) /\ (laurent_qexpand complex_ring n (modular_jq
     complex_ring)) IN ring_carrier (laurent_field complex_ring)`,
    GEN_TAC THEN DISCH_TAC THEN ASSUME_TAC FIELD_COMPLEX_RING THEN
    SUBGOAL_THEN `field (x0_function_field_full complex_ring n) /\ ring_carrier
      (x0_function_field_full complex_ring n) subfield_of (laurent_field
      complex_ring)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[X0_FULL_SUBFIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier (x0_function_field_full complex_ring n) SUBSET
      ring_carrier (laurent_field complex_ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_carrier (x0_function_field_full complex_ring n)
       subfield_of (laurent_field complex_ring)` THEN SIMP_TAC[subfield_of;
       subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier (subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))) SUBSET ring_carrier
      (x0_function_field_full complex_ring n)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(x0_function_field_full complex_ring n)`; `modular_jq
       complex_ring INSERT IMAGE (laurent_const complex_ring) (ring_carrier
       complex_ring)`] x0d_hom) THEN ASM_SIMP_TAC[ring_homomorphism; IMAGE_I];
       ALL_TAC] THEN
    SUBGOAL_THEN `(laurent_qexpand complex_ring n (modular_jq complex_ring)) IN
      ring_carrier (x0_function_field_full complex_ring n)` ASSUME_TAC THENL
     [MP_TAC(SPEC `n:num` x0d_b_sub) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
        ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN `coeff i (minimal_polynomial ((subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier
      complex_ring))),(x0_function_field_full complex_ring n)) I
      (laurent_qexpand complex_ring n (modular_jq complex_ring))) IN
      ring_carrier (subfield_generated (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
      (ring_carrier complex_ring)))` MP_TAC THENL
     [MATCH_MP_TAC COEFF_IN_CARRIER THEN MATCH_MP_TAC
       RING_POLYNOMIAL_IMP_POWERSERIES THEN
      MP_TAC(CONJUNCT1(UNDISCH(SPEC `n:num` x0d_van))) THEN
        REWRITE_TAC[POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[];
      ASM SET_TAC[]]) in
  let x0d_subL = prove
   (`!n (h:(((1->num)->complex)#((1->num)->complex)->bool)->bool). h subfield_of
     x0_function_field_full complex_ring n <=>
        h subfield_of laurent_field complex_ring /\ h SUBSET
          ring_carrier(x0_function_field_full complex_ring n)`,
    REWRITE_TAC[x0_function_field_full; SUBFIELD_OF_SUBFIELD_GENERATED_EQ]) in
  let x0d_s0_sub = prove
   (`!n:num. (modular_jq complex_ring INSERT
              IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))
             SUBSET ring_carrier(x0_function_field_full complex_ring n)`,
    GEN_TAC THEN REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
     [SIMP_TAC[X0_FULL_MODULAR_JQ; FIELD_COMPLEX_RING];
      MP_TAC(ISPECL [`complex_ring`; `n:num`] MC_X0_FULL_GENS) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; x0_function_field_full] THEN DISCH_TAC
        THEN
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC
        `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
        ASM_REWRITE_TAC[IN_UNION]]) in
  let x0d_q0sub = prove
   (`{ring_div (laurent_field complex_ring) x y |
      x,y | (x:((1->num)->complex)#((1->num)->complex)->bool) IN
            IMAGE (poly_extend (complex_ring,laurent_field complex_ring)
              (laurent_const complex_ring)
                               (\v:1. modular_jq complex_ring))
                  (ring_carrier (poly_ring complex_ring (:1))) /\
            (y:((1->num)->complex)#((1->num)->complex)->bool) IN
            IMAGE (poly_extend (complex_ring,laurent_field complex_ring)
              (laurent_const complex_ring)
                               (\v:1. modular_jq complex_ring))
                  (ring_carrier (poly_ring complex_ring (:1))) /\
            ~(y = ring_0 (laurent_field complex_ring))}
     subfield_of laurent_field complex_ring`,
    MATCH_MP_TAC SUBFIELD_OF_SUBRING_QUOTIENTS THEN REWRITE_TAC[x0d_r0sub] THEN
    MP_TAC(CONJUNCT1(MATCH_MP LAURENT_FIELD FIELD_COMPLEX_RING)) THEN DISCH_TAC
      THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_UNIT] THEN
    MP_TAC(MATCH_MP SUBRING_OF_IMP_SUBSET x0d_r0sub) THEN SET_TAC[]) in
  let x0d_gens = prove
   (`(modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
     (ring_carrier complex_ring)) SUBSET IMAGE (poly_extend
     (complex_ring,laurent_field complex_ring) (laurent_const complex_ring)
                        (\v:1. modular_jq complex_ring))
           (ring_carrier (poly_ring complex_ring (:1)))`,
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN CONJ_TAC
      THENL
     [EXISTS_TAC `poly_var complex_ring (one:1)` THEN
      SIMP_TAC[POLY_EXTEND_VAR; LAURENT_CONST; MODULAR_JQ; FIELD_COMPLEX_RING;
        POLY_VAR; IN_UNIV];
      X_GEN_TAC `c:complex` THEN DISCH_TAC THEN EXISTS_TAC `poly_const
        complex_ring (c:complex):(1->num)->complex` THEN
      ASM_SIMP_TAC[POLY_EXTEND_CONST; LAURENT_CONST; FIELD_COMPLEX_RING;
        POLY_CONST]]) in
  let x0d_r0q0 = prove
   (`IMAGE (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
     complex_ring)
                        (\v:1. modular_jq complex_ring))
           (ring_carrier (poly_ring complex_ring (:1))) SUBSET {ring_div
             (laurent_field complex_ring) x y |
      x,y | (x:((1->num)->complex)#((1->num)->complex)->bool) IN IMAGE
        (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
        complex_ring)
                        (\v:1. modular_jq complex_ring))
           (ring_carrier (poly_ring complex_ring (:1))) /\
            (y:((1->num)->complex)#((1->num)->complex)->bool) IN IMAGE
              (poly_extend (complex_ring,laurent_field complex_ring)
              (laurent_const complex_ring)
                        (\v:1. modular_jq complex_ring))
           (ring_carrier (poly_ring complex_ring (:1))) /\
            ~(y = ring_0 (laurent_field complex_ring))}`,
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC
      `z:((1->num)->complex)#((1->num)->complex)->bool` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`z:((1->num)->complex)#((1->num)->complex)->bool`;
      `ring_1 (laurent_field complex_ring)`] THEN
    MP_TAC x0d_r0sub THEN REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MESON_TAC[FIELD_NONTRIVIAL; LAURENT_FIELD; FIELD_COMPLEX_RING];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_DIV_1 THEN ASM SET_TAC[]]) in
  let x0d_kfrac = prove
   (`!n. ring_carrier (subfield_generated (x0_function_field_full complex_ring
     n)
                (modular_jq complex_ring INSERT
                 IMAGE (laurent_const complex_ring) (ring_carrier
                   complex_ring))) SUBSET {ring_div (laurent_field complex_ring)
                   x y |
      x,y | (x:(((1->num)->complex)#((1->num)->complex)->bool)) IN IMAGE
        (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
        complex_ring)
                        (\v:1. modular_jq complex_ring))
           (ring_carrier (poly_ring complex_ring (:1))) /\
            (y:(((1->num)->complex)#((1->num)->complex)->bool)) IN IMAGE
              (poly_extend (complex_ring,laurent_field complex_ring)
              (laurent_const complex_ring)
                        (\v:1. modular_jq complex_ring))
           (ring_carrier (poly_ring complex_ring (:1))) /\
            ~(y = ring_0 (laurent_field complex_ring))}`,
    GEN_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `{ring_div (laurent_field complex_ring) x y |
      x,y | (x:(((1->num)->complex)#((1->num)->complex)->bool)) IN IMAGE
        (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
        complex_ring)
                        (\v:1. modular_jq complex_ring))
           (ring_carrier (poly_ring complex_ring (:1))) /\
            (y:(((1->num)->complex)#((1->num)->complex)->bool)) IN IMAGE
              (poly_extend (complex_ring,laurent_field complex_ring)
              (laurent_const complex_ring)
                        (\v:1. modular_jq complex_ring))
           (ring_carrier (poly_ring complex_ring (:1))) /\
            ~(y = ring_0 (laurent_field complex_ring))} INTER
              ring_carrier(x0_function_field_full complex_ring (n:num))` THEN
    REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    REWRITE_TAC[x0d_subL; INTER_SUBSET; SUBSET_INTER; x0d_s0_sub] THEN
    SIMP_TAC[SUBFIELD_OF_INTER; x0d_q0sub; X0_FULL_SUBFIELD; FIELD_COMPLEX_RING]
      THEN
    MESON_TAC[x0d_gens; x0d_r0q0; SUBSET_TRANS]) in
  let x0d_cden = prove
   (`!(r:A ring) (s:A->bool) (f:num->A) (m:num).
       field r /\ s subring_of r /\ (!i. i <= m ==> f i IN ring_carrier r) /\
       (!i. i <= m ==> ?b. b IN s /\ ~(b = ring_0 r) /\ ring_mul r b (f i) IN s)
       ==> ?d. d IN s /\ ~(d = ring_0 r) /\ !i. i <= m ==> ring_mul r d (f i) IN
         s`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[LE; FORALL_UNWIND_THM2] THEN MESON_TAC[];
      INTRO_TAC "fr sr a1 a2" THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
       [ASM_MESON_TAC[ARITH_RULE `(i:num) <= m ==> i <= SUC m` (* i <= m ==> i
         <= m+1 *)];
        DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)] THEN
      REMOVE_THEN "a2" (MP_TAC o SPEC `SUC m`) THEN REWRITE_TAC[LE_REFL] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
      USE_THEN "sr" (STRIP_ASSUME_TAC o REWRITE_RULE[subring_of]) THEN
      SUBGOAL_THEN `(b:A) IN ring_carrier r /\ (d:A) IN ring_carrier r`
        STRIP_ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `ring_mul r (b:A) d` THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
        X_GEN_TAC `i:num` THEN REWRITE_TAC[LE] THEN STRIP_TAC THENL
         [FIRST_X_ASSUM SUBST1_TAC THEN
          MP_TAC(ISPECL [`r:A ring`; `b:A`; `d:A`] RING_MUL_SYM) THEN
            ASM_REWRITE_TAC[] THEN
          DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; LE_REFL];
          ASM_SIMP_TAC[GSYM RING_MUL_ASSOC;
                       ARITH_RULE `(i:num) <= m ==> i <= SUC m` (* i <= m ==> i
                         <= m+1 *)]]]]) in
  let x0d_divm = prove
   (`!(r:A ring) (x:A) (y:A). field r /\ x IN ring_carrier r /\ y IN
     ring_carrier r /\ ~(y = ring_0 r)
       ==> ring_mul r y (ring_div r x y) = x`,
    (* Elliptic/algebra.ml *)
    ACCEPT_TAC FIELD_DIV_LMUL) in
  let x0d_den = prove
   (`!n:num. ~(n = 0)
      ==> ?d. d IN (IMAGE (poly_extend (complex_ring,laurent_field complex_ring)
        (laurent_const complex_ring) (\v:1. modular_jq complex_ring))
        (ring_carrier (poly_ring complex_ring (:1)))) /\ ~(d = ring_0
        (laurent_field complex_ring)) /\
              !i:num. i <= poly_deg (subfield_generated (x0_function_field_full
                complex_ring n) (modular_jq complex_ring INSERT IMAGE
                (laurent_const complex_ring) (ring_carrier complex_ring)))
                (minimal_polynomial ((subfield_generated (x0_function_field_full
                complex_ring n) (modular_jq complex_ring INSERT IMAGE
                (laurent_const complex_ring) (ring_carrier
                complex_ring))),(x0_function_field_full complex_ring n)) I
                (laurent_qexpand complex_ring n (modular_jq complex_ring))) ==>
                ring_mul (laurent_field complex_ring) d (coeff i
                (minimal_polynomial ((subfield_generated (x0_function_field_full
                complex_ring n) (modular_jq complex_ring INSERT IMAGE
                (laurent_const complex_ring) (ring_carrier
                complex_ring))),(x0_function_field_full complex_ring n)) I
                (laurent_qexpand complex_ring n (modular_jq complex_ring)))) IN
                (IMAGE (poly_extend (complex_ring,laurent_field complex_ring)
                (laurent_const complex_ring) (\v:1. modular_jq complex_ring))
                (ring_carrier (poly_ring complex_ring (:1))))`,
    GEN_TAC THEN DISCH_TAC THEN ASSUME_TAC FIELD_COMPLEX_RING THEN
    SUBGOAL_THEN `field (laurent_field complex_ring)` ASSUME_TAC THENL
      [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `(IMAGE (poly_extend (complex_ring,laurent_field complex_ring)
      (laurent_const complex_ring) (\v:1. modular_jq complex_ring))
      (ring_carrier (poly_ring complex_ring (:1)))) SUBSET ring_carrier
      (laurent_field complex_ring)` ASSUME_TAC THENL
     [MP_TAC x0d_r0sub THEN SIMP_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `!i:num. coeff i (minimal_polynomial ((subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier
      complex_ring))),(x0_function_field_full complex_ring n)) I
      (laurent_qexpand complex_ring n (modular_jq complex_ring))) IN
      ring_carrier (subfield_generated (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
      (ring_carrier complex_ring)))` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN MATCH_MP_TAC
       RING_POLYNOMIAL_IMP_POWERSERIES THEN
      MP_TAC(CONJUNCT1(UNDISCH(SPEC `n:num` x0d_van))) THEN
        REWRITE_TAC[POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `n:num` x0d_kfrac) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_TAC THEN
    MATCH_MP_TAC x0d_cden THEN ASM_REWRITE_TAC[x0d_r0sub; BETA_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    (FIRST_X_ASSUM(MP_TAC o SPEC `coeff i (minimal_polynomial
      ((subfield_generated (x0_function_field_full complex_ring n) (modular_jq
      complex_ring INSERT IMAGE (laurent_const complex_ring) (ring_carrier
      complex_ring))),(x0_function_field_full complex_ring n)) I
      (laurent_qexpand complex_ring n (modular_jq complex_ring)))`) THEN
      ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:(((1->num)->complex)#((1->num)->complex)->bool)`
      (X_CHOOSE_THEN `w:(((1->num)->complex)#((1->num)->complex)->bool)`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(u:(((1->num)->complex)#((1->num)->complex)->bool)) IN
      ring_carrier (laurent_field complex_ring) /\
      (w:(((1->num)->complex)#((1->num)->complex)->bool)) IN ring_carrier
      (laurent_field complex_ring)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
       ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THENL [ASM_SIMP_TAC[RING_DIV]; EXISTS_TAC
      `w:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
      ASM_SIMP_TAC[x0d_divm]]) in
  let x0d_phisum = prove
   (`!(P:(1->num)->complex) (p:num).
       P IN ring_carrier(poly_ring complex_ring (:1)) /\ poly_deg complex_ring P
         <= p
       ==> (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
         complex_ring)
                        (\v:1. modular_jq complex_ring)) P =
           ring_sum (laurent_field complex_ring) (0..p)
            (\s. ring_mul (laurent_field complex_ring) (laurent_const
              complex_ring (coeff s P))
                   (ring_pow (laurent_field complex_ring) (modular_jq
                     complex_ring) s))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_UNIVARIATE; LAURENT_CONST; MODULAR_JQ;
      FIELD_COMPLEX_RING] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0] THEN BETA_TAC THEN CONJ_TAC THENL
     [ASM_ARITH_TAC (* x <= deg P /\ deg P <= p ==> x <= p *); ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `coeff i (P:(1->num)->complex) = ring_0 complex_ring`
      SUBST1_TAC THENL
     [MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
      ASM_ARITH_TAC (* ~(i <= deg P) ==> deg P < i *); ALL_TAC] THEN
    MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING)) THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN SIMP_TAC[RING_POW; MODULAR_JQ;
      FIELD_COMPLEX_RING]) in
  let x0d_last = prove
   (`!n:num. ~(n = 0) ==> ~(poly_deg (subfield_generated (x0_function_field_full
     complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
     complex_ring) (ring_carrier complex_ring))) (minimal_polynomial
     ((subfield_generated (x0_function_field_full complex_ring n) (modular_jq
     complex_ring INSERT IMAGE (laurent_const complex_ring) (ring_carrier
     complex_ring))),(x0_function_field_full complex_ring n)) I (laurent_qexpand
     complex_ring n (modular_jq complex_ring))) < dedekind_psi n)`,
    GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN ASSUME_TAC FIELD_COMPLEX_RING
      THEN
    SUBGOAL_THEN `field (laurent_field complex_ring)` ASSUME_TAC THENL
      [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `(IMAGE (poly_extend (complex_ring,laurent_field complex_ring)
      (laurent_const complex_ring) (\v:1. modular_jq complex_ring))
      (ring_carrier (poly_ring complex_ring (:1)))) SUBSET ring_carrier
      (laurent_field complex_ring)` (LABEL_TAC "r0s") THENL
     [MP_TAC x0d_r0sub THEN SIMP_TAC[subring_of]; ALL_TAC] THEN
    MP_TAC(UNDISCH(SPEC `n:num` x0d_van)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mon")
      (LABEL_TAC "van"))) THEN
    MP_TAC(UNDISCH(SPEC `n:num` x0d_cin)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "xc")) THEN
    MP_TAC(UNDISCH(SPEC `n:num` x0d_den)) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(((1->num)->complex)#((1->num)->complex)->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dnz")
      (X_CHOOSE_THEN `Pf:num->(1->num)->complex` (LABEL_TAC "pf") o
       REWRITE_RULE[IN_IMAGE; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])))) THEN
    SUBGOAL_THEN `(d:(((1->num)->complex)#((1->num)->complex)->bool)) IN
      ring_carrier (laurent_field complex_ring)` (LABEL_TAC "dc") THENL
     [USE_THEN "r0s" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?p:num. !i:num. i <= poly_deg (subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
      (minimal_polynomial ((subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
      complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
      complex_ring)))
                    ==> poly_deg complex_ring ((Pf:num->(1->num)->complex) i) <=
                      p`
     (X_CHOOSE_THEN `p:num` (LABEL_TAC "pb")) THENL
     [MP_TAC(ISPEC `IMAGE (\i:num. poly_deg complex_ring
       ((Pf:num->(1->num)->complex) i))
                          (0..poly_deg (subfield_generated
                            (x0_function_field_full complex_ring n) (modular_jq
                            complex_ring INSERT IMAGE (laurent_const
                            complex_ring) (ring_carrier complex_ring)))
                            (minimal_polynomial ((subfield_generated
                            (x0_function_field_full complex_ring n) (modular_jq
                            complex_ring INSERT IMAGE (laurent_const
                            complex_ring) (ring_carrier
                            complex_ring))),(x0_function_field_full complex_ring
                            n)) I (laurent_qexpand complex_ring n (modular_jq
                            complex_ring))))` num_FINITE) THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE; IN_NUMSEG; LE_0]
        THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(r:num) (s:num). r <= poly_deg (subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
      (minimal_polynomial ((subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
      complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
      complex_ring))) /\ s <= p
                    ==> coeff s ((Pf:num->(1->num)->complex) r) = Cx(&0)`
                      (LABEL_TAC "cz") THENL
     [MP_TAC(BETA_RULE(ISPECL [`n:num`; `poly_deg (subfield_generated
       (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
       (minimal_polynomial ((subfield_generated (x0_function_field_full
       complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
       complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
       complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
       complex_ring)))`; `p:num`;
                      `\(r:num) (s:num). coeff s ((Pf:num->(1->num)->complex)
                        r)`] X0_QEXPAND_MODPOLY_MINIMAL)) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_ACCEPT_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum (laurent_field complex_ring) (0..poly_deg (subfield_generated
         (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
         IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
         (minimal_polynomial ((subfield_generated (x0_function_field_full
         complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
         complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
         complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
         complex_ring))))
          (\i:num. ring_mul (laurent_field complex_ring)
            (d:(((1->num)->complex)#((1->num)->complex)->bool)) (ring_mul
            (laurent_field complex_ring) (coeff i (minimal_polynomial
            ((subfield_generated (x0_function_field_full complex_ring n)
            (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
            (ring_carrier complex_ring))),(x0_function_field_full complex_ring
            n)) I (laurent_qexpand complex_ring n (modular_jq complex_ring))))
            (ring_pow (laurent_field complex_ring) (laurent_qexpand complex_ring
            n (modular_jq complex_ring)) i)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
        X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "il") THEN
        USE_THEN "il" (fun il -> USE_THEN "pf" (MP_TAC o C MATCH_MP il) THEN
                                 USE_THEN "pb" (MP_TAC o C MATCH_MP il)) THEN
        DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") ASSUME_TAC)
          THEN
        MP_TAC(ISPECL [`(Pf:num->(1->num)->complex) i`; `p:num`] x0d_phisum)
          THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "e1" (SUBST1_TAC o SYM) THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
          ASM_SIMP_TAC[RING_POW];
        ASM_SIMP_TAC[RING_SUM_LMUL; FINITE_NUMSEG; RING_MUL; RING_POW;
          RING_MUL_RZERO]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(poly_extend (complex_ring,laurent_field complex_ring)
      (laurent_const complex_ring) (\v:1. modular_jq complex_ring))
      ((Pf:num->(1->num)->complex) (poly_deg (subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
      (minimal_polynomial ((subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
      complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
      complex_ring))))) = ring_0 (laurent_field complex_ring)` MP_TAC THENL
     [USE_THEN "pf" (MP_TAC o C MATCH_MP (SPEC `poly_deg (subfield_generated
       (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
       (minimal_polynomial ((subfield_generated (x0_function_field_full
       complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
       complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
       complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
       complex_ring)))` LE_REFL)) THEN
      USE_THEN "pb" (MP_TAC o C MATCH_MP (SPEC `poly_deg (subfield_generated
        (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
        IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
        (minimal_polynomial ((subfield_generated (x0_function_field_full
        complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
        complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
        complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
        complex_ring)))` LE_REFL)) THEN
      DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
      MP_TAC(ISPECL [`(Pf:num->(1->num)->complex) (poly_deg (subfield_generated
        (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
        IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
        (minimal_polynomial ((subfield_generated (x0_function_field_full
        complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
        complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
        complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
        complex_ring))))`; `p:num`] x0d_phisum) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `s:num` THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[LE_REFL] THEN
      SUBGOAL_THEN `laurent_const complex_ring (Cx(&0)) = ring_0 (laurent_field
        complex_ring)` SUBST1_TAC THENL
       [MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING)) THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
          REWRITE_TAC[COMPLEX_RING_CLAUSES];
        ALL_TAC] THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN SIMP_TAC[RING_POW; MODULAR_JQ;
        FIELD_COMPLEX_RING];
      ALL_TAC] THEN
    USE_THEN "pf" (MP_TAC o CONJUNCT1 o C MATCH_MP (SPEC `poly_deg
      (subfield_generated (x0_function_field_full complex_ring n) (modular_jq
      complex_ring INSERT IMAGE (laurent_const complex_ring) (ring_carrier
      complex_ring))) (minimal_polynomial ((subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier
      complex_ring))),(x0_function_field_full complex_ring n)) I
      (laurent_qexpand complex_ring n (modular_jq complex_ring)))` LE_REFL))
      THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "mon" (SUBST1_TAC o REWRITE_RULE[monic]) THEN
    REWRITE_TAC(x0_function_field_full::x0d_sgops) THEN
    USE_THEN "dc" (fun dc -> REWRITE_TAC[MATCH_MP RING_MUL_RID dc]) THEN
      ASM_REWRITE_TAC[]) in
  prove
   (`!n. ~(n = 0)
          ==> CARD (group_cosets modular_group (congruence_subgroup_0 n)) <=
              extension_degree
               (subfield_generated (x0_function_field_full complex_ring n)
                 (modular_jq complex_ring INSERT
                  IMAGE (laurent_const complex_ring) (ring_carrier
                    complex_ring)),
                x0_function_field_full complex_ring n) I`,
    GEN_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP DEDEKIND_PSI_GAMMA0_INDEX) THEN
    MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `poly_deg (subfield_generated (x0_function_field_full
        complex_ring n)
       (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
         (ring_carrier complex_ring)))
       (minimal_polynomial ((subfield_generated (x0_function_field_full
         complex_ring n)
       (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
         (ring_carrier complex_ring))),
          x0_function_field_full complex_ring n)
            (I:(((1->num)->complex)#((1->num)->complex)->bool)->
            (((1->num)->complex)#((1->num)->complex)->bool))
          (laurent_qexpand complex_ring n (modular_jq complex_ring)))` THEN
      CONJ_TAC THENL
       [(REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC) THEN
        (MP_TAC(SPEC `n:num` x0d_last) THEN ASM_REWRITE_TAC[]);
        MATCH_MP_TAC MINIMAL_POLYNOMIAL_DEG_LE_EXTENSION_DEGREE THEN
          ASM_SIMP_TAC[X0_FULL_FINITE_OVER_JQ] THEN
        (MP_TAC(SPEC `n:num` x0d_b_sub) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM]
          THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
        ASM_REWRITE_TAC[DIVIDES_REFL])]);;

let X0_FULL_CURVE_OVER = prove
 (`!n. ~(n = 0)
       ==> curve_over (complex_ring,x0_function_field_full complex_ring n)
                      (laurent_const complex_ring)`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
  EXISTS_TAC `modular_jq complex_ring` THEN
  ASM_SIMP_TAC[X0_FULL_FIELD_EXTENSION; X0_FULL_JQ_TRANSCENDENTAL;
               X0_FULL_FINITE_OVER_JQ; FIELD_COMPLEX_RING;
               PERFECT_FIELD_CHAR_0; RING_CHAR_COMPLEX_RING]);;

let X0_FULL_FINITELY_GENERATED = prove
 (`!n. ~(n = 0)
       ==> finitely_generated_extension
            (complex_ring,x0_function_field_full complex_ring n)
            (laurent_const complex_ring)`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
  EXISTS_TAC `modular_jq complex_ring` THEN
  ASM_SIMP_TAC[X0_FULL_FIELD_EXTENSION; X0_FULL_MODULAR_JQ;
               X0_FULL_FINITE_OVER_JQ; FIELD_COMPLEX_RING]);;

let X0_FULL_CANONICAL_DIVISOR = prove
 (`!n. ~(n = 0)
       ==> curve_has_canonical_divisor
            (complex_ring,x0_function_field_full complex_ring n)
            (laurent_const complex_ring)`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR THEN
  ASM_SIMP_TAC[X0_FULL_CURVE_OVER; X0_FULL_FINITELY_GENERATED;
               FIELD_COMPLEX_RING; PERFECT_FIELD_CHAR_0;
               RING_CHAR_COMPLEX_RING]);;
