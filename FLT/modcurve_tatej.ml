(* ========================================================================= *)
(* The discriminant, c4^3 and the j-invariant of the Tate curve over the     *)
(* Laurent field k((q)): E4^3 - E6^2 = 1728 q prod_{j >= 1} (1 - q^j)^24     *)
(* over Z, the discriminant, c4^3 = jq times the discriminant and j = jq.    *)
(* The identity over Z comes from the analytic one of FLT/mf_etaunit.ml by   *)
(* comparing real coefficients rc p n = real_of_int(p(\i. if i = 0 then n    *)
(* else 0)).                                                                 *)
(* ========================================================================= *)

needs "FLT/mf_etaunit.ml";;
needs "FLT/modcurve_eisen4.ml";;

(* ------------------------------------------------------------------------- *)
(* The real coefficients rc of sums, constants, 1 and q, of products (as     *)
(* rpowser_mul, through the ring map to the series in (:1),                  *)
(* tj_powser0_hom1), of a monomial times a series and of powers.             *)
(* ------------------------------------------------------------------------- *)

let TATEJ_RC_CLAUSES = prove
 (`(!p q:(num->num)->int.
      (\n. real_of_int(ring_sub (powser_ring integer_ring {0:num}) p q
                         (\i. if i = 0 then n else 0))) =
      (\n. real_of_int(p (\i. if i = 0 then n else 0)) -
           real_of_int(q (\i. if i = 0 then n else 0)))) /\
   (!k. (\n. real_of_int(ring_of_num (powser_ring integer_ring {0:num}) k
                           (\i. if i = 0 then n else 0))) =
        (\n. if n = 0 then &k else &0)) /\
   (\n. real_of_int(ring_1 (powser_ring integer_ring {0:num})
                      (\i. if i = 0 then n else 0))) =
   (\n. if n = 0 then &1 else &0) /\
   (\n. real_of_int(poly_var integer_ring (0:num)
                      (\i. if i = 0 then n else 0))) =
   (\n. if n = 1 then &1 else &0)`,
  SUBGOAL_THEN `!n. (\i:num. if i = 0 then n else 0) = monomial_1 <=> n = 0`
  ASSUME_TAC THENL
   [REWRITE_TAC[monomial_1; FUN_EQ_THM] THEN GEN_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[]; SIMP_TAC[COND_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (\i:num. if i = 0 then n else 0) = monomial_var 0 <=> n = 1`
  ASSUME_TAC THENL
   [REWRITE_TAC[monomial_var; FUN_EQ_THM] THEN GEN_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `n:num` THEN BETA_TAC THEN
  REWRITE_TAC[ring_sub; POWSER_RING; RING_OF_NUM_POWSER_RING; poly_add;
              poly_neg; poly_1; poly_const; poly_var] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[INTEGER_RING; INTEGER_RING_OF_NUM] THEN
  REWRITE_TAC[int_add_th; int_neg_th; real_sub] THEN
  TRY COND_CASES_TAC THEN REWRITE_TAC[int_of_num_th]);;

let TATEJ_RC_MUL =
  let tj_powser0_hom1 = prove
   (`ring_homomorphism(powser_ring integer_ring {0:num},
                       powser_ring integer_ring (:1))
       (\(p:(num->num)->int) (n:1->num). p (\i. if i = 0 then n one else 0))`,
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `(\(p:(num->num)->int) (n:1->num).
          if ?m. monomial {0} m /\ (\x:1. m 0) = n
          then p(@m. monomial {0} m /\ (\x:1. m 0) = n)
          else ring_0 integer_ring)` THEN
    CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`integer_ring`; `{0:num}`; `(:1)`; `\m:num->num. (\x:1. m 0)`]
       POWSER_MONOMIAL_EMBEDDING)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[monomial_mul; monomial_1] THEN CONJ_TAC THENL
         [MESON_TAC[monomial; FINITE_SUBSET; FINITE_1; SUBSET_UNIV];
          REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM;
                      IN_SING; FUN_EQ_THM] THEN
          SMT_TAC[]];
        SIMP_TAC[ring_monomorphism]];
      X_GEN_TAC `f:(num->num)->int` THEN DISCH_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:1->num` THEN BETA_TAC THEN
      SUBGOAL_THEN
       `!m:num->num. monomial {0} m /\ (!x:1. m 0 = n x) <=>
                     m = (\i. if i = 0 then n one else 0)`
      ASSUME_TAC THENL
       [X_GEN_TAC `m:num->num` THEN
        REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM; IN_SING] THEN
        EQ_TAC THENL
         [STRIP_TAC THEN
          REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN X_GEN_TAC `i:num` THEN
          COND_CASES_TAC THEN ASM_MESON_TAC[];
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN
          REWRITE_TAC[] THEN
          SUBGOAL_THEN `!x. ~((if x = 0 then n one else 0) = 0) ==> x = 0`
          ASSUME_TAC THENL
           [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{0}` THEN
            REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
            FIRST_ASSUM MATCH_ACCEPT_TAC;
            FIRST_ASSUM MATCH_ACCEPT_TAC;
            MESON_TAC[one]]];
        ASM_REWRITE_TAC[EXISTS_REFL; SELECT_REFL]]]) in
  prove
   (`!p q:(num->num)->int.
          p IN ring_carrier(powser_ring integer_ring {0}) /\
          q IN ring_carrier(powser_ring integer_ring {0})
          ==> (\n. real_of_int(ring_mul (powser_ring integer_ring {0}) p q
                                 (\i. if i = 0 then n else 0))) =
              rpowser_mul (\n. real_of_int(p (\i. if i = 0 then n else 0)))
                          (\n. real_of_int(q (\i. if i = 0 then n else 0)))`,
    SUBGOAL_THEN `!(f:num->int) (m:num). real_of_int(isum (0..m) f) =
                    sum (0..m) (\i. real_of_int(f i))` ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ISUM_CLAUSES_NUMSEG; SUM_CLAUSES_NUMSEG; LE_0;
                      int_add_th];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL tj_powser0_hom1) THEN
    DISCH_THEN(MP_TAC o SPECL [`p:(num->num)->int`; `q:(num->num)->int`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `\v:1. (n:num)`) THEN BETA_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[POWSER_RING; BETA_RULE(REWRITE_RULE[COEFF] COEFF_POLY_MUL)] THEN
    ASM_REWRITE_TAC[INTEGER_RING_SUM; INTEGER_RING; int_mul_th; rpowser_mul]);;

let TATEJ_RPOWSER_MUL_MONO = prove
 (`!k (c:real) (b:num->real) n.
        rpowser_mul (\i. if i = k then c else &0) b n =
        if k <= n then c * b (n - k) else &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rpowser_mul] THEN BETA_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum (0..n) (\i. if i = k then (c:real) * b (n - k) else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LZERO];
    REWRITE_TAC[SUM_DELTA; IN_NUMSEG; LE_0]]);;

let TATEJ_RC_POW = prove
 (`!p:(num->num)->int k.
        p IN ring_carrier(powser_ring integer_ring {0})
        ==> (\n. real_of_int(ring_pow (powser_ring integer_ring {0}) p k
                               (\i. if i = 0 then n else 0))) =
            rpowser_pow (\n. real_of_int(p (\i. if i = 0 then n else 0))) k`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; rpowser_pow; TATEJ_RC_CLAUSES];
    ASM_SIMP_TAC[ring_pow; rpowser_pow; TATEJ_RC_MUL; RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The real coefficients of modular_etaunit are those of                     *)
(* dedekind_eta_unit^24, by the finite products eta_partial N                *)
(* (tj_rc_etaprod) and their stability (ETA_PARTIAL_STABLE,                  *)
(* tj_rpowser_pow_trunc); those of E4 and E6 are 1 + 240 sum sigma_3(n) q^n  *)
(* and 1 - 504 sum sigma_5(n) q^n.                                           *)
(* ------------------------------------------------------------------------- *)

let TATEJ_RC_ETAUNIT =
  let tj_rc_varpow = prove
   (`!j. (\n. real_of_int(ring_pow (powser_ring integer_ring {0:num})
                            (poly_var integer_ring 0) j
                            (\i. if i = 0 then n else 0))) =
         (\n. if n = j then &1 else &0)`,
    SIMP_TAC[TATEJ_RC_POW; POWSER_VAR; IN_SING; TATEJ_RC_CLAUSES] THEN
    INDUCT_TAC THEN REWRITE_TAC[rpowser_pow] THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; TATEJ_RPOWSER_MUL_MONO] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `1 <= n` THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THENL
     [ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> (n - 1 = j <=> n = SUC j)`];
      ASM_SIMP_TAC[ARITH_RULE `~(1 <= n) ==> ~(n = SUC j)`]]) in
  let tj_rc_etaprod = prove
   (`!N. (\n. real_of_int(ring_product (powser_ring integer_ring {0:num}) (1..N)
                (\j. ring_sub (powser_ring integer_ring {0})
                       (ring_1 (powser_ring integer_ring {0}))
                       (ring_pow (powser_ring integer_ring {0})
                          (poly_var integer_ring 0) j))
                (\i. if i = 0 then n else 0))) = eta_partial N`,
    SUBGOAL_THEN
     `!j. ring_sub (powser_ring integer_ring {0:num})
            (ring_1 (powser_ring integer_ring {0}))
            (ring_pow (powser_ring integer_ring {0})
                      (poly_var integer_ring 0) j)
          IN ring_carrier(powser_ring integer_ring {0})`
    ASSUME_TAC THENL
     [SIMP_TAC[RING_SUB; RING_1; RING_POW; POWSER_VAR; IN_SING]; ALL_TAC] THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[RING_PRODUCT_CLAUSES_NUMSEG; ARITH_EQ; eta_partial;
                  TATEJ_RC_CLAUSES];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_PRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
    ASM_SIMP_TAC[TATEJ_RC_MUL; RING_PRODUCT] THEN
    REWRITE_TAC[eta_partial] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN
    REWRITE_TAC(map (fun th -> BETA_RULE(REWRITE_RULE[FUN_EQ_THM] th))
                    [TATEJ_RC_CLAUSES; tj_rc_varpow]) THEN
    BETA_TAC THEN ASM_CASES_TAC `n = 0` THEN
    ASM_REWRITE_TAC[ARITH_RULE `~(0 = SUC N)`; REAL_SUB_RZERO] THEN
    COND_CASES_TAC THEN REAL_ARITH_TAC) in
  let tj_rpowser_pow_trunc = prove
   (`!(a:num->real) (b:num->real) k n.
          (!i. i <= n ==> a i = b i) ==> rpowser_pow a k n = rpowser_pow b k n`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!k j. j <= n ==> rpowser_pow (a:num->real) k j = rpowser_pow b k j`
     (fun th -> MESON_TAC[th; LE_REFL]) THEN
    INDUCT_TAC THEN REWRITE_TAC[rpowser_pow] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[rpowser_mul] THEN BETA_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    REPEAT STRIP_TAC THEN BETA_TAC THEN BINOP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC) in
  prove
   (`(\n. real_of_int(modular_etaunit (\i. if i = 0 then n else 0))) =
     rpowser_pow dedekind_eta_unit 24`,
    REWRITE_TAC[FUN_EQ_THM; modular_etaunit] THEN X_GEN_TAC `n:num` THEN
    BETA_TAC THEN
    SIMP_TAC[BETA_RULE(REWRITE_RULE[FUN_EQ_THM] TATEJ_RC_POW);
             RING_PRODUCT] THEN
    REWRITE_TAC[tj_rc_etaprod] THEN
    MATCH_MP_TAC tj_rpowser_pow_trunc THEN SIMP_TAC[ETA_PARTIAL_STABLE]);;

let TATEJ_RC_EISEN46 = prove
 (`(\n. real_of_int(modular_eisen4 (\i. if i = 0 then n else 0))) =
   (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n)) /\
   (\n. real_of_int(modular_eisen6 (\i. if i = 0 then n else 0))) =
   (\n. if n = 0 then &1 else --(&504 * &(divisor_sum 5 n)))`,
  SUBGOAL_THEN
   `!k (s:num->bool). FINITE s
         ==> real_of_int(isum s (\d. &d pow k)) = &(nsum s (\d. d EXP k))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[ISUM_CLAUSES; NSUM_CLAUSES; int_add_th; int_of_num_th;
             int_pow_th; REAL_OF_NUM_ADD; REAL_OF_NUM_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n i. ~(i = 0) ==> (if i = 0 then n else 0) = 0`
   (fun th -> REWRITE_TAC[FUN_EQ_THM; modular_eisen4; modular_eisen6] THEN
              BETA_TAC THEN REWRITE_TAC[th])
  THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[int_of_num_th; int_mul_th; int_neg_th; divisor_sum;
               FINITE_DIVISORS; REAL_MUL_LNEG]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_EISEN4_CUBE_SUB_SQ:                                               *)
(* E4^3 - E6^2 = 1728 q modular_etaunit over Z. Route: two series in {0} are *)
(* equal when their coefficients at all q^n are (tj_powser0_eq); the real    *)
(* coefficients of both sides agree by the q-expansion identity of the       *)
(* normalized Eisenstein series and Delta                                    *)
(* (MODULAR_DISCRIMINANT_EISENSTEIN_E, QEXP1_DELTA: tj_e4e6_delta_real).     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_EISEN4_CUBE_SUB_SQ =
  let tj_powser0_eq = prove
   (`!p q:(num->num)->int.
          p IN ring_carrier(powser_ring integer_ring {0}) /\
          q IN ring_carrier(powser_ring integer_ring {0}) /\
          (!n. p (\i. if i = 0 then n else 0) = q (\i. if i = 0 then n else 0))
          ==> p = q`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `m:num->num` THEN
    ASM_CASES_TAC `!i. ~(i = 0) ==> (m:num->num) i = 0` THENL
     [SUBGOAL_THEN `m = (\i. if i = 0 then (m:num->num) 0 else 0)` SUBST1_TAC
      THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `(p:(num->num)->int) m = &0 /\ (q:(num->num)->int) m = &0`
       (fun th -> REWRITE_TAC[th]) THEN
      ASM_MESON_TAC[TATEJ_POWSER0_SUPPORT]]) in
  let tj_e4e6_delta_real = prove
   (`!n. rpowser_mul
    (\n. if n = 0 then (&1:real) else &240 * &(divisor_sum 3 n))
          (rpowser_mul
           (\n. if n = 0 then (&1:real) else &240 * &(divisor_sum 3 n))
                       (\n. if n = 0 then (&1:real)
                            else &240 * &(divisor_sum 3 n))) n -
         rpowser_mul
             (\n. if n = 0 then (&1:real) else --(&504 * &(divisor_sum 5 n)))
                     (\n. if n = 0 then (&1:real)
                          else --(&504 * &(divisor_sum 5 n))) n =
         &1728 * (if n = 0 then &0
                  else rpowser_pow dedekind_eta_unit 24 (n - 1))`,
    ABBREV_TAC
      `e = (\n. if n = 0 then (&1:real) else &240 * &(divisor_sum 3 n))` THEN
    ABBREV_TAC
      `s =
          (\n. if n = 0 then (&1:real) else --(&504 * &(divisor_sum 5 n)))`
          THEN
    SUBGOAL_THEN `qexp1 (eisenstein_e 4) /\
        qcoefficient (&1) (eisenstein_e 4) = (\n. Cx(e n))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN
      SIMP_TAC[QEXP1_EISNORM; ARITH; FUN_EQ_THM; QCOEFF_E4_SIGMA];
      ALL_TAC] THEN
    SUBGOAL_THEN `qexp1 (eisenstein_e 6) /\
        qcoefficient (&1) (eisenstein_e 6) = (\n. Cx(s n))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN
      SIMP_TAC[QEXP1_EISNORM; ARITH; FUN_EQ_THM; QCOEFF_E6_SIGMA];
      ALL_TAC] THEN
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
    FIRST_ASSUM(MP_TAC o ISPECL
                [`eisenstein_e 4`; `eisenstein_e 4`; `e:num->real`;
                                 `e:num->real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; BETA_TAC THEN STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o ISPECL [`eisenstein_e 4`;
                                 `\z:complex. eisenstein_e 4 z *
                                     eisenstein_e 4 z`;
                                 `e:num->real`; `rpowser_mul e e`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; BETA_TAC THEN STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o ISPECL
                [`eisenstein_e 6`; `eisenstein_e 6`; `s:num->real`;
                                 `s:num->real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; BETA_TAC THEN STRIP_TAC] THEN
    MP_TAC(ISPECL
           [`\z:complex. eisenstein_e 4 z * eisenstein_e 4 z *
            eisenstein_e 4 z`;
                   `\z:complex. eisenstein_e 6 z * eisenstein_e 6 z`]
                   QEXP1_SUB) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Cx(&1728)`; `modular_discriminant`] QCOEFF_CMUL_QEXP1) THEN
    REWRITE_TAC[QEXP1_DELTA] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `qcoefficient (&1)
         (\z. eisenstein_e 4 z * eisenstein_e 4 z * eisenstein_e 4 z -
                       eisenstein_e 6 z * eisenstein_e 6 z) =
      qcoefficient (&1) (\z. Cx(&1728) * modular_discriminant z)`
    MP_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MODULAR_DISCRIMINANT_EISENSTEIN_E] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[QCOEFF_DELTA_ETA; FUN_EQ_THM] THEN
    REWRITE_TAC[GSYM CX_SUB; GSYM CX_MUL; CX_INJ] THEN SIMP_TAC[]) in
  prove
   (`ring_sub (powser_ring integer_ring {0:num})
      (ring_pow (powser_ring integer_ring {0:num}) modular_eisen4 3)
      (ring_pow (powser_ring integer_ring {0:num}) modular_eisen6 2) =
    ring_mul (powser_ring integer_ring {0:num})
      (ring_of_num (powser_ring integer_ring {0:num}) 1728)
      (ring_mul (powser_ring integer_ring {0:num})
        (poly_var integer_ring (0:num)) modular_etaunit)`,
    SUBGOAL_THEN
     `modular_eisen4 IN ring_carrier(powser_ring integer_ring {0:num}) /\
      modular_eisen6 IN ring_carrier(powser_ring integer_ring {0:num})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN
      REWRITE_TAC[modular_eisen4; modular_eisen6] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a:num->real. rpowser_pow a 3 = rpowser_mul a (rpowser_mul a a) /\
                    rpowser_pow a 2 = rpowser_mul a a`
    ASSUME_TAC THENL
     [REWRITE_TAC[num_CONV `3`; num_CONV `2`; rpowser_pow; RPOWSER_POW_1];
      ALL_TAC] THEN
    MATCH_MP_TAC tj_powser0_eq THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_POW];
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; POWSER_VAR; IN_SING;
                   TATEJ_ETAUNIT_CARRIER];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN ONCE_REWRITE_TAC[int_eq] THEN
    ASM_SIMP_TAC(map (fun th -> BETA_RULE(REWRITE_RULE[FUN_EQ_THM] th))
      [TATEJ_RC_CLAUSES; TATEJ_RC_POW; TATEJ_RC_MUL; TATEJ_RC_EISEN46;
       TATEJ_RC_ETAUNIT] @
      [RING_MUL; RING_OF_NUM; POWSER_VAR; IN_SING; TATEJ_ETAUNIT_CARRIER;
       ETA_AX]) THEN
    ASM_REWRITE_TAC[tj_e4e6_delta_real; TATEJ_RPOWSER_MUL_MONO; LE_0;
                    SUB_0; REAL_MUL_LID; ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_TATEPOWSER_DISC: the discriminant of the Tate curve over Z[[q]]   *)
(* is q modular_etaunit: 1728 disc = E4^3 - E6^2 = 1728 q modular_etaunit    *)
(* over Z (TATEJ_TATEPOWSER_DISC1728, MODULAR_EISEN4_CUBE_SUB_SQ) and Z[[q]] *)
(* has no torsion.                                                           *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TATEPOWSER_DISC = prove
 (`ec_disc modular_tatepowser =
   ring_mul (powser_ring integer_ring {0:num}) (poly_var integer_ring 0)
     modular_etaunit`,
  SUBGOAL_THEN
   `modular_tatea4 IN ring_carrier(powser_ring integer_ring {0:num}) /\
    modular_tatea6 IN ring_carrier(powser_ring integer_ring {0:num})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN
    REWRITE_TAC[modular_tatea4; modular_tatea6] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  EXISTS_TAC `powser_ring integer_ring {0:num}` THEN
  EXISTS_TAC `ring_of_num (powser_ring integer_ring {0:num}) 1728` THEN
  REWRITE_TAC[TATEJ_TATEPOWSER_DISC1728; GSYM MODULAR_EISEN4_CUBE_SUB_SQ] THEN
  REWRITE_TAC[INTEGRAL_DOMAIN_POWSER_RING; INTEGRAL_DOMAIN_INTEGER_RING;
              RING_OF_NUM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_POWSER_RING; POWSER_RING; INTEGER_RING_OF_NUM;
                poly_const; poly_0; FUN_EQ_THM; INTEGER_RING] THEN
    DISCH_THEN(MP_TAC o SPEC `monomial_1:num->num`) THEN REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[modular_tatepowser; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    RING_CARRIER_TAC;
    MATCH_MP_TAC RING_MUL THEN
    REWRITE_TAC[TATEJ_ETAUNIT_CARRIER; POWSER_VAR; IN_SING]]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_TATELAURENT_DISC: over a field k, the discriminant of the Tate    *)
(* curve over k((q)) is the image of q modular_etaunit:                      *)
(* MODULAR_TATEPOWSER_DISC mapped by laurent_ofint (EC_DISC_MAP).            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TATELAURENT_DISC = prove
   (`!k:A ring.
          field k
          ==> ec_disc(modular_tatelaurent k) =
              laurent_ofint k
               (ring_mul (powser_ring integer_ring {0})
                         (poly_var integer_ring 0)
                  modular_etaunit)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(powser_ring integer_ring {0},laurent_field k)
                       (laurent_ofint (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_OFINT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_tatea4 IN ring_carrier(powser_ring integer_ring {0}) /\
      modular_tatea6 IN ring_carrier(powser_ring integer_ring {0})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN
      REWRITE_TAC[modular_tatea4; modular_tatea6] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[modular_tatelaurent] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th);
                  GSYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
    MP_TAC(ISPECL [`powser_ring integer_ring {0}`; `laurent_field(k:A ring)`;
                   `laurent_ofint(k:A ring)`;
                   `ring_1(powser_ring integer_ring {0})`;
                   `ring_0(powser_ring integer_ring {0})`;
                   `ring_0(powser_ring integer_ring {0})`;
                   `modular_tatea4`; `modular_tatea6`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[RING_1; RING_0] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[GSYM MODULAR_TATEPOWSER_DISC] THEN
    REWRITE_TAC[modular_tatepowser]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_TATELAURENT_C4_POW_3: over a field k, c4^3 = jq disc for the      *)
(* Tate curve over k((q)). Route: E4 and modular_etaunit at q^n are the      *)
(* series in (:1) of modular_jnum (tj_rc1_clauses, tj_eisen4_etaunit_to1),   *)
(* so their images in k((q)) are embeddings (tj_laurent_ofint_to1); with U   *)
(* = modular_etaunit a unit, jnum U = E4^3 and jq q = jnum.                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TATELAURENT_C4_POW_3 =
  let tj_rc1_clauses = prove
   (`(!(p:(1->num)->int) (q:(1->num)->int).
        (\n. real_of_int(coeff n
           (ring_mul (powser_ring integer_ring (:1)) p q))) =
        rpowser_mul (\n. real_of_int(coeff n p))
                    (\n. real_of_int(coeff n q))) /\
     (!(p:(1->num)->int) (k:num).
        (\n. real_of_int(coeff n
           (ring_pow (powser_ring integer_ring (:1)) p k))) =
        rpowser_pow (\n. real_of_int(coeff n p)) k) /\
     (\n. real_of_int(coeff n (\m:1->num.
         ring_product (powser_ring integer_ring (:1)) (1..m one)
          (\j. ring_sub (powser_ring integer_ring (:1))
                (ring_1 (powser_ring integer_ring (:1)))
                (ring_pow (powser_ring integer_ring (:1))
                   (poly_var integer_ring one) j)) m))) = dedekind_eta_unit`,
    (SUBGOAL_THEN `!(f:num->int) (m:num). real_of_int(isum (0..m) f) =
                    sum (0..m) (\i. real_of_int(f i))` ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ISUM_CLAUSES_NUMSEG; SUM_CLAUSES_NUMSEG; LE_0;
                      int_add_th];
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
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[]) in
  let tj_eisen4_etaunit_to1 = prove
   (`!n. modular_eisen4 (\i. if i = 0 then n else 0) =
         (if n = 0 then (&1:int)
          else &240 * &(nsum {d | d divides n} (\d. d EXP 3))) /\
         modular_etaunit (\i. if i = 0 then n else 0) =
         coeff n (ring_pow (powser_ring integer_ring (:1))
                   (\m:1->num.
                     ring_product (powser_ring integer_ring (:1)) (1..m one)
                      (\j. ring_sub (powser_ring integer_ring (:1))
                            (ring_1 (powser_ring integer_ring (:1)))
                            (ring_pow (powser_ring integer_ring (:1))
                               (poly_var integer_ring one) j)) m) 24)`,
    GEN_TAC THEN ONCE_REWRITE_TAC[int_eq] THEN CONJ_TAC THENL
     [MP_TAC(AP_THM (CONJUNCT1 TATEJ_RC_EISEN46) `n:num`) THEN BETA_TAC THEN
      DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[int_of_num_th; int_mul_th; divisor_sum];
      MP_TAC(AP_THM TATEJ_RC_ETAUNIT `n:num`) THEN
      REWRITE_TAC[BETA_RULE(REWRITE_RULE[FUN_EQ_THM]
                   (CONJUNCT1(CONJUNCT2 tj_rc1_clauses)))] THEN
      REWRITE_TAC[CONJUNCT2(CONJUNCT2 tj_rc1_clauses)] THEN
      BETA_TAC THEN SIMP_TAC[]]) in
  let tj_laurent_ofint_to1 = prove
   (`!k:A ring.
       laurent_ofint k modular_eisen4 =
       laurent_embed k
        (\m:1->num. ring_of_int k
          (if m one = 0 then (&1:int)
           else &240 * &(nsum {d | d divides m one} (\d. d EXP 3)))) /\
       laurent_ofint k modular_etaunit =
       laurent_embed k
        (\m:1->num. ring_of_int k
          (ring_pow (powser_ring integer_ring (:1))
                   (\m:1->num.
                      ring_product (powser_ring integer_ring (:1)) (1..m one)
                       (\j. ring_sub (powser_ring integer_ring (:1))
                             (ring_1 (powser_ring integer_ring (:1)))
                             (ring_pow (powser_ring integer_ring (:1))
                                (poly_var integer_ring one) j)) m) 24 m)) /\
       laurent_ofint k (poly_var integer_ring 0) = laurent_t k`,
    GEN_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[laurent_ofint; tj_eisen4_etaunit_to1];
      REWRITE_TAC[laurent_ofint; tj_eisen4_etaunit_to1; COEFF] THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
      BETA_TAC THEN
      SUBGOAL_THEN `(\v:1. (m:1->num) one) = m` (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one];
      REWRITE_TAC[laurent_ofint; laurent_t] THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
      REWRITE_TAC[poly_var; monomial_var] THEN BETA_TAC THEN
      SUBGOAL_THEN
       `((\i:num. if i = 0 then (m:1->num) one else 0) =
         (\i. if i = 0 then 1 else 0) <=> m one = 1) /\
        (m = (\i:1. if i = one then 1 else 0) <=> m one = 1)`
       (fun th -> REWRITE_TAC[th])
      THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN EQ_TAC THENL
         [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[];
          DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
          DISCH_THEN(MP_TAC o SPEC `one`) THEN REWRITE_TAC[];
          DISCH_TAC THEN X_GEN_TAC `u:1` THEN
          SUBGOAL_THEN `u:1 = one` SUBST1_TAC THENL
           [MESON_TAC[one]; ASM_REWRITE_TAC[]]];
        COND_CASES_TAC THEN
        REWRITE_TAC[INTEGER_RING; RING_OF_INT_1; RING_OF_INT_0]]]) in
  prove
   (`!k:A ring.
          field k
          ==> ring_pow (laurent_field k) (ec_c4(modular_tatelaurent k)) 3 =
              ring_mul (laurent_field k) (modular_jq k)
                       (ec_disc(modular_tatelaurent k))`,
    GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MODULAR_TATELAURENT_C4; MODULAR_TATELAURENT_DISC] THEN
    MP_TAC(SPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:(1->num)->int. x IN ring_carrier(powser_ring integer_ring (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[LRW_POWSER1_CARRIER; INTEGER_RING; IN_UNIV]; ALL_TAC] THEN
    ABBREV_TAC
     `E = \X:(1->num)->int.
        laurent_embed (k:A ring) (\m. ring_of_int k (X m))` THEN
    SUBGOAL_THEN
     `ring_homomorphism(powser_ring integer_ring (:1),
                       laurent_field (k:A ring)) E`
    ASSUME_TAC THENL
     [EXPAND_TAC "E" THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC
       `laurent_embed (k:A ring) o
        (\p:(1->num)->int. (ring_of_int k:int->A) o p)`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_RINGS THEN
          REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
          ASM_SMT_TAC[ring_monomorphism]];
        SIMP_TAC[o_DEF]];
      ALL_TAC] THEN
    ABBREV_TAC
     `U = ring_pow (powser_ring integer_ring (:1))
           (\m:1->num.
              ring_product (powser_ring integer_ring (:1)) (1..m one)
               (\j. ring_sub (powser_ring integer_ring (:1))
                     (ring_1 (powser_ring integer_ring (:1)))
                     (ring_pow (powser_ring integer_ring (:1))
                        (poly_var integer_ring one) j)) m) 24` THEN
    ABBREV_TAC
     `e = \m:1->num. if m one = 0 then (&1:int)
                     else &240 * &(nsum {d | d divides m one}
                                   (\d. d EXP 3))` THEN
    SUBGOAL_THEN
     `laurent_ofint (k:A ring) modular_eisen4 = E e /\
      laurent_ofint k modular_etaunit = E U /\
      laurent_ofint k (poly_var integer_ring 0) = laurent_t k /\
      modular_jq k = ring_div (laurent_field k) (E modular_jnum) (laurent_t k)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "E" THEN EXPAND_TAC "U" THEN EXPAND_TAC "e" THEN BETA_TAC THEN
      REWRITE_TAC[tj_laurent_ofint_to1; modular_jq];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (powser_ring integer_ring (:1)) U` ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN MATCH_MP_TAC RING_UNIT_POW THEN
      ASM_REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
      REWRITE_TAC[monomial_1; NUMSEG_CLAUSES; ARITH_EQ; RING_PRODUCT_CLAUSES;
                  POWSER_RING_CLAUSES; poly_1; poly_const; RING_UNIT_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (powser_ring integer_ring (:1)) modular_jnum U =
      ring_pow (powser_ring integer_ring (:1)) e 3`
    ASSUME_TAC THENL
     [REWRITE_TAC[modular_jnum] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `!X:(1->num)->int. E X IN ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL
     [UNDISCH_THEN
       `ring_homomorphism(powser_ring integer_ring (:1),
                         laurent_field (k:A ring)) E`
       (fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field (k:A ring)) (modular_jq k) (laurent_t k) =
      E modular_jnum`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_unit (laurent_field k) (laurent_t (k:A ring))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
      ASM_REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_INV; RING_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field (k:A ring)) (E modular_jnum) (E U) =
      E (ring_mul (powser_ring integer_ring (:1)) modular_jnum U) /\
      E (ring_pow (powser_ring integer_ring (:1)) e 3) =
      ring_pow (laurent_field (k:A ring)) (E e) 3`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW]; ALL_TAC] THEN
    UNDISCH_THEN
     `modular_jq (k:A ring) =
      ring_div (laurent_field k) (E modular_jnum) (laurent_t k)`
      (K ALL_TAC) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_LAURENT_OFINT
             (ASSUME `field (k:A ring)`)) THEN
    DISCH_THEN(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                  POWSER_VAR; IN_SING;
                                  TATEJ_ETAUNIT_CARRIER]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; MODULAR_JQ] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_TATELAURENT_JINV: over a field k, the j-invariant of the Tate     *)
(* curve over k((q)) is jq, since j = c4^3 / disc and the discriminant is a  *)
(* unit (MODULAR_TATELAURENT_ELLIPTIC).                                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TATELAURENT_JINV = prove
 (`!k:A ring. field k ==> ec_jinv(modular_tatelaurent k) = modular_jq k`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` MODULAR_TATELAURENT_C4_POW_3) THEN
  MP_TAC(SPEC `k:A ring` MODULAR_TATELAURENT_ELLIPTIC) THEN
  MP_TAC(SPEC `k:A ring` MODULAR_JQ) THEN
  ASM_REWRITE_TAC[modular_tatelaurent; ec_jinv] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_UNIT_IN_CARRIER; RING_INV] THEN
  ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_RID]);;
