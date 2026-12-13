(* ========================================================================= *)
(* Theta of the q-expansions of E4, E6, the discriminant and jq over the     *)
(* Laurent field: the q-expansion identity E4 theta(Delta) - 3 theta(E4)     *)
(* Delta = E6 Delta, its Laurent form over any field and over Q:             *)
(* LAURENT_THETA_JQ_DELTA, LAURENT_THETA_JQ_E4, LAURENT_THETA_JQ_POW6 and,   *)
(* by the Ramanujan system of E4 and E6, the identity for the second theta   *)
(* of jq over Q, LAURENT_THETA_THETA_JQ.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 13 theorems of this file are kept.  *)

needs "FLT/modcurve_tatej.ml";;
needs "FLT/modcurve_diffqexp.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/mf_ramanujanode.ml";;
needs "FLT/mf_taurec.ml";;
needs "FLT/mf_eisint.ml";;

(* Coefficients of laurent_ofint k h (any h), pointwise real coefficients  *)
(* of products, and carriers of E4, E6 and q prod (1 - q^j)^24 over Z.     *)

let LAURENT_OFINT_COEFF = prove
   (`!(k:A ring) (h:(num->num)->int).
       field k
       ==> laurent_ofint k h IN ring_carrier(laurent_field k) /\
           !i. laurent_coeff k i (laurent_ofint k h) =
               if &0 <= i
               then ring_of_int k (h (\j. if j = 0 then num_of_int i else 0))
               else ring_0 k`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\m:1->num. ring_of_int k (h (\i. if i = 0 then m one else 0)))
      IN ring_carrier(powser_ring (k:A ring) (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                  RING_OF_INT] THEN
      GEN_TAC THEN MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
      REWRITE_TAC[INFINITE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{one}` THEN REWRITE_TAC[FINITE_SING; SUBSET; IN_SING] THEN
      MESON_TAC[one];
      ALL_TAC] THEN
    REWRITE_TAC[laurent_ofint] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP LAURENT_FIELD) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[LAURENT_COEFF_EMBED] THEN REWRITE_TAC[coeff]]);;

let TATEJ_RC_MUL_AT = prove
   (`!p q:(num->num)->int n.
       p IN ring_carrier(powser_ring integer_ring {0}) /\
       q IN ring_carrier(powser_ring integer_ring {0})
       ==> real_of_int(ring_mul (powser_ring integer_ring {0}) p q
                         (\i. if i = 0 then n else 0)) =
           rpowser_mul (\n. real_of_int(p (\i. if i = 0 then n else 0)))
                       (\n. real_of_int(q (\i. if i = 0 then n else 0))) n`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`p:(num->num)->int`; `q:(num->num)->int`] TATEJ_RC_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN
    BETA_TAC THEN MESON_TAC[]);;

let MODULAR_EISEN46_DELTA_CARRIER = prove
 (`modular_eisen4 IN ring_carrier(powser_ring integer_ring {0:num}) /\
   modular_eisen6 IN ring_carrier(powser_ring integer_ring {0:num}) /\
   ring_mul (powser_ring integer_ring {0:num}) (poly_var integer_ring 0)
     modular_etaunit IN ring_carrier(powser_ring integer_ring {0:num})`,
  REPEAT CONJ_TAC THENL
   [ALL_TAC; ALL_TAC;
    MATCH_MP_TAC RING_MUL THEN
    REWRITE_TAC[POWSER_VAR; IN_SING; TATEJ_ETAUNIT_CARRIER]] THEN
  MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN
  REWRITE_TAC[modular_eisen4; modular_eisen6] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let QEXP_E4_THETA_DELTA_SUB = prove
 (`!n. vsum(0..n) (\i. qcoefficient (&1) (eisenstein_e 4) i *
                      (Cx(&(n - i)) *
                       qcoefficient (&1) modular_discriminant (n - i))) -
       Cx(&3) *
           vsum(0..n) (\i. (Cx(&i) * qcoefficient (&1) (eisenstein_e 4) i) *
                               qcoefficient (&1) modular_discriminant (n - i))
                                   =
       vsum(0..n) (\i. qcoefficient (&1) (eisenstein_e 6) i *
                       qcoefficient (&1) modular_discriminant (n - i))`,
  let E4 = MP (SPEC `4` QEXP1_EISNORM)
    (EQT_ELIM(REWRITE_CONV[ARITH] `4 <= 4 /\ EVEN 4`))
  and E6 = MP (SPEC `6` QEXP1_EISNORM)
    (EQT_ELIM(REWRITE_CONV[ARITH] `4 <= 6 /\ EVEN 6`)) in
  let Q4 = MATCH_MP QEXP1_QDERIV E4
  and QD = MATCH_MP QEXP1_QDERIV QEXP1_DELTA in
  let TA = MATCH_MP QEXP1_MUL (CONJ E4 (CONJUNCT1 QD))
  and TB = MATCH_MP QEXP1_MUL (CONJ (CONJUNCT1 Q4) QEXP1_DELTA)
  and TC = MATCH_MP QEXP1_MUL (CONJ E6 QEXP1_DELTA) in
  let SA = BETA_RULE(REWRITE_RULE[qexp1] (CONJUNCT1 TA))
  and SB = BETA_RULE(REWRITE_RULE[qexp1] (CONJUNCT1 TB)) in
  GEN_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. eisenstein_e 6 z * modular_discriminant z) =
    (\n. qcoefficient (&1)
     (\z. eisenstein_e 4 z * qderiv modular_discriminant z) n -
         Cx(&3) *
             qcoefficient (&1)
                 (\z. qderiv (eisenstein_e 4) z * modular_discriminant z) n)`
  MP_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN
     `eisenstein_e 6 z * modular_discriminant z =
      eisenstein_e 4 z * qderiv modular_discriminant z -
      Cx(&3) * (qderiv (eisenstein_e 4) z * modular_discriminant z)`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `z:complex` RAMANUJAN_E4) THEN
      ASM_SIMP_TAC[QDERIV_DELTA] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_SUB THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SA];
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[SB]];
    DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN
    REWRITE_TAC[CONJUNCT2 TA; CONJUNCT2 TB; CONJUNCT2 TC;
                CONJUNCT2 Q4; CONJUNCT2 QD] THEN
    BETA_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* Theta of laurent_ofint k h multiplies the q^n coefficient by n, and two   *)
(* univariate power series over Z are equal if their coefficients agree.     *)

let LAURENT_THETA_OFINT = prove
 (`!(k:A ring) (h:(num->num)->int).
     field k
     ==> laurent_theta k (laurent_ofint k h) =
         laurent_ofint k (\m. &(m 0) * h m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_THETA; LAURENT_OFINT_COEFF] THEN
  X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT; INT_OF_NUM_OF_INT;
               RING_OF_INT_MUL]);;

let TATEJ_POWSER0_EQ = prove
 (`!p q:(num->num)->int.
        p IN ring_carrier(powser_ring integer_ring {0}) /\
        q IN ring_carrier(powser_ring integer_ring {0}) /\
        (!n. p (\i. if i = 0 then n else 0) = q (\i. if i = 0 then n else
            0))
        ==> p = q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `m:num->num` THEN
  ASM_CASES_TAC `!i. ~(i = 0) ==> (m:num->num) i = 0` THENL
   [SUBGOAL_THEN `m = (\i. if i = 0 then (m:num->num) 0 else 0)` SUBST1_TAC
    THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `(p:(num->num)->int) m = &0 /\ (q:(num->num)->int) m = &0`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[TATEJ_POWSER0_SUPPORT]]);;

let LAURENT_E4_THETA_DELTA_SUB =
  let rcsub = prove
     (`!p q:(num->num)->int n.
         real_of_int(ring_sub (powser_ring integer_ring {0:num}) p q
                       (\i. if i = 0 then n else 0)) =
         real_of_int(p (\i. if i = 0 then n else 0)) -
         real_of_int(q (\i. if i = 0 then n else 0))`,
      REPEAT GEN_TAC THEN
      MP_TAC(SPECL [`p:(num->num)->int`; `q:(num->num)->int`]
        (CONJUNCT1 TATEJ_RC_CLAUSES)) THEN
      DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN BETA_TAC THEN MESON_TAC[])
  and cpt = prove
     (`!p:(num->num)->int.
         p IN ring_carrier(powser_ring integer_ring {0})
         ==> (\m:num->num. &(m 0) * p m)
             IN ring_carrier(powser_ring integer_ring {0})`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN
      REWRITE_TAC[INT_ENTIRE; DE_MORGAN_THM] THEN
      ASM_MESON_TAC[TATEJ_POWSER0_SUPPORT]) in
  let pw th = GEN `n:num` (BETA_RULE(AP_THM th `n:num`)) in
  let cpt46d = CONJ
      (MATCH_MP cpt (CONJUNCT2(CONJUNCT2 MODULAR_EISEN46_DELTA_CARRIER)))
      (MATCH_MP cpt (CONJUNCT1 MODULAR_EISEN46_DELTA_CARRIER)) in
  let monof = prove
   (`!k (c:real) b. rpowser_mul (\i. if i = k then c else &0) b =
                    (\n. if k <= n then c * b (n - k) else &0)`,
    REWRITE_TAC[FUN_EQ_THM; TATEJ_RPOWSER_MUL_MONO]) in
  let int_id = prove
     (`ring_sub (powser_ring integer_ring {0:num})
        (ring_mul (powser_ring integer_ring {0:num}) modular_eisen4
          (\m. &(m 0) *
               ring_mul (powser_ring integer_ring {0:num})
                 (poly_var integer_ring 0) modular_etaunit m))
        (ring_mul (powser_ring integer_ring {0:num})
          (ring_of_num (powser_ring integer_ring {0:num}) 3)
          (ring_mul (powser_ring integer_ring {0:num})
            (\m. &(m 0) * modular_eisen4 m)
            (ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit))) =
       ring_mul (powser_ring integer_ring {0:num}) modular_eisen6
         (ring_mul (powser_ring integer_ring {0:num})
           (poly_var integer_ring 0) modular_etaunit)`,
      MATCH_MP_TAC TATEJ_POWSER0_EQ THEN
      SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM; cpt;
          MODULAR_EISEN46_DELTA_CARRIER] THEN
      CONJ_TAC THENL
       [SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM; cpt46d;
           MODULAR_EISEN46_DELTA_CARRIER];
        ALL_TAC] THEN
      X_GEN_TAC `n:num` THEN REWRITE_TAC[int_eq] THEN
      SIMP_TAC[rcsub; TATEJ_RC_MUL_AT; RING_MUL; RING_OF_NUM; cpt46d;
               MODULAR_EISEN46_DELTA_CARRIER; POWSER_VAR; IN_SING;
               TATEJ_ETAUNIT_CARRIER] THEN
      REWRITE_TAC[TATEJ_RC_CLAUSES; TATEJ_RC_ETAUNIT; TATEJ_RC_EISEN46;
                  pw(CONJUNCT1 TATEJ_RC_EISEN46);
                  pw(CONJUNCT2 TATEJ_RC_EISEN46);
                  pw TATEJ_RC_ETAUNIT;
                  int_mul_th; int_of_num_th; ETA_AX] THEN
      REWRITE_TAC[TATEJ_RPOWSER_MUL_MONO; LE_0; SUB_0; REAL_MUL_LID] THEN
      SIMP_TAC[TATEJ_RC_MUL_AT; POWSER_VAR; IN_SING; TATEJ_ETAUNIT_CARRIER] THEN
      REWRITE_TAC[TATEJ_RC_CLAUSES; TATEJ_RC_ETAUNIT; ETA_AX] THEN
      REWRITE_TAC[monof; TATEJ_RPOWSER_MUL_MONO; REAL_MUL_LID] THEN
      REWRITE_TAC[rpowser_mul; ARITH_RULE `!m. 1 <= m <=> ~(m = 0)`;
                  COND_SWAP] THEN
      MP_TAC(SPEC `n:num` QEXP_E4_THETA_DELTA_SUB) THEN
      REWRITE_TAC[QCOEFF_E4_SIGMA; QCOEFF_E6_SIGMA; QCOEFF_DELTA_ETA] THEN
      REWRITE_TAC[GSYM CX_MUL] THEN
      REWRITE_TAC[VSUM_CX; GSYM CX_SUB; GSYM CX_MUL; CX_INJ]) in
  prove
   (`!k:A ring.
       field k
       ==> ring_sub (laurent_field k)
            (ring_mul (laurent_field k) (laurent_ofint k modular_eisen4)
              (laurent_theta k
                (laurent_ofint k
                  (ring_mul (powser_ring integer_ring {0:num})
                    (poly_var integer_ring 0) modular_etaunit))))
            (ring_mul (laurent_field k)
              (ring_mul (laurent_field k) (ring_of_num (laurent_field k) 3)
                (laurent_theta k (laurent_ofint k modular_eisen4)))
              (laurent_ofint k
                (ring_mul (powser_ring integer_ring {0:num})
                  (poly_var integer_ring 0) modular_etaunit))) =
           ring_mul (laurent_field k) (laurent_ofint k modular_eisen6)
             (laurent_ofint k
               (ring_mul (powser_ring integer_ring {0:num})
                 (poly_var integer_ring 0) modular_etaunit))`,
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[LAURENT_THETA_OFINT] THEN
    MP_TAC(AP_TERM `laurent_ofint (k:A ring)` int_id) THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
      MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
      RING_SUB; RING_MUL; RING_OF_NUM; cpt46d;
          MODULAR_EISEN46_DELTA_CARRIER]) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_NUM; LAURENT_OFINT_COEFF]);;

let DELTA_SERIES_OFINT = prove
 (`delta_series =
   laurent_ofint rational_field
     (ring_mul (powser_ring integer_ring {0:num})
       (poly_var integer_ring 0) modular_etaunit)`,
  REWRITE_TAC[delta_series] THEN
  MP_TAC(ISPECL [`rational_field`;
    `laurent_ofint rational_field
       (ring_mul (powser_ring integer_ring {0:num})
         (poly_var integer_ring 0) modular_etaunit)`] LAURENT_OF_COEFF) THEN
  SIMP_TAC[FIELD_RATIONAL_FIELD; LAURENT_OFINT_COEFF] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:int` THEN
  SIMP_TAC[LAURENT_OFINT_COEFF; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_OF_INT;
           RATIONAL_FIELD_CLAUSES] THEN
  SIMP_TAC[TATEJ_RC_MUL_AT; POWSER_VAR; IN_SING; TATEJ_ETAUNIT_CARRIER] THEN
  REWRITE_TAC[TATEJ_RC_CLAUSES; TATEJ_RC_ETAUNIT; ETA_AX] THEN
  REWRITE_TAC[TATEJ_RPOWSER_MUL_MONO; REAL_MUL_LID] THEN
  ASM_CASES_TAC `&0 <= (i:int)` THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
    REWRITE_TAC[INT_OF_NUM_LE; NUM_OF_INT_OF_NUM; INT_POS; LE_0] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[INT_OF_NUM_SUB; NUM_OF_INT_OF_NUM; REAL_MUL_LID];
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN INT_ARITH_TAC]);;

let LAURENT_JQ_MUL_DELTA_OFINT = prove
 (`!k:A ring.
     field k
     ==> ~(laurent_ofint k modular_eisen4 = ring_0(laurent_field k)) /\
         ring_mul (laurent_field k) (modular_jq k)
           (laurent_ofint k
             (ring_mul (powser_ring integer_ring {0:num})
               (poly_var integer_ring 0) modular_etaunit)) =
         ring_pow (laurent_field k) (laurent_ofint k modular_eisen4) 3`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&0)`) THEN
    ASM_SIMP_TAC[LAURENT_OFINT_COEFF; LRF_COEFF_0; INT_LE_REFL;
        NUM_OF_INT_OF_NUM] THEN
    REWRITE_TAC[modular_eisen4; COND_ID] THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; FIELD_NONTRIVIAL];
    MP_TAC(ISPEC `k:A ring` MODULAR_TATELAURENT_C4_POW_3) THEN
    ASM_SIMP_TAC[MODULAR_TATELAURENT_C4; MODULAR_TATELAURENT_DISC] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let LAURENT_THETA_JQ_DELTA =
  let gen3 = INTEGRAL_DOMAIN_RULE
   `!(r:B ring) j d tj td e4 te4 e6.
      integral_domain r /\ j IN ring_carrier r /\ d IN ring_carrier r /\
      tj IN ring_carrier r /\ td IN ring_carrier r /\ e4 IN ring_carrier r /\
      te4 IN ring_carrier r /\ e6 IN ring_carrier r /\
      ~(e4 = ring_0 r) /\
      ring_mul r j d = ring_pow r e4 3 /\
      ring_add r (ring_mul r j td) (ring_mul r d tj) =
      ring_mul r (ring_of_num r 3) (ring_mul r (ring_pow r e4 2) te4) /\
      ring_sub r (ring_mul r e4 td)
        (ring_mul r (ring_mul r (ring_of_num r 3) te4) d) = ring_mul r e6 d
      ==> ring_mul r tj d = ring_neg r (ring_mul r (ring_pow r e4 2) e6)` in
  let th3 = prove
   (`!(k:A ring) x.
       field k /\ x IN ring_carrier(laurent_field k)
       ==> laurent_theta k (ring_pow (laurent_field k) x 3) =
           ring_mul (laurent_field k) (ring_of_num (laurent_field k) 3)
             (ring_mul (laurent_field k) (ring_pow (laurent_field k) x 2)
               (laurent_theta k x))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_RULE `!r x:B. x IN ring_carrier r
                   ==> ring_pow r x 3 = ring_mul r x (ring_mul r x x)`] THEN
    ASM_SIMP_TAC[LAURENT_THETA_MUL; RING_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `!r x t:B. x IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_add r (ring_mul r x (ring_add r (ring_mul r x t)
                                                (ring_mul r x t)))
                       (ring_mul r (ring_mul r x x) t) =
            ring_mul r (ring_of_num r 3) (ring_mul r (ring_pow r x 2) t)`) THEN
    ASM_SIMP_TAC[LAURENT_THETA]) in
  let g3 = prove
   (`!k:A ring.
       field k
       ==> ring_mul (laurent_field k) (laurent_theta k (modular_jq k))
             (laurent_ofint k
               (ring_mul (powser_ring integer_ring {0:num})
                 (poly_var integer_ring 0) modular_etaunit)) =
           ring_neg (laurent_field k)
             (laurent_ofint k
               (ring_mul (powser_ring integer_ring {0:num})
                 (ring_pow (powser_ring integer_ring {0:num}) modular_eisen4 2)
                 modular_eisen6))`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW;
          MODULAR_EISEN46_DELTA_CARRIER]) THEN
    SUBGOAL_THEN
     `~(laurent_ofint k modular_eisen4 = ring_0(laurent_field (k:A ring)))`
    ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&0)`) THEN
      ASM_SIMP_TAC[LAURENT_OFINT_COEFF; LRF_COEFF_0; INT_LE_REFL;
          NUM_OF_INT_OF_NUM] THEN
      REWRITE_TAC[modular_eisen4; COND_ID] THEN
      ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (modular_jq k)
        (laurent_ofint k
          (ring_mul (powser_ring integer_ring {0:num})
            (poly_var integer_ring 0) modular_etaunit)) =
      ring_pow (laurent_field (k:A ring)) (laurent_ofint k modular_eisen4) 3`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` MODULAR_TATELAURENT_C4_POW_3) THEN
      ASM_SIMP_TAC[MODULAR_TATELAURENT_C4; MODULAR_TATELAURENT_DISC] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (laurent_field k)
        (ring_mul (laurent_field k) (modular_jq k)
          (laurent_theta k (laurent_ofint k
            (ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit))))
        (ring_mul (laurent_field k)
          (laurent_ofint k
            (ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit))
          (laurent_theta k (modular_jq k))) =
      ring_mul (laurent_field k) (ring_of_num (laurent_field k) 3)
        (ring_mul (laurent_field k)
          (ring_pow (laurent_field k) (laurent_ofint k modular_eisen4) 2)
          (laurent_theta (k:A ring) (laurent_ofint k modular_eisen4)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o AP_TERM `laurent_theta (k:A ring)`) THEN
      SIMP_TAC[LAURENT_THETA_MUL; th3; MODULAR_JQ; LAURENT_OFINT_COEFF;
               ASSUME `field (k:A ring)`];
      ALL_TAC] THEN
    MATCH_MP_TAC gen3 THEN
    MAP_EVERY EXISTS_TAC
     [`modular_jq (k:A ring)`;
      `laurent_theta (k:A ring) (laurent_ofint k
         (ring_mul (powser_ring integer_ring {0:num})
           (poly_var integer_ring 0) modular_etaunit))`;
      `laurent_theta (k:A ring) (laurent_ofint k modular_eisen4)`] THEN
    ASM_SIMP_TAC[LAURENT_FIELD; FIELD_IMP_INTEGRAL_DOMAIN; MODULAR_JQ;
                 LAURENT_THETA; LAURENT_OFINT_COEFF;
                     LAURENT_E4_THETA_DELTA_SUB]) in
  prove
   (`ring_mul (laurent_field rational_field)
       (laurent_theta rational_field (modular_jq rational_field))
       delta_series =
     ring_neg (laurent_field rational_field)
       (laurent_ofint rational_field
         (ring_mul (powser_ring integer_ring {0:num})
           (ring_pow (powser_ring integer_ring {0:num}) modular_eisen4 2)
           modular_eisen6))`,
    REWRITE_TAC[DELTA_SERIES_OFINT] THEN SIMP_TAC[g3; FIELD_RATIONAL_FIELD]);;

let LAURENT_THETA_JQ_POW6 =
  let gen5 = INTEGRAL_DOMAIN_RULE
   `!(r:B ring) j d tj e4 e6.
      integral_domain r /\ j IN ring_carrier r /\ d IN ring_carrier r /\
      tj IN ring_carrier r /\ e4 IN ring_carrier r /\ e6 IN ring_carrier r /\
      ~(e4 = ring_0 r) /\
      ring_mul r j d = ring_pow r e4 3 /\
      ring_mul r tj d = ring_neg r (ring_mul r (ring_pow r e4 2) e6) /\
      ring_sub r (ring_pow r e4 3) (ring_pow r e6 2) =
      ring_mul r (ring_of_num r 1728) d
      ==> ring_pow r tj 6 =
          ring_mul r (ring_mul r (ring_pow r j 4)
                       (ring_pow r (ring_sub r j (ring_of_num r 1728)) 3)) d` in
  prove
   (`ring_pow (laurent_field rational_field)
       (laurent_theta rational_field (modular_jq rational_field)) 6 =
     ring_mul (laurent_field rational_field)
       (ring_mul (laurent_field rational_field)
         (ring_pow (laurent_field rational_field) (modular_jq rational_field) 4)
         (ring_pow (laurent_field rational_field)
           (ring_sub (laurent_field rational_field) (modular_jq rational_field)
             (ring_of_num (laurent_field rational_field) 1728)) 3))
       delta_series`,
    MATCH_MP_TAC gen5 THEN
    MAP_EVERY EXISTS_TAC [`laurent_ofint rational_field modular_eisen4`;
                          `laurent_ofint rational_field modular_eisen6`] THEN
    SUBGOAL_THEN
     `delta_series IN ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL
     [REWRITE_TAC[DELTA_SERIES_OFINT] THEN SIMP_TAC[LAURENT_OFINT_COEFF;
         FIELD_RATIONAL_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPEC `rational_field` LAURENT_JQ_MUL_DELTA_OFINT) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; GSYM DELTA_SERIES_OFINT] THEN STRIP_TAC
        THEN
    MP_TAC(AP_TERM `laurent_ofint rational_field` MODULAR_EISEN4_CUBE_SUB_SQ)
        THEN
    MP_TAC LAURENT_THETA_JQ_DELTA THEN
    MP_TAC(ISPEC `rational_field` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; MATCH_MP RING_HOMOMORPHISM_SUB th;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th; RING_POW; RING_MUL;
      RING_OF_NUM; MODULAR_EISEN46_DELTA_CARRIER]) THEN
    REWRITE_TAC[GSYM DELTA_SERIES_OFINT] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD; FIELD_IMP_INTEGRAL_DOMAIN;
                 MODULAR_JQ; LAURENT_THETA; LAURENT_OFINT_COEFF]);;
