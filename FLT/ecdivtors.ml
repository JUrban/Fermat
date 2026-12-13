(* ========================================================================= *)
(* Torsion facts and nonvanishing of the division polynomials of a           *)
(* Weierstrass curve.                                                        *)
(*                                                                           *)
(* Over a field k with disc <> 0, for P = (x,y) on E(k): 2P = O iff          *)
(* Psi2Sq(x) = 0 (EC_DOUBLE_EQ_NONE_PSI2SQ, EC_PSI2SQ_OF_DOUBLE_EQ_NONE);    *)
(* nP = O implies PsiSq_n(x) = 0 (EC_PSISQ_OF_ZPOW_EQ_NONE). The             *)
(* polynomials Psi2Sq and prePsi_n (n odd) are nonzero (EC_PSI2SQ_NONZERO,   *)
(* EC_PREPSI_NONZERO_ODD), from the non-torsion generic point of the function *)
(* field (Elliptic/hasse.ml, Elliptic/ectors.ml). Over any ring with ec_disc *)
(* a unit, l odd and prePsi_l(x) = 0, the value 2y + a1 x + a3 is a unit     *)
(* (EC_PSI2_UNIT_OF_PREPSI_ODD), by reduction modulo a maximal ideal.        *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 6 theorems of this file are kept.    *)

needs "FLT/ecdivmul.ml";;

let EC_DOUBLE_EQ_NONE_PSI2SQ = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (x:A) (y:A).
    field f /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
    ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
    ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
    ==> (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 = NONE <=>
         poly_eval f (ec_psisq (f,a1,a2,a3,a4,a6) (&2:int)) x = ring_0 f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_psi_at (f,a1,a2,a3,a4,a6) (&2:int) (x:A,y:A) IN ring_carrier f`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `&2:int`; `x:A`; `y:A`]
           EC_PSI_AT_PREPSI) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN NT_CURVES_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`] EC_PREPSI_EVAL_012) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; ARITH] THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
     `y:A`; `&2:int`]
         EC_ZPOW_EQ_NONE_PSI) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
     `y:A`; `&2:int`] EC_PSI_AT_SQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ]);;

let EC_PSISQ_OF_ZPOW_EQ_NONE = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (n:int).
    field f /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
    ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
    ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
    group_zpow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) n = NONE
    ==> poly_eval f (ec_psisq (f,a1,a2,a3,a4,a6) n) x = ring_0 f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
     `y:A`; `n:int`]
         EC_ZPOW_EQ_NONE_PSI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
     `y:A`; `n:int`] EC_PSI_AT_SQ) THEN
  ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* Set-up at the generic point of the function field ec_ffield, used by      *)
(* EC_PSI2SQ_NONZERO and EC_PREPSI_NONZERO_ODD: field, coefficients,         *)
(* discriminant, the generic point on the curve and of infinite order,       *)
(* and the constant embedding k -> ec_ffield as a ring homomorphism.         *)
let ECDT_GENERIC_TAC (n:term) : tactic =
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
     `a6:A`] EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
     `a6:A`] EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[ec_fcurve] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
     `a6:A`] EC_GENERIC_POINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL ([`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
     `a6:A`] @ [n]) EC_GENERIC_POW_X) THEN
  ASM_REWRITE_TAC[ec_fcurve; ec_generic; ARITH_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(f,ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) o poly_const f)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) IN
            ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) o poly_const f`; `c:A`]
           RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  NT_CURVES_TAC;;

let EC_PREPSI_NONZERO_ODD = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (n:num).
    field f /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
    ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ODD n
    ==> ~(ec_prepsi (f,a1,a2,a3,a4,a6) (&n) = ring_0 (poly_ring f (:1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  ECDT_GENERIC_TAC `n:num` THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) o poly_const f`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `&n:int`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`] EC_PREPSI_EXTEND) THEN
  ASM_SIMP_TAC[o_THM; POLY_RING_CLAUSES; POLY_EXTEND_0] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
       `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
       `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
       `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
       `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
       `n:num`] EC_POW_EQ_NONE_PREPSI_ODD) THEN
  ASM_SIMP_TAC[distinctness "option"; GSYM(distinctness "option")]);;
