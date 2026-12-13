(* ========================================================================= *)
(* The formal group law of a general Weierstrass model, and the inertia      *)
(* shape at a supersingular prime.                                           *)
(*                                                                           *)
(*   the formal group law of y^2 + a1 x y + a3 y = x^3 + a2 x^2 + a4 x + a6  *)
(*   (the chord through (T0, w(T0)), (T1, w(T1)), the third point z3 and the *)
(*   formal inverse); w(z), the inverse and the law commute with ring        *)
(*   homomorphisms (EC_WGEN_HOM, EC_FGLW_HOM), and for a1 = a3 = 0 the law   *)
(*   is ec_fgl (EC_FGLW_SHORT)                                               *)
(*   at a supersingular prime p the commutators of inertia act on E[p]       *)
(*   through a subgroup of p-power-order elements (the wild inertia of the   *)
(*   p-torsion field), and p^2 - 1 divides the order of the image of         *)
(*   inertia (EC_SUPERSINGULAR_INERTIA_SHAPE)                                *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/echeighttwo.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecformalw_iface = !the_interface;;
let ellport_ecformalw_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The formal group law of a general Weierstrass model.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Definitions: the formal group law of y^2 + a1 x y + a3 y = x^3 + a2 x^2 + *)
(* a4 x + a6 in the coordinates z = -x / y, w = -1 / y (ec_wgen of           *)
(* ecdivisor.ml is w(z)): the chord through (T0, w(T0)) and (T1, w(T1)) with *)
(* slope l and intercept n meets the curve again at z3 = -T0 - T1 - B / A,   *)
(* and F = i(z3) for the formal inverse i(z) = -z / (1 - a1 z - a3 w(z)).    *)
(* ------------------------------------------------------------------------- *)

let ec_fglw_slope = new_definition
 `ec_fglw_slope (k:A ring) a1 a2 a3 a4 a6 =
        \m:num->num. if monomial_vars m SUBSET {0,1}
                     then coeff (m 0 + m 1 + 1) (ec_wgen k a1 a2 a3 a4 a6)
                     else ring_0 k`;;

let ec_fglw_icept = new_definition
 `ec_fglw_icept (k:A ring) a1 a2 a3 a4 a6 =
        ring_sub (powser_ring k (:num))
         (powser_compose k (ec_wgen k a1 a2 a3 a4 a6) (poly_var k 0))
         (ring_mul (powser_ring k (:num)) (ec_fglw_slope k a1 a2 a3 a4 a6)
                   (poly_var k 0))`;;

let ec_fglw_lead = new_definition
 `ec_fglw_lead (k:A ring) a1 a2 a3 a4 a6 =
        ring_add (powser_ring k (:num)) (ring_1 (powser_ring k (:num)))
         (ring_add (powser_ring k (:num))
           (ring_mul (powser_ring k (:num)) (poly_const k a2)
                     (ec_fglw_slope k a1 a2 a3 a4 a6))
           (ring_add (powser_ring k (:num))
             (ring_mul (powser_ring k (:num)) (poly_const k a4)
                       (ring_pow (powser_ring k (:num))
                                 (ec_fglw_slope k a1 a2 a3 a4 a6) 2))
             (ring_mul (powser_ring k (:num)) (poly_const k a6)
                       (ring_pow (powser_ring k (:num))
                                 (ec_fglw_slope k a1 a2 a3 a4 a6) 3))))`;;

let ec_fglw_third = new_definition
 `ec_fglw_third (k:A ring) a1 a2 a3 a4 a6 =
        ring_sub (powser_ring k (:num))
         (ring_neg (powser_ring k (:num))
           (ring_add (powser_ring k (:num)) (poly_var k 0) (poly_var k 1)))
         (ring_div (powser_ring k (:num))
           (ring_add (powser_ring k (:num))
             (ring_mul (powser_ring k (:num)) (poly_const k a1)
                       (ec_fglw_slope k a1 a2 a3 a4 a6))
             (ring_add (powser_ring k (:num))
               (ring_mul (powser_ring k (:num)) (poly_const k a3)
                         (ring_pow (powser_ring k (:num))
                                   (ec_fglw_slope k a1 a2 a3 a4 a6) 2))
               (ring_add (powser_ring k (:num))
                 (ring_mul (powser_ring k (:num)) (poly_const k a2)
                           (ec_fglw_icept k a1 a2 a3 a4 a6))
                 (ring_add (powser_ring k (:num))
                   (ring_mul (powser_ring k (:num))
                      (poly_const k (ring_mul k (ring_of_num k 2) a4))
                      (ring_mul (powser_ring k (:num))
                         (ec_fglw_slope k a1 a2 a3 a4 a6)
                         (ec_fglw_icept k a1 a2 a3 a4 a6)))
                   (ring_mul (powser_ring k (:num))
                      (poly_const k (ring_mul k (ring_of_num k 3) a6))
                      (ring_mul (powser_ring k (:num))
                         (ring_pow (powser_ring k (:num))
                            (ec_fglw_slope k a1 a2 a3 a4 a6) 2)
                         (ec_fglw_icept k a1 a2 a3 a4 a6)))))))
           (ec_fglw_lead k a1 a2 a3 a4 a6))`;;

let ec_finv = new_definition
 `ec_finv (k:A ring) a1 a2 a3 a4 a6 =
        ring_div (powser_ring k (:1))
         (ring_neg (powser_ring k (:1)) (poly_var k one))
         (ring_sub (powser_ring k (:1)) (ring_1 (powser_ring k (:1)))
           (ring_add (powser_ring k (:1))
             (ring_mul (powser_ring k (:1)) (poly_const k a1)
                       (poly_var k one))
             (ring_mul (powser_ring k (:1)) (poly_const k a3)
                       (ec_wgen k a1 a2 a3 a4 a6))))`;;

let ec_fglw = new_definition
 `ec_fglw (k:A ring) a1 a2 a3 a4 a6 =
        powser_compose k (ec_finv k a1 a2 a3 a4 a6)
                         (ec_fglw_third k a1 a2 a3 a4 a6)`;;

(* ------------------------------------------------------------------------- *)
(* Base change of the formal group law.                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The series w(z) of a general model commutes with ring homomorphisms.      *)
(* ------------------------------------------------------------------------- *)

let FGG_WGEN_ITER_HOM = prove
 (`!R1 R2 (h:A->B) a1 a2 a3 a4 a6 n.
        ring_homomorphism(R1,R2) h /\
        a1 IN ring_carrier R1 /\ a2 IN ring_carrier R1 /\
        a3 IN ring_carrier R1 /\ a4 IN ring_carrier R1 /\
        a6 IN ring_carrier R1
        ==> h o ec_wgen_iter R1 a1 a2 a3 a4 a6 n =
            ec_wgen_iter R2 (h a1) (h a2) (h a3) (h a4) (h a6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ec_wgen_iter] THENL
   [REWRITE_TAC[MATCH_MP ECFBASE_POLY_01
                 (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `(:1)`]
    RING_HOMOMORPHISM_POWSER_RINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`powser_ring (R1:A ring) (:1)`; `powser_ring (R2:B ring) (:1)`;
    `\p:(1->num)->A. (h:A->B) o p`;
    `poly_const R1 a1:(1->num)->A`; `poly_const R1 a2:(1->num)->A`;
    `poly_const R1 a3:(1->num)->A`; `poly_const R1 a4:(1->num)->A`;
    `poly_const R1 a6:(1->num)->A`; `poly_var R1 one:(1->num)->A`;
    `ec_wgen_iter (R1:A ring) a1 a2 a3 a4 a6 n`] LRW_WGFORM_HOM)) THEN
  ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR_UNIV; LRW_ITER_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`]
                 POLY_COMPOSE_HOMOMORPHISM_CONST;
               ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`]
                 POLY_COMPOSE_HOMOMORPHISM_VAR]);;

let EC_WGEN_HOM = prove
 (`!R1 R2 (h:A->B) a1 a2 a3 a4 a6.
        ring_homomorphism(R1,R2) h /\
        a1 IN ring_carrier R1 /\ a2 IN ring_carrier R1 /\
        a3 IN ring_carrier R1 /\ a4 IN ring_carrier R1 /\
        a6 IN ring_carrier R1
        ==> h o ec_wgen R1 a1 a2 a3 a4 a6 =
            ec_wgen R2 (h a1) (h a2) (h a3) (h a4) (h a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_wgen; FUN_EQ_THM; o_THM] THEN
  X_GEN_TAC `m:1->num` THEN
  MP_TAC(SPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                `a3:A`; `a4:A`; `a6:A`; `(m:1->num) one`]
    FGG_WGEN_ITER_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C AP_THM `m:1->num`) THEN REWRITE_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The building blocks of the general law: carriers and constant terms.      *)
(* FGG_CONST_TAC, on a goal `e monomial_1 = c` with e a ring expression in   *)
(* powser_ring k s, pushes the constant-term map through e and adds the      *)
(* resulting equation (with its carrier antecedents) to the goal.            *)
(* ------------------------------------------------------------------------- *)

let FGG_CONST_TAC : tactic =
  fun (asl,w) ->
    let e = rator(lhand w) in
    let rg = hd(snd(strip_comb e)) in
    let k,s = match snd(strip_comb rg) with
                [k;s] -> k,s
              | _ -> failwith "FGG_CONST_TAC" in
    let th = BETA_RULE(RING_HOMOMORPHISM_IMAGE_RULE
                        (ISPECL [k;s] SVW_CONST_HOM) e) in
    MP_TAC(itlist DISCH (hyp th) th) (asl,w);;

let FGG_POLY_CONST_1 = prove
 (`!(r:A ring) c. (poly_const r c:(V->num)->A) monomial_1 = c`,
  REWRITE_TAC[poly_const]);;

let FGG_WGEN_POWERSERIES = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ring_powerseries k (ec_wgen k a1 a2 a3 a4 a6)`,
  SIMP_TAC[RING_POWERSERIES; EC_WGEN_IN_CARRIER]);;

let FGG_WGEN_1 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ec_wgen k a1 a2 a3 a4 a6 monomial_1 = ring_0 k`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LRW_WGEN_LOW3) THEN
  SIMP_TAC[COEFF_0]);;

let FGG_SLOPE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ec_fglw_slope k a1 a2 a3 a4 a6 IN
            ring_carrier(powser_ring k (:num)) /\
            ec_fglw_slope k a1 a2 a3 a4 a6 monomial_1 = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM; ec_fglw_slope] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
      MATCH_MP_TAC COEFF_IN_CARRIER THEN ASM_SIMP_TAC[FGG_WGEN_POWERSERIES];
      REWRITE_TAC[monomial; SUBSET_UNIV] THEN X_GEN_TAC `m:num->num` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{0,1}` THEN
      ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]];
    SIMP_TAC[ec_fglw_slope; MONOMIAL_VARS_1; EMPTY_SUBSET] THEN
    REWRITE_TAC[monomial_1; ADD_CLAUSES] THEN
    ASM_SIMP_TAC[LRW_WGEN_LOW3]]);;

let FGG_W0 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 v.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> powser_compose k (ec_wgen k a1 a2 a3 a4 a6) (poly_var k v) IN
            ring_carrier(powser_ring k (:num)) /\
            powser_compose k (ec_wgen k a1 a2 a3 a4 a6) (poly_var k v)
              monomial_1 = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ec_wgen (k:A ring) a1 a2 a3 a4 a6`;
                 `poly_var (k:A ring) v:(num->num)->A`; `(:num)`]
    POWSER_COMPOSE_IN_CARRIER) THEN
  ASM_SIMP_TAC[EC_WGEN_IN_CARRIER; LRW_WGEN_LOW3; POWSER_VAR_UNIV;
               POLY_VAR_MONOMIAL_1]);;

let FGG_ATOMS = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> poly_var k 0 IN ring_carrier(powser_ring k (:num)) /\
            poly_var k 1 IN ring_carrier(powser_ring k (:num)) /\
            (poly_const k a1:(num->num)->A) IN
            ring_carrier(powser_ring k (:num)) /\
            (poly_const k a2:(num->num)->A) IN
            ring_carrier(powser_ring k (:num)) /\
            (poly_const k a3:(num->num)->A) IN
            ring_carrier(powser_ring k (:num)) /\
            (poly_const k a4:(num->num)->A) IN
            ring_carrier(powser_ring k (:num)) /\
            (poly_const k a6:(num->num)->A) IN
            ring_carrier(powser_ring k (:num)) /\
            (poly_const k (ring_mul k (ring_of_num k 2) a4):(num->num)->A) IN
            ring_carrier(powser_ring k (:num)) /\
            (poly_const k (ring_mul k (ring_of_num k 3) a6):(num->num)->A) IN
            ring_carrier(powser_ring k (:num)) /\
            ec_fglw_slope k a1 a2 a3 a4 a6 IN
            ring_carrier(powser_ring k (:num)) /\
            ec_fglw_slope k a1 a2 a3 a4 a6 monomial_1 = ring_0 k /\
            powser_compose k (ec_wgen k a1 a2 a3 a4 a6) (poly_var k 0) IN
            ring_carrier(powser_ring k (:num)) /\
            powser_compose k (ec_wgen k a1 a2 a3 a4 a6) (poly_var k 0)
              monomial_1 = ring_0 k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FGG_SLOPE; FGG_W0] THEN
  ASM_SIMP_TAC[POWSER_VAR_UNIV; POWSER_CONST; RING_MUL; RING_OF_NUM]);;

let FGG_ICEPT = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ec_fglw_icept k a1 a2 a3 a4 a6 IN
            ring_carrier(powser_ring k (:num)) /\
            ec_fglw_icept k a1 a2 a3 a4 a6 monomial_1 = ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                       STRIP_ASSUME_TAC(MATCH_MP FGG_ATOMS th)) THEN
  REWRITE_TAC[ec_fglw_icept] THEN CONJ_TAC THENL
   [RING_CARRIER_TAC; ALL_TAC] THEN
  FGG_CONST_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[POLY_VAR_MONOMIAL_1; RING_MUL_LZERO; RING_SUB_RZERO; RING_0]);;

let FGG_LEAD = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ec_fglw_lead k a1 a2 a3 a4 a6 IN
            ring_carrier(powser_ring k (:num)) /\
            ec_fglw_lead k a1 a2 a3 a4 a6 monomial_1 = ring_1 k /\
            ring_unit (powser_ring k (:num)) (ec_fglw_lead k a1 a2 a3 a4 a6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                       STRIP_ASSUME_TAC(MATCH_MP FGG_ATOMS th)) THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ec_fglw_lead] THEN RING_CARRIER_TAC;
    REWRITE_TAC[ec_fglw_lead] THEN FGG_CONST_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FGG_POLY_CONST_1] THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_0; RING_1];
    SIMP_TAC[RING_UNIT_POWSER_RING; RING_UNIT_1]]);;

let FGG_THIRD = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ec_fglw_third k a1 a2 a3 a4 a6 IN
            ring_carrier(powser_ring k (:num)) /\
            ec_fglw_third k a1 a2 a3 a4 a6 monomial_1 = ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                       STRIP_ASSUME_TAC(MATCH_MP FGG_ATOMS th) THEN
                       STRIP_ASSUME_TAC(MATCH_MP FGG_ICEPT th) THEN
                       STRIP_ASSUME_TAC(MATCH_MP FGG_LEAD th)) THEN
  SUBGOAL_THEN
   `ring_inv (powser_ring k (:num)) (ec_fglw_lead k a1 a2 a3 a4 a6) IN
    ring_carrier(powser_ring k (:num)) /\
    ring_inv (powser_ring k (:num)) (ec_fglw_lead (k:A ring) a1 a2 a3 a4 a6)
      monomial_1 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV; POWSER_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[ec_fglw_third; ring_div] THEN CONJ_TAC THENL
   [RING_CARRIER_TAC; ALL_TAC] THEN
  FGG_CONST_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FGG_POLY_CONST_1; POLY_VAR_MONOMIAL_1] THEN
  ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_RZERO; RING_MUL_LZERO;
               RING_ADD_RZERO; RING_ADD_LZERO; RING_NEG_0; RING_SUB_RZERO;
               RING_0; RING_1; RING_MUL; RING_OF_NUM]);;

let FGG_FINV_DENOM = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ring_unit (powser_ring k (:1))
             (ring_sub (powser_ring k (:1)) (ring_1 (powser_ring k (:1)))
               (ring_add (powser_ring k (:1))
                 (ring_mul (powser_ring k (:1)) (poly_const k a1)
                           (poly_var k one))
                 (ring_mul (powser_ring k (:1)) (poly_const k a3)
                           (ec_wgen k a1 a2 a3 a4 a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(poly_const k a1:(1->num)->A) IN ring_carrier(powser_ring k (:1)) /\
    (poly_const k a3:(1->num)->A) IN ring_carrier(powser_ring k (:1)) /\
    poly_var k one IN ring_carrier(powser_ring (k:A ring) (:1)) /\
    ec_wgen k a1 a2 a3 a4 a6 IN ring_carrier(powser_ring k (:1)) /\
    ec_wgen (k:A ring) a1 a2 a3 a4 a6 monomial_1 = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR_UNIV; EC_WGEN_IN_CARRIER;
                 FGG_WGEN_1];
    ALL_TAC] THEN
  REWRITE_TAC[RING_UNIT_POWSER_RING] THEN CONJ_TAC THENL
   [RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[RING_UNIT_1]
   `!x:A. x = ring_1 k ==> ring_unit k x`) THEN
  FGG_CONST_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FGG_POLY_CONST_1; POLY_VAR_MONOMIAL_1] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_SUB_RZERO; RING_0;
               RING_1]);;

let FGG_FINV = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ec_finv k a1 a2 a3 a4 a6 IN ring_carrier(powser_ring k (:1)) /\
            ec_finv k a1 a2 a3 a4 a6 monomial_1 = ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
               ASSUME_TAC(MATCH_MP RING_UNIT_IN_CARRIER
                            (MATCH_MP FGG_FINV_DENOM th))) THEN
  SUBGOAL_THEN
   `poly_var k one IN ring_carrier(powser_ring (k:A ring) (:1))`
  ASSUME_TAC THENL [REWRITE_TAC[POWSER_VAR_UNIV]; ALL_TAC] THEN
  REWRITE_TAC[ec_finv] THEN CONJ_TAC THENL
   [RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  W(fun (asl,w) ->
    let u = rand(rator(lhand w)) in
    SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,
                   mk_comb(u,`monomial_1:1->num`)),`ring_carrier(k:A ring)`))
    ASSUME_TAC THENL
     [MATCH_MP_TAC POWSER_MONOMIAL_IN_CARRIER THEN
      EXISTS_TAC `(:1)` THEN RING_CARRIER_TAC;
      ALL_TAC]) THEN
  FGG_CONST_TAC THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[POLY_VAR_MONOMIAL_1] THEN
  ASM_SIMP_TAC[RING_NEG_0; RING_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* The formal inverse and the formal group law commute with ring             *)
(* homomorphisms (coefficientwise).                                          *)
(* ------------------------------------------------------------------------- *)

let FGG_DIV_HOM = prove
 (`!R1 R2 (h:A->B) (s:V->bool) x y.
        ring_homomorphism(R1,R2) h /\
        x IN ring_carrier(powser_ring R1 s) /\
        ring_unit (powser_ring R1 s) y
        ==> h o ring_div (powser_ring R1 s) x y =
            ring_div (powser_ring R2 s) (h o x) (h o y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `s:V->bool`]
    RING_HOMOMORPHISM_POWSER_RINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(BETA_RULE(SPECL
   [`x:(V->num)->A`; `ring_inv (powser_ring R1 s) (y:(V->num)->A)`]
   (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(powser_ring R1 s,powser_ring R2 s)
                       (\p:(V->num)->A. (h:A->B) o p)`)))) THEN
  MP_TAC(BETA_RULE(SPEC `y:(V->num)->A`
   (MATCH_MP RING_HOMOMORPHISM_INV (ASSUME
     `ring_homomorphism(powser_ring R1 s,powser_ring R2 s)
                       (\p:(V->num)->A. (h:A->B) o p)`)))) THEN
  ASM_SIMP_TAC[RING_INV]);;

let FGG_SLOPE_HOM = prove
 (`!R1 R2 (h:A->B) a1 a2 a3 a4 a6.
        ring_homomorphism(R1,R2) h /\
        a1 IN ring_carrier R1 /\ a2 IN ring_carrier R1 /\
        a3 IN ring_carrier R1 /\ a4 IN ring_carrier R1 /\
        a6 IN ring_carrier R1
        ==> h o ec_fglw_slope R1 a1 a2 a3 a4 a6 =
            ec_fglw_slope R2 (h a1) (h a2) (h a3) (h a4) (h a6)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_fglw_slope; FUN_EQ_THM; o_THM] THEN
  X_GEN_TAC `m:num->num` THEN COND_CASES_TAC THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
               (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)] THEN
  MP_TAC(SPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                `a3:A`; `a4:A`; `a6:A`] EC_WGEN_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COEFF; o_THM]);;

let FGG_COMPOSE_VAR_HOM = prove
 (`!R1 R2 (h:A->B) a1 a2 a3 a4 a6 (v:V).
        ring_homomorphism(R1,R2) h /\
        a1 IN ring_carrier R1 /\ a2 IN ring_carrier R1 /\
        a3 IN ring_carrier R1 /\ a4 IN ring_carrier R1 /\
        a6 IN ring_carrier R1
        ==> h o powser_compose R1 (ec_wgen R1 a1 a2 a3 a4 a6)
                                  (poly_var R1 v) =
            powser_compose R2
              (ec_wgen R2 (h a1) (h a2) (h a3) (h a4) (h a6))
              (poly_var R2 v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`;
                 `ec_wgen (R1:A ring) a1 a2 a3 a4 a6`;
                 `poly_var (R1:A ring) (v:V)`] FGC_HOM_COMPOSE) THEN
  ASM_SIMP_TAC[FGG_WGEN_POWERSERIES; POWSER_VAR_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                `a3:A`; `a4:A`; `a6:A`] EC_WGEN_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATCH_MP POLY_COMPOSE_HOMOMORPHISM_VAR
               (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)]);;

let EC_FGLW_HOM = prove
 (`!R1 R2 (h:A->B) a1 a2 a3 a4 a6.
        ring_homomorphism(R1,R2) h /\
        a1 IN ring_carrier R1 /\ a2 IN ring_carrier R1 /\
        a3 IN ring_carrier R1 /\ a4 IN ring_carrier R1 /\
        a6 IN ring_carrier R1
        ==> h o ec_finv R1 a1 a2 a3 a4 a6 =
            ec_finv R2 (h a1) (h a2) (h a3) (h a4) (h a6) /\
            h o ec_fglw R1 a1 a2 a3 a4 a6 =
            ec_fglw R2 (h a1) (h a2) (h a3) (h a4) (h a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `(:num)`]
    RING_HOMOMORPHISM_POWSER_RINGS) THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `(:1)`]
    RING_HOMOMORPHISM_POWSER_RINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier R1 /\ a2 IN ring_carrier R1 /\
    a3 IN ring_carrier R1 /\ a4 IN ring_carrier R1 /\ a6 IN ring_carrier R1`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP FGG_ATOMS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP FGG_ICEPT th) THEN
    STRIP_ASSUME_TAC(MATCH_MP FGG_LEAD th) THEN
    STRIP_ASSUME_TAC(MATCH_MP FGG_THIRD th) THEN
    STRIP_ASSUME_TAC(MATCH_MP FGG_FINV th) THEN
    ASSUME_TAC(MATCH_MP FGG_FINV_DENOM th) THEN
    ASSUME_TAC(MATCH_MP EC_WGEN_IN_CARRIER th)) THEN
  SUBGOAL_THEN
   `(poly_const R1 a1:(1->num)->A) IN ring_carrier(powser_ring R1 (:1)) /\
    (poly_const R1 a3:(1->num)->A) IN ring_carrier(powser_ring R1 (:1)) /\
    poly_var R1 one IN ring_carrier(powser_ring (R1:A ring) (:1)) /\
    ring_inv (powser_ring R1 (:num)) (ec_fglw_lead R1 a1 a2 a3 a4 a6) IN
    ring_carrier(powser_ring (R1:A ring) (:num))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR_UNIV; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B)(ring_mul R1 (ring_of_num R1 2) a4) =
    ring_mul R2 (ring_of_num R2 2) (h a4) /\
    h(ring_mul R1 (ring_of_num R1 3) a6) =
    ring_mul R2 (ring_of_num R2 3) (h a6)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`);
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
                  (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`);
                 RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h o poly_var R1 0 = poly_var R2 0 /\
    h o poly_var R1 1 = poly_var R2 1 /\
    h o poly_var R1 one = poly_var R2 one /\
    h o (poly_const R1 a1:(num->num)->A) = poly_const R2 ((h:A->B) a1) /\
    h o (poly_const R1 a2:(num->num)->A) = poly_const R2 (h a2) /\
    h o (poly_const R1 a3:(num->num)->A) = poly_const R2 (h a3) /\
    h o (poly_const R1 a4:(num->num)->A) = poly_const R2 (h a4) /\
    h o (poly_const R1 a6:(num->num)->A) = poly_const R2 (h a6) /\
    h o (poly_const R1 a1:(1->num)->A) = poly_const R2 (h a1) /\
    h o (poly_const R1 a3:(1->num)->A) = poly_const R2 (h a3) /\
    h o (poly_const R1 (ring_mul R1 (ring_of_num R1 2) a4):(num->num)->A) =
    poly_const R2 (ring_mul R2 (ring_of_num R2 2) (h a4)) /\
    h o (poly_const R1 (ring_mul R1 (ring_of_num R1 3) a6):(num->num)->A) =
    poly_const R2 (ring_mul R2 (ring_of_num R2 3) (h a6))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`]
                   POLY_COMPOSE_HOMOMORPHISM_CONST;
                 ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`]
                   POLY_COMPOSE_HOMOMORPHISM_VAR;
                 RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                `a3:A`; `a4:A`; `a6:A`] FGG_SLOPE_HOM) THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `0`] FGG_COMPOSE_VAR_HOM) THEN
  MP_TAC(SPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                `a3:A`; `a4:A`; `a6:A`] EC_WGEN_HOM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `h o ec_fglw_icept R1 a1 a2 a3 a4 a6 =
    ec_fglw_icept R2 ((h:A->B) a1) (h a2) (h a3) (h a4) (h a6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_fglw_icept] THEN
    FGC_PUSH_TAC (ASSUME
     `ring_homomorphism(powser_ring R1 (:num),powser_ring R2 (:num))
                       (\p. (h:A->B) o p)`) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h o ec_fglw_lead R1 a1 a2 a3 a4 a6 =
    ec_fglw_lead R2 ((h:A->B) a1) (h a2) (h a3) (h a4) (h a6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_fglw_lead] THEN
    FGC_PUSH_TAC (ASSUME
     `ring_homomorphism(powser_ring R1 (:num),powser_ring R2 (:num))
                       (\p. (h:A->B) o p)`) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h o ring_inv (powser_ring R1 (:num)) (ec_fglw_lead R1 a1 a2 a3 a4 a6) =
    ring_inv (powser_ring R2 (:num))
             (ec_fglw_lead R2 ((h:A->B) a1) (h a2) (h a3) (h a4) (h a6))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `ec_fglw_lead R1 a1 a2 a3 a4 (a6:A)`
      (MATCH_MP RING_HOMOMORPHISM_INV (ASSUME
        `ring_homomorphism(powser_ring R1 (:num),powser_ring R2 (:num))
                          (\p. (h:A->B) o p)`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h o ec_fglw_third R1 a1 a2 a3 a4 a6 =
    ec_fglw_third R2 ((h:A->B) a1) (h a2) (h a3) (h a4) (h a6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_fglw_third; ring_div] THEN
    FGC_PUSH_TAC (ASSUME
     `ring_homomorphism(powser_ring R1 (:num),powser_ring R2 (:num))
                       (\p. (h:A->B) o p)`) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h o ec_finv R1 a1 a2 a3 a4 a6 =
    ec_finv R2 ((h:A->B) a1) (h a2) (h a3) (h a4) (h a6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_finv] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FGG_DIV_HOM o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THEN
    FGC_PUSH_TAC (ASSUME
     `ring_homomorphism(powser_ring R1 (:1),powser_ring R2 (:1))
                       (\p. (h:A->B) o p)`) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_fglw] THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`;
                 `ec_finv (R1:A ring) a1 a2 a3 a4 a6`;
                 `ec_fglw_third (R1:A ring) a1 a2 a3 a4 a6`]
    FGC_HOM_COMPOSE) THEN
  ASM_REWRITE_TAC[RING_POWERSERIES]);;

(* ------------------------------------------------------------------------- *)
(* For a1 = a3 = 0 the general law is the law ec_fgl of formalgroup.ml.      *)
(* ------------------------------------------------------------------------- *)

let FGG_POLY_CONST_0 = prove
 (`!(k:A ring).
        (poly_const k (ring_0 k):(V->num)->A) = ring_0 (powser_ring k (:V))`,
  REWRITE_TAC[POLY_CONST_0; POWSER_RING]);;

let FGG_WGFORM_SHORT = prove
 (`!(R:B ring) a b c t w.
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        t IN ring_carrier R /\ w IN ring_carrier R
        ==> ec_wgform R (ring_0 R) a (ring_0 R) b c t w =
            ec_tsform R a b c t w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_wgform; ec_tsform] THEN RING_TAC);;

let FGG_WGEN_ITER_SHORT = prove
 (`!(k:A ring) a b c n.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_wgen_iter k (ring_0 k) a (ring_0 k) b c n =
            ec_wser_iter k a b c n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ec_wgen_iter; ec_wser_iter] THEN
  REWRITE_TAC[FGG_POLY_CONST_0] THEN MATCH_MP_TAC FGG_WGFORM_SHORT THEN
  ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR_UNIV; SVW_ITER_IN_CARRIER]);;

let FGG_WGEN_SHORT = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_wgen k (ring_0 k) a (ring_0 k) b c = ec_wser k a b c`,
  SIMP_TAC[ec_wgen; ec_wser; FGG_WGEN_ITER_SHORT]);;

let FGG_PARTS_SHORT = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_fglw_slope k (ring_0 k) a (ring_0 k) b c =
            ec_fgl_slope k a b c /\
            ec_fglw_icept k (ring_0 k) a (ring_0 k) b c =
            ec_fgl_icept k a b c /\
            ec_fglw_lead k (ring_0 k) a (ring_0 k) b c =
            ec_fgl_lead k a b c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ec_fglw_slope; ec_fgl_slope; FGG_WGEN_SHORT];
    DISCH_TAC THEN
    ASM_SIMP_TAC[ec_fglw_icept; ec_fgl_icept; ec_fglw_lead; ec_fgl_lead;
                 FGG_WGEN_SHORT]]);;

let FGG_FINV_SHORT = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_finv k (ring_0 k) a (ring_0 k) b c =
            ring_neg (powser_ring k (:1)) (poly_var k one)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_wgen (k:A ring) (ring_0 k) a (ring_0 k) b c IN
    ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_WGEN_IN_CARRIER THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  REWRITE_TAC[ec_finv; FGG_POLY_CONST_0] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; POWSER_VAR_UNIV; RING_ADD_LZERO;
               RING_SUB_RZERO; RING_0; RING_1; RING_DIV_1; RING_NEG]);;

let FGG_COMPOSE_NEG_VAR = prove
 (`!(k:A ring) (g:(V->num)->A).
        g IN ring_carrier(powser_ring k (:V)) /\ g monomial_1 = ring_0 k
        ==> powser_compose k (ring_neg (powser_ring k (:1)) (poly_var k one))
                           g =
            ring_neg (powser_ring k (:V)) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:(V->num)->A`; `(:V)`]
    POWSER_COMPOSE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `poly_var k one:(1->num)->A` o
             MATCH_MP RING_HOMOMORPHISM_NEG) THEN
  ASM_SIMP_TAC[POWSER_VAR_UNIV; POWSER_COMPOSE_VAR]);;

let FGG_NUMER_SHORT = prove
 (`!(R:B ring) l n a b2 c3.
        l IN ring_carrier R /\ n IN ring_carrier R /\
        a IN ring_carrier R /\ b2 IN ring_carrier R /\ c3 IN ring_carrier R
        ==> ring_add R (ring_mul R (ring_0 R) l)
             (ring_add R (ring_mul R (ring_0 R) (ring_pow R l 2))
               (ring_add R (ring_mul R a n)
                 (ring_add R (ring_mul R b2 (ring_mul R l n))
                   (ring_mul R c3 (ring_mul R (ring_pow R l 2) n))))) =
            ring_mul R n
             (ring_add R a
               (ring_add R (ring_mul R b2 l)
                           (ring_mul R c3 (ring_pow R l 2))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let FGG_NEG_THIRD = prove
 (`!(R:B ring) s q.
        s IN ring_carrier R /\ q IN ring_carrier R
        ==> ring_neg R (ring_sub R (ring_neg R s) q) = ring_add R s q`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_FGLW_SHORT = prove
 (`!(k:A ring) a b c.
        integral_domain k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_wgen k (ring_0 k) a (ring_0 k) b c = ec_wser k a b c /\
            ec_fglw k (ring_0 k) a (ring_0 k) b c = ec_fgl k a b c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[FGG_WGEN_SHORT] THEN
  SUBGOAL_THEN
   `(ring_0 k:A) IN ring_carrier k /\ a IN ring_carrier k /\
    ring_0 k IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k`
  MP_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP FGG_ATOMS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP FGG_ICEPT th) THEN
    STRIP_ASSUME_TAC(MATCH_MP FGG_LEAD th) THEN
    STRIP_ASSUME_TAC(MATCH_MP FGG_THIRD th)) THEN
  ASM_SIMP_TAC[ec_fglw; FGG_FINV_SHORT; FGG_COMPOSE_NEG_VAR] THEN
  REWRITE_TAC[ec_fglw_third; ec_fgl; ec_fgl_next; FGG_POLY_CONST_0] THEN
  MP_TAC(ISPECL
   [`powser_ring (k:A ring) (:num)`;
    `ec_fglw_slope (k:A ring) (ring_0 k) a (ring_0 k) b c`;
    `ec_fglw_icept (k:A ring) (ring_0 k) a (ring_0 k) b c`;
    `poly_const k a:(num->num)->A`;
    `poly_const k (ring_mul k (ring_of_num k 2) b):(num->num)->A`;
    `poly_const k (ring_mul k (ring_of_num k 3) c):(num->num)->A`]
   FGG_NUMER_SHORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FGG_NEG_THIRD o lhand o snd) THEN
  ANTS_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FGG_PARTS_SHORT]);;

(* ------------------------------------------------------------------------- *)
(* The inertia shape at a supersingular prime.                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* SSH part 1: elementary facts. Two maps with the same fibres on s have     *)
(* images of the same size; commutators lie in the kernel of a map to an     *)
(* abelian group; the first vector of a basis of E[n], n >= 2, is not O.     *)
(* ------------------------------------------------------------------------- *)

let SSH_CARD_IMAGE_EQ = prove
 (`!(f:A->B) (g:A->C) s.
        FINITE(IMAGE f s) /\
        (!x y. x IN s /\ y IN s ==> (f x = f y <=> g x = g y))
        ==> FINITE(IMAGE g s) /\ CARD(IMAGE g s) = CARD(IMAGE f s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `G = \z:B. (g:A->C)(@x. x IN s /\ (f:A->B) x = z)` THEN
  SUBGOAL_THEN `!y:A. y IN s ==> (G:B->C)((f:A->B) y) = (g:A->C) y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(@x. x IN s /\ (f:A->B) x = f y) IN s /\
      f(@x. x IN s /\ (f:A->B) x = f y) = f y`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (g:A->C) s = IMAGE (G:B->C) (IMAGE (f:A->B) s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let SSH_COMMUTATOR_KERNEL = prove
 (`!(H:A group) (U:B group) th a b.
        group_homomorphism(H,U) th /\ abelian_group U /\
        a IN group_carrier H /\ b IN group_carrier H
        ==> group_mul H (group_mul H (group_mul H a b) (group_inv H a))
                      (group_inv H b) IN group_kernel(H,U) th`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
    MATCH_MP GROUP_HOMOMORPHISM_MUL th;
    MATCH_MP GROUP_HOMOMORPHISM_INV th]) THEN
  SUBGOAL_THEN
   `(th:A->B) a IN group_carrier U /\ th b IN group_carrier U`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul U ((th:A->B) a) (th b) = group_mul U (th b) (th a)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(GROUP_RULE
     `!G x y:B. x IN group_carrier G /\ y IN group_carrier G
                ==> group_mul G (group_mul G (group_mul G y x)
                                             (group_inv G x))
                                (group_inv G y) = group_id G`) THEN
    ASM_REWRITE_TAC[]]);;

let SSH_BASIS_NONZERO = prove
 (`!f a1 a2 a3 a4 a6 n P Q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\ 2 <= n
        ==> ~(P = NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_id(ec_group(f,a1,a2,a3,a4,a6)) = NONE:(A#A)option`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP_CURVE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
    GRB_TORSION_BASIS_INJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `0`; `1`; `0`] o last o CONJUNCTS) THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  UNDISCH_TAC `group_id(ec_group(f,a1,a2,a3,a4,a6)) = NONE:(A#A)option` THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[SYM th; GROUP_POW_ID]) THEN
  UNDISCH_TAC `2 <= n` THEN ARITH_TAC);;

let SSH_VUNIT = prove
 (`!(k:A ring) v m u.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ring_unit (subring_generated k v) u
        ==> u IN v /\ ~(u IN m) /\ ~(u = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_unit (subring_generated k v) (u:A)` THEN
  ASM_REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
    UNDISCH_TAC `ring_mul k u w = ring_1 (k:A ring)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul k (ring_0 k) w = ring_1 (k:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL]]);;

(* ------------------------------------------------------------------------- *)
(* SSH part 2: the n-torsion field. A finite Galois subfield l of k that     *)
(* contains the coordinates of E[n] and is fixed by every element of the     *)
(* Galois group acting trivially on E[n] (the elements of a finite Galois    *)
(* subfield e0 containing the coordinates, GXA_GALOIS_COORDS, fixed by that  *)
(* normal subgroup: GPD_FIXED_SUBFIELD_GALOIS).                              *)
(* ------------------------------------------------------------------------- *)

let SSH_TORSION_FIELD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ~(n = 0)
        ==> ?l. l IN finite_galois_subfields
                      (subfield_generated k {},k) I /\
                (!x y. SOME(x,y) IN
                       ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) n
                       ==> x IN l /\ y IN l) /\
                (!g z. g IN group_carrier
                             (galois_group(subfield_generated k {},
                                           k) I) /\
                       (!R. R IN ec_tors (k,ring_of_int k A1,
                                          ring_of_int k A2,ring_of_int k A3,
                                          ring_of_int k A4,ring_of_int k A6) n
                            ==> ec_map g R = R) /\
                       z IN l
                       ==> g z = z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `n:num`] GXA_GALOIS_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  ABBREV_TAC `tt = ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6) n` THEN
  SUBGOAL_THEN
   `!g R. g IN group_carrier G /\ R IN tt ==> ec_map (g:A->A) R IN tt`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                   `I:A->A`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `g:A->A`]
      EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `R:(A#A)option`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f g. f IN group_carrier G /\ g IN group_carrier G
           ==> (f:A->A) o g IN group_carrier G) /\
    (!f. f IN group_carrier G ==> inverse(f:A->A) IN group_carrier G) /\
    (!f. f IN group_carrier G
         ==> (f:A->A) o inverse f = I /\ inverse f o f = I)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    SIMP_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE] THEN
    MESON_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES_o];
    ALL_TAC] THEN
  ABBREV_TAC
   `ts = {g | g IN group_carrier G /\
              !R. R IN tt ==> ec_map (g:A->A) R = R}` THEN
  SUBGOAL_THEN
   `!g. g IN ts <=>
        g IN group_carrier G /\ !R. R IN tt ==> ec_map (g:A->A) R = R`
  (LABEL_TAC "tsiff") THENL
   [EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  EXISTS_TAC `{z | z IN e0 /\ !g. g IN ts ==> (g:A->A) z = z}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPD_FIXED_SUBFIELD_GALOIS THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f:A->A`; `g:A->A`] THEN STRIP_TAC THEN
    EXISTS_TAC `inverse (f:A->A) o (g:A->A) o f` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
      REWRITE_TAC[SLN_EC_MAP_O] THEN
      SUBGOAL_THEN
       `ec_map (g:A->A) (ec_map (f:A->A) (R:(A#A)option)) = ec_map f R`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM SLN_EC_MAP_O] THEN ASM_SIMP_TAC[GRA_EC_MAP_I];
      REWRITE_TAC[o_ASSOC] THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GSYM o_ASSOC] THEN ASM_SIMP_TAC[I_O_ID]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `(x:A) IN e0 /\ (y:A) IN e0` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x:A,y:A)`) THEN
    ASM_REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `z:A`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "tsiff" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* SSH part 3: rho_{E,n} through the torsion field. Two elements of the      *)
(* Galois group have the same image under rho iff they agree on l, for l as  *)
(* in SSH_TORSION_FIELD (EC_GALOIS_REP_HOMOMORPHISM, EC_GALOIS_REP_KERNEL).  *)
(* ------------------------------------------------------------------------- *)

let SSH_REP_RES = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n P Q l g1 g2.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ~(n = 0) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) n (P,Q) /\
        (!x y. SOME(x,y) IN
               ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) n
               ==> x IN l /\ y IN l) /\
        (!g z. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               (!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) n
                    ==> ec_map g R = R) /\
               z IN l
               ==> g z = z) /\
        g1 IN group_carrier
               (galois_group(subfield_generated k {},k) I) /\
        g2 IN group_carrier
               (galois_group(subfield_generated k {},k) I)
        ==> (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) n (P,Q) g1 =
             ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) n (P,Q) g2 <=>
             !z. z IN l ==> g1 z = g2 z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "coords")
     (CONJUNCTS_THEN2 (LABEL_TAC "fix") STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let th' = GEN_REWRITE_RULE I [ec_torsion_basis] th in
    ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `n:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  ABBREV_TAC `tt = ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6) n` THEN
  ABBREV_TAC `rho = ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int (k:A ring) A6) n
                                  (P:(A#A)option,Q)` THEN
  SUBGOAL_THEN
   `(!f g. f IN group_carrier G /\ g IN group_carrier G
           ==> (f:A->A) o g IN group_carrier G) /\
    (!f. f IN group_carrier G ==> inverse(f:A->A) IN group_carrier G) /\
    (!f z. f IN group_carrier G ==> (f:A->A) (inverse f z) = z)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    SIMP_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE] THEN
    MESON_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `inverse (g1:A->A) o (g2:A->A) IN group_carrier G`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(rho:(A->A)->int^2^2) (inverse g1 o (g2:A->A)) =
      ring_matrix_1 (integer_mod_ring n)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `inverse (g1:A->A) o (g2:A->A) = group_mul G (group_inv G g1) g2`
      SUBST1_TAC THENL
       [EXPAND_TAC "G" THEN REWRITE_TAC[CONJUNCT2 GALOIS_GROUP]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_INV;
        MATCH_MP GROUP_HOMOMORPHISM_MUL th;
        MATCH_MP GROUP_HOMOMORPHISM_INV th]) THEN
      REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      MATCH_MP_TAC GROUP_MUL_LINV THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `n:num`; `P:(A#A)option`;
                   `Q:(A#A)option`; `inverse (g1:A->A) o (g2:A->A)`]
      EC_GALOIS_REP_KERNEL) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    USE_THEN "fix"
     (MP_TAC o SPECL [`inverse (g1:A->A) o (g2:A->A)`; `z:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[o_THM]] THEN
    DISCH_THEN(MP_TAC o AP_TERM `g1:A->A`) THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `!R. R IN tt ==> ec_map (g1:A->A) R = ec_map g2 R`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
      USE_THEN "coords" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      ASM_SIMP_TAC[option_INJ; PAIR_EQ];
      ALL_TAC] THEN
    EXPAND_TAC "rho" THEN REWRITE_TAC[ec_galois_rep] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* SSH part 4: the restriction of the inertia group at (v,m) to a finite     *)
(* Galois subfield l is the inertia group of l at P = m cap O_l              *)
(* (QBAR_INERTIA_GROUP_RESTRICTION), with e(P) elements                      *)
(* (NUMBER_FIELD_DECOMPOSITION_GROUP), and the relative index over the prime *)
(* field is the absolute one (NUMBER_FIELD_RAMIFICATION_INDEX_TOWER: Q is    *)
(* unramified over Z, as in GPD_FIXED_SUBFIELD_UNRAMIFIED).                  *)
(* ------------------------------------------------------------------------- *)

let SSH_INERTIA_CARD = prove
 (`!(k:A ring) p v m l.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        l IN finite_galois_subfields(subfield_generated k {},k) I
        ==> FINITE(IMAGE (\f x. if x IN l then f x else x)
                     (group_carrier
                       (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m))) /\
            CARD(IMAGE (\f x. if x IN l then f x else x)
                   (group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m))) =
            ramification_index
             (integer_ring,ring_of_integers(subfield_generated k l))
             (ring_of_int(subfield_generated k l))
             (m INTER ring_carrier(ring_of_integers(subfield_generated k l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `l:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `l:A->bool`]
    QBAR_INERTIA_GROUP_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `P = m INTER ring_carrier(ring_of_integers
                              (subfield_generated k (l:A->bool)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `group_carrier(galois_group(subfield_generated k {},
                                 subfield_generated k l) (I:A->A))` THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    REWRITE_TAC[inertia_group] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated k {}:A ring) /\
    ring_homomorphism(subfield_generated k {},subfield_generated k l)
                     (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
      check (fun th -> can (term_match [] `finite_extension(a,b) (h:A->A)`)
                        (concl th))) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated k l)) (P:A->bool) /\
    ~(P = {ring_0(subfield_generated k l):A})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k {}:A ring`;
                 `subfield_generated k l:A ring`; `I:A->A`; `P:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k l:A ring`; `p0:A->bool`; `P:A->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`subfield_generated k {}:A ring`;
                 `subfield_generated k l:A ring`; `I:A->A`; `p0:A->bool`;
                 `P:A->bool`] NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k {}:A ring`; `p0:A->bool`;
                 `p:num`] NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD; PRIME_SUBFIELD_SUBFIELD_GENERATED]
  THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k {}:A ring`;
                   `subfield_generated k l:A ring`; `I:A->A`; `p0:A->bool`;
                   `P:A->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM RING_OF_INT_OF_NUM;
                RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[INT_DIVIDES_REFL];
      MP_TAC(ISPECL [`subfield_generated k (l:A->bool)`; `&p:int`]
        RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED]];
    DISCH_THEN(SUBST1_TAC o MATCH_MP GPD_MULT_LE_1) THEN
    REWRITE_TAC[MULT_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* SSH part 5: p^2 - 1 divides e(P) for P = m cap O_l, l a finite Galois     *)
(* subfield containing the coordinates of a nonzero p-torsion point (x,y)    *)
(* at a good supersingular prime p: x^((p^2-1)/2) p and y^2 / x^3 are units  *)
(* of v (EC_SUPERSINGULAR_TORSION_VALUATION), so n v_P(x) + e = 0 and        *)
(* 2 v_P(y) = 3 v_P(x) with p^2 - 1 = 2 n, whence e = (p^2 - 1)(v_P(x) -     *)
(* v_P(y)).                                                                  *)
(* ------------------------------------------------------------------------- *)

let SSH_RAM_DIVIDES = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m l x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p) /\
        valuation_lies_over k (v,m) p /\
        l IN finite_galois_subfields(subfield_generated k {},k) I /\
        x IN l /\ y IN l /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p
        ==> (p EXP 2 - 1) divides
            ramification_index
             (integer_ring,ring_of_integers(subfield_generated k l))
             (ring_of_int(subfield_generated k l))
             (m INTER ring_carrier(ring_of_integers(subfield_generated k l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
    EC_SUPERSINGULAR_TORSION_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `p EXP 2 - 1 = 2 * ((p EXP 2 - 1) DIV 2) /\
    ~((p EXP 2 - 1) DIV 2 = 0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ODD p /\ 2 <= p` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_ODD; PRIME_GE_2]; ALL_TAC] THEN
    SUBGOAL_THEN `2 EXP 2 <= p EXP 2` MP_TAC THENL
     [ASM_REWRITE_TAC[EXP_MONO_LE]; ALL_TAC] THEN
    CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN DISCH_TAC THEN
    SUBGOAL_THEN `EVEN(p EXP 2 - 1)` MP_TAC THENL
     [REWRITE_TAC[EVEN_SUB; GSYM NOT_ODD; ODD_EXP] THEN
      ASM_REWRITE_TAC[ARITH];
      ALL_TAC] THEN
    REWRITE_TAC[EVEN_EXISTS] THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
    ASM_SIMP_TAC[DIV_MULT; ARITH_EQ] THEN
    UNDISCH_TAC `4 <= p EXP 2` THEN UNDISCH_TAC `p EXP 2 - 1 = 2 * j` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `n = (p EXP 2 - 1) DIV 2` THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_mul k (ring_pow k x n) (ring_of_num k p):A`] SSH_VUNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_div k (ring_pow k y 2) (ring_pow k x 3):A`] SSH_VUNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM; ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = ring_0 k) /\ ~(y:A = ring_0 k)` STRIP_ASSUME_TAC
  THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC
       `~(ring_mul k (ring_pow k x n) (ring_of_num k p) = ring_0 (k:A ring))`;
      UNDISCH_TAC
       `~(ring_div k (ring_pow k y 2) (ring_pow k x 3) = ring_0 (k:A ring))`]
    THEN ASM_SIMP_TAC[RING_POW_ZERO; RING_MUL_LZERO; RING_OF_NUM; ring_div;
                      RING_INV; RING_POW; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `l:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `l:A->bool`]
    ASM_NF_INT_FACTS) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_pow k x 3 IN (l:A->bool) /\ ~(ring_pow k x 3 = ring_0 k) /\
    ring_pow k y 2 IN l /\ ~(ring_pow k y 2 = ring_0 k) /\
    ring_pow k x n IN l /\ ~(ring_pow k x n = ring_0 k) /\
    ring_of_num k p IN l /\ ~(ring_of_num k p = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBFIELD_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; IN_SUBRING_NUM;
                 SUBFIELD_IMP_SUBRING_OF; RING_OF_NUM_EQ_0] THEN
    ASM_SMT_TAC[DIVIDES_ZERO; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k x n) (ring_of_num k p) IN (l:A->bool) /\
    ring_div k (ring_pow k y 2) (ring_pow k x 3) IN l`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (subfield_generated k l) (ring_pow k y 2) (ring_pow k x 3) =
    ring_div k (ring_pow k y 2) (ring_pow k x 3):A`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_div; CONJUNCT2 SUBFIELD_GENERATED] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated k l))
      (m INTER ring_carrier(ring_of_integers
                              (subfield_generated k (l:A->bool))))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k (l:A->bool)`;
                 `m INTER ring_carrier(ring_of_integers
                                        (subfield_generated k (l:A->bool)))`]
    NF_RESIDUE_CHAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
  ABBREV_TAC
   `vq = dedekind_valuation
         (ring_of_integers(subfield_generated k l),subfield_generated k l)
         I (m INTER ring_carrier(ring_of_integers
                                  (subfield_generated k (l:A->bool))))` THEN
  ABBREV_TAC
   `e = ramification_index
         (integer_ring,ring_of_integers(subfield_generated k l))
         (ring_of_int(subfield_generated k l))
         (m INTER ring_carrier(ring_of_integers
                                (subfield_generated k (l:A->bool))))` THEN
  ABBREV_TAC
   `PL = m INTER ring_carrier(ring_of_integers
                               (subfield_generated k (l:A->bool)))` THEN
  SUBGOAL_THEN
   `!z j. z IN (l:A->bool) /\ ~(z = ring_0 k)
          ==> (vq:A->int)(ring_pow k z j) = &j * vq z`
  (LABEL_TAC "vpow") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated k (l:A->bool)`; `PL:A->bool`;
                   `z:A`; `(vq:A->int) z`; `j:num`] CNT_VAL_POW) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED;
                    RING_POW_SUBFIELD_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(vq:A->int)(ring_mul k (ring_pow k x n) (ring_of_num k p)) =
    &n * vq x + &e`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k (l:A->bool)`; `PL:A->bool`;
                   `ring_pow k x n:A`; `ring_of_num k p:A`;
                   `&n * (vq:A->int) x`; `&e:int`] CNT_VAL_MUL) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(vq:A->int)(ring_div k (ring_pow k y 2) (ring_pow k x 3)) =
    &2 * vq(y:A) - &3 * vq x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k (l:A->bool)`; `PL:A->bool`;
                   `ring_pow k y 2:A`; `ring_pow k x 3:A`;
                   `&2 * (vq:A->int) y`; `&3 * (vq:A->int) x`]
      CNT_VAL_DIV) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN (l:A->bool) /\ z IN v /\ ~(z IN m) /\ ~(z = ring_0 k)
        ==> (vq:A->int) z = &0`
  (LABEL_TAC "unit") THENL
   [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:A->bool`;
                   `z:A`] QBAR_NUMBER_SUBFIELD_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(vq:A->int)(ring_mul k (ring_pow k x n) (ring_of_num k p)) = &0 /\
    vq(ring_div k (ring_pow k y 2) (ring_pow k x 3)) = &0`
  MP_TAC THENL
   [CONJ_TAC THEN REMOVE_THEN "unit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[num_divides; int_divides] THEN
  EXISTS_TAC `(vq:A->int) x - vq y` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY UNDISCH_TAC
   [`&n * (vq:A->int) x + &e = &0`; `&2 * (vq:A->int) y - &3 * vq x = &0`] THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* SSH part 6: the wild part. For any homomorphism rho of the Galois group   *)
(* that is trivial on the elements fixing a finite Galois subfield l, the    *)
(* elements whose restriction to l lies in the wild inertia group of l at    *)
(* P = m cap O_l form a subgroup W containing the commutators of inertia     *)
(* (the tame map of INERTIA_GROUP_TAME_HOMOMORPHISM goes to an abelian group *)
(* with kernel the wild group), and rho maps W to elements of p-power order  *)
(* (INERTIA_GROUP_WILD_PGROUP).                                              *)
(* ------------------------------------------------------------------------- *)

let SSH_WILD = prove
 (`!(k:A ring) p v m l (rho:(A->A)->B) H.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        l IN finite_galois_subfields(subfield_generated k {},k) I /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,H) rho /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I) /\
             (!z. z IN l ==> g z = z)
             ==> rho g = group_id H)
        ==> ?W. W subgroup_of
                galois_group(subfield_generated k {},k) I /\
                (!g g'. g IN group_carrier
                              (inertia_group(subfield_generated k {},k) I
                                (subring_generated k v) m) /\
                        g' IN group_carrier
                              (inertia_group(subfield_generated k {},k) I
                                (subring_generated k v) m)
                        ==> group_mul
                             (galois_group(subfield_generated k {},
                                           k) I)
                             (group_mul
                               (galois_group(subfield_generated k {},k) I)
                               (group_mul
                                 (galois_group(subfield_generated k
                                                {},k) I) g g')
                               (group_inv
                                 (galois_group(subfield_generated k
                                                {},k) I) g))
                             (group_inv
                               (galois_group(subfield_generated k
                                              {},k) I) g') IN W) /\
                (!g. g IN W
                     ==> ?n. group_pow H (rho g) (p EXP n) = group_id H)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "triv"))))))) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `l:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `l:A->bool`]
    ASM_NF_INT_FACTS) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; nf_residue_field] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `l:A->bool`]
    QBAR_INERTIA_GROUP_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated k l))
      (m INTER ring_carrier(ring_of_integers
                              (subfield_generated k (l:A->bool))))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (subfield_generated k l)
      (ring_carrier(ring_of_integers(subfield_generated k l))) =
    ring_of_integers(subfield_generated k l) /\
    (!f. f IN group_carrier(galois_group(subfield_generated k {},
                                         subfield_generated k l) I)
         ==> IMAGE f (ring_carrier(ring_of_integers(subfield_generated k l)))
             SUBSET ring_carrier(ring_of_integers(subfield_generated k l))) /\
    dedekind_domain(ring_of_integers(subfield_generated k l)) /\
    field_of_fractions(ring_of_integers(subfield_generated k l),
                       subfield_generated k l) I /\
    ~(m INTER ring_carrier(ring_of_integers(subfield_generated k l)) =
      {ring_0(ring_of_integers(subfield_generated k (l:A->bool)))}) /\
    ~(m INTER ring_carrier(ring_of_integers(subfield_generated k l)) =
      {ring_0(subfield_generated k (l:A->bool))})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP_RING_OF_INTEGERS] THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; RING_OF_INTEGERS_FRACTION_FIELD;
                 RING_OF_INTEGERS; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `PL = m INTER ring_carrier(ring_of_integers
                               (subfield_generated k (l:A->bool)))` THEN
  ABBREV_TAC `OL = ring_of_integers(subfield_generated k (l:A->bool))` THEN
  MP_TAC(ISPECL [`OL:A ring`; `PL:A->bool`]
    DEDEKIND_PRIME_IDEAL_UNIFORMIZER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k l:A ring`; `OL:A ring`; `PL:A->bool`;
                 `t:A`] INERTIA_GROUP_TAME_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:(A->A)->(A->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k l:A ring`; `OL:A ring`; `PL:A->bool`]
    INERTIA_GROUP_WILD_PGROUP) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[PGROUP_SING] THEN DISCH_TAC THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  ABBREV_TAC
   `GL = galois_group(subfield_generated k {},
                      subfield_generated k l) (I:A->A)` THEN
  ABBREV_TAC `res = \(f:A->A) x. if x IN l then f x else x` THEN
  EXISTS_TAC
   `{g | g IN group_carrier G /\
         (res:(A->A)->A->A) g IN
         group_carrier(inertia_group(subfield_generated k {},
                                     subfield_generated k l) I OL
                        (ideal_pow OL PL 2))}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `GL:(A->A)group` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "GL" THEN REWRITE_TAC[inertia_group] THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `g':A->A`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `(g:A->A) IN group_carrier G /\ (g':A->A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(SET_RULE `!s t x:A. s SUBSET t /\ x IN s ==> x IN t`) THEN
      EXISTS_TAC
       `group_carrier(inertia_group(subfield_generated k {},k) I
                        (ring_of_integers k)
                        (m INTER ring_carrier(ring_of_integers (k:A ring))))`
      THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "G" THEN
      REWRITE_TAC[inertia_group] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
      REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `(res:(A->A)->A->A) g IN
      group_carrier(inertia_group(subfield_generated k {},
                                  subfield_generated k l) I OL PL) /\
      res g' IN
      group_carrier(inertia_group(subfield_generated k {},
                                  subfield_generated k l) I OL PL)`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check
       (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
                  fst(strip_comb(lhs(concl th))) = `IMAGE:((A->A)->(A->A))->
                    ((A->A)->bool)->((A->A)->bool)`)) THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      MATCH_MP GROUP_HOMOMORPHISM_INV th]) o check
      (fun th -> is_comb(concl th) &&
                 rand(concl th) = `res:(A->A)->A->A`)) THEN
    SUBGOAL_THEN
     `group_mul (GL:(A->A)group) =
      group_mul(inertia_group(subfield_generated k {},
                              subfield_generated k l) I OL PL) /\
      group_inv GL =
      group_inv(inertia_group(subfield_generated k {},
                              subfield_generated k l) I OL PL)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [EXPAND_TAC "GL" THEN REWRITE_TAC[INERTIA_GROUP; CONJUNCT2 GALOIS_GROUP];
      ALL_TAC] THEN
    UNDISCH_TAC
     `group_kernel
       (inertia_group(subfield_generated k {},subfield_generated k l)
          I OL PL,
        unit_group(quotient_ring OL PL)) (th:(A->A)->(A->bool)) =
      group_carrier
       (inertia_group(subfield_generated k {},subfield_generated k l)
          (I:A->A) OL (ideal_pow OL PL 2))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SSH_COMMUTATOR_KERNEL THEN
    ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP];
    X_GEN_TAC `g:A->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(res:(A->A)->A->A) g` o check
      (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN EXISTS_TAC `j:num` THEN
    MP_TAC(ISPECL
     [`inertia_group(subfield_generated k {},subfield_generated k l)
         (I:A->A) OL (ideal_pow OL PL 2)`;
      `(res:(A->A)->A->A) g`] GROUP_POW_ELEMENT_ORDER) THEN
    ASM_REWRITE_TAC[INERTIA_GROUP] THEN
    REWRITE_TAC[inertia_group; GROUP_POW_SUBGROUP_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(res:(A->A)->A->A) (group_pow G g (p EXP j)) = I`
    ASSUME_TAC THENL
     [FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th])
        o check (fun th -> is_comb(concl th) &&
                           rand(concl th) = `res:(A->A)->A->A`));
      ALL_TAC] THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)])
      o check (fun th -> is_comb(concl th) &&
                         rand(concl th) = `rho:(A->A)->B`)) THEN
    REMOVE_THEN "triv" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `z:A` o check
      (fun th -> is_eq(concl th) && rhs(concl th) = `I:A->A` &&
                 is_comb(lhs(concl th)) &&
                 rator(lhs(concl th)) = `res:(A->A)->A->A`)) THEN
    EXPAND_TAC "res" THEN ASM_REWRITE_TAC[I_THM]]);;

(* ------------------------------------------------------------------------- *)
(* SSH part 7: the inertia shape at a good supersingular prime.              *)
(* ------------------------------------------------------------------------- *)

let EC_SUPERSINGULAR_INERTIA_SHAPE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q) /\
        valuation_lies_over k (v,m) p
        ==> (?W. W subgroup_of
                 galois_group(subfield_generated k {},k) I /\
                 (!g g'. g IN group_carrier
                               (inertia_group(subfield_generated k {},k) I
                                 (subring_generated k v) m) /\
                         g' IN group_carrier
                               (inertia_group(subfield_generated k {},k) I
                                 (subring_generated k v) m)
                         ==> group_mul
                              (galois_group(subfield_generated k {},
                                            k) I)
                              (group_mul
                                (galois_group(subfield_generated k {},k) I)
                                (group_mul
                                  (galois_group(subfield_generated k
                                                 {},k) I) g g')
                                (group_inv
                                  (galois_group(subfield_generated k
                                                 {},k) I) g))
                              (group_inv
                                (galois_group(subfield_generated k
                                               {},k) I) g') IN W) /\
                 (!g. g IN W
                      ==> ?n. group_pow
                               (general_linear_group (integer_mod_ring p))
                               (ec_galois_rep
                                  (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p (P,Q) g)
                               (p EXP n) =
                              group_id
                               (general_linear_group (integer_mod_ring p)))) /\
            (p EXP 2 - 1) divides
            CARD(IMAGE (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) p (P,Q))
                       (group_carrier
                         (inertia_group(subfield_generated k {},k) I
                           (subring_generated k v) m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)` ASSUME_TAC
  THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&p:int) divides &0)` THEN REWRITE_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_GE_2]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`] SSH_TORSION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "coords") (LABEL_TAC "fix")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g1 g2. g1 IN group_carrier
                   (galois_group(subfield_generated k {},k) I) /\
            g2 IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
            ==> (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p (P,Q) g1 =
                 ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p (P,Q) g2 <=>
                 !z. z IN l ==> g1 z = (g2:A->A) z)`
  (LABEL_TAC "rr") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SSH_REP_RES THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [USE_THEN "coords" ACCEPT_TAC; USE_THEN "fix" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(subfield_generated k {},k) I
                   (subring_generated k v) m) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) (I:A->A))`
  ASSUME_TAC THENL
   [REWRITE_TAC[inertia_group] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SSH_WILD THEN EXISTS_TAC `l:A->bool` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
    USE_THEN "rr" (MP_TAC o SPECL [`g:A->A`; `I:A->A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `galois_group(subfield_generated k {},k) (I:A->A)`
        GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
      [group_homomorphism] o check (fun th -> is_comb(concl th) &&
        is_comb(rator(concl th)) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism"))
    THEN REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `l:A->bool`]
    SSH_INERTIA_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(f:A->A) x. if x IN l then f x else x`;
    `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6) p
                   (P:(A#A)option,Q)`;
    `group_carrier(inertia_group(subfield_generated k {},k) I
                    (subring_generated k v) (m:A->bool))`]
    SSH_CARD_IMAGE_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`g1:A->A`; `g2:A->A`] THEN
    STRIP_TAC THEN
    USE_THEN "rr" (MP_TAC o SPECL [`g1:A->A`; `g2:A->A`]) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(P:(A#A)option = NONE)` MP_TAC THENL
   [MATCH_MP_TAC SSH_BASIS_NONZERO THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
      `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
      `p:num`; `Q:(A#A)option`] THEN
    ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:(A#A)option) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) p`
  MP_TAC THENL
   [ASM_SMT_TAC[ec_torsion_basis]; ALL_TAC] THEN
  MP_TAC(ISPEC `P:(A#A)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST1_TAC))) THEN
  REWRITE_TAC[option_DISTINCT] THEN DISCH_TAC THEN
  MATCH_MP_TAC SSH_RAM_DIVIDES THEN
  MAP_EVERY EXISTS_TAC
   [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `v:A->bool`;
    `x:A`; `y:A`] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "coords" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecformalw_iface;;
type_invention_error := ellport_ecformalw_tie;;
