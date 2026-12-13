(* ========================================================================= *)
(* Principal divisors for the function field of X_0(n) over a perfect        *)
(* field.                                                                    *)
(*                                                                           *)
(* Over a perfect field k every element of k((q)) that is integral over      *)
(* k(j) is separable over k(j): if the minimal polynomial f had zero         *)
(* derivative, the derivation theta = q d/dq of k((q)), nonzero on j,        *)
(* would kill the coefficients of f                                          *)
(* (MINIMAL_POLYNOMIAL_DERIVATION_COEFFS_ZERO), so they would be p-th        *)
(* powers in k(j) (DERIVATION_KERNEL_PTH_POWER of FLT/curvepthpower.ml)      *)
(* and f would be a p-th power. With the integrality of j_n over k(j)        *)
(* (FLT/modcurve_ffbar.ml) the function field k(j, j_n) of X_0(n) then       *)
(* has principal divisors by the separable form of the adjunction theorem    *)
(* CURVE_HAS_PRINCIPAL_DIVISORS_ADJOIN of FLT/curveprincipal.ml. No new      *)
(* constants.                                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/curveprincipal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_diffqexp.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvepthpower.ml";;
type_invention_error := false;;
needs "FLT/curvegaloiswild.ml";;
type_invention_error := true;;

let modcurve_pdperfect_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Polynomials with p-th power coefficients.                                 *)
(* ------------------------------------------------------------------------- *)

(* In characteristic p, a polynomial with zero derivative whose              *)
(* coefficients are p-th powers is a p-th power.                             *)
let POLY_DERIV_EQ_0_PTH_POWER = prove
 (`!(k:A ring) p.
        field k /\ prime(ring_char k) /\
        p IN ring_carrier(poly_ring k (:1)) /\
        poly_deriv k p = poly_0 k /\
        (!i. ?y. y IN ring_carrier k /\ ring_pow k y (ring_char k) = coeff i p)
        ==> ?q. q IN ring_carrier(poly_ring k (:1)) /\
                p = ring_pow (poly_ring k (:1)) q (ring_char k)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `rt = \a:A. @y. y IN ring_carrier k /\
                              ring_pow k y (ring_char k) = a` THEN
  ABBREV_TAC `c = ring_char(k:A ring)` THEN
  ABBREV_TAC `d = poly_deg (k:A ring) (p:(1->num)->A)` THEN
  SUBGOAL_THEN `ring_polynomial k (p:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. (rt:A->A)(coeff ((c:num) * j) (p:(1->num)->A)) IN ring_carrier k /\
        ring_pow k (rt(coeff ((c:num) * j) p)) c = coeff ((c:num) * j) p`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "rt" THEN REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_sum (poly_ring (k:A ring) (:1)) {j | j < d + 1}
      (\j. ring_mul (poly_ring k (:1))
             (poly_const k (rt(coeff ((c:num) * j) (p:(1->num)->A))))
             (ring_pow (poly_ring k (:1)) (poly_var k one) j))` THEN
  REWRITE_TAC[RING_SUM] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (:1)`; `1`;
    `\j. ring_mul (poly_ring (k:A ring) (:1))
           (poly_const k (rt(coeff ((c:num) * j) (p:(1->num)->A))))
           (ring_pow (poly_ring k (:1)) (poly_var k one) j)`;
    `d + 1`] FROBENIUS_SUM_POWER) THEN
  ASM_SIMP_TAC[RING_CHAR_POLY_RING; EXP_1; RING_MUL; POLY_CONST; RING_POW;
               POLY_VAR_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MUL_POW; POLY_CONST; RING_POW; POLY_VAR_UNIV; RING_POW_POW;
               GSYM(MATCH_MP RING_HOMOMORPHISM_POW
                 (SPEC_ALL RING_HOMOMORPHISM_POLY_CONST))] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; MULT_SYM; GSYM FUN_EQ_COEFF] THEN
  X_GEN_TAC `n:num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_SUM o rand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POLYNOMIAL_MUL THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; COEFF_IN_CARRIER_ALT;
                 RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[COEFF_POLY_LMUL; COEFF_IN_CARRIER_ALT; COEFF_POLY_VARPOW;
               RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_POW;
               RING_POLYNOMIAL_VAR] THEN
  REWRITE_TAC[COND_RAND] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; COEFF_IN_CARRIER_ALT] THEN
  ASM_CASES_TAC `(c:num) divides n` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
      REWRITE_RULE[divides]) THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k {j | j < d + 1}
        (\j. if j = m then coeff (c * m) (p:(1->num)->A) else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; COEFF_IN_CARRIER_ALT] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `m:num` THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m = 1 * m`] THEN
      MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
      ASM_SMT_TAC[PRIME_GE_2; ARITH_RULE `2 <= c ==> 1 <= c`];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[EQ_MULT_LCANCEL; PRIME_IMP_NZ] THEN
      ASM_CASES_TAC `j:num = m` THEN ASM_REWRITE_TAC[]];
    TRANS_TAC EQ_TRANS `ring_0 k:A` THEN CONJ_TAC THENL
     [MATCH_MP_TAC POLY_DERIV_EQ_0_COEFF THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
      X_GEN_TAC `j:num` THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SMT_TAC[divides]]]);;

(* An irreducible polynomial whose coefficients are p-th powers is           *)
(* separable.                                                                *)
let POLY_SEPARABLE_OF_PTH_POWER_COEFFS = prove
 (`!(k:A ring) p.
        field k /\ ring_irreducible (poly_ring k (:1)) p /\
        (!i. ?y. y IN ring_carrier k /\ ring_pow k y (ring_char k) = coeff i p)
        ==> poly_separable k p`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_SEPARABLE_EQ_DERIV_NONZERO] THEN DISCH_TAC THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP INTEGRAL_DOMAIN_CHAR o
    MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] POLY_DERIV_NONZERO_CHAR0) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      IRREDUCIBLE_IMP_POLY_DEG_NZ) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POLYNOMIAL;
                 RING_IRREDUCIBLE_IN_CARRIER] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
    POLY_DERIV_EQ_0_PTH_POWER) THEN
  ASM_SIMP_TAC[RING_IRREDUCIBLE_IN_CARRIER; NOT_EXISTS_THM] THEN
  X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_irreducible (poly_ring k (:1)) (p:(1->num)->A)` THEN
  ASM_REWRITE_TAC[ring_irreducible] THEN
  ASM_SIMP_TAC[RING_UNIT_POW_EQ; PRIME_IMP_NZ; RING_POW] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
   [`q:(1->num)->A`;
    `ring_pow (poly_ring (k:A ring) (:1)) q (ring_char k - 1)`]) THEN
  ASM_SIMP_TAC[RING_POW; RING_UNIT_POW_EQ; NOT_IMP] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  SUBGOAL_THEN `ring_char(k:A ring) = SUC(ring_char k - 1)`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
  THENL [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]]);;

(* ------------------------------------------------------------------------- *)
(* Derivations and minimal polynomials.                                      *)
(* ------------------------------------------------------------------------- *)

(* For a derivation D over k with D x nonzero, D a / D x lies in k(x)        *)
(* for every a in k(x).                                                      *)
let DERIVATION_DIV_IN_SUBFIELD_GENERATED = prove
 (`!k l (h:A->B) D x a.
        field l /\ ring_homomorphism (k,l) h /\
        derivation (k,l) h (ring_module l) D /\
        x IN ring_carrier l /\ ~(D x = ring_0 l) /\
        a IN ring_carrier
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
        ==> ring_div l (D a) (D x) IN
            ring_carrier
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [DERIVATION_RING_MODULE]) THEN
  ABBREV_TAC
   `G = subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN `field(G:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier G SUBSET ring_carrier(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 G = ring_0 l /\ ring_1 G = ring_1 l /\ ring_neg G = ring_neg l /\
    ring_add G = ring_add l /\ ring_mul G = (ring_mul l:B->B->B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier G /\ ~(a = ring_0 l)
         ==> ring_inv l a IN ring_carrier G) /\
    (!a b. a IN ring_carrier G /\ b IN ring_carrier G
           ==> ring_add l a b IN ring_carrier G /\
               ring_mul l a b IN ring_carrier G) /\
    (!a. a IN ring_carrier G ==> ring_neg l a IN ring_carrier G) /\
    ring_0 l IN ring_carrier G /\ ring_1 l IN ring_carrier (G:B ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "G" THEN
      ASM_SMT_TAC[RING_INV_SUBFIELD_GENERATED; RING_INV];
      ASM_SMT_TAC[RING_ADD; RING_MUL];
      ASM_MESON_TAC[RING_NEG];
      ASM_MESON_TAC[RING_0];
      ASM_MESON_TAC[RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:B->B)(ring_0 l) = ring_0 l /\ D(ring_1 l) = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier G
        ==> a IN ring_carrier G /\
            ring_div l ((D:B->B) a) (D x) IN ring_carrier G`
   (fun th -> ASM_MESON_TAC[th]) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l /\ y IN x INSERT IMAGE (h:A->B) (ring_carrier k)
        ==> y IN ring_carrier G`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    MP_TAC(ISPECL [`l:B ring`; `x INSERT IMAGE (h:A->B) (ring_carrier k)`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l ((D:B->B) x) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l ==> (D:B->B)(ring_neg l y) = ring_neg l (D y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_module(l:B ring)`;
                   `D:B->B`] DERIVATION_NEG) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l /\ ~(y = ring_0 l)
        ==> (D:B->B)(ring_inv l y) =
            ring_neg l (ring_mul l (ring_inv l y)
                                   (ring_mul l (ring_inv l y) (D y)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_module(l:B ring)`;
                   `D:B->B`; `y:B`] DERIVATION_INV) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[ring_unit; FIELD_MUL_RINV; RING_INV]; ALL_TAC] THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  EXPAND_TAC "G" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INDUCT THEN
  ASM_REWRITE_TAC[ring_div] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL_LZERO] THEN ASM SET_TAC[];
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_MUL_LZERO];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_LNEG; RING_NEG];
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_inv l (z:B) IN ring_carrier l /\
                  ring_inv l z IN ring_carrier G` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `(D:B->B) z IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_mul (r:B ring) (ring_neg r (ring_mul r a (ring_mul r a d))) e =
      ring_neg r (ring_mul r a (ring_mul r a (ring_mul r d e)))`] THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB; GSYM RING_MUL_ASSOC; RING_MUL]]);;

(* If the minimal polynomial f of y over k(x) has zero derivative, a         *)
(* derivation D over k with D x nonzero kills every coefficient of f.        *)
let MINIMAL_POLYNOMIAL_DERIVATION_COEFFS_ZERO = prove
 (`!k l (h:A->B) D x y.
        field_extension (k,l) h /\
        derivation (k,l) h (ring_module l) D /\
        x IN ring_carrier l /\ ~(D x = ring_0 l) /\
        algebraic_over
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I y /\
        poly_deriv (subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
         (minimal_polynomial
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I y) =
        poly_0 (subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
        ==> !i. D(coeff i
                  (minimal_polynomial
                    (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),
                     l) I y)) = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  ABBREV_TAC
   `Fx = subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN `field_extension (Fx,l) (I:B->B)` ASSUME_TAC THENL
   [EXPAND_TAC "Fx" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 Fx = ring_0 l /\ ring_1 Fx = ring_1 l /\
    ring_add Fx = ring_add l /\ ring_mul Fx = (ring_mul l:B->B->B) /\
    ring_carrier Fx SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Fx" THEN
    REWRITE_TAC[SUBFIELD_GENERATED; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num Fx = (ring_of_num l:num->B)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ring_of_num];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p:(1->num)->B. poly_deg Fx p = poly_deg l p` ASSUME_TAC THENL
   [EXPAND_TAC "Fx" THEN REWRITE_TAC[POLY_DEG_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_0 Fx = (poly_0 l:(1->num)->B)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[poly_0; poly_const]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring Fx (:1))
        ==> (p:(1->num)->B) IN ring_carrier(poly_ring l (:1))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries;
                poly_vars; SUBSET_UNIV] THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `Fx:B ring`; `l:B ring`; `y:B`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `f = minimal_polynomial (Fx,l) (I:B->B) y` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [DERIVATION_RING_MODULE]) THEN
  SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (Fx,l) (I:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:B->B)(ring_0 l) = ring_0 l /\ D(ring_1 l) = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:B->B) x IN ring_carrier l /\ D y IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. (f:(1->num)->B) m IN ring_carrier Fx` ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(1->num)->B) IN ring_carrier(poly_ring Fx (:1))` THEN
    REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (f:(1->num)->B) IN ring_carrier l /\
                    (D:B->B)(coeff i f) IN ring_carrier l`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `coeff i (f:(1->num)->B) IN ring_carrier l` ASSUME_TAC THENL
     [REWRITE_TAC[coeff] THEN ASM SET_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:(1->num)->B) IN ring_carrier(poly_ring l (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_deriv l (f:(1->num)->B) = poly_0 l` ASSUME_TAC THENL
   [UNDISCH_TAC `poly_deriv Fx (f:(1->num)->B) = poly_0 Fx` THEN
    ASM_REWRITE_TAC[poly_deriv];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_eval l (f:(1->num)->B) y = ring_0 l` ASSUME_TAC THENL
   [UNDISCH_TAC `poly_extend (Fx,l) (I:B->B) (\v:1. y) f = ring_0 l` THEN
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; I_O_ID; poly_eval];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `D:B->B`;
                 `f:(1->num)->B`; `y:B`] DERIVATION_POLY_EVAL) THEN
  ASM_REWRITE_TAC[POLY_EVAL_0] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_SUM] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  ABBREV_TAC `g = \m:1->num. ring_div l ((D:B->B)(f m)) (D x)` THEN
  SUBGOAL_THEN
   `!i. coeff i (g:(1->num)->B) = ring_div l ((D:B->B)(coeff i f)) (D x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[coeff]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. (f:(1->num)->B) m = ring_0 l ==> g m = ring_0 l`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
    ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:(1->num)->B) IN ring_carrier(poly_ring Fx (:1))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(1->num)->B) IN ring_carrier(poly_ring Fx (:1))` THEN
    REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries;
                poly_vars; SUBSET_UNIV] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `m:1->num` THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
      EXPAND_TAC "Fx" THEN
      MATCH_MP_TAC DERIVATION_DIV_IN_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{m | ~((f:(1->num)->B) m = ring_0 l)}` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:(1->num)->B) = poly_0 Fx` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `Fx:B ring`; `l:B ring`; `y:B`;
                   `g:(1->num)->B`] MINIMAL_POLYNOMIAL_DEG_LE) THEN
    ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; I_O_ID; GSYM poly_eval] THEN
      MP_TAC(ISPECL [`l:B ring`; `g:(1->num)->B`; `y:B`;
                     `poly_deg l (f:(1->num)->B)`] POLY_EVAL_COEFF) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_POLYNOMIAL] THEN
        MATCH_MP_TAC POLY_DEG_LE_COEFF THEN CONJ_TAC THENL
         [ASM_SMT_TAC[RING_POLYNOMIAL; ring_polynomial]; ALL_TAC] THEN
        X_GEN_TAC `d:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC COEFF_NONZERO_LE_DEG THEN
        ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_TAC THEN
        UNDISCH_TAC `~(coeff d (g:(1->num)->B) = ring_0 l)` THEN
        ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
        DISCH_THEN SUBST1_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum l (0..poly_deg l (f:(1->num)->B))
          (\i. ring_mul l (ring_mul l (ring_pow l y i) ((D:B->B)(coeff i f)))
                          (ring_inv l (D x)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[ring_div] THEN
        ASM_SIMP_TAC[RING_MUL_AC; RING_INV; RING_POW];
        ASM_SIMP_TAC[RING_SUM_RMUL; RING_INV; RING_MUL; RING_POW;
                     FINITE_NUMSEG] THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV]];
      ASM_REWRITE_TAC[NOT_LE] THEN
      SUBGOAL_THEN `~(coeff (poly_deg l g) (g:(1->num)->B) = ring_0 l)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC POLY_TOP_NONZERO THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[]; REWRITE_TAC[POLY_RING] THEN ASM_SMT_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `coeff (poly_deg l (f:(1->num)->B)) (g:(1->num)->B) = ring_0 l`
      ASSUME_TAC THENL
       [UNDISCH_TAC `monic Fx (f:(1->num)->B)` THEN
        ASM_REWRITE_TAC[monic] THEN DISCH_TAC THEN
        ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `f:(1->num)->B`;
                     `poly_deg l (g:(1->num)->B)`] COEFF_NONZERO_LE_DEG) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_TAC THEN
        UNDISCH_TAC `~(coeff (poly_deg l g) (g:(1->num)->B) = ring_0 l)` THEN
        ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
        ALL_TAC] THEN
      ASM_CASES_TAC
       `poly_deg l (g:(1->num)->B) = poly_deg l (f:(1->num)->B)` THENL
       [ASM_SMT_TAC[]; ASM_ARITH_TAC]];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `coeff (i:num):((1->num)->B)->B`) THEN
  ASM_REWRITE_TAC[COEFF_POLY_0] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_0]);;

(* Over a perfect field k, with x transcendental and a derivation D          *)
(* over k with D x nonzero, every element integral over k(x) is              *)
(* separable over k(x).                                                      *)
let SEPARABLE_ELEMENT_OF_DERIVATION = prove
 (`!k l (h:A->B) D x y.
        field_extension (k,l) h /\ perfect_field k /\
        transcendental_over (k,l) h x /\
        derivation (k,l) h (ring_module l) D /\ ~(D x = ring_0 l) /\
        integral_element
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I y
        ==> separable_element
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC
   `Fx = subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN `field_extension (Fx,l) (I:B->B)` ASSUME_TAC THENL
   [EXPAND_TAC "Fx" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (Fx,l) (I:B->B) y` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (Fx:B ring) = ring_char (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "Fx" THEN REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED] THEN
    ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char (Fx:B ring) = 0` THENL
   [ASM_MESON_TAC[SEPARABLE_ELEMENT_CHAR0]; ALL_TAC] THEN
  SUBGOAL_THEN `field (Fx:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char (Fx:B ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC]
       THEN
  MP_TAC(ISPECL [`I:B->B`; `Fx:B ring`; `l:B ring`; `y:B`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `f = minimal_polynomial (Fx,l) (I:B->B) y` THEN STRIP_TAC THEN
  REWRITE_TAC[separable_element] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `poly_deriv (Fx:B ring) f = poly_0 Fx` THENL
   [ALL_TAC; ASM_SIMP_TAC[POLY_SEPARABLE_EQ_DERIV_NONZERO]] THEN
  MATCH_MP_TAC POLY_SEPARABLE_OF_PTH_POWER_COEFFS THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i. (D:B->B)(coeff i f) = ring_0 l` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN EXPAND_TAC "Fx" THEN
    MATCH_MP_TAC MINIMAL_POLYNOMIAL_DERIVATION_COEFFS_ZERO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,Fx) (h:A->B)` ASSUME_TAC THENL
   [EXPAND_TAC "Fx" THEN MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED
       THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 Fx = ring_0 l /\ ring_1 Fx = ring_1 l /\
    ring_add Fx = ring_add l /\ ring_mul Fx = (ring_mul l:B->B->B) /\
    ring_carrier Fx SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Fx" THEN
    REWRITE_TAC[SUBFIELD_GENERATED; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier Fx` ASSUME_TAC THENL
   [EXPAND_TAC "Fx" THEN
    MP_TAC(ISPECL [`l:B ring`; `x INSERT IMAGE (h:A->B) (ring_carrier k)`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [DERIVATION_RING_MODULE]) THEN
  SUBGOAL_THEN `ring_inv l ((D:B->B) x) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN
  SUBGOAL_THEN `coeff i (f:(1->num)->B) IN ring_carrier Fx` ASSUME_TAC THENL
   [ASM_SMT_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `Fx:B ring`; `h:A->B`; `x:B`;
                 `\a:B. ring_div l ((D:B->B) a) (D x)`;
                 `coeff i (f:(1->num)->B)`] DERIVATION_KERNEL_PTH_POWER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[transcendental_over] THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`h:A->B`; `I:B->B`; `k:A ring`; `Fx:B ring`; `l:B ring`; `x:B`]
       ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      REWRITE_TAC[I_O_ID; I_THM] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SMT_TAC[transcendental_over]];
      EXPAND_TAC "Fx" THEN REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT] THEN
      ASM_REWRITE_TAC[algebraic_extension] THEN
      ASM_MESON_TAC[ALGEBRAIC_OVER_IMAGE; I_THM; field_extension;
                    RING_MONOMORPHISM_I];
      REWRITE_TAC[DERIVATION_RING_MODULE] THEN ASM_REWRITE_TAC[ring_div] THEN
      REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ring_div] THEN
        EXPAND_TAC "Fx" THEN MATCH_MP_TAC DERIVATION_DIV_IN_SUBFIELD_GENERATED
            THEN
        ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(x':B) IN ring_carrier l /\ (y':B) IN ring_carrier l`
          STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_ADD_RDISTRIB];
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(x':B) IN ring_carrier l /\ (y':B) IN ring_carrier l`
          STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_ADD_RDISTRIB; GSYM RING_MUL_ASSOC; RING_MUL];
        ASM_SIMP_TAC[RING_MUL_LZERO]];
      SUBGOAL_THEN `(D:B->B) x IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV];
      ASM_SIMP_TAC[ring_div; RING_MUL_LZERO]];
    DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Principal divisors of a separable adjunction.                             *)
(* ------------------------------------------------------------------------- *)

(* The function field k(x, ts) has principal divisors when the finite set    *)
(* ts is integral over k(x) and every element integral over k(x) is          *)
(* separable (the form of CURVE_HAS_PRINCIPAL_DIVISORS_ADJOIN without        *)
(* characteristic 0).                                                        *)
let CURVE_HAS_PRINCIPAL_DIVISORS_ADJOIN_SEPARABLE = prove
 (`!k l (h:A->B) x ts.
        field_extension (k,l) h /\
        transcendental_over (k,l) h x /\ FINITE ts /\
        (!t. t IN ts
             ==> integral_element
                  (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I t) /\
        (!y. integral_element
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I y
             ==> separable_element
                  (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I y)
        ==> curve_has_principal_divisors
             (k,subfield_generated l
                 (x INSERT (ts UNION IMAGE h (ring_carrier k)))) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x INSERT (ts UNION IMAGE (h:A->B) (ring_carrier k)) SUBSET
    ring_carrier(subfield_generated l
      (x INSERT (ts UNION IMAGE (h:A->B) (ring_carrier k))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[integral_element];
      ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (k,subfield_generated l
         (x INSERT (ts UNION IMAGE (h:A->B) (ring_carrier k)))) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subfield_generated l
      (x INSERT (ts UNION IMAGE (h:A->B) (ring_carrier k)))`;
    `h:A->B`; `x:B`] CURVE_HAS_PRINCIPAL_DIVISORS_TRANSCENDENTAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `subfield_generated
     (subfield_generated l
       (x INSERT (ts UNION IMAGE (h:A->B) (ring_carrier k))))
     (x INSERT IMAGE h (ring_carrier k)) =
    subfield_generated l (x INSERT IMAGE h (ring_carrier k))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[transcendental_over] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`h:A->B`; `I:B->B`; `k:A ring`;
      `subfield_generated l
        (x INSERT (ts UNION IMAGE (h:A->B) (ring_carrier k)))`;
      `l:B ring`; `x:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[I_O_ID; I_THM] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM SET_TAC[];
        ASM_MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ASM_MESON_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension]];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_MESON_TAC[transcendental_over]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ (q \/ r)`) THEN
  CONJ_TAC THENL [ALL_TAC; DISCH_TAC THEN REWRITE_TAC[separable_extension] THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),
        subfield_generated l (x INSERT (ts UNION IMAGE h (ring_carrier k))))
       (I:B->B) /\
      ring_monomorphism
       (subfield_generated l (x INSERT (ts UNION IMAGE h (ring_carrier k))),
        l) (I:B->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    FIELD_EXTENSION_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`I:B->B`; `I:B->B`;
      `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `subfield_generated l
        (x INSERT (ts UNION IMAGE (h:A->B) (ring_carrier k)))`;
      `l:B ring`; `y:B`] SEPARABLE_ELEMENT_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `I:B->B`; `y:B`] INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL
     [`I:B->B`; `I:B->B`;
      `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `subfield_generated l
        (x INSERT (ts UNION IMAGE (h:A->B) (ring_carrier k)))`;
      `l:B ring`; `y:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension]] THEN
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `l:B ring`; `ts:B->bool`] FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION)
  THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `I:B->B`; `t:B`] INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated l
     (x INSERT (ts UNION IMAGE (h:A->B) (ring_carrier k))) =
    subring_generated l
     (ring_carrier
       (subfield_generated l (x INSERT IMAGE h (ring_carrier k))) UNION ts)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`l:B ring`;
    `ring_carrier
      (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))) UNION
     ts`] SUBRING_EQ_SUBFIELD_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_UNION_LEFT] THEN AP_TERM_TAC THEN SET_TAC[]);;

(* The function field k(j, j_n) of X_0(n)                                    *)
(* has principal divisors over a perfect field k.                            *)
let X0_FUNCTION_FIELD_HAS_PRINCIPAL_DIVISORS_PERFECT = prove
 (`!(k:A ring) n.
        field k /\ perfect_field k /\ ~(n = 0)
        ==> curve_has_principal_divisors (k,x0_function_field k n)
             (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (k,laurent_field k) (laurent_const (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[field_extension] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
                   `laurent_const (k:A ring)`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~a ==> a \/ b ==> b`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (k:A ring)`) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  REWRITE_TAC[x0_function_field] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) UNION
    {modular_jq k, laurent_qexpand k n (modular_jq (k:A ring))} =
    modular_jq k INSERT
    ({laurent_qexpand k n (modular_jq k)} UNION
     IMAGE (laurent_const k) (ring_carrier k))`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_HAS_PRINCIPAL_DIVISORS_ADJOIN_SEPARABLE THEN
  ASM_SIMP_TAC[MODULAR_JQ_TRANSCENDENTAL; FINITE_SING; IN_SING;
               FORALL_UNWIND_THM2; X0_JQN_INTEGRAL_OVER_JQ_SUBFIELD] THEN
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SEPARABLE_ELEMENT_OF_DERIVATION THEN
  EXISTS_TAC `laurent_theta (k:A ring)` THEN
  ASM_SIMP_TAC[MODULAR_JQ_TRANSCENDENTAL; LAURENT_THETA_DERIVATION;
               LAURENT_THETA_MODULAR_JQ]);;

the_interface := modcurve_pdperfect_saved_interface;;
