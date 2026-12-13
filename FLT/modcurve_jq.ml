(* ========================================================================= *)
(* The q-expansion of the modular invariant j.                               *)
(*                                                                           *)
(* The modular invariant j as a Laurent series over any field k.             *)
(* modular_jnum is the integer power series E_4^3 / prod_{j >= 1} (1 -       *)
(* q^j)^24 = q j(q), with E_4 = 1 + 240 sum_{m >= 1} sigma_3(m) q^m, and has *)
(* constant term 1 (MODULAR_JNUM_0); modular_jq k is its image in k((q))     *)
(* divided by q (MODULAR_JQ).                                                *)
(*                                                                           *)
(* Statements: the coefficient of q^-1 in j is 1 (MODULAR_JQ_COEFF_NEG1); j  *)
(* is compatible with coefficient maps and q-expansions along any field      *)
(* homomorphism (MODULAR_JQ_COEFFMAP;                                        *)
(* MODULAR_JQ_COEFFEMB, for the map from Q;                                  *)
(* MODULAR_JQ_COEFFMAP_QEXPAND), and transcendental over the constants       *)
(* (MODULAR_JQ_TRANSCENDENTAL, over any field;                               *)
(* MODULAR_JQ_TRANSCENDENTAL_RAT, transcendental_jq, over Q): the            *)
(* coefficient of q^-d in a polynomial of degree d in j is its leading       *)
(* coefficient (MC_JQ_TERM_COEFF).                                           *)
(* Further statements: j is nonzero (MODULAR_JQ_NONZERO), and so             *)
(* is its image under Q -> l (MODULAR_JQ_COEFFEMB_NONZERO);                  *)
(* the coefficient of q^-n in j^n is 1                                       *)
(* (MODULAR_JQ_POW_COEFF_SELF) and those below q^-n                          *)
(* are 0 (MODULAR_JQ_POW_COEFF_LT).                                          *)
(*                                                                           *)
(* Two new constants: modular_jnum and modular_jq. The local lemmas          *)
(* MC_COEFF0_JFORM, MC_JQ_POW_REP and MC_JQ_TERM_COEFF stay with their       *)
(* users. The file needs FLT/modcurve_laurent.ml.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 27 theorems of this file are kept.  *)

needs "FLT/modcurve_laurent.ml";;

(* ------------------------------------------------------------------------- *)
(* The numerator of j.                                                       *)
(* ------------------------------------------------------------------------- *)

let modular_jnum = new_definition
 `modular_jnum =
        let r = powser_ring integer_ring (:1) in
        let e4 = (\m:1->num. if m one = 0 then (&1:int)
                             else &240 * &(nsum {d | d divides m one}
                                                (\d. d EXP 3))) in
        let etp = (\m:1->num.
                     ring_product r (1..m one)
                      (\j. ring_sub r (ring_1 r)
                             (ring_pow r (poly_var integer_ring one) j)) m) in
        ring_mul r (ring_pow r e4 3) (ring_inv r (ring_pow r etp 24))`;;

let MC_COEFF0_JFORM = prove
 (`!(a:(1->num)->int) b m n.
        coeff 0 a = &1 /\ coeff 0 b = &1
        ==> coeff 0 (ring_mul (powser_ring integer_ring (:1))
                      (ring_pow (powser_ring integer_ring (:1)) a m)
                      (ring_inv (powser_ring integer_ring (:1))
                         (ring_pow (powser_ring integer_ring (:1)) b n))) =
            &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:(1->num)->int. x IN ring_carrier(powser_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LRW_POWSER1_CARRIER; INTEGER_RING; IN_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `(:1)`]
    POWSER_RING_HOMOMORPHISM_COEFF_0) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `coeff 0 (ring_pow (powser_ring integer_ring (:1)) (b:(1->num)->int) n) =
    ring_1 integer_ring`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 INTEGER_RING)));
                RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (powser_ring integer_ring (:1))
      (ring_pow (powser_ring integer_ring (:1)) (b:(1->num)->int) n)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[COEFF_0] o
      check ((=) `coeff 0 (ring_pow (powser_ring integer_ring (:1))
                  (b:(1->num)->int) n)` o lhand o concl)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; RING_UNIT_1]);
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                     MATCH_MP RING_HOMOMORPHISM_INV th]) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
  REWRITE_TAC[RING_INV_1;
              GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 INTEGER_RING)));
              RING_POW_ONE] THEN
  SIMP_TAC[RING_MUL_RID; RING_1]);;

let MODULAR_JNUM_0 = prove
 (`coeff 0 modular_jnum = &1`,
  REWRITE_TAC[modular_jnum] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC MC_COEFF0_JFORM THEN REWRITE_TAC[COEFF] THEN
  REWRITE_TAC[NUMSEG_CLAUSES; ARITH_EQ; RING_PRODUCT_CLAUSES;
              POWSER_RING_CLAUSES; poly_1; poly_const; monomial_1;
              INTEGER_RING]);;

(* ------------------------------------------------------------------------- *)
(* The modular invariant j as a Laurent series.                              *)
(* ------------------------------------------------------------------------- *)

let modular_jq = new_definition
 `modular_jq (k:A ring) =
        ring_div (laurent_field k)
         (laurent_embed k (\m:1->num. ring_of_int k (modular_jnum m)))
         (laurent_t k)`;;

let MODULAR_JQ = prove
 (`!k:A ring.
        field k
        ==> modular_jq k IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i (modular_jq k) =
                if &0 <= i + &1
                then ring_of_int k (coeff (num_of_int(i + &1)) modular_jnum)
                else ring_0 k`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\m:1->num. ring_of_int (k:A ring) (modular_jnum m)) IN
    ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) =
    ring_div (laurent_field k)
     (laurent_embed k (\m:1->num. ring_of_int k (modular_jnum m)))
     (ring_pow (laurent_field k) (laurent_t k) 1)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[modular_jq; RING_POW_1; LRF_BASICS]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_REP; RING_DIV; LRF_EMBED; LRF_T_POW] THEN
  REWRITE_TAC[COEFF]);;

let MODULAR_JQ_COEFF_NEG1 = prove
 (`!k:A ring. field k ==> laurent_coeff k (--(&1)) (modular_jq k) = ring_1 k`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MODULAR_JQ; INT_ADD_LINV; INT_LE_REFL; NUM_OF_INT_OF_NUM;
               MODULAR_JNUM_0; RING_OF_INT_1]);;

let MODULAR_JQ_NONZERO = prove
 (`!k:A ring. field k ==> ~(modular_jq k = ring_0(laurent_field k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ_COEFF_NEG1) THEN
  ASM_SIMP_TAC[LRF_COEFF_0] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

let MODULAR_JQ_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B).
        field k /\ field k' /\ ring_homomorphism(k,k') h
        ==> laurent_coeffmap (k,k') h (modular_jq k) = modular_jq k'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; MODULAR_JQ] THEN
  X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; RING_HOMOMORPHISM_0]);;

let MODULAR_JQ_COEFFEMB = prove
 (`!(l:B ring) (h:real->B).
        field l /\ ring_homomorphism(rational_field,l) h
        ==> laurent_coeffmap (rational_field,l) h (modular_jq rational_field) =
            modular_jq l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_JQ_COEFFMAP THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD]);;

let MODULAR_JQ_COEFFEMB_NONZERO = prove
 (`!(l:B ring) (h:real->B).
        field l /\ ring_homomorphism(rational_field,l) h
        ==> ~(laurent_coeffmap (rational_field,l) h
                (modular_jq rational_field) =
              ring_0(laurent_field l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_JQ_COEFFEMB; MODULAR_JQ_NONZERO]);;

let MODULAR_JQ_COEFFMAP_QEXPAND = prove
 (`!(k:A ring) (k':B ring) (h:A->B) n.
        field k /\ field k' /\ ring_homomorphism(k,k') h /\ ~(n = 0)
        ==> laurent_coeffmap (k,k') h (laurent_qexpand k n (modular_jq k)) =
            laurent_qexpand k' n (modular_jq k')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `n:num`;
                 `modular_jq (k:A ring)`] LAURENT_COEFFMAP_QEXPAND) THEN
  ASM_SIMP_TAC[MODULAR_JQ; MODULAR_JQ_COEFFMAP]);;

(* j(q^p) = j^p in characteristic p (MODULAR_JQ_QEXPAND_CHAR, field          *)
(* form).                                                                    *)

let MODULAR_JQ_QEXPAND_CHAR = prove
 (`!(k:A ring) p.
        field k /\ prime p /\ ring_char k = p
        ==> laurent_qexpand k p (modular_jq k) =
            ring_pow (laurent_field k) (modular_jq k) p`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC LAURENT_POW_CHAR_QEXPAND_INT THEN
  ASM_SIMP_TAC[MODULAR_JQ] THEN X_GEN_TAC `i:int` THEN COND_CASES_TAC THENL
   [MESON_TAC[];
    EXISTS_TAC `&0:int` THEN REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0]]);;

(* j(q^n)(q^p) = j(q^n)^p in characteristic p (MODULAR_JQN_QEXPAND_CHAR,     *)
(* field form).                                                              *)

let MODULAR_JQN_QEXPAND_CHAR = prove
 (`!(k:A ring) p n.
        field k /\ prime p /\ ring_char k = p /\ ~(n = 0)
        ==> laurent_qexpand k p (laurent_qexpand k n (modular_jq k)) =
            ring_pow (laurent_field k) (laurent_qexpand k n (modular_jq k)) p`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC LAURENT_POW_CHAR_QEXPAND_INT THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ] THEN X_GEN_TAC `i:int` THEN
  REPEAT COND_CASES_TAC THEN
  MESON_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0]);;

(* ------------------------------------------------------------------------- *)
(* Transcendence of j.                                                       *)
(* ------------------------------------------------------------------------- *)

let MC_JQ_POW_REP = prove
 (`!(k:A ring) e.
        field k
        ==> ring_pow (laurent_field k) (modular_jq k) e =
            ring_div (laurent_field k)
             (laurent_embed k
               (ring_pow (powser_ring k (:1))
                  (\m:1->num. ring_of_int k (modular_jnum m)) e))
             (ring_pow (laurent_field k) (laurent_t k) e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\m:1->num. ring_of_int (k:A ring) (modular_jnum m)) IN
    ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT]; ALL_TAC] THEN
  REWRITE_TAC[modular_jq] THEN
  MP_TAC(ISPEC `laurent_field (k:A ring)` RING_PULL_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`laurent_embed (k:A ring) (\m:1->num. ring_of_int k (modular_jnum m))`;
    `laurent_t (k:A ring)`; `e:num`] o CONJUNCT1) THEN
  ASM_SIMP_TAC[LRF_EMBED] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let MC_JQ_TERM_COEFF = prove
 (`!(k:A ring) c d e.
        field k /\ c IN ring_carrier k /\ e <= d
        ==> laurent_coeff k (--(&d))
              (ring_mul (laurent_field k) (laurent_const k c)
                 (ring_pow (laurent_field k) (modular_jq k) e)) =
            if e = d then c else ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\m:1->num. ring_of_int (k:A ring) (modular_jnum m)) IN
    ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT]; ALL_TAC] THEN
  ASM_SIMP_TAC[MC_JQ_POW_REP; laurent_const] THEN
  ASM_SIMP_TAC[LRF_MUL_DIV; LRF_EMBED; LRF_T_POW; RING_POW;
               POWSER_CONST] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k) (laurent_embed k (poly_const k c))
      (laurent_embed k (ring_pow (powser_ring k (:1))
         (\m:1->num. ring_of_int (k:A ring) (modular_jnum m)) e)) =
    laurent_embed k (ring_mul (powser_ring k (:1)) (poly_const k c)
      (ring_pow (powser_ring k (:1))
         (\m:1->num. ring_of_int (k:A ring) (modular_jnum m)) e))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_POW; POWSER_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_REP; RING_MUL; RING_POW; POWSER_CONST] THEN
  ASM_CASES_TAC `&0 <= --(&d) + &e:int` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `e:num = d` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`e:num <= d`; `&0 <= --(&d) + &e:int`] THEN
      REWRITE_TAC[INT_ARITH `&0 <= --x + y <=> x <= y:int`;
                  INT_OF_NUM_LE] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `--x + x:int = &0`; NUM_OF_INT_OF_NUM] THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`]
      POWSER_RING_HOMOMORPHISM_COEFF_0) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW; POWSER_CONST]) THEN
    REWRITE_TAC[COEFF_POLY_CONST] THEN
    REWRITE_TAC[COEFF; REWRITE_RULE[COEFF] MODULAR_JNUM_0; RING_OF_INT_1;
                RING_POW_ONE] THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ASM_CASES_TAC `e:num = d` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_MESON_TAC[INT_ARITH `!x:int. &0 <= --x + x`]]);;

let MODULAR_JQ_POW_COEFF_SELF = prove
 (`!(k:A ring) n.
        field k
        ==> laurent_coeff k (--(&n))
              (ring_pow (laurent_field k) (modular_jq k) n) = ring_1 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1(k:A ring)`; `n:num`; `n:num`]
    MC_JQ_TERM_COEFF) THEN
  ASM_SIMP_TAC[RING_1; LE_REFL; LAURENT_CONST_1; RING_MUL_LID; RING_POW;
               MODULAR_JQ]);;

let MODULAR_JQ_POW_COEFF_LT = prove
 (`!(k:A ring) n i.
        field k /\ i < --(&n)
        ==> laurent_coeff k i (ring_pow (laurent_field k) (modular_jq k) n) =
            ring_0 k`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(SPEC `i:int` INT_IMAGE) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[INT_ARITH `!d n. ~(&d:int < --(&n))`]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_LT_NEG2; INT_OF_NUM_LT]) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1(k:A ring)`; `d:num`; `n:num`]
    MC_JQ_TERM_COEFF) THEN
  ASM_SIMP_TAC[RING_1; LT_IMP_LE; LT_IMP_NE; LAURENT_CONST_1; RING_MUL_LID;
               RING_POW; MODULAR_JQ]);;

let MODULAR_JQ_TRANSCENDENTAL = prove
 (`!(k:A ring).
        field k
        ==> transcendental_over (k,laurent_field k) (laurent_const k)
                                (modular_jq k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[transcendental_over; algebraic_over] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
  X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!i. coeff i (q:(1->num)->A) IN ring_carrier k`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN
    UNDISCH_TAC `(q:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
                 `laurent_const (k:A ring)`; `\v:1. modular_jq (k:A ring)`;
                 `q:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = poly_deg (k:A ring) (q:(1->num)->A)` THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (--(&d))`) THEN
  ASM_SIMP_TAC[LRF_COEFF_0; LAURENT_COEFF_SUM; RING_MUL; RING_POW] THEN
  SUBGOAL_THEN
   `ring_sum k (0..d)
      (\j. laurent_coeff k (--(&d))
             (ring_mul (laurent_field k) (laurent_const k (coeff j q))
                (ring_pow (laurent_field k) (modular_jq k) j))) =
    ring_sum k (0..d)
      (\j. if j = d then coeff d (q:(1->num)->A) else ring_0 k)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MC_JQ_TERM_COEFF] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; LE_REFL]] THEN
  ASM_MESON_TAC[POLY_TOP_NONZERO]);;

(* The image of j under a coefficient map Q -> l, l of characteristic 0,     *)
(* is transcendental over any integral domain a embedded in l                *)
(* (MODULAR_JQ_TRANSCENDENTAL_COEFFEMB).                                     *)

let MODULAR_JQ_TRANSCENDENTAL_COEFFEMB = prove
 (`!(a:C ring) (l:A ring) (g:real->A) (h:C->A) j.
        field l /\ ring_char l = 0 /\ integral_domain a /\
        ring_homomorphism(rational_field,l) g /\ ring_monomorphism(a,l) h /\
        j = laurent_coeffmap (rational_field,l) g (modular_jq rational_field)
        ==> transcendental_over (a,laurent_field l) (laurent_const l o h) j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; FIELD_RATIONAL_FIELD] THEN
  MP_TAC(ISPEC `l:A ring` MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[transcendental_over] THEN
  ASM_SMT_TAC[ALGEBRAIC_OVER_FROM_MONOMORPHIC_IMAGE; LAURENT_CONST]);;

(* Coefficients of polynomials in j: if every coefficient of P(j) lies in a  *)
(* subring R of k, so does every coefficient of P, and for P nonzero the     *)
(* order of P(j) is -deg P (MODULAR_JQ_POLY_COEFF_SUBRING); helpers:         *)
(* subring closure of Laurent products (LAURENT_COEFF_MUL_SUBRING) and of    *)
(* powers of j (MODULAR_JQ_POW_COEFF_SUBRING), and the coefficients of P(j)  *)
(* as finite sums (MODULAR_JQ_POLY_EXTEND_COEFF).                            *)

let LAURENT_COEFF_MUL_SUBRING = prove
 (`!(k:A ring) (R:A->bool) z w n.
        field k /\ R subring_of k /\
        z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        (!j. j < --(&n) ==> laurent_coeff k j z = ring_0 k) /\
        (!j. j < --(&n) ==> laurent_coeff k j w = ring_0 k) /\
        (!i. laurent_coeff k i z IN R) /\ (!i. laurent_coeff k i w IN R)
        ==> !i. laurent_coeff k i (ring_mul (laurent_field k) z w) IN R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:int` THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
                 `w:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
        LAURENT_COEFF_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:int` THEN DISCH_TAC THEN ASM_MESON_TAC[IN_SUBRING_MUL]);;

let MODULAR_JQ_POW_COEFF_SUBRING = prove
 (`!(k:A ring) (R:A->bool) e i.
        field k /\ R subring_of k
        ==> laurent_coeff k i (ring_pow (laurent_field k) (modular_jq k) e)
            IN R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`i:int`,`i:int`) THEN
  SPEC_TAC(`e:num`,`e:num`) THEN INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
   [MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[subring_of];
    MATCH_MP_TAC LAURENT_COEFF_MUL_SUBRING THEN EXISTS_TAC `SUC e` THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(&0 <= j + &1:int)` (fun th -> REWRITE_TAC[th]) THEN
      POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
      INT_ARITH_TAC;
      X_GEN_TAC `j:int` THEN DISCH_TAC THEN MATCH_MP_TAC
        MODULAR_JQ_POW_COEFF_LT THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
      REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
      GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SMT_TAC[IN_SUBRING_INT; subring_of]]]);;

let MODULAR_JQ_POLY_EXTEND_COEFF =
  let cm_lemma = prove
   (`!(k:A ring) c (z:((1->num)->A)#((1->num)->A)->bool) n i.
     field k /\ c IN ring_carrier k /\ z IN ring_carrier(laurent_field k) /\
     (!j. j < --(&n) ==> laurent_coeff k j z = ring_0 k)
     ==> laurent_coeff k i (ring_mul (laurent_field k) (laurent_const k c) z) =
         ring_mul k c (laurent_coeff k i z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zb"))))
     THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
    THEN
  SUBGOAL_THEN `!j. j < --(&n) ==> laurent_coeff k j (laurent_const k (c:A)) =
    ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `j < --(&n):int` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_const k (c:A)`;
                 `z:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
        LAURENT_COEFF_MUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN
    SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) {j:int | --(&n) <= j /\ j <= i + &n}
      (\j. if j = &0 then ring_mul k (c:A) (laurent_coeff k i
        (z:((1->num)->A)#((1->num)->A)->bool)) else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "zb" (MP_TAC o SPEC `i:int`) THEN
    ANTS_TAC THENL
     [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER]
       THEN
      INT_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]) in
  prove
   (`!(k:A ring) (p:(1->num)->A) i.
        field k /\ p IN ring_carrier(poly_ring k (:1))
        ==> laurent_coeff k i
              (poly_extend (k,laurent_field k) (laurent_const k)
                           (\v:1. modular_jq k) p) =
            ring_sum k (0..poly_deg k p)
              (\e. ring_mul k (coeff e p)
                     (laurent_coeff k i
                        (ring_pow (laurent_field k) (modular_jq k) e)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
    THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
    THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
                 `laurent_const (k:A ring)`; `\v:1. modular_jq (k:A ring)`;
                 `p:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!j. coeff j (p:(1->num)->A) IN ring_carrier k` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN
    UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_SUM; FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  BETA_TAC THEN MATCH_MP_TAC cm_lemma THEN EXISTS_TAC `e:num` THEN
  ASM_SIMP_TAC[RING_POW; MODULAR_JQ_POW_COEFF_LT]);;

let MODULAR_JQ_POLY_COEFF_SUBRING =
  let ord_lemma = prove
   (`!(k:A ring) (p:(1->num)->A).
     field k /\ p IN ring_carrier(poly_ring k (:1)) /\ ~(p = ring_0(poly_ring
       k (:1)))
     ==> laurent_ord k (poly_extend (k,laurent_field k) (laurent_const k)
                                    (\v:1. modular_jq k) p) = --(&(poly_deg k
                                      p))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LRF_ORD_UNIQUE THEN
  SUBGOAL_THEN `!j. coeff j (p:(1->num)->A) IN ring_carrier k` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN
    UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_JQ_POLY_EXTEND_COEFF] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sum k (0..poly_deg k p)
        (\e. ring_mul k (coeff e (p:(1->num)->A))
               (laurent_coeff k (--(&(poly_deg k p)))
                  (ring_pow (laurent_field k) (modular_jq k) e))) =
      ring_sum k (0..poly_deg k p)
        (\e. if e = poly_deg k p then coeff (poly_deg k p) p else ring_0 k)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[MODULAR_JQ_POW_COEFF_SELF;
        RING_MUL_RID] THEN
      SUBGOAL_THEN `--(&(poly_deg k (p:(1->num)->A))) < --(&e):int`
      ASSUME_TAC THENL
       [REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC]
         THEN
      ASM_SIMP_TAC[MODULAR_JQ_POW_COEFF_LT; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; LE_REFL] THEN
      ASM_MESON_TAC[POLY_TOP_NONZERO]];
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `e:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC
      THEN
    SUBGOAL_THEN `i < --(&e):int` ASSUME_TAC THENL
     [UNDISCH_TAC `i < --(&(poly_deg k (p:(1->num)->A))):int` THEN
      UNDISCH_TAC `e <= poly_deg k (p:(1->num)->A)` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[MODULAR_JQ_POW_COEFF_LT; RING_MUL_RZERO]]]) in
  let c1_lemma = prove
   (`!(k:A ring) (R:A->bool) (p:(1->num)->A).
        field k /\ R subring_of k /\ p IN ring_carrier(poly_ring k (:1)) /\
        (!n. laurent_coeff k n
               (poly_extend (k,laurent_field k) (laurent_const k)
                            (\v:1. modular_jq k) p) IN R)
        ==> !i. coeff i p IN R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial k (p:(1->num)->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. coeff j (p:(1->num)->A) IN ring_carrier k` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN
    UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (!e. i < e ==> coeff e (p:(1->num)->A) IN R) ==> coeff i p IN R`
  (LABEL_TAC "core") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `poly_deg k (p:(1->num)->A) < i` THENL
     [SUBGOAL_THEN `coeff i (p:(1->num)->A) = ring_0 k` SUBST1_TAC THENL
       [MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[IN_SUBRING_0]];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `--(&i):int`) THEN
      ASM_SIMP_TAC[MODULAR_JQ_POLY_EXTEND_COEFF] THEN
    ABBREV_TAC
     `f = \e. ring_mul k (coeff e (p:(1->num)->A))
                (laurent_coeff k (--(&i):int)
                   (ring_pow (laurent_field k) (modular_jq k) e))` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(f:num->A) i = coeff i p` ASSUME_TAC THENL
     [EXPAND_TAC "f" THEN ASM_SIMP_TAC[MODULAR_JQ_POW_COEFF_SELF;
       RING_MUL_RID]; ALL_TAC] THEN
    SUBGOAL_THEN
     `coeff i (p:(1->num)->A) =
      ring_sub k (ring_sum k (0..poly_deg k p) f)
                 (ring_sum k ((0..poly_deg k p) DELETE i) f)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `f:num->A`; `0..poly_deg k (p:(1->num)->A)`;
                     `i:num`] RING_SUM_DELETE) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                  ==> x = ring_sub r y (ring_sub r y x)`) THEN
      ASM_REWRITE_TAC[RING_SUM];
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_SUM THEN
      ASM_REWRITE_TAC[IN_DELETE; IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `e:num` THEN STRIP_TAC THEN EXPAND_TAC "f" THEN
      ASM_CASES_TAC `i < e:num` THENL
       [MATCH_MP_TAC IN_SUBRING_MUL THEN
         ASM_SIMP_TAC[MODULAR_JQ_POW_COEFF_SUBRING];
        SUBGOAL_THEN `--(&i) < --(&e):int` ASSUME_TAC THENL
         [REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT] THEN
          MAP_EVERY UNDISCH_TAC [`~(i < e:num)`; `~(e:num = i)`] THEN
          ARITH_TAC;
          ALL_TAC] THEN
        ASM_SIMP_TAC[MODULAR_JQ_POW_COEFF_LT; RING_MUL_RZERO; IN_SUBRING_0]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m i. poly_deg k (p:(1->num)->A) <= i + m ==> coeff i p IN R`
  MP_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "core" MATCH_MP_TAC THEN X_GEN_TAC `e:num` THEN DISCH_TAC THENL
     [SUBGOAL_THEN `coeff e (p:(1->num)->A) = ring_0 k` SUBST1_TAC THENL
       [MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC;
        ASM_SIMP_TAC[IN_SUBRING_0]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_TAC THEN X_GEN_TAC `i:num` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `poly_deg k (p:(1->num)->A)` THEN ARITH_TAC]) in
  prove
   (`!(k:A ring) (R:A->bool) (p:(1->num)->A).
        field k /\ R subring_of k /\ p IN ring_carrier(poly_ring k (:1)) /\
        (!n. laurent_coeff k n
               (poly_extend (k,laurent_field k) (laurent_const k)
                            (\v:1. modular_jq k) p) IN R)
        ==> (!i. coeff i p IN R) /\
            (~(p = ring_0(poly_ring k (:1)))
             ==> laurent_ord k
                   (poly_extend (k,laurent_field k) (laurent_const k)
                                (\v:1. modular_jq k) p) =
                 --(&(poly_deg k p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `R:A->bool`; `p:(1->num)->A`] c1_lemma) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] ord_lemma) THEN
    ASM_REWRITE_TAC[]]);;

(* Degree of k(j) over k(j^p) in characteristic p: a transcendental t is     *)
(* not in k(t^n) for n >= 2 (TRANSCENDENTAL_NOT_IN_SUBFIELD_POW),            *)
(* [k(t):k(t^p)] = p for p = char k prime with no perfectness hypothesis     *)
(* (EXTENSION_DEGREE_SUBFIELD_POW_TRANSCENDENTAL), and the theorem           *)
(* MODULAR_JQ_RELFINRANK_POW.                                                *)

let TRANSCENDENTAL_NOT_IN_SUBFIELD_POW =
  let arith_lemma = prove
   (`!n:num a:num b:num. 2 <= n ==> ~(n * a = 1 + n * b)`,
    REPEAT STRIP_TAC THEN
    DISJ_CASES_TAC(ARITH_RULE `(a:num) <= b \/ b + 1 <= a`) THENL
     [SUBGOAL_THEN `(n:num) * a <= n * b` MP_TAC THENL
       [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[ARITH_RULE `!x:num. ~(1 + x <= x)`]];
      SUBGOAL_THEN `(n:num) * (b + 1) <= n * a` MP_TAC THENL
       [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES;
          ARITH_RULE `!x n:num. x + n <= 1 + x <=> n <= 1`] THEN
        ASM_ARITH_TAC]]) in
  prove
 (`!(k:A ring) (l:B ring) h t n.
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\ 2 <= n
        ==> ~(t IN ring_carrier
                (subfield_generated l
                  (IMAGE h (ring_carrier k) UNION {ring_pow l t n})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  ABBREV_TAC `s = ring_pow l (t:B) n` THEN
  SUBGOAL_THEN `(s:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) s` ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k,l) (h:A->B) t` THEN
    ASM_REWRITE_TAC[transcendental_over] THEN EXPAND_TAC "s" THEN
    ASM_SIMP_TAC[ALGEBRAIC_OVER_POW_EQ; ARITH_RULE `2 <= n:num ==> ~(n = 0)`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B`; `t:B`]
    SUBFIELD_GENERATED_INSERT_FRACTIONS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(s:B) INSERT IMAGE (h:A->B) (ring_carrier k) =
                  IMAGE h (ring_carrier k) UNION {s}` SUBST1_TAC THENL
     [SET_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A`
   (X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_sub l (ring_pow l (poly_extend (k,l) (h:A->B) (\u. s)
     (p:(1->num)->A)) n)
     (ring_mul l s (ring_pow l (poly_extend (k,l) h (\u. s) (q:(1->num)->A))
       n)) =
    ring_0 l`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul l (t:B) (poly_extend (k,l) (h:A->B) (\u. s) (q:(1->num)->A)) =
      poly_extend (k,l) h (\u. s) (p:(1->num)->A)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_POW; POLY_EXTEND] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL; RING_POW; POLY_EXTEND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_pow k p n =
    poly_mul k (poly_var k one) (poly_pow k (q:(1->num)->A) n)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (k:A ring) (:1)`; `poly_pow k (p:(1->num)->A) n`;
      `poly_mul k (poly_var k one) (poly_pow k (q:(1->num)->A) n)`]
      RING_SUB_EQ_0) THEN
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_MUL;
                 RING_POLYNOMIAL_VAR] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `transcendental_over (k,l) (h:A->B) s` THEN
    ASM_REWRITE_TAC[transcendental_over; algebraic_over; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
      `poly_sub k (poly_pow k p n)
         (poly_mul k (poly_var k one) (poly_pow k (q:(1->num)->A) n))`) THEN
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_POW;
      RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_VAR; POLY_EXTEND_SUB;
      POLY_EXTEND_POW; POLY_EXTEND_MUL; POLY_EXTEND_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((q:(1->num)->A) = poly_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(poly_extend (k,l) (h:A->B) (\u. s) (q:(1->num)->A) = ring_0
      l)` THEN
    ASM_SIMP_TAC[POLY_EXTEND_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `~(poly_pow k (q:(1->num)->A) n = poly_0 k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `q:(1->num)->A`; `n:num`]
      INTEGRAL_DOMAIN_POW_EQ_0) THEN
    ASM_REWRITE_TAC[INTEGRAL_DOMAIN_POLY_RING; POLY_RING_CLAUSES;
                    IN_ELIM_THM; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(poly_var k one = poly_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `poly_deg (k:A ring):((1->num)->A)->num`) THEN
    REWRITE_TAC[POLY_DEG_VAR; POLY_DEG_0] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `poly_deg (k:A ring):((1->num)->A)->num` o
    check (fun th -> is_eq(concl th) &&
                     free_in `poly_var (k:A ring) one` (concl th))) THEN
  ASM_SIMP_TAC[POLY_DEG_POW; POLY_DEG_MUL; POLY_DEG_VAR; RING_POLYNOMIAL_VAR;
               RING_POLYNOMIAL_POW; FIELD_NONTRIVIAL] THEN
  MATCH_MP_TAC arith_lemma THEN ASM_REWRITE_TAC[]);;

let EXTENSION_DEGREE_SUBFIELD_POW_TRANSCENDENTAL =
  let frob_lemma = prove
   (`!(k:A ring) (l:B ring) h s.
        prime(ring_char k) /\ field_extension (k,l) h /\
        s SUBSET ring_carrier l
        ==> IMAGE (\x. ring_pow l x (ring_char k))
             (ring_carrier
               (subfield_generated l (IMAGE h (ring_carrier k) UNION s)))
                 SUBSET
            ring_carrier
             (subfield_generated l
               (IMAGE h (ring_carrier k) UNION
                IMAGE (\x. ring_pow l x (ring_char k)) s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`;
                 `\x. ring_pow (l:B ring) x (ring_char (k:A ring))`;
                 `IMAGE (h:A->B) (ring_carrier k) UNION s`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_char(l:B ring) = ring_char(k:A ring)`)) THEN
      MATCH_MP_TAC RING_MONOMORPHISM_FROBENIUS THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      REWRITE_TAC[UNION_SUBSET] THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[ring_homomorphism]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN REWRITE_TAC[IMAGE_UNION] THEN
  MATCH_MP_TAC(SET_RULE
   `(a:B->bool) SUBSET c ==> a UNION b SUBSET c UNION b`) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A` THEN
  DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `ring_pow k (c:A) (ring_char k)` THEN
  ASM_SIMP_TAC[RING_POW] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_POW]) in
  prove
 (`!(k:A ring) (l:B ring) h t.
        prime(ring_char k) /\ field_extension (k,l) h /\
        transcendental_over (k,l) h t
        ==> extension_degree
             (subfield_generated l
               (IMAGE h (ring_carrier k) UNION {ring_pow l t (ring_char k)}),
              subfield_generated l (IMAGE h (ring_carrier k) UNION {t})) I =
            ring_char k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
  (* k(t^p) <= k(t), k(t) purely inseparable over k(t^p) *)
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)}))
    SUBSET
    ring_carrier(subfield_generated l (IMAGE h (ring_carrier k) UNION {t}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; UNION_SUBSET; SING_SUBSET] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC RING_POW_IN_SUBFIELD_GENERATED THEN
      MATCH_MP_TAC(SET_RULE `!s. s SUBSET t /\ (x:B) IN s ==> x IN t`) THEN
      EXISTS_TAC `IMAGE (h:A->B) (ring_carrier k) UNION {t}` THEN
      REWRITE_TAC[IN_UNION; IN_SING] THEN
      MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET; SUBSET_REFL] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x. ring_pow l x (ring_char k))
          (ring_carrier(subfield_generated l
             (IMAGE (h:A->B) (ring_carrier k) UNION {t}))) SUBSET
    ring_carrier(subfield_generated l
      (IMAGE h (ring_carrier k) UNION {ring_pow l t (ring_char k)}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `{t:B}`]
      frob_lemma) THEN
    ASM_REWRITE_TAC[SING_SUBSET; IMAGE_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `purely_inseparable_extension
     (subfield_generated l
       (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)}),
      subfield_generated l (IMAGE h (ring_carrier k) UNION {t})) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:B->B`;
      `subfield_generated l
        (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)})`;
      `subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t})`]
      PURELY_INSEPARABLE_EXTENSION_EQ_POW) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET;
                 RING_CHAR_SUBFIELD_GENERATED; IMAGE_I] THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[EXP_1; IMAGE_I; RING_POW_SUBFIELD_GENERATED;
                    RING_CHAR_SUBFIELD_GENERATED] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      try fst(dest_const(fst(strip_comb(lhand(concl th))))) = "IMAGE"
      with Failure _ -> false)) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l t (ring_char k) IN
    ring_carrier(subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)})) /\
    t IN
    ring_carrier(subfield_generated l (IMAGE h (ring_carrier k) UNION {t}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[UNION_SUBSET; SING_SUBSET; IN_UNION; IN_SING; RING_POW];
    ALL_TAC] THEN
  (* t is a root of X^p - t^p over f = k(t^p) *)
  SUBGOAL_THEN
   `algebraic_over
     (subfield_generated l
       (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)}),
      l) I t /\
    poly_deg
     (subfield_generated l
       (IMAGE h (ring_carrier k) UNION {ring_pow l t (ring_char k)}))
     (minimal_polynomial
       (subfield_generated l
         (IMAGE h (ring_carrier k) UNION {ring_pow l t (ring_char k)}),l)
       I t) <= ring_char k`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `field(subfield_generated l
        (IMAGE (h:A->B) (ring_carrier k) UNION
         {ring_pow l t (ring_char k)})) /\
      field_extension
       (subfield_generated l
         (IMAGE h (ring_carrier k) UNION {ring_pow l t (ring_char k)}),l) I`
    MP_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                   FIELD_EXTENSION_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_pow l t (ring_char k) IN
      ring_carrier(subfield_generated l
        (IMAGE (h:A->B) (ring_carrier k) UNION
         {ring_pow l t (ring_char k)}))` THEN
    SPEC_TAC(`subfield_generated l
               (IMAGE (h:A->B) (ring_carrier k) UNION
                {ring_pow l t (ring_char k)})`,`f:B ring`) THEN
    GEN_TAC THEN DISCH_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN
     `poly_sub f (poly_pow f (poly_var f one) (ring_char(k:A ring)))
                 (poly_const f (ring_pow l (t:B) (ring_char k)))
      IN ring_carrier(poly_ring f (:1)) /\
      poly_deg f
       (poly_sub f (poly_pow f (poly_var f one) (ring_char k))
                   (poly_const f (ring_pow l t (ring_char k)))) =
      ring_char k /\
      poly_extend (f,l) I (\v:1. t)
       (poly_sub f (poly_pow f (poly_var f one) (ring_char k))
                   (poly_const f (ring_pow l t (ring_char k)))) = ring_0 l`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_POW;
                   RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST] THEN
      ASM_SIMP_TAC[POLY_DEG_SUB_CONST; RING_POLYNOMIAL_POW;
                   RING_POLYNOMIAL_VAR; POLY_DEG_VAR_POW; FIELD_NONTRIVIAL]
                     THEN
      ASM_SIMP_TAC[POLY_EXTEND_SUB; POLY_EXTEND_POW; POLY_EXTEND_VAR;
                   POLY_EXTEND_CONST; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
                   RING_POLYNOMIAL_CONST; FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   I_THM; RING_SUB_REFL; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(poly_sub f (poly_pow f (poly_var f one) (ring_char(k:A ring)))
                   (poly_const f (ring_pow l (t:B) (ring_char k))) =
        poly_0 f)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `poly_deg f
         (poly_sub f (poly_pow f (poly_var f one) (ring_char(k:A ring)))
                     (poly_const f (ring_pow l (t:B) (ring_char k)))) =
        ring_char k` THEN
      ASM_REWRITE_TAC[POLY_DEG_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC
       `poly_sub f (poly_pow f (poly_var f one) (ring_char(k:A ring)))
                   (poly_const f (ring_pow l (t:B) (ring_char k)))` THEN
      ASM_REWRITE_TAC[POLY_RING];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM(check (fun th ->
      try lhand(concl th) =
          `poly_deg f
            (poly_sub f (poly_pow f (poly_var f one) (ring_char(k:A ring)))
                        (poly_const f (ring_pow l (t:B) (ring_char k))))`
      with Failure _ -> false) th)]) THEN
    MATCH_MP_TAC POLY_DEG_DIVIDES_LE THEN EXISTS_TAC `(:1)` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MP_TAC(ISPECL
     [`I:B->B`; `f:B ring`; `l:B ring`; `t:B`;
      `poly_sub f (poly_pow f (poly_var f one) (ring_char(k:A ring)))
                  (poly_const f (ring_pow l (t:B) (ring_char k)))`]
      MINIMAL_POLYNOMIAL_DIVIDES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* k(t) = k(t^p)(t), of degree at most p over k(t^p) *)
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)})`;
    `l:B ring`; `t:B`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
  SUBGOAL_THEN
   `subfield_generated l
     (t INSERT
      ring_carrier(subfield_generated l
        (IMAGE (h:A->B) (ring_carrier k) UNION
         {ring_pow l t (ring_char k)}))) =
    subfield_generated l (IMAGE h (ring_carrier k) UNION {t})`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[INSERT_SUBSET];
      REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC
         `ring_carrier(subfield_generated l
            (IMAGE (h:A->B) (ring_carrier k) UNION
             {ring_pow l t (ring_char k)}))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
          ASM_REWRITE_TAC[] THEN SET_TAC[];
          MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
          REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
          SET_TAC[]];
        MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
        ASM_REWRITE_TAC[IN_INSERT; INSERT_SUBSET;
                        RING_CARRIER_SUBFIELD_GENERATED_SUBSET]]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  (* a power of p, not 1 (t is not in k(t^p)), at most p *)
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)})`;
    `subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t})`]
    PURELY_INSEPARABLE_EXTENSION_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED]] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  SUBGOAL_THEN
   `~(extension_degree
       (subfield_generated l
         (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)}),
        subfield_generated l (IMAGE h (ring_carrier k) UNION {t})) I = 1) /\
    extension_degree
     (subfield_generated l
       (IMAGE h (ring_carrier k) UNION {ring_pow l t (ring_char k)}),
      subfield_generated l (IMAGE h (ring_carrier k) UNION {t})) I <=
    ring_char(k:A ring)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`I:B->B`;
        `subfield_generated l
          (IMAGE (h:A->B) (ring_carrier k) UNION
           {ring_pow l t (ring_char k)})`;
        `subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t})`]
        EXTENSION_DEGREE_EQ_1) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET; IMAGE_I] THEN
      DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(fun th ->
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`;
                       `ring_char(k:A ring)`]
                         TRANSCENDENTAL_NOT_IN_SUBFIELD_POW) THEN
        REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[PRIME_GE_2];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(lhand(concl th))))) =
        "extension_degree" &&
        fst(dest_const(fst(strip_comb(rand(concl th))))) = "EXP"
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `ring_char(k:A ring)` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_char(k:A ring)`,`p:num`) THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `e = 0` THEN ASM_REWRITE_TAC[EXP] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[]
    THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
  REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC);;

let MODULAR_JQ_RELFINRANK_POW = prove
 (`!(k:A ring) p.
        field k /\ prime p /\ ring_char k = p
        ==> extension_degree
             (subfield_generated (laurent_field k)
               (ring_carrier
                 (subfield_generated (laurent_field k)
                   (IMAGE (laurent_const k) (ring_carrier k) UNION
                    {ring_pow (laurent_field k) (modular_jq k) p})) INTER
                ring_carrier
                 (subfield_generated (laurent_field k)
                   (IMAGE (laurent_const k) (ring_carrier k) UNION
                    {modular_jq k}))),
              subfield_generated (laurent_field k)
               (IMAGE (laurent_const k) (ring_carrier k) UNION
                {modular_jq k})) I =
            p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN
   `field_extension (k,laurent_field k) (laurent_const (k:A ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
                   `laurent_const (k:A ring)`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~a ==> a \/ b ==> b`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (k:A ring)`) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (laurent_field k)
     (ring_carrier
      (subfield_generated (laurent_field k)
      (IMAGE (laurent_const k) (ring_carrier k) UNION
       {ring_pow (laurent_field k) (modular_jq k) (ring_char k)})) INTER
      ring_carrier
      (subfield_generated (laurent_field (k:A ring))
      (IMAGE (laurent_const k) (ring_carrier k) UNION {modular_jq k}))) =
    subfield_generated (laurent_field k)
      (IMAGE (laurent_const k) (ring_carrier k) UNION
       {ring_pow (laurent_field k) (modular_jq k) (ring_char k)})`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN
    MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    REWRITE_TAC[SUBSET_INTER] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN ASM_SIMP_TAC[RING_POW];
      MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET; SUBSET_UNION; IN_UNION;
                      IN_SING] THEN
      ASM_SIMP_TAC[RING_POW];
      REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        MATCH_MP_TAC RING_POW_IN_SUBFIELD_GENERATED THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
        ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET; IN_UNION; IN_SING]]];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSION_DEGREE_SUBFIELD_POW_TRANSCENDENTAL THEN
    ASM_REWRITE_TAC[]);;
