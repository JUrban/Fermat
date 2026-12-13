(* ========================================================================= *)
(* The modular unit Delta(z) / Delta(q z) in a prolongation tuple: its first *)
(* residue.                                                                  *)
(*                                                                           *)
(* Let q be a prime, v a valuation ring over q of an algebraically closed    *)
(* field k0 over the rationals, with residue field kr and a field k of       *)
(* characteristic q over it, and let (redbar, iota, (w1,r1), (w2,r2)) be a   *)
(* prolongation tuple of v to the function field of X_0(N q) over k0. The    *)
(* modular unit u is the image over k0 of the series Delta(T) / Delta(T^q).  *)
(* This file proves:                                                         *)
(*  - X0F_MODULAR_UNIT_FST_INTEGER: u lies in the first ring w1; its first   *)
(*    residue is not zero, is the coefficientwise reduction of a series with *)
(*    coefficients in v and has order 1 - q as a Laurent series;             *)
(*  - X0F_MODULAR_UNIT_RESIDUE_FST_ORD_ZERO: for k algebraically closed the  *)
(*    first residue, read over k by iota, has order 0 at every affine place  *)
(*    of X_0(N) over k that is not supersingular;                            *)
(*  - X0NQ_TUPLE_MODULAR_UNIT_RESIDUE_PRODUCT: it is the product over the    *)
(*    supersingular values a of (j - a)^(12 DIV ec_jwidth_char k q a);       *)
(*  - X0NQ_TUPLE_MODULAR_UNIT_SS_ORD, X0NQ_TUPLE_MODULAR_UNIT_SS_ORD_POS:    *)
(*    its order at a supersingular place w, and at the image of w under the  *)
(*    arithmetic Frobenius, is 12 DIV (the width of the value of j at w)     *)
(*    times the ramification index of j at w; it is positive;                *)
(*  - X0NQ_TUPLE_MODULAR_UNIT_ORD_REGULAR_J: at a place of level N q that    *)
(*    holds j the unit and q^12 / u have order 0, and they and their         *)
(*    inverses lie in the place; X0NQ_REDUCE_FST_JBAR_REGULAR: a place of    *)
(*    level N q whose first reduction holds j holds j.                       *)
(*                                                                           *)
(* How the proofs go. The unit series has integer coefficients, order 1 - q  *)
(* and leading coefficient 1 (MODULAR_UNIT_SERIES_INTEGER_COEFFS,            *)
(* MODULAR_UNIT_SERIES_ORD), and the first residue of a series with          *)
(* coefficients in v is its coefficientwise reduction: that gives the first  *)
(* statement. The residue field kr of v is not the field k of the residue    *)
(* curve; but iota acts on coefficients too, and the coefficients are        *)
(* integers, so the first residue read over k is the series                  *)
(* Delta / Delta(T^q) over k itself                                          *)
(* (PROLONGATION_TUPLE_MODULAR_UNIT_IOTA_RESIDUE). Over an algebraically     *)
(* closed field of characteristic q that series is the product above: for    *)
(* 5 <= q by MODULAR_DELTA_JQ_PRODUCT and Delta(T^q) = Delta^q, for q = 2, 3 *)
(* because it is j^(q-1) and 0 is the only supersingular value               *)
(* (MODULAR_DELTA_QUOTIENT_PRODUCT_SSJSET). At a place that holds j only the *)
(* factor of the value of j can vanish                                       *)
(* (X0_PLACE_ORD_MODULAR_DELTA_QUOTIENT), and the arithmetic Frobenius fixes *)
(* a series with integer coefficients (ARITH_FROB_C_MODULAR_DELTA_QUOTIENT). *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*  - MODULAR_DELTA_QUOTIENT_COEFF_UNIT_SERIES,                              *)
(*    MODULAR_UNIT_SERIES_COEFFMAP_DELTA_QUOTIENT,                           *)
(*    MODULAR_DELTA_QUOTIENT_COEFFMAP_FIXED: the coefficients of             *)
(*    Delta / Delta(T^p) over any field;                                     *)
(*  - MODULAR_DELTA_QUOTIENT_PRODUCT_SSJSET and its form in the function     *)
(*    field of X_0(N): the product for every prime;                          *)
(*  - X0_FUNCTION_FIELD_JQ_SUB_CONST: j - a is a function other than zero;   *)
(*  - X0_PLACE_ORD_MODULAR_DELTA_QUOTIENT,                                   *)
(*    X0_SS_PLACE_ORD_MODULAR_DELTA_QUOTIENT,                                *)
(*    ARITH_FROB_C_MODULAR_DELTA_QUOTIENT: the orders of the unit over k;    *)
(*  - MODULAR_UNIT_COEFFMAP_IN_LEVEL, MODULAR_UNIT_ORD_REGULAR_J: the unit   *)
(*    at level N q over k0;                                                  *)
(*  - PLACE_SPECIALIZATION_JBAR_REGULAR.                                     *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

(* The needs lines. The lines with priorities, and the line for              *)
(* Elliptic/ectatepar.ml, make every file below be read under an order of    *)
(* the numeral priorities under which it has been read before.               *)
let mg_modular_unit_residue_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_width_base.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_glue_sep.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_fibres.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ectatepar.ml";;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ss_hasse.ml";;
type_invention_error := false;;
needs "FLT/unitseriesresidue.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesord.ml";;
type_invention_error := true;;

let mg_modular_unit_residue_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* THE UNIT Delta / Delta(T^p) OVER ANY FIELD HAS THE INTEGER                *)
(* COEFFICIENTS OF THE UNIT SERIES.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Over every field k the coefficients of Delta / Delta(T^p) are the images  *)
(* of the integer coefficients of the unit series over the rationals: both   *)
(* are F / T^(p-1) for one power series F with integer coefficients.         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DELTA_QUOTIENT_COEFF_UNIT_SERIES = prove
 (`!p (k:A ring) i n.
        ~(p = 0) /\ field k /\
        laurent_coeff rational_field i (modular_unit_series p) =
        ring_of_int rational_field n
        ==> laurent_coeff k i
             (ring_mul (laurent_field k)
               (laurent_ofint k
                 (ring_mul (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) modular_etaunit))
               (ring_inv (laurent_field k)
                 (laurent_qexpand k p
                   (laurent_ofint k
                     (ring_mul (powser_ring integer_ring {0})
                       (poly_var integer_ring 0) modular_etaunit))))) =
            ring_of_int k n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[modular_unit_series; delta_series_n; DELTA_SERIES_OFINT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[MODULAR_DELTA_QEXPAND_QUOTIENT; FIELD_RATIONAL_FIELD] THEN
  W(fun (_,w) -> ABBREV_TAC
    (mk_eq(mk_var("ff",`:(num->num)->int`),
           rand(find_term (fun t -> is_comb t &&
              rator t = `laurent_ofint rational_field`) w)))) THEN
  ASM_SIMP_TAC[RING_DIV; SB_OFINT_COEFF; RING_POW; LRF_BASICS;
               FIELD_RATIONAL_FIELD; LAURENT_COEFF_MUL_T_POW] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[RING_OF_INT_EQ; RING_CHAR_RATIONAL_FIELD; INT_CONG_MOD_0] THEN
    SIMP_TAC[INT_CONG_REFL];
    DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[RING_OF_INT_EQ_0; RING_CHAR_RATIONAL_FIELD;
                INT_DIVIDES_ZERO] THEN
    SIMP_TAC[RING_OF_INT_0]]);;

(* ------------------------------------------------------------------------- *)
(* Hence a coefficientwise map of the unit series over the rationals that    *)
(* sends every integer to itself gives Delta / Delta(T^p) over k (the map    *)
(* need not be a homomorphism on all rationals: a reduction is defined on a  *)
(* valuation ring only).                                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_UNIT_SERIES_COEFFMAP_DELTA_QUOTIENT = prove
 (`!p (k:A ring) (h:real->A).
        ~(p = 0) /\ field k /\
        (!n. h(ring_of_int rational_field n) = ring_of_int k n)
        ==> laurent_coeffmap (rational_field,k) h (modular_unit_series p) =
            ring_mul (laurent_field k)
              (laurent_ofint k
                (ring_mul (powser_ring integer_ring {0})
                  (poly_var integer_ring 0) modular_etaunit))
              (ring_inv (laurent_field k)
                (laurent_qexpand k p
                  (laurent_ofint k
                    (ring_mul (powser_ring integer_ring {0})
                      (poly_var integer_ring 0) modular_etaunit))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_coeffmap] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] MODULAR_DELTA_QUOTIENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
   [GSYM(MATCH_MP LAURENT_OF_COEFF
      (CONJ (ASSUME `field (k:A ring)`) th))]) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:int` THEN
  MP_TAC(SPEC `p:num` MODULAR_UNIT_SERIES_INTEGER_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:int` o SPEC `i:int` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MODULAR_DELTA_QUOTIENT_COEFF_UNIT_SERIES THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* And a coefficientwise map of k((T)) that fixes the integers of k fixes    *)
(* Delta / Delta(T^p) (so the arithmetic Frobenius of a field of prime       *)
(* characteristic fixes it).                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DELTA_QUOTIENT_COEFFMAP_FIXED = prove
 (`!p (k:A ring) (h:A->A).
        ~(p = 0) /\ field k /\
        (!n. h(ring_of_int k n) = ring_of_int k n)
        ==> laurent_coeffmap (k,k) h
             (ring_mul (laurent_field k)
               (laurent_ofint k
                 (ring_mul (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) modular_etaunit))
               (ring_inv (laurent_field k)
                 (laurent_qexpand k p
                   (laurent_ofint k
                     (ring_mul (powser_ring integer_ring {0})
                       (poly_var integer_ring 0) modular_etaunit))))) =
            ring_mul (laurent_field k)
              (laurent_ofint k
                (ring_mul (powser_ring integer_ring {0})
                  (poly_var integer_ring 0) modular_etaunit))
              (ring_inv (laurent_field k)
                (laurent_qexpand k p
                  (laurent_ofint k
                    (ring_mul (powser_ring integer_ring {0})
                      (poly_var integer_ring 0) modular_etaunit))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_coeffmap] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] MODULAR_DELTA_QUOTIENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
   [GSYM(MATCH_MP LAURENT_OF_COEFF
      (CONJ (ASSUME `field (k:A ring)`) th))]) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:int` THEN
  MP_TAC(SPEC `p:num` MODULAR_UNIT_SERIES_INTEGER_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:int` o SPEC `i:int` o CONJUNCT2) THEN
  MP_TAC(ISPECL [`p:num`; `k:A ring`; `i:int`; `n:int`]
    MODULAR_DELTA_QUOTIENT_COEFF_UNIT_SERIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Delta / Delta(T^q) IN CHARACTERISTIC q IS A PRODUCT OVER THE              *)
(* SUPERSINGULAR j-INVARIANTS, FOR EVERY PRIME q.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Over an algebraically closed field k of prime characteristic q:           *)
(* Delta / Delta(T^q) = prod (j - a)^(12 DIV ec_jwidth_char k q a) over the  *)
(* supersingular values a. For 5 <= q this is MODULAR_DELTA_JQ_PRODUCT with  *)
(* Delta(T^q) = Delta^q; for q = 2, 3 the only supersingular value is 0, the *)
(* exponent is q - 1, and Delta / Delta(T^q) = j^(q-1).                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DELTA_QUOTIENT_PRODUCT_SSJSET = prove
 (`!q (k:A ring).
        algebraically_closed_field k /\ prime q /\ ring_char k = q
        ==> ring_mul (laurent_field k)
              (laurent_ofint k
                (ring_mul (powser_ring integer_ring {0})
                  (poly_var integer_ring 0) modular_etaunit))
              (ring_inv (laurent_field k)
                (laurent_qexpand k q
                  (laurent_ofint k
                    (ring_mul (powser_ring integer_ring {0})
                      (poly_var integer_ring 0) modular_etaunit)))) =
            ring_product (laurent_field k) (ec_ssjset q k)
             (\a. ring_pow (laurent_field k)
                   (ring_sub (laurent_field k) (modular_jq k)
                      (laurent_const k a))
                   (12 DIV ec_jwidth_char k q a))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_CASES_TAC `q < 5` THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`]
      MODULAR_DELTA_QEXPAND_QUOTIENT_CHARP_SMALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`] EC_SSJSET_SMALL_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `laurent_const k (ring_0 (k:A ring)) = ring_0(laurent_field k)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[LAURENT_CONST; RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    REWRITE_TAC[RING_PRODUCT_SING; EC_JWIDTH_CHAR] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_POW] THEN
    MP_TAC(SPEC `q:num` PRIME_LT_5_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `5 <= q /\ ~(q = 2) /\ ~(q = 3)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[EC_JWIDTH_CHAR] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`] MODULAR_DELTA_JQ_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_DELTA_OFINT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_mul (powser_ring integer_ring {0})
       (poly_var integer_ring 0) modular_etaunit`] SB_OFINT_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `d = laurent_ofint (k:A ring)
         (ring_mul (powser_ring integer_ring {0})
           (poly_var integer_ring 0) modular_etaunit)` THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `ec_ssjset q (k:A ring)`;
    `\a. ring_pow (laurent_field (k:A ring))
           (ring_sub (laurent_field k) (modular_jq k) (laurent_const k a))
           (12 DIV ec_jwidth k a)`] RING_PRODUCT) THEN
  ABBREV_TAC
   `pp = ring_product (laurent_field (k:A ring)) (ec_ssjset q k)
          (\a. ring_pow (laurent_field k)
                (ring_sub (laurent_field k) (modular_jq k)
                   (laurent_const k a))
                (12 DIV ec_jwidth k a))` THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dco")) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand k q d = ring_pow (laurent_field (k:A ring)) d q`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_POW_CHAR_QEXPAND_INT THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    MESON_TAC[RING_OF_INT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field k) d q =
    ring_mul (laurent_field k) d
     (ring_pow (laurent_field (k:A ring)) d (q - 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC FIELD_MUL_INV_MUL_CANCEL THEN
  ASM_SIMP_TAC[LRF_BASICS; RING_POW] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ring_1(laurent_field (k:A ring))`))
  THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* In the function field of X_0(N) over k: j - a is a function other than    *)
(* zero for every constant a (j is transcendental over k).                   *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_JQ_SUB_CONST = prove
 (`!(k:A ring) N a.
        field k /\ ~(N = 0) /\ a IN ring_carrier k
        ==> laurent_const k a IN ring_carrier(x0_function_field k N) /\
            ~(modular_jq k = laurent_const k a) /\
            ring_sub (x0_function_field k N) (modular_jq k)
              (laurent_const k a) IN ring_carrier(x0_function_field k N) /\
            ~(ring_sub (x0_function_field k N) (modular_jq k)
                (laurent_const k a) = ring_0(x0_function_field k N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ext") THEN
  USE_THEN "ext" (MP_TAC o REWRITE_RULE[field_extension]) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fxk mono" THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k (a:A) IN ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(modular_jq (k:A ring) = laurent_const k a)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`]
      X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[transcendental_over] THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The product for Delta / Delta(T^q) read in the function field of X_0(N)   *)
(* over k, in which the unit therefore lies.                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DELTA_QUOTIENT_PRODUCT_SSJSET_X0 = prove
 (`!q (k:A ring) N.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0)
        ==> ring_mul (laurent_field k)
              (laurent_ofint k
                (ring_mul (powser_ring integer_ring {0})
                  (poly_var integer_ring 0) modular_etaunit))
              (ring_inv (laurent_field k)
                (laurent_qexpand k q
                  (laurent_ofint k
                    (ring_mul (powser_ring integer_ring {0})
                      (poly_var integer_ring 0) modular_etaunit)))) IN
            ring_carrier(x0_function_field k N) /\
            ring_mul (laurent_field k)
              (laurent_ofint k
                (ring_mul (powser_ring integer_ring {0})
                  (poly_var integer_ring 0) modular_etaunit))
              (ring_inv (laurent_field k)
                (laurent_qexpand k q
                  (laurent_ofint k
                    (ring_mul (powser_ring integer_ring {0})
                      (poly_var integer_ring 0) modular_etaunit)))) =
            ring_product (x0_function_field k N) (ec_ssjset q k)
             (\a. ring_pow (x0_function_field k N)
                   (ring_sub (x0_function_field k N) (modular_jq k)
                      (laurent_const k a))
                   (12 DIV ec_jwidth_char k q a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC(MESON[RING_PRODUCT]
   `(x:Z) = ring_product r (s:W->bool) f
    ==> x IN ring_carrier r /\ x = ring_product r s f`) THEN
  SUBGOAL_THEN
   `!a. a IN ec_ssjset q (k:A ring)
        ==> ring_pow (x0_function_field k N)
              (ring_sub (x0_function_field k N) (modular_jq k)
                 (laurent_const k a))
              (12 DIV ec_jwidth_char k q a) IN
            ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN REWRITE_TAC[ec_ssjset; IN_ELIM_THM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN MATCH_MP_TAC RING_POW THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_JQ_SUB_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`]
    MODULAR_DELTA_QUOTIENT_PRODUCT_SSJSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`;
    `IMAGE (laurent_const k) (ring_carrier k) UNION
     {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}`;
    `ec_ssjset q (k:A ring)`;
    `\a. ring_pow (x0_function_field (k:A ring) N)
           (ring_sub (x0_function_field k N) (modular_jq k)
              (laurent_const k a))
           (12 DIV ec_jwidth_char k q a)`]
   RING_PRODUCT_SUBFIELD_GENERATED_EQ) THEN
  REWRITE_TAC[GSYM x0_function_field] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED; ring_sub;
              SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The order of Delta / Delta(T^q) at a place y of X_0(N) over k that holds  *)
(* j: if the value c of j at y is supersingular it is 12 DIV (the width of   *)
(* c) times the order of j - c at y, and else it is 0. (In the product only  *)
(* the factor of c can vanish at y: j - a has the value c - a there.)        *)
(* ------------------------------------------------------------------------- *)

let X0_PLACE_ORD_MODULAR_DELTA_QUOTIENT = prove
 (`!q (k:A ring) N y.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        modular_jq k IN y
        ==> curve_ord (x0_function_field k N) y
             (ring_mul (laurent_field k)
               (laurent_ofint k
                 (ring_mul (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) modular_etaunit))
               (ring_inv (laurent_field k)
                 (laurent_qexpand k q
                   (laurent_ofint k
                     (ring_mul (powser_ring integer_ring {0})
                       (poly_var integer_ring 0) modular_etaunit))))) =
            if curve_eval (k,x0_function_field k N) (laurent_const k) y
                 (modular_jq k) IN ec_ssjset q k
            then &(12 DIV ec_jwidth_char k q
                     (curve_eval (k,x0_function_field k N) (laurent_const k)
                        y (modular_jq k))) *
                 curve_ord (x0_function_field k N) y
                   (ring_sub (x0_function_field k N) (modular_jq k)
                     (laurent_const k
                       (curve_eval (k,x0_function_field k N)
                          (laurent_const k) y (modular_jq k))))
            else &0`,
  let yv = `y:(((1->num)->A)#((1->num)->A)->bool)->bool` in
  REPEAT GEN_TAC THEN INTRO_TAC "ack pq ch nz pl jy" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `N:num`]
    MODULAR_DELTA_QUOTIENT_PRODUCT_SSJSET_X0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ABBREV_TAC
   `c = curve_eval ((k:A ring),x0_function_field k N) (laurent_const k) y
          (modular_jq k)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ext") THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; yv]
    X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "deg") THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`; yv] CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "fx" (el 0 ths) THEN LABEL_TAC "ysub" (el 2 ths) THEN
    LABEL_TAC "ycon" (el 6 ths)) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k /\ ~(a = c)
        ==> curve_ord (x0_function_field (k:A ring) N) y
              (ring_sub (x0_function_field k N) (modular_jq k)
                 (laurent_const k a)) = &0`
  (LABEL_TAC "zero") THENL
   [X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`; `a:A`]
      X0_FUNCTION_FIELD_JQ_SUB_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`; yv; `modular_jq (k:A ring)`;
                   `a:A`] CURVE_EVAL_EQ_CONST) THEN
    ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
    SUBGOAL_THEN `~(c:A = a)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`; yv;
                   `ring_sub (x0_function_field (k:A ring) N) (modular_jq k)
                      (laurent_const k a)`] CURVE_PLACE_ORD_NONNEG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_SIMP_TAC[];
      INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    yv; `ec_ssjset q (k:A ring)`;
    `\a. ring_pow (x0_function_field (k:A ring) N)
           (ring_sub (x0_function_field k N) (modular_jq k)
              (laurent_const k a))
           (12 DIV ec_jwidth_char k q a)`] CURVE_ORD_RING_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_EC_SSJSET] THEN ANTS_TAC THENL
   [X_GEN_TAC `a:A` THEN REWRITE_TAC[ec_ssjset; IN_ELIM_THM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`; `a:A`]
      X0_FUNCTION_FIELD_JQ_SUB_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ISUM_DELTA] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `a:A` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[ec_ssjset; IN_ELIM_THM]) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `a:A`]
    X0_FUNCTION_FIELD_JQ_SUB_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    yv;
    `ring_sub (x0_function_field (k:A ring) N) (modular_jq k)
       (laurent_const k a)`;
    `12 DIV ec_jwidth_char (k:A ring) q a`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `a:A = c` THENL
   [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[INT_MUL_RZERO]]);;

(* ========================================================================= *)
(* THE ORDER AT THE SUPERSINGULAR PLACES AND AT THEIR FROBENIUS IMAGES.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The arithmetic Frobenius of the function field of X_0(N) over k fixes     *)
(* Delta / Delta(T^q): the coefficients are integers of k, and the q-th      *)
(* power fixes them.                                                         *)
(* ------------------------------------------------------------------------- *)

let ARITH_FROB_C_MODULAR_DELTA_QUOTIENT = prove
 (`!q (k:A ring) N.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0)
        ==> FST(arith_frob_c k q N)
             (ring_mul (laurent_field k)
               (laurent_ofint k
                 (ring_mul (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) modular_etaunit))
               (ring_inv (laurent_field k)
                 (laurent_qexpand k q
                   (laurent_ofint k
                     (ring_mul (powser_ring integer_ring {0})
                       (poly_var integer_ring 0) modular_etaunit))))) =
            ring_mul (laurent_field k)
              (laurent_ofint k
                (ring_mul (powser_ring integer_ring {0})
                  (poly_var integer_ring 0) modular_etaunit))
              (ring_inv (laurent_field k)
                (laurent_qexpand k q
                  (laurent_ofint k
                    (ring_mul (powser_ring integer_ring {0})
                      (poly_var integer_ring 0) modular_etaunit))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `N:num`]
    MODULAR_DELTA_QUOTIENT_PRODUCT_SSJSET_X0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[arith_frob_c] THEN
  MATCH_MP_TAC MODULAR_DELTA_QUOTIENT_COEFFMAP_FIXED THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
  ASM_REWRITE_TAC[ring_endomorphism] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a supersingular place w of X_0(N) over k, with c the value of j at w:  *)
(* the order of Delta / Delta(T^q) at w, and at the image of w under the     *)
(* arithmetic Frobenius, is (12 DIV the width of c) times the ramification   *)
(* index of j at w; it is positive.                                          *)
(* ------------------------------------------------------------------------- *)

let X0_SS_PLACE_ORD_MODULAR_DELTA_QUOTIENT = prove
 (`!q (k:A ring) N w.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\ w IN ss_places q N k
        ==> curve_ord (x0_function_field k N) w
             (ring_mul (laurent_field k)
               (laurent_ofint k
                 (ring_mul (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) modular_etaunit))
               (ring_inv (laurent_field k)
                 (laurent_qexpand k q
                   (laurent_ofint k
                     (ring_mul (powser_ring integer_ring {0})
                       (poly_var integer_ring 0) modular_etaunit))))) =
            &((12 DIV ec_jwidth_char k q
                  (curve_eval (k,x0_function_field k N) (laurent_const k) w
                     (modular_jq k))) *
              place_ramification_j k N w) /\
            curve_ord (x0_function_field k N)
              (IMAGE (FST(arith_frob_c k q N)) w)
             (ring_mul (laurent_field k)
               (laurent_ofint k
                 (ring_mul (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) modular_etaunit))
               (ring_inv (laurent_field k)
                 (laurent_qexpand k q
                   (laurent_ofint k
                     (ring_mul (powser_ring integer_ring {0})
                       (poly_var integer_ring 0) modular_etaunit))))) =
            &((12 DIV ec_jwidth_char k q
                  (curve_eval (k,x0_function_field k N) (laurent_const k) w
                     (modular_jq k))) *
              place_ramification_j k N w) /\
            0 < (12 DIV ec_jwidth_char k q
                   (curve_eval (k,x0_function_field k N) (laurent_const k) w
                      (modular_jq k))) *
                place_ramification_j k N w`,
  let wv = `w:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and dq =
   `ring_mul (laurent_field (k:A ring))
      (laurent_ofint k
        (ring_mul (powser_ring integer_ring {0})
          (poly_var integer_ring 0) modular_etaunit))
      (ring_inv (laurent_field k)
        (laurent_qexpand k q
          (laurent_ofint k
            (ring_mul (powser_ring integer_ring {0})
              (poly_var integer_ring 0) modular_etaunit))))` in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SS_PLACES; IN_ELIM_THM; IS_SUPERSINGULAR_PLACE;
              IS_AFFINE_GEOM_PLACE] THEN
  INTRO_TAC "ack pq ch nz pw deg (jw jnw) ss" THEN
  SUBGOAL_THEN `field(k:A ring) /\ perfect_field k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `N:num`; wv]
    X0_PLACE_ORD_MODULAR_DELTA_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ow") THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `N:num`]
    ARITH_FROB_C_MODULAR_DELTA_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sd") THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `N:num`]
    MODULAR_DELTA_QUOTIENT_PRODUCT_SSJSET_X0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    ARITH_FROB_C_RING_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `FST(arith_frob_c (k:A ring) q N)`; wv; dq] CURVE_ORD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `c = curve_eval ((k:A ring),x0_function_field k N) (laurent_const k) w
          (modular_jq k)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` (LABEL_TAC "cc") THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `c:A`]
    X0_FUNCTION_FIELD_JQ_SUB_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < curve_ord (x0_function_field (k:A ring) N) w
          (ring_sub (x0_function_field k N) (modular_jq k)
             (laurent_const k c))`
  (LABEL_TAC "tp0") THENL
   [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`; wv; `modular_jq (k:A ring)`;
                   `c:A`] CURVE_EVAL_EQ_CONST) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(place_ramification_j (k:A ring) N w):int =
    curve_ord (x0_function_field k N) w
      (ring_sub (x0_function_field k N) (modular_jq k) (laurent_const k c))`
  (LABEL_TAC "rdef") THENL
   [REWRITE_TAC[place_ramification_j] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&0 <= curve_ord (x0_function_field (k:A ring) N) w
              (ring_sub (x0_function_field k N) (modular_jq k)
                 (laurent_const k c))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[INT_LT_IMP_LE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_MAX] THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  REWRITE_TAC[LT_MULT] THEN CONJ_TAC THENL
   [REWRITE_TAC[EC_JWIDTH_CHAR; ec_jwidth] THEN
    REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE MODULAR UNIT IN THE FIRST RING OF A PROLONGATION TUPLE.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The unit series Delta(z) / Delta(q z) lies in the full field of level     *)
(* N q over the rationals, and its image under the coefficient map in the    *)
(* field of level N q over k0.                                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_UNIT_COEFFMAP_IN_LEVEL = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(q = 0)
        ==> modular_unit_series q IN
            ring_carrier(x0_function_field_full rational_field (N * q)) /\
            laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
            IN ring_carrier(modular_function_field_bar k0 hq (N * q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `q:num`; `N * q`]
      X0_FUNCTION_FIELD_FULL_MONO) THEN
    ANTS_TAC THENL [MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD_FULL];
    DISCH_TAC THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD;
                 MODULAR_UNIT_SERIES_IN_CARRIER] THEN
    REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In a prolongation tuple the image u of the unit series has coefficients   *)
(* in v, so it lies in the first ring, its first residue is its              *)
(* coefficientwise reduction, and the coefficients of that reduction are     *)
(* the images of the integer coefficients of the unit series.                *)
(* ------------------------------------------------------------------------- *)

let PROLONGATION_TUPLE_MODULAR_UNIT_FST = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 u.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(q = 0) /\
        v subring_of k0 /\ field kr /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
        ==> u IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            u IN laurent_integral_coeffs k0 v /\
            u IN w1 /\
            r1 u = laurent_coeffmap (k0,kr) res u /\
            laurent_coeffmap (k0,kr) res u IN
            ring_carrier(laurent_field kr) /\
            (!i. laurent_coeff kr i (laurent_coeffmap (k0,kr) res u) =
                 res(hq(laurent_coeff rational_field i
                          (modular_unit_series q))))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 hom qz vs fkr hres pt ueq" THEN
  REMOVE_THEN "ueq" (ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC `q:num` MODULAR_UNIT_SERIES_INTEGER_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    MODULAR_UNIT_COEFFMAP_IN_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`;
                 `modular_unit_series q`]
    LAURENT_COEFFMAP_INTEGER_COEFFS_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "pt" (fun th ->
    MP_TAC(SPEC `u:((1->num)->B)#((1->num)->B)->bool`
     (el 6 (CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th))))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `kr:C ring`; `v:B->bool`; `res:B->C`;
                 `u:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
  MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`;
                 `modular_unit_series q`] LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE CARD ON THE FIRST INTEGERS: in a prolongation tuple the modular unit  *)
(* lies in the first ring; its first residue is not zero, is the             *)
(* coefficientwise reduction of a series with coefficients in v, and has     *)
(* order 1 - q as a Laurent series (the unit series has order 1 - q with     *)
(* leading coefficient 1: MODULAR_UNIT_SERIES_ORD).                          *)
(* ------------------------------------------------------------------------- *)

let X0F_MODULAR_UNIT_FST_INTEGER = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 f.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ f IN
       ring_carrier(modular_function_field_bar k0 hq (N * q)) /\ f =
       laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
   ==> f IN w1 /\ ~(r1 f = ring_0(x0_function_field_full kr N)) /\
       f IN laurent_integral_coeffs k0 v /\
       r1 f = laurent_coeffmap (k0,kr) res f /\
       laurent_ord kr (r1 f) = &1 - &q`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires " ^
             "kres pt fin feq") THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` (LABEL_TAC "vs") THENL
   [ASM_SMT_TAC[valuation_lies_over; valuation_subring]; ALL_TAC] THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(INST [`f:((1->num)->B)#((1->num)->B)->bool`,
               `u:((1->num)->B)#((1->num)->B)->bool`]
    (SPEC_ALL PROLONGATION_TUPLE_MODULAR_UNIT_FST)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `q:num` MODULAR_UNIT_SERIES_ORD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(hq:real->B) (&1) = ring_1 k0 /\ (hq:real->B) (&0) = ring_0 k0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0;
                  RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `(res:B->C) (ring_1 k0) = ring_1 kr /\
                (res:B->C) (ring_0 k0) = ring_0 kr`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0;
                  SUBRING_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&1 - &q:int` o
      check (is_forall o concl)) THEN
    ASM_SIMP_TAC[LRF_COEFF_0] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    MATCH_MP_TAC LRF_ORD_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[FIELD_NONTRIVIAL];
      X_GEN_TAC `i:int` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`q:num`; `i:int`] MODULAR_UNIT_SERIES_COEFF_LT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The first residue of the modular unit, read over k by the map iota of     *)
(* the tuple, is Delta / Delta(T^q) over k: a function of level N over k     *)
(* that is not zero. (The coefficients of the unit are integers, the         *)
(* residue and iota act on coefficients, and the three maps hq, res and      *)
(* redbar send integers to integers.)                                        *)
(* ------------------------------------------------------------------------- *)

let PROLONGATION_TUPLE_MODULAR_UNIT_IOTA_RESIDUE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 u.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(q = 0) /\
        v subring_of k0 /\ field kr /\ field k /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
        ==> r1 u IN ring_carrier(x0_function_field_full kr N) /\
            iota(r1 u) IN ring_carrier(x0_function_field k N) /\
            iota(r1 u) =
            ring_mul (laurent_field k)
              (laurent_ofint k
                (ring_mul (powser_ring integer_ring {0})
                  (poly_var integer_ring 0) modular_etaunit))
              (ring_inv (laurent_field k)
                (laurent_qexpand k q
                  (laurent_ofint k
                    (ring_mul (powser_ring integer_ring {0})
                      (poly_var integer_ring 0) modular_etaunit)))) /\
            ~(iota(r1 u) = ring_0(x0_function_field k N))`,
  let incar = MESON[RING_HOMOMORPHISM_IN_CARRIER]
   `ring_homomorphism (r,r') (f:X->Y)
    ==> !x. x IN ring_carrier r ==> f x IN ring_carrier r'` in
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 hom qz vs fkr fk hres pt ueq" THEN
  REMOVE_THEN "ueq" (ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC_ALL PROLONGATION_TUPLE_MODULAR_UNIT_FST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "pt" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "rb" (el 0 ths) THEN LABEL_TAC "ih" (el 2 ths) THEN
    LABEL_TAC "ic" (el 3 ths) THEN
    MP_TAC(SPEC `u:((1->num)->B)#((1->num)->B)->bool`
     (el 5 (CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING (el 4 ths)))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "ih" (fun th -> MP_TAC(ISPEC
    `laurent_coeffmap (k0:B ring,kr:C ring) res u` (MATCH_MP incar th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "ic" (MP_TAC o SPEC
    `laurent_coeffmap (k0:B ring,kr:C ring) res u`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (kr:C ring,k:A ring) redbar
      (laurent_coeffmap (k0:B ring,kr) res u) =
    laurent_coeffmap (rational_field,k)
      (\x. redbar(res((hq:real->B) x))) (modular_unit_series q)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [laurent_coeffmap] THEN
    GEN_REWRITE_TAC RAND_CONV [laurent_coeffmap] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`;
                 `\x:real. (redbar:C->A)((res:B->C)((hq:real->B) x))`]
    MODULAR_UNIT_SERIES_COEFFMAP_DELTA_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "hom" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
    USE_THEN "hres" (fun th ->
      REWRITE_TAC[REWRITE_RULE[RING_OF_INT_SUBRING_GENERATED]
        (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)]) THEN
    USE_THEN "rb" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]);
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] MODULAR_DELTA_QUOTIENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[x0_function_field; SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* THE CARD ON THE ORDINARY PLACES: the first residue of the modular unit,   *)
(* read over k, has order 0 at every affine place of X_0(N) over k that is   *)
(* not supersingular. (It is Delta / Delta(T^q) over k; over the             *)
(* algebraically closed field k an affine place where j has a supersingular  *)
(* value is a supersingular place.)                                          *)
(* ------------------------------------------------------------------------- *)

let X0F_MODULAR_UNIT_RESIDUE_FST_ORD_ZERO = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 f u.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
       algebraically_closed_field k /\
   f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\ f =
       laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\ f
       IN w1 /\
   curve_place (k,x0_function_field k N) (laurent_const k) u /\
       is_affine_geom_place k N u /\ ~(u IN ss_places q N k)
   ==> curve_ord (x0_function_field k N) u (iota(r1 f)) = &0`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires " ^
             "kres pt ack fin feq fw1 pl aff nss") THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` (LABEL_TAC "vs") THENL
   [ASM_SMT_TAC[valuation_lies_over; valuation_subring]; ALL_TAC] THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(INST [`f:((1->num)->B)#((1->num)->B)->bool`,
               `u:((1->num)->B)#((1->num)->B)->bool`]
    (SPEC_ALL PROLONGATION_TUPLE_MODULAR_UNIT_IOTA_RESIDUE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `N:num`;
                 `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0_PLACE_ORD_MODULAR_DELTA_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "aff" (ACCEPT_TAC o CONJUNCT1 o
      REWRITE_RULE[IS_AFFINE_GEOM_PLACE]);
    DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "nss" MP_TAC THEN
  REWRITE_TAC[SS_PLACES; IN_ELIM_THM; IS_SUPERSINGULAR_PLACE] THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED]);;

(* ========================================================================= *)
(* THE UNIT AND q^12 / u AT THE PLACES OF LEVEL N q WHERE j IS REGULAR.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* At a place W of the field of level N q over k0 that holds j the modular   *)
(* unit u has order 0 (ORD_COEFF_EMB_MODULAR_UNIT_SERIES_EQ_0_OF_NOT_IS_CUSP *)
(* at the level N q), and so has the constant q^12 times its inverse; u,     *)
(* q^12 / u and their inverses lie in W. No prolongation is needed.          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_UNIT_ORD_REGULAR_J = prove
 (`!(k0:B ring) (hq:real->B) N q W u.
        field k0 /\ ring_monomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        ~(q = 0) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        modular_jbar k0 hq IN W /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
        ==> u IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ~(u = ring_0(modular_function_field_bar k0 hq (N * q))) /\
            laurent_const k0 (hq(&q pow 12)) IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ~(laurent_const k0 (hq(&q pow 12)) =
              ring_0(modular_function_field_bar k0 hq (N * q))) /\
            curve_ord (modular_function_field_bar k0 hq (N * q)) W u = &0 /\
            curve_ord (modular_function_field_bar k0 hq (N * q)) W
              (ring_mul (modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0 (hq(&q pow 12)))
                 (ring_inv (modular_function_field_bar k0 hq (N * q)) u)) =
            &0 /\
            u IN W /\
            ring_inv (modular_function_field_bar k0 hq (N * q)) u IN W /\
            ring_mul (modular_function_field_bar k0 hq (N * q))
              (laurent_const k0 (hq(&q pow 12)))
              (ring_inv (modular_function_field_bar k0 hq (N * q)) u) IN W /\
            ring_inv (modular_function_field_bar k0 hq (N * q))
              (ring_mul (modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0 (hq(&q pow 12)))
                 (ring_inv (modular_function_field_bar k0 hq (N * q)) u))
            IN W`,
  let lv = `modular_function_field_bar (k0:B ring) hq (N * q)`
  and wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and uv = `u:((1->num)->B)#((1->num)->B)->bool`
  and cv = `laurent_const (k0:B ring) (hq(&q pow 12))`
  and iu = `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q)) u`
  and cu =
   `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))
      (laurent_const k0 (hq(&q pow 12)))
      (ring_inv (modular_function_field_bar k0 hq (N * q)) u)` in
  let icu = mk_comb(rator iu,cu) in
  REPEAT GEN_TAC THEN INTRO_TAC "fk0 mono nz qz pl jw ueq" THEN
  REMOVE_THEN "ueq" (ASSUME_TAC o SYM) THEN
  USE_THEN "mono"
   (LABEL_TAC "hom" o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    MODULAR_UNIT_COEFFMAP_IN_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`; `q:num`; wv]
    ORD_COEFF_EMB_MODULAR_UNIT_SERIES_EQ_0_OF_NOT_IS_CUSP) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ext") THEN
  USE_THEN "ext" (MP_TAC o REWRITE_RULE[field_extension]) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "ffl monoc" THEN
  SUBGOAL_THEN
   `(hq:real->B)(&q pow 12) IN ring_carrier k0 /\
    ~(hq(&q pow 12) = ring_0 k0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `rational_field` THEN
      ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN SIMP_TAC[RATIONAL_CLOSED];
      MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`;
                     `&q pow 12`] RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
      SIMP_TAC[RATIONAL_CLOSED] THEN
      ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k0 ((hq:real->B)(&q pow 12)) IN
    ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
    ~(laurent_const k0 (hq(&q pow 12)) =
      ring_0(modular_function_field_bar k0 hq (N * q)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k0:B ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL [`k0:B ring`; lv; `laurent_const (k0:B ring)`;
                     `(hq:real->B)(&q pow 12)`] RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(u = ring_0(modular_function_field_bar (k0:B ring) hq (N * q)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MODULAR_FUNCTION_FIELD_BAR_OPERATIONS] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`;
                   `modular_unit_series q`] LAURENT_COEFFMAP) THEN
    MP_TAC(SPEC `q:num` MODULAR_UNIT_SERIES_ORD) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `&1 - &q:int` o CONJUNCT2) THEN
    ASM_SIMP_TAC[LRF_COEFF_0] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; RATIONAL_FIELD_CLAUSES;
                  FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; lv; `laurent_const (k0:B ring)`; wv;
                 `(hq:real->B)(&q pow 12)`] CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; lv; `laurent_const (k0:B ring)`; wv; uv]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[INT_NEG_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q)) u IN
    ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
    ~(ring_inv (modular_function_field_bar k0 hq (N * q)) u =
      ring_0(modular_function_field_bar k0 hq (N * q)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; lv; `laurent_const (k0:B ring)`; wv; cv; iu]
    CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[INT_ADD_LID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; lv; `laurent_const (k0:B ring)`; wv; cu]
    CURVE_ORD_INV) THEN
  ASM_SIMP_TAC[RING_MUL; INT_NEG_0] THEN DISCH_TAC THEN
  MAP_EVERY (fun x ->
    MP_TAC(ISPECL [`k0:B ring`; lv; `laurent_const (k0:B ring)`; wv; x]
      CURVE_PLACE_MEM_OF_ORD_NONNEG)) [uv; iu; cu; icu] THEN
  ASM_SIMP_TAC[RING_INV; RING_MUL; INT_LE_REFL]);;

(* ========================================================================= *)
(* THE PLACES OF LEVEL N q WHOSE FIRST REDUCTION HOLDS j.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A place of level N whose image under the place map of a place             *)
(* specialization holds j holds j itself: j - a is in the place for some a   *)
(* of v (PLACE_SPECIALIZATION_JBAR_SUB_NONUNIT), and so are the constants.   *)
(* ------------------------------------------------------------------------- *)

let PLACE_SPECIALIZATION_JBAR_REGULAR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic P.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        valuation_subring k0 v /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq N)
          (laurent_const k0) P /\
        modular_jq k IN sp P
        ==> modular_jbar k0 hq IN P`,
  let radd = prove
   (`!r (x:Z) y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_add r (ring_sub r x y) y = x`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and pv = `P:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  REPEAT GEN_TAC THEN INTRO_TAC "fk0 hom vv ps pl jsp" THEN
  MP_TAC(SPEC_ALL PLACE_SPECIALIZATION_JBAR_SUB_NONUNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
                 `laurent_const (k0:B ring)`; pv] CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "psub" (el 2 ths) THEN LABEL_TAC "pcon" (el 6 ths)) THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jbar (k0:B ring) hq IN
    ring_carrier(modular_function_field_bar k0 hq N) /\
    laurent_const k0 (a:B) IN
    ring_carrier(modular_function_field_bar k0 hq N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
        MODULAR_JBAR_IN_BASE_CHANGE) THEN
      ASM_REWRITE_TAC[modular_function_field_bar];
      MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
        MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (modular_function_field_bar (k0:B ring) hq N)
      (ring_sub (modular_function_field_bar k0 hq N)
         (modular_jbar k0 hq) (laurent_const k0 a))
      (laurent_const k0 a) IN P`
  MP_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pcon" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[radd]]);;

(* ------------------------------------------------------------------------- *)
(* Hence a place W of level N q whose first reduction holds j holds j (the   *)
(* restriction of W to the level N is a place of level N).                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_REDUCE_FST_JBAR_REGULAR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ valuation_subring k0 v /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
          (laurent_const k0) W /\
        modular_jq k IN place_spec_reduce_fst k0 hq N q sp W
        ==> modular_jbar k0 hq IN W`,
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  REPEAT GEN_TAC THEN INTRO_TAC "fk0 hom pq nz vv ps pl jsp" THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; wv]
    X0NQ_REDUCE_FST_RESTRICTION_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(let th = PLACE_SPECIALIZATION_JBAR_REGULAR in
         let vs,_ = strip_forall(concl th) in
         SPEC `{x | x IN ring_carrier(modular_function_field_bar
                           (k0:B ring) hq N) /\
                    hecke_alpha_bar k0 N q x IN
                    (W:(((1->num)->B)#((1->num)->B)->bool)->bool)}`
              (SPECL (butlast vs) th)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM place_spec_reduce_fst] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; hecke_alpha_bar] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* THE STATEMENTS ON THE UNIT IN THE FRAME OF THE CARDS: a place             *)
(* specialization with a prolongation tuple (field k0 .. prolongation_tuple).*)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In the frame, at a place W of level N q that holds j: the unit u and      *)
(* q^12 / u have order 0 at W, and they and their inverses lie in W.         *)
(* ------------------------------------------------------------------------- *)
let X0NQ_TUPLE_MODULAR_UNIT_ORD_REGULAR_J = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 u W.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) W /\
        modular_jbar k0 hq IN W
        ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W u = &0 /\
            curve_ord (modular_function_field_bar k0 hq (N * q)) W
              (ring_mul (modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0 (hq(&q pow 12)))
                 (ring_inv (modular_function_field_bar k0 hq (N * q)) u)) =
            &0 /\
            u IN W /\
            ring_inv (modular_function_field_bar k0 hq (N * q)) u IN W /\
            ring_mul (modular_function_field_bar k0 hq (N * q))
              (laurent_const k0 (hq(&q pow 12)))
              (ring_inv (modular_function_field_bar k0 hq (N * q)) u) IN W /\
            ring_inv (modular_function_field_bar k0 hq (N * q))
              (ring_mul (modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0 (hq(&q pow 12)))
                 (ring_inv (modular_function_field_bar k0 hq (N * q)) u))
            IN W`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires " ^
             "kres pt ueq pl jw") THEN
  SUBGOAL_THEN `ring_monomorphism(rational_field,k0:B ring) hq`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPEC_ALL MODULAR_UNIT_ORD_REGULAR_J) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In the frame, for k algebraically closed: the first residue of the unit,  *)
(* read over k, is a function of level N over k other than zero, and it is   *)
(* the product over the supersingular values a of (j - a)^(12 DIV            *)
(* ec_jwidth_char k q a), in the Laurent field and in the function field.    *)
(* ------------------------------------------------------------------------- *)
let X0NQ_TUPLE_MODULAR_UNIT_RESIDUE_PRODUCT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 u.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
        algebraically_closed_field k /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
        ==> iota(r1 u) IN ring_carrier(x0_function_field k N) /\
            ~(iota(r1 u) = ring_0(x0_function_field k N)) /\
            iota(r1 u) =
            ring_product (laurent_field k) (ec_ssjset q k)
             (\a. ring_pow (laurent_field k)
                   (ring_sub (laurent_field k) (modular_jq k)
                      (laurent_const k a))
                   (12 DIV ec_jwidth_char k q a)) /\
            iota(r1 u) =
            ring_product (x0_function_field k N) (ec_ssjset q k)
             (\a. ring_pow (x0_function_field k N)
                   (ring_sub (x0_function_field k N) (modular_jq k)
                      (laurent_const k a))
                   (12 DIV ec_jwidth_char k q a))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires " ^
             "kres pt ack ueq") THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` (LABEL_TAC "vs") THENL
   [ASM_SMT_TAC[valuation_lies_over; valuation_subring]; ALL_TAC] THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPEC_ALL PROLONGATION_TUPLE_MODULAR_UNIT_IOTA_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    REWRITE_TAC[el 1 ths; el 3 ths] THEN SUBST1_TAC(el 2 ths)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_DELTA_QUOTIENT_PRODUCT_SSJSET THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `N:num`]
      MODULAR_DELTA_QUOTIENT_PRODUCT_SSJSET_X0) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In the frame, for k algebraically closed, at a supersingular place w      *)
(* with c the value of j at w: the first residue of the unit, read over k,   *)
(* has at w and at the image of w under the arithmetic Frobenius the order   *)
(* (12 DIV ec_jwidth_char k q c) times the ramification index of j at w.     *)
(* ------------------------------------------------------------------------- *)
let X0NQ_TUPLE_MODULAR_UNIT_SS_ORD = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 u w.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
        algebraically_closed_field k /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        w IN ss_places q N k
        ==> curve_ord (x0_function_field k N) w (iota(r1 u)) =
            &((12 DIV ec_jwidth_char k q
                  (curve_eval (k,x0_function_field k N) (laurent_const k) w
                     (modular_jq k))) *
              place_ramification_j k N w) /\
            curve_ord (x0_function_field k N)
              (IMAGE (FST(arith_frob_c k q N)) w) (iota(r1 u)) =
            &((12 DIV ec_jwidth_char k q
                  (curve_eval (k,x0_function_field k N) (laurent_const k) w
                     (modular_jq k))) *
              place_ramification_j k N w)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires " ^
             "kres pt ack ueq ss") THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` (LABEL_TAC "vs") THENL
   [ASM_SMT_TAC[valuation_lies_over; valuation_subring]; ALL_TAC] THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPEC_ALL PROLONGATION_TUPLE_MODULAR_UNIT_IOTA_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `N:num`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0_SS_PLACE_ORD_MODULAR_DELTA_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In the frame, for k algebraically closed and q not dividing N: the first  *)
(* residue of the unit, read over k, vanishes at the image under the         *)
(* arithmetic Frobenius of every supersingular place. (The antecedent on     *)
(* q and N is not used: the statement before this one gives the order.)      *)
(* ------------------------------------------------------------------------- *)
let X0NQ_TUPLE_MODULAR_UNIT_SS_ORD_POS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 u w.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ ~(q divides N)
            /\
        algebraically_closed_field k /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        w IN ss_places q N k
        ==> &0 < curve_ord (x0_function_field k N)
                   (IMAGE (FST(arith_frob_c k q N)) w) (iota(r1 u))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires " ^
             "kres pt nd ack ueq ss") THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` (LABEL_TAC "vs") THENL
   [ASM_SMT_TAC[valuation_lies_over; valuation_subring]; ALL_TAC] THEN
  USE_THEN "pq" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPEC_ALL PROLONGATION_TUPLE_MODULAR_UNIT_IOTA_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `N:num`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0_SS_PLACE_ORD_MODULAR_DELTA_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 th); INT_OF_NUM_LT;
                CONJUNCT2(CONJUNCT2 th)]));;

the_interface := mg_modular_unit_residue_saved_interface;;
type_invention_error := mg_modular_unit_residue_saved_tie;;
