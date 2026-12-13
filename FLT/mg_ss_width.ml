(* ========================================================================= *)
(* THE ORDERS OF j AND OF j(q^l) AT A SUPERSINGULAR PLACE IN                 *)
(* CHARACTERISTIC q, WEIGHTED BY THE WIDTHS OF THE j-INVARIANTS.             *)
(*                                                                           *)
(* Let k be an algebraically closed field of characteristic q. The width of  *)
(* a j-invariant a in characteristic q, ec_jwidth_char k q a, is 12, 6 at    *)
(* a = 0 for q = 2, 3, and 3, 2, 1 at a = 0, a = 1728 and elsewhere for      *)
(* 5 <= q; it divides 12. Here:                                              *)
(*  - MODULAR_DELTA_JQ_PRODUCT_JWIDTH_CHAR: in k((q)), Delta^(q-1) times     *)
(*    the product over the supersingular j-invariants a of                   *)
(*    (j - a)^(12 DIV ec_jwidth_char k q a) is 1, for every prime q (the     *)
(*    exponents of MODULAR_DELTA_JQ_PRODUCT_ALL_PRIMES made explicit);       *)
(*  - CURVE_ORD_SSJ_PRODUCT: at a place y of degree 1 of a function field    *)
(*    inside k((q)) and x in y with a supersingular value a, the order at y  *)
(*    of a product of powers (x - b)^(n b) over the supersingular b is n a   *)
(*    times the order of x - a;                                              *)
(*  - CURVE_PLACE_SUPERSINGULAR_ORD_QEXPAND: for a prime l other than q, at  *)
(*    a place y where j has a supersingular value a, and b the value of      *)
(*    j(q^l): (12 DIV width of a) * ord_y (j - a) =                          *)
(*    (12 DIV width of b) * ord_y (j(q^l) - b), and both orders are          *)
(*    positive (the Hasse products of j and of j(q^l) differ by a power of   *)
(*    the unit Delta / Delta(q^l), which has order 0 where j is finite);     *)
(*    X0_PLACE_SUPERSINGULAR_ORD_QEXPAND is the same at a level M;           *)
(*  - CURVE_ORD_SUB_CONST_RESTRICT: under a restriction of places along a    *)
(*    field extension, the order of x - a upstairs is the ramification       *)
(*    index times the order downstairs, with the same value a.               *)
(* No elliptic curve and no automorphism of a modular curve is used.         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ss_width_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ss_hasse.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := true;;

let mg_ss_width_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE WIDTHS OF THE j-INVARIANTS AND THE EXPONENTS OF THE HASSE PRODUCT.    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The width of a j-invariant in characteristic q is positive and divides    *)
(* 12 (its values are 1, 2, 3, 6, 12).                                       *)
(* ------------------------------------------------------------------------- *)

let EC_JWIDTH_CHAR_MUL_DIV_12 = prove
 (`!(k:A ring) q a.
        ec_jwidth_char k q a * (12 DIV ec_jwidth_char k q a) = 12 /\
        0 < ec_jwidth_char k q a /\
        0 < 12 DIV ec_jwidth_char k q a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_JWIDTH_CHAR; ec_jwidth] THEN
  REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The Hasse product with its exponents, for all primes q: Delta^(q-1)       *)
(* times the product of the (j - a)^(12 DIV ec_jwidth_char k q a) over the   *)
(* supersingular j-invariants a is 1. For 5 <= q this is                     *)
(* MODULAR_DELTA_JQ_PRODUCT; for q = 2, 3 the set is {0}, the exponent is    *)
(* 12 DIV 12 = 1 and 12 DIV 6 = 2, that is q - 1, and j Delta = 1            *)
(* (SB_JQ_DELTA_SMALL).                                                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DELTA_JQ_PRODUCT_JWIDTH_CHAR = prove
 (`!(k:A ring) q.
        algebraically_closed_field k /\ prime q /\ ring_char k = q
        ==> ring_mul (laurent_field k)
             (ring_pow (laurent_field k)
               (laurent_ofint k
                 (ring_mul (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) modular_etaunit))
               (q - 1))
             (ring_product (laurent_field k) (ec_ssjset q k)
               (\a. ring_pow (laurent_field k)
                     (ring_sub (laurent_field k) (modular_jq k)
                       (laurent_const k a))
                     (12 DIV ec_jwidth_char k q a))) =
            ring_1(laurent_field k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `5 <= q` THENL
   [SUBGOAL_THEN `~(q = 2) /\ ~(q = 3)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `5 <= q` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[EC_JWIDTH_CHAR] THEN
    MATCH_MP_TAC MODULAR_DELTA_JQ_PRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `q < 5` ASSUME_TAC THENL
   [UNDISCH_TAC `~(5 <= q)` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] EC_SSJSET_SMALL_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[RING_PRODUCT_SING; MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  SUBGOAL_THEN `12 DIV ec_jwidth_char (k:A ring) q (ring_0 k) = q - 1`
  SUBST1_TAC THENL
   [MP_TAC(SPEC `q:num` PRIME_LT_5_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[EC_JWIDTH_CHAR; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO; MODULAR_JQ; RING_POW] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_POW; MODULAR_JQ; LAURENT_OFINT_COEFF] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k)
     (laurent_ofint k
       (ring_mul (powser_ring integer_ring {0})
         (poly_var integer_ring 0) modular_etaunit))
     (modular_jq (k:A ring)) =
    ring_1(laurent_field k)`
  SUBST1_TAC THENL
   [MP_TAC(ISPEC `k:A ring` SB_JQ_DELTA_SMALL) THEN
    MP_TAC(SPEC `q:num` PRIME_LT_5_CASES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_OFINT_COEFF];
    REWRITE_TAC[RING_POW_ONE]]);;

(* ========================================================================= *)
(* ORDERS AT A PLACE OF DEGREE 1.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* At a place w of degree 1 and x in w whose value is not d, the function    *)
(* x - d has order 0: it lies in w and its value is not 0.                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_SUB_CONST_EQ_0 = prove
 (`!k l (h:A->B) w x d.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ x IN w /\
        d IN ring_carrier k /\ ~(curve_eval (k,l) h w x = d)
        ==> curve_ord l w (ring_sub l x (h d)) = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_EVAL_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "evh") THEN
  SUBGOAL_THEN
   `(h:A->B) d IN w /\ x IN ring_carrier l /\ h d IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l x ((h:A->B) d) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(x = (h:A->B) d)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(curve_eval (k,l) (h:A->B) w (h d) = d)` THEN
    ASM_SIMP_TAC[CURVE_EVAL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) w (ring_sub l x (h d)) =
    ring_sub k (curve_eval (k,l) h w x) d`
  ASSUME_TAC THENL
   [USE_THEN "evh" (fun th -> MP_TAC(ISPECL [`x:B`; `(h:A->B) d`]
     (MATCH_MP RING_HOMOMORPHISM_SUB th))) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_SUB_SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `ring_sub l x ((h:A->B) d)`] CURVE_EVAL_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; CURVE_EVAL_IN_CARRIER] THEN
  SUBGOAL_THEN `&0 <= curve_ord l w (ring_sub l x ((h:A->B) d))` MP_TAC THENL
   [UNDISCH_TAC `ring_sub l x ((h:A->B) d) IN w` THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [MATCH_MP CURVE_PLACE_ORD_SET th]) THEN
    SIMP_TAC[IN_ELIM_THM];
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* At a place y of degree 1 of a function field inside k((q)) and x in y     *)
(* with a supersingular value a: a nonzero product of the (x - b)^(n b)      *)
(* over the supersingular j-invariants b has the order n a times the order   *)
(* of x - a (the other factors have order 0).                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_SSJ_PRODUCT = prove
 (`!(k:A ring) q t y (n:A->num) x.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        curve_place (k,subfield_generated (laurent_field k) t)
                    (laurent_const k) y /\
        curve_place_degree (k,subfield_generated (laurent_field k) t)
                           (laurent_const k) y = 1 /\
        x IN y /\
        curve_eval (k,subfield_generated (laurent_field k) t)
                   (laurent_const k) y x IN ec_ssjset q k /\
        ~(ring_product (laurent_field k) (ec_ssjset q k)
           (\a. ring_pow (laurent_field k)
                 (ring_sub (laurent_field k) x (laurent_const k a))
                 (n a)) =
          ring_0(laurent_field k))
        ==> curve_ord (subfield_generated (laurent_field k) t) y
             (ring_product (laurent_field k) (ec_ssjset q k)
               (\a. ring_pow (laurent_field k)
                     (ring_sub (laurent_field k) x (laurent_const k a))
                     (n a))) =
            &(n (curve_eval (k,subfield_generated (laurent_field k) t)
                            (laurent_const k) y x)) *
            curve_ord (subfield_generated (laurent_field k) t) y
             (ring_sub (laurent_field k) x
               (laurent_const k
                 (curve_eval (k,subfield_generated (laurent_field k) t)
                             (laurent_const k) y x)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac pq ch py dy xy ss nz" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   LAURENT_SUBFIELD_PLACE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  USE_THEN "py" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `FINITE(ec_ssjset q (k:A ring)) /\ ec_ssjset q k SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EC_SSJSET THEN ASM_REWRITE_TAC[];
      SIMP_TAC[SUBSET; IN_EC_SSJSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `y subring_of laurent_field (k:A ring)` (LABEL_TAC "ysl") THENL
   [MATCH_MP_TAC SUBRING_OF_SUBRING_GENERATED_REV THEN
    EXISTS_TAC
     `ring_carrier(subfield_generated (laurent_field (k:A ring)) t)` THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `a0 = curve_eval (k:A ring,subfield_generated (laurent_field k) t)
                    (laurent_const k) y x` THEN
  (* the factors: in y, powers in y, none is 0                               *)
  SUBGOAL_THEN
   `!a. a IN ec_ssjset q (k:A ring)
        ==> ring_sub (laurent_field k) x (laurent_const k a) IN y`
  (LABEL_TAC "fy") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ec_ssjset q (k:A ring)
        ==> ring_pow (laurent_field k)
             (ring_sub (laurent_field k) x (laurent_const k a)) (n a) IN y`
  (LABEL_TAC "fin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ec_ssjset q (k:A ring)
        ==> ~(ring_pow (laurent_field k)
               (ring_sub (laurent_field k) x (laurent_const k a)) (n a) =
              ring_0(laurent_field k))`
  (LABEL_TAC "fnz") THENL
   [REMOVE_THEN "nz" MP_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* the product in the subfield is the product in k((q))                    *)
  SUBGOAL_THEN
   `ring_product (subfield_generated (laurent_field (k:A ring)) t)
      (ec_ssjset q k)
      (\a. ring_pow (laurent_field k)
            (ring_sub (laurent_field k) x (laurent_const k a)) (n a)) =
    ring_product (laurent_field k) (ec_ssjset q k)
      (\a. ring_pow (laurent_field k)
            (ring_sub (laurent_field k) x (laurent_const k a)) (n a))`
  (SUBST1_TAC o SYM) THENL
   [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV)
     [GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    SIMP_TAC[RING_PRODUCT_SUBRING_GENERATED; SUBRING_SUBFIELD_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  (* the order of the product is the sum of the orders of the factors        *)
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (laurent_field (k:A ring)) t`;
    `laurent_const (k:A ring)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `ec_ssjset q (k:A ring)`;
    `\a:A. ring_pow (laurent_field k)
            (ring_sub (laurent_field k)
              (x:((1->num)->A)#((1->num)->A)->bool) (laurent_const k a))
            (n a)`] CURVE_ORD_RING_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN ASM_SMT_TAC[SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  (* the factor at a0 alone has an order                                     *)
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `isum (ec_ssjset q (k:A ring))
     (\a. if a = a0
          then &(n a0) *
               curve_ord (subfield_generated (laurent_field k) t) y
                (ring_sub (laurent_field k) x (laurent_const k a0))
          else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `subfield_generated (laurent_field (k:A ring)) t`;
      `laurent_const (k:A ring)`;
      `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `ring_sub (laurent_field k)
        (x:((1->num)->A)#((1->num)->A)->bool) (laurent_const k (a:A))`;
      `(n:A->num) a`] CURVE_ORD_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `subfield_generated (laurent_field (k:A ring)) t`;
      `laurent_const (k:A ring)`;
      `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `x:((1->num)->A)#((1->num)->A)->bool`; `a:A`]
     CURVE_ORD_SUB_CONST_EQ_0) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_MUL_RZERO]];
    ASM_REWRITE_TAC[ISUM_DELTA]]);;

(* ========================================================================= *)
(* THE ORDERS OF j AND OF j(q^l) AT A SUPERSINGULAR PLACE.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a prime l other than the characteristic q, at a place y of degree 1   *)
(* of a subfield of k((q)) that holds j and j(q^l), where j has a            *)
(* supersingular value a, and with b the value of j(q^l) (supersingular      *)
(* too): the orders of j - a and of j(q^l) - b at y are positive and         *)
(*   (12 DIV width of a) * ord (j - a) = (12 DIV width of b) * ord (j(q^l)   *)
(*   - b).                                                                   *)
(* With H the Hasse product with the exponents 12 DIV width and W the        *)
(* (q-1)-th power of the unit Delta / Delta(q^l): H(j(q^l)) = H(j) W, W has  *)
(* order 0 at y (it and its inverse are integral over k[j]), both products   *)
(* vanish at y, and the order of each product is the exponent times the      *)
(* order of the one factor that vanishes (CURVE_ORD_SSJ_PRODUCT).            *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_SUPERSINGULAR_ORD_QEXPAND =
  let fld = prove
   (`!(r:A ring) hj hl w.
        field r /\ hj IN ring_carrier r /\ hl IN ring_carrier r /\
        w IN ring_carrier r /\ ~(hj = ring_0 r) /\ ~(w = ring_0 r) /\
        ring_mul r hj w = hl
        ==> ring_mul r (ring_inv r hj) hl = w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID])
  and ilem = prove
   (`!a b (x:int) z s t.
        &1 <= s /\ &1 <= t /\ t = s /\ s = &a * x /\ t = &b * z
        ==> &0 < x /\ &0 < z /\ &a * x = &b * z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n (v:int). &1 <= &n * v ==> &0 < v` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM INT_NOT_LE] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`&n:int`; `--v:int`] INT_LE_MUL) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[INT_POS] THEN ASM_INT_ARITH_TAC;
        REWRITE_TAC[INT_MUL_RNEG] THEN ASM_INT_ARITH_TAC];
      ASM_MESON_TAC[]]) in
  prove
 (`!(k:A ring) q l t y.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        prime l /\ ~(l = q) /\
        curve_place (k,subfield_generated (laurent_field k) t)
                    (laurent_const k) y /\
        curve_place_degree (k,subfield_generated (laurent_field k) t)
                           (laurent_const k) y = 1 /\
        modular_jq k IN y /\
        laurent_qexpand k l (modular_jq k) IN
        ring_carrier(subfield_generated (laurent_field k) t) /\
        curve_eval (k,subfield_generated (laurent_field k) t)
                   (laurent_const k) y (modular_jq k) IN ec_ssjset q k
        ==> &0 < curve_ord (subfield_generated (laurent_field k) t) y
                  (ring_sub (laurent_field k) (modular_jq k)
                    (laurent_const k
                      (curve_eval (k,subfield_generated (laurent_field k) t)
                                  (laurent_const k) y (modular_jq k)))) /\
            &0 < curve_ord (subfield_generated (laurent_field k) t) y
                  (ring_sub (laurent_field k)
                    (laurent_qexpand k l (modular_jq k))
                    (laurent_const k
                      (curve_eval (k,subfield_generated (laurent_field k) t)
                                  (laurent_const k) y
                                  (laurent_qexpand k l (modular_jq k))))) /\
            &(12 DIV ec_jwidth_char k q
                (curve_eval (k,subfield_generated (laurent_field k) t)
                            (laurent_const k) y (modular_jq k))) *
            curve_ord (subfield_generated (laurent_field k) t) y
             (ring_sub (laurent_field k) (modular_jq k)
               (laurent_const k
                 (curve_eval (k,subfield_generated (laurent_field k) t)
                             (laurent_const k) y (modular_jq k)))) =
            &(12 DIV ec_jwidth_char k q
                (curve_eval (k,subfield_generated (laurent_field k) t)
                            (laurent_const k) y
                            (laurent_qexpand k l (modular_jq k)))) *
            curve_ord (subfield_generated (laurent_field k) t) y
             (ring_sub (laurent_field k)
               (laurent_qexpand k l (modular_jq k))
               (laurent_const k
                 (curve_eval (k,subfield_generated (laurent_field k) t)
                             (laurent_const k) y
                             (laurent_qexpand k l (modular_jq k)))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac pq ch pl lq py dy jy jl ss" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(ring_of_num (k:A ring) l = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   LAURENT_SUBFIELD_PLACE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  USE_THEN "py" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  (* j(q^l) lies in y and its value is supersingular                         *)
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `l:num`;
    `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   CURVE_PLACE_SUPERSINGULAR_VALUE_QEXPAND_IFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jly") (LABEL_TAC "ssl")) THEN
  (* the unit and the two Hasse products                                     *)
  ABBREV_TAC
   `u = ring_mul (laurent_field k)
         (laurent_ofint (k:A ring)
           (ring_mul (powser_ring integer_ring {0})
             (poly_var integer_ring 0) modular_etaunit))
         (ring_inv (laurent_field k)
           (laurent_qexpand k l
             (laurent_ofint k
               (ring_mul (powser_ring integer_ring {0})
                 (poly_var integer_ring 0) modular_etaunit))))` THEN
  ABBREV_TAC
   `hj = ring_product (laurent_field k) (ec_ssjset q k)
          (\a:A. ring_pow (laurent_field k)
                  (ring_sub (laurent_field k) (modular_jq k)
                    (laurent_const k a))
                  (12 DIV ec_jwidth_char k q a))` THEN
  ABBREV_TAC
   `hl = ring_product (laurent_field k) (ec_ssjset q k)
          (\a:A. ring_pow (laurent_field k)
                  (ring_sub (laurent_field k)
                    (laurent_qexpand k l (modular_jq k))
                    (laurent_const k a))
                  (12 DIV ec_jwidth_char k q a))` THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    MODULAR_DELTA_JQ_PRODUCT_JWIDTH_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rel") THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `q:num`; `l:num`;
    `\a:A. 12 DIV ec_jwidth_char (k:A ring) q a`]
   MODULAR_DELTA_JQ_PRODUCT_QEXPAND)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sub" o SYM) THEN
  SUBGOAL_THEN `~(hj = ring_0(laurent_field (k:A ring)))` ASSUME_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "rel" MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; LAURENT_OFINT_COEFF] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`] MODULAR_DELTA_QUOTIENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`]
    ISINTEGRAL_ADJOIN_JQ_MODULAR_DELTA_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iu") (LABEL_TAC "iv")) THEN
  (* W = u^(q-1): W and 1 / W are integral over k[j]; W is not 0             *)
  SUBGOAL_THEN
   `integral_element
     (subring_generated (laurent_field k)
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      laurent_field k) I
     (ring_pow (laurent_field (k:A ring)) u (q - 1)) /\
    integral_element
     (subring_generated (laurent_field k)
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      laurent_field k) I
     (ring_inv (laurent_field k) (ring_pow (laurent_field k) u (q - 1)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "iw") (LABEL_TAC "iwi")) THENL
   [ASM_SIMP_TAC[RING_INV_POW] THEN CONJ_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_POW THEN
    ASM_REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field (k:A ring)) u (q - 1) IN
    ring_carrier(laurent_field k) /\
    ~(ring_pow (laurent_field k) u (q - 1) = ring_0(laurent_field k))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `w = ring_pow (laurent_field (k:A ring)) u (q - 1)` THEN
  (* the two products lie in y and vanish there                              *)
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `q:num`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `\a:A. 12 DIV ec_jwidth_char (k:A ring) q a`;
    `laurent_qexpand k l (modular_jq (k:A ring))`]
   CURVE_EVAL_SSJ_PRODUCT_EQ_0)) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `q:num`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `\a:A. 12 DIV ec_jwidth_char (k:A ring) q a`; `modular_jq (k:A ring)`]
   CURVE_EVAL_SSJ_PRODUCT_EQ_0)) THEN
  ASM_REWRITE_TAC[EC_JWIDTH_CHAR_MUL_DIV_12] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hjy") (LABEL_TAC "ehj")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hly") (LABEL_TAC "ehl")) THEN
  SUBGOAL_THEN
   `hj IN ring_carrier(subfield_generated (laurent_field (k:A ring)) t) /\
    hl IN ring_carrier(subfield_generated (laurent_field k) t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hj IN ring_carrier(laurent_field (k:A ring)) /\
    hl IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field (k:A ring)`;
      `t:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN
                         ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  (* W = hl / hj lies in the subfield and has order 0 at y; hl is not 0      *)
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `hj:((1->num)->A)#((1->num)->A)->bool`;
    `hl:((1->num)->A)#((1->num)->A)->bool`;
    `w:((1->num)->A)#((1->num)->A)->bool`] fld) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "weq") THEN
  SUBGOAL_THEN
   `w IN ring_carrier(subfield_generated (laurent_field (k:A ring)) t)`
  ASSUME_TAC THENL
   [USE_THEN "weq" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[SUBRING_SUBFIELD_GENERATED;
                 RING_INV_SUBFIELD_GENERATED_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `w:((1->num)->A)#((1->num)->A)->bool`]
   CURVE_ORD_EQ_0_OF_INTEGRAL_ADJOIN_JQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ow") THEN
  SUBGOAL_THEN `~(hl = ring_0(laurent_field (k:A ring)))` ASSUME_TAC THENL
   [USE_THEN "sub" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  (* the orders: of the products by their factors, at least 1, and equal     *)
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `q:num`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `\a:A. 12 DIV ec_jwidth_char (k:A ring) q a`;
    `laurent_qexpand k l (modular_jq (k:A ring))`]
   CURVE_ORD_SSJ_PRODUCT)) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `q:num`; `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `\a:A. 12 DIV ec_jwidth_char (k:A ring) q a`; `modular_jq (k:A ring)`]
   CURVE_ORD_SSJ_PRODUCT)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (laurent_field (k:A ring)) t`;
    `laurent_const (k:A ring)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hl:((1->num)->A)#((1->num)->A)->bool`] CURVE_EVAL_EQ_0) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (laurent_field (k:A ring)) t`;
    `laurent_const (k:A ring)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hj:((1->num)->A)#((1->num)->A)->bool`] CURVE_EVAL_EQ_0) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (laurent_field (k:A ring)) t`;
    `laurent_const (k:A ring)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hj:((1->num)->A)#((1->num)->A)->bool`;
    `w:((1->num)->A)#((1->num)->A)->bool`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; INT_ADD_RID] THEN
  REPEAT DISCH_TAC THEN MATCH_MP_TAC ilem THEN
  MAP_EVERY EXISTS_TAC
   [`curve_ord (subfield_generated (laurent_field (k:A ring)) t) y hj`;
    `curve_ord (subfield_generated (laurent_field (k:A ring)) t) y hl`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same at the function field of X_0(M) over an algebraically closed     *)
(* field of characteristic q (every place has degree 1), with the            *)
(* subtraction of that field as place_ramification_j has it.                 *)
(* ------------------------------------------------------------------------- *)

let X0_PLACE_SUPERSINGULAR_ORD_QEXPAND = prove
 (`!(k:A ring) q M l y.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(M = 0) /\ prime l /\ ~(l = q) /\
        curve_place (k,x0_function_field k M) (laurent_const k) y /\
        modular_jq k IN y /\
        laurent_qexpand k l (modular_jq k) IN
        ring_carrier(x0_function_field k M) /\
        curve_eval (k,x0_function_field k M) (laurent_const k) y
                   (modular_jq k) IN ec_ssjset q k
        ==> &0 < curve_ord (x0_function_field k M) y
                  (ring_sub (x0_function_field k M) (modular_jq k)
                    (laurent_const k
                      (curve_eval (k,x0_function_field k M) (laurent_const k)
                                  y (modular_jq k)))) /\
            &0 < curve_ord (x0_function_field k M) y
                  (ring_sub (x0_function_field k M)
                    (laurent_qexpand k l (modular_jq k))
                    (laurent_const k
                      (curve_eval (k,x0_function_field k M) (laurent_const k)
                                  y (laurent_qexpand k l (modular_jq k))))) /\
            &(12 DIV ec_jwidth_char k q
                (curve_eval (k,x0_function_field k M) (laurent_const k) y
                            (modular_jq k))) *
            curve_ord (x0_function_field k M) y
             (ring_sub (x0_function_field k M) (modular_jq k)
               (laurent_const k
                 (curve_eval (k,x0_function_field k M) (laurent_const k) y
                             (modular_jq k)))) =
            &(12 DIV ec_jwidth_char k q
                (curve_eval (k,x0_function_field k M) (laurent_const k) y
                            (laurent_qexpand k l (modular_jq k)))) *
            curve_ord (x0_function_field k M) y
             (ring_sub (x0_function_field k M)
               (laurent_qexpand k l (modular_jq k))
               (laurent_const k
                 (curve_eval (k,x0_function_field k M) (laurent_const k) y
                             (laurent_qexpand k l (modular_jq k)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[x0_function_field]) THEN
  REWRITE_TAC[x0_function_field; RING_SUB_SUBFIELD_GENERATED] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_SUPERSINGULAR_ORD_QEXPAND THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE ORDER OF x - a UNDER A RESTRICTION OF PLACES.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let w be a place of l' whose restriction along the field extension j of   *)
(* l is the place v of degree 1, x in l and a in k such that j x - a has a   *)
(* positive order at w. Then x lies in v with the value a, x - a has a       *)
(* positive order at v, and the order upstairs is the ramification index     *)
(* times the order downstairs (in the form of place_ramification_j).         *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_SUB_CONST_RESTRICT = prove
 (`!k l l' (h:A->B) (j:B->C) v w x a.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        curve_place_degree (k,l) h v = 1 /\
        x IN ring_carrier l /\ a IN ring_carrier k /\
        &0 < curve_ord l' w (ring_sub l' (j x) (j (h a)))
        ==> x IN v /\ curve_eval (k,l) h v x = a /\
            &0 < curve_ord l v (ring_sub l x (h a)) /\
            num_of_int(int_max (&0:int)
             (curve_ord l' w (ring_sub l' (j x) (j (h a))))) =
            ramification_index
             (subring_generated l v,subring_generated l' w) j
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
            num_of_int(int_max (&0:int)
             (curve_ord l v (ring_sub l x (h a))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe fj pv pw rs dv xl ak pos" THEN
  USE_THEN "pv" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`; `v:B->bool`;
    `w:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `e = ramification_index
         (subring_generated l v,subring_generated l' w) (j:B->C)
         {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}` THEN
  DISCH_THEN(LABEL_TAC "epos") THEN
  (* the order upstairs is e times the order downstairs                      *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`; `v:B->bool`;
    `w:C->bool`; `ring_sub l x ((h:A->B) a)`] CURVE_ORD_RESTRICT) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  SUBGOAL_THEN
   `(j:B->C) (ring_sub l x ((h:A->B) a)) = ring_sub l' (j x) (j (h a))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ordr") THEN
  SUBGOAL_THEN `&0 < curve_ord l v (ring_sub l x ((h:A->B) a))`
  (LABEL_TAC "posv") THENL
   [REMOVE_THEN "pos" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INT_LT_MUL_EQ; INT_OF_NUM_LT];
    ALL_TAC] THEN
  (* x lies in v, with the value a                                           *)
  SUBGOAL_THEN `(x:B) IN v` ASSUME_TAC THENL
   [USE_THEN "pv" (fun th ->
      ONCE_REWRITE_TAC[MATCH_MP CURVE_PLACE_ORD_SET th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_ORD_NONNEG_OF_SUB_CONST THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `a:A`] THEN
    ASM_SIMP_TAC[INT_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) v x = a` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `x:B`; `a:A`]
     CURVE_ORD_SUB_CONST_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN REMOVE_THEN "posv" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "posv" MP_TAC THEN
  SPEC_TAC(`curve_ord l v (ring_sub l x ((h:A->B) a))`,`t:int`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL] THEN
  SUBGOAL_THEN `&0:int <= &e * t` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_ARITH `&0:int <= x ==> int_max (&0:int) x = x`;
               INT_LT_IMP_LE; INT_OF_NUM_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ss_width_saved_interface;;
type_invention_error := mg_ss_width_saved_tie;;
