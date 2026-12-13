(* ========================================================================= *)
(* THE PLACES OVER THE POLE OF j ON THE MODULAR CURVE OF Gamma0(N) OVER A    *)
(* PERFECT FIELD, AND THE PLACE MAP OF A PLACE SPECIALIZATION OF PRIME       *)
(* LEVEL NEAR THE TWO CUSPS.                                                 *)
(*                                                                           *)
(* k is a perfect field of any characteristic; F = x0_function_field k N is  *)
(* the function field of X_0(N) over k, j = modular_jq k and j_N =           *)
(* laurent_qexpand k N (modular_jq k).                                       *)
(*                                                                           *)
(* 1. X0_FUNCTION_FIELD_POLE_ORD_SUM_LE  Over any finite set of places of F  *)
(*    at which j is not integral the orders of the pole of j add up to at    *)
(*    most dedekind_psi N (F is finite of degree at most dedekind_psi N and  *)
(*    separable over k(j): X0_FUNCTION_FIELD_DEGREE_LE_PSI, LAURENT_         *)
(*    SUBFIELD_SEPARABLE_OVER_JQ; then CURVE_POLE_ORD_SUM_LE).               *)
(* 2. Prime level p. X0_PRIME_LEVEL_POLE_PLACES_LE: two places at which j    *)
(*    has a pole of order at least p are equal. X0_PRIME_LEVEL_POLE_PLACES_  *)
(*    OTHER: beside a place z at which j has a pole of order at least p,     *)
(*    there is at most one more place at which j has a pole. X0_PRIME_       *)
(*    LEVEL_POLE_TYPES: THE TWO TYPES OF PLACES OVER THE POLE OF j: at most  *)
(*    one place y with ord_y j_p = p ord_y j < 0 (given a place of the       *)
(*    other type) and at most one place z with ord_z j = p ord_z j_p < 0.    *)
(*    (In characteristic 0 this is the statement that X_0(p) has the two     *)
(*    cusps infinity and 0; here in every characteristic, also p.)           *)
(* 3. Values at a place of degree one: the two forms of                      *)
(*    "f has the value a", the value of f / gg^n, a function with another    *)
(*    value; a function whose quotient by another has a nonzero value has    *)
(*    the order of the other.                                                *)
(* 4. CUSP_ZERO_BAR_ZERO_SIDE  In characteristic 0 and prime level p: at     *)
(*    the cusp 0 the function j_p - a has a pole for every constant a, and   *)
(*    j / j_p^p is regular with the value 1 (the image under the Fricke      *)
(*    involution of the statement at the cusp infinity).                     *)
(* 5. PLACE_SPEC_PRIME_LEVEL_CUSP_INFTY, PLACE_SPEC_PRIME_LEVEL_CUSP_ZERO    *)
(*    THE CUSP RULE ON PLACES for a place specialization (place_             *)
(*    specialization of FLT/modcurve_placespecdef.ml) of prime level p       *)
(*    with a perfect residue field: a place W at which j - a has no zero     *)
(*    for a in v and j_p / j^p has a value t in v that the residue map does  *)
(*    not send to 0 has the same image under the place map as the cusp       *)
(*    infinity; the same with j and j_p exchanged and the cusp 0.            *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0door_cusps_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0door_lib.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_frobfix.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_sides.ml";;
type_invention_error := false;;
needs "FLT/mg_x0moduli_base.ml";;
type_invention_error := false;;
needs "FLT/modcurve_chartfst.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
needs "FLT/modcurve_inftyside.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

let mg_x0door_cusps_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. THE POLES OF j ON X_0(N) OVER A PERFECT FIELD.                         *)
(* ========================================================================= *)

let X0_FUNCTION_FIELD_POLE_ORD_SUM_LE = prove
 (`!(k:A ring) N s.
        perfect_field k /\ ~(N = 0) /\ FINITE s /\
        (!w. w IN s
             ==> curve_place (k,x0_function_field k N) (laurent_const k) w /\
                 ~(modular_jq k IN w))
        ==> isum s (\w. --(curve_ord (x0_function_field k N) w
                                     (modular_jq k))) <=
            &(dedekind_psi N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERFECT_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_FINITE_OVER_JQ) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_DEGREE_LE_PSI) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC INT_LE_TRANS THEN
  EXISTS_TAC
   `&(extension_degree
       (subfield_generated (x0_function_field (k:A ring) N)
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
        x0_function_field k N) I):int` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LE] THEN
  MATCH_MP_TAC CURVE_POLE_ORD_SUM_LE THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION;
               X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL] THEN
  REWRITE_TAC[x0_function_field] THEN
  MATCH_MP_TAC LAURENT_SUBFIELD_SEPARABLE_OVER_JQ THEN
  REWRITE_TAC[GSYM x0_function_field] THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN SET_TAC[]);;

(* ========================================================================= *)
(* 2. PRIME LEVEL: THE TWO TYPES OF PLACES OVER THE POLE OF j.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A place at which j has negative order does not contain j.                 *)
(* ------------------------------------------------------------------------- *)

let X0_PLACE_POLE_NOT_IN = prove
 (`!(k:A ring) N y.
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        curve_ord (x0_function_field k N) y (modular_jq k) < &0
        ==> ~(modular_jq k IN y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`; `modular_jq (k:A ring)`]
   CURVE_PLACE_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two places at which j has a pole of order at least p are equal.           *)
(* ------------------------------------------------------------------------- *)

let X0_PRIME_LEVEL_POLE_PLACES_LE = prove
 (`!(k:A ring) p y z.
        perfect_field k /\ prime p /\
        curve_place (k,x0_function_field k p) (laurent_const k) y /\
        curve_place (k,x0_function_field k p) (laurent_const k) z /\
        curve_ord (x0_function_field k p) y (modular_jq k) <= --(&p) /\
        curve_ord (x0_function_field k p) z (modular_jq k) <= --(&p)
        ==> y = z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= (&p:int)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`;
    `{(y:(((1->num)->A)#((1->num)->A)->bool)->bool),z}`]
   X0_FUNCTION_FIELD_POLE_ORD_SUM_LE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `p:num`] X0_PLACE_POLE_NOT_IN) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP DEDEKIND_PSI_PRIME) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Beside a place z at which j has a pole of order at least p there is at    *)
(* most one more place at which j has a pole.                                *)
(* ------------------------------------------------------------------------- *)

let X0_PRIME_LEVEL_POLE_PLACES_OTHER = prove
 (`!(k:A ring) p y y' z.
        perfect_field k /\ prime p /\
        curve_place (k,x0_function_field k p) (laurent_const k) y /\
        curve_place (k,x0_function_field k p) (laurent_const k) y' /\
        curve_place (k,x0_function_field k p) (laurent_const k) z /\
        curve_ord (x0_function_field k p) y (modular_jq k) < &0 /\
        curve_ord (x0_function_field k p) y' (modular_jq k) < &0 /\
        curve_ord (x0_function_field k p) z (modular_jq k) <= --(&p) /\
        ~(y = z) /\ ~(y' = z)
        ==> y = y'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= (&p:int)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`;
    `{(y:(((1->num)->A)#((1->num)->A)->bool)->bool),y',z}`]
   X0_FUNCTION_FIELD_POLE_ORD_SUM_LE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `p:num`] X0_PLACE_POLE_NOT_IN) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP DEDEKIND_PSI_PRIME) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE TWO TYPES. A place z is of the type of the cusp 0 when j_p has a      *)
(* pole at z and ord_z j = p ord_z j_p; a place y is of the type of the cusp *)
(* infinity when j has a pole at y and ord_y j_p = p ord_y j. There is at    *)
(* most one place of the type of the cusp 0; and when there is one, there    *)
(* is at most one place of the type of the cusp infinity.                    *)
(* ------------------------------------------------------------------------- *)

let X0_PRIME_LEVEL_POLE_TYPE_ZERO = prove
 (`!(k:A ring) p z z'.
        perfect_field k /\ prime p /\
        curve_place (k,x0_function_field k p) (laurent_const k) z /\
        curve_place (k,x0_function_field k p) (laurent_const k) z' /\
        curve_ord (x0_function_field k p) z
                  (laurent_qexpand k p (modular_jq k)) < &0 /\
        curve_ord (x0_function_field k p) z (modular_jq k) =
        &p * curve_ord (x0_function_field k p) z
                       (laurent_qexpand k p (modular_jq k)) /\
        curve_ord (x0_function_field k p) z'
                  (laurent_qexpand k p (modular_jq k)) < &0 /\
        curve_ord (x0_function_field k p) z' (modular_jq k) =
        &p * curve_ord (x0_function_field k p) z'
                       (laurent_qexpand k p (modular_jq k))
        ==> z = z'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!b:int. b < &0 ==> &p * b <= --(&p)` (LABEL_TAC "hp") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`&p:int`; `b:int`; `-- &1:int`] INT_LE_LMUL) THEN
    REWRITE_TAC[INT_POS] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC X0_PRIME_LEVEL_POLE_PLACES_LE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check
   (fun th -> is_eq(concl th) && is_binary "int_mul" (rand(concl th))))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  USE_THEN "hp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let X0_PRIME_LEVEL_POLE_TYPE_INFTY = prove
 (`!(k:A ring) p y y' z.
        perfect_field k /\ prime p /\
        curve_place (k,x0_function_field k p) (laurent_const k) y /\
        curve_place (k,x0_function_field k p) (laurent_const k) y' /\
        curve_place (k,x0_function_field k p) (laurent_const k) z /\
        curve_ord (x0_function_field k p) y (modular_jq k) < &0 /\
        curve_ord (x0_function_field k p) y
                  (laurent_qexpand k p (modular_jq k)) =
        &p * curve_ord (x0_function_field k p) y (modular_jq k) /\
        curve_ord (x0_function_field k p) y' (modular_jq k) < &0 /\
        curve_ord (x0_function_field k p) y'
                  (laurent_qexpand k p (modular_jq k)) =
        &p * curve_ord (x0_function_field k p) y' (modular_jq k) /\
        curve_ord (x0_function_field k p) z
                  (laurent_qexpand k p (modular_jq k)) < &0 /\
        curve_ord (x0_function_field k p) z (modular_jq k) =
        &p * curve_ord (x0_function_field k p) z
                       (laurent_qexpand k p (modular_jq k))
        ==> y = y'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= (&p:int)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:int. b < &0 ==> &p * b <= --(&p) /\ &p * b <= &2 * b`
  (LABEL_TAC "hp") THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`&p:int`; `b:int`; `-- &1:int`] INT_LE_LMUL) THEN
      REWRITE_TAC[INT_POS] THEN ASM_INT_ARITH_TAC;
      MP_TAC(ISPECL [`&p - &2:int`; `b:int`; `&0:int`] INT_LE_LMUL) THEN
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(y:(((1->num)->A)#((1->num)->A)->bool)->bool = z) /\ ~(y' = z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "hp" (fun th ->
      MP_TAC(SPEC `curve_ord (x0_function_field (k:A ring) p) z
                     (modular_jq k)` th) THEN
      MP_TAC(SPEC `curve_ord (x0_function_field (k:A ring) p) z
                     (laurent_qexpand k p (modular_jq k))` th)) THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y':(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `z:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0_PRIME_LEVEL_POLE_PLACES_OTHER) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "hp" (MP_TAC o SPEC
   `curve_ord (x0_function_field (k:A ring) p) z
              (laurent_qexpand k p (modular_jq k))`) THEN
  ASM_INT_ARITH_TAC);;

(* ========================================================================= *)
(* 3. VALUES AT A PLACE OF DEGREE ONE.                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The two forms of "f has the value a at w": f is the constant a or f - a   *)
(* has positive order; f lies in w and its value is a.                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_VALUE_FORM = prove
 (`!k l (h:A->B) w f a.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        f IN ring_carrier l /\ a IN ring_carrier k
        ==> (f = h a \/ &0 < curve_ord l w (ring_sub l f (h a)) <=>
             f IN w /\ curve_eval (k,l) h w f = a)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `f:B = h (a:A)` THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[CURVE_PLACE_IMP];
      MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CURVE_EVAL_EQ_CONST THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A function with the value b at w has no zero of f - c for c other than b. *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_VALUE_OTHER = prove
 (`!k l (h:A->B) w f c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        f IN ring_carrier l /\ c IN ring_carrier k /\
        ~(f IN w /\ curve_eval (k,l) h w f = c)
        ==> curve_ord l w (ring_sub l f (h c)) <= &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`; `c:A`]
    CURVE_PLACE_VALUE_FORM) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The value of f / gg^n when gg has a value other than 0.                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_VALUE_QUOTIENT_POW = prove
 (`!k l (h:A->B) w f gg n.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ f IN w /\ gg IN w /\
        ~(curve_eval (k,l) h w gg = ring_0 k)
        ==> ring_div l f (ring_pow l gg n) IN w /\
            curve_eval (k,l) h w (ring_div l f (ring_pow l gg n)) =
            ring_div k (curve_eval (k,l) h w f)
                       (ring_pow k (curve_eval (k,l) h w gg) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  ABBREV_TAC `b = curve_eval (k,l) (h:A->B) w gg` THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(gg:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (gg:B) n IN w /\
    curve_eval (k,l) (h:A->B) w (ring_pow l gg n) = ring_pow k b n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_POW; CURVE_EVAL_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `ring_pow l (gg:B) n`;
    `ring_pow k (b:A) n`] CURVE_PLACE_UNIT_VALUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `ring_pow l (gg:B) n`;
      `ring_pow k (b:A) n`] CURVE_PLACE_VALUE_FORM) THEN
    ASM_SIMP_TAC[RING_POW];
    STRIP_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; CURVE_EVAL_MUL]);;

(* ------------------------------------------------------------------------- *)
(* If the quotient a / b has a value other than 0 at w (in the form with     *)
(* the difference), a and b have the same order at w.                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_OF_QUOTIENT_VALUE =
  let sub_add = RING_RULE
   `!r (x:A) y. x IN ring_carrier r /\ y IN ring_carrier r
                ==> ring_add r x (ring_sub r y x) = y` in
  prove
 (`!k l (h:A->B) w a b c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        a IN ring_carrier l /\ ~(a = ring_0 l) /\
        b IN ring_carrier l /\ ~(b = ring_0 l) /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        (ring_sub l (ring_div l a b) (h c) = ring_0 l \/
         &0 < curve_ord l w (ring_sub l (ring_div l a b) (h c)))
        ==> curve_ord l w a = curve_ord l w b`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe pl a a0 b b0 c c0 dj" THEN
  USE_THEN "pl" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ ~(h c = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "fe" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [field_extension]) THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:A`]
    CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `q = ring_div l (a:B) b` THEN
  SUBGOAL_THEN `(q:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l w (q:B) = &0` MP_TAC THENL
   [USE_THEN "dj" DISJ_CASES_TAC THENL
     [SUBGOAL_THEN `q = (h:A->B) c` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_SUB_EQ_0]; ASM_REWRITE_TAC[]];
      ABBREV_TAC `u = ring_sub l (q:B) ((h:A->B) c)` THEN
      SUBGOAL_THEN `(u:B) IN ring_carrier l /\ ~(u = ring_0 l)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_SUB];
          DISCH_THEN SUBST_ALL_TAC THEN
          UNDISCH_TAC `&0 < curve_ord l w (ring_0 l:B)` THEN
          REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL]];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `(h:A->B) c`; `u:B`]
       CURVE_ORD_ADD_STRICT) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_add l ((h:A->B) c) u = q` SUBST1_TAC THENL
       [EXPAND_TAC "u" THEN MATCH_MP_TAC sub_add THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  EXPAND_TAC "q" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:B`; `b:B`]
    CURVE_ORD_DIV) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Values under an automorphism s of l over the constants: s f lies in       *)
(* the image place when f lies in the place, s f is the constant a when f    *)
(* is, and                                                                   *)
(* s f - a has at the image place the order of f - a.                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_IMAGE_VALUE = prove
 (`!k l (h:A->B) s w f a.
        field_extension (k,l) h /\ ring_automorphism l s /\
        (!c. c IN ring_carrier k ==> s (h c) = h c) /\
        curve_place (k,l) h w /\ f IN ring_carrier l /\ a IN ring_carrier k
        ==> (s f IN IMAGE s w <=> f IN w) /\
            (s f = h a <=> f = h a) /\
            curve_ord l (IMAGE s w) (ring_sub l (s f) (h a)) =
            curve_ord l w (ring_sub l f (h a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_monomorphism (l,l) (s:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier l /\ y IN ring_carrier l
          ==> ((s:B->B) x = s y <=> x = y)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_INJECTIVE_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l /\ (s:B->B) (h a) = h a`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
    ASM_SMT_TAC[];
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `s:B->B`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`f:B`; `(h:A->B) a`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CURVE_ORD_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_SUB]]);;

(* ========================================================================= *)
(* 4. THE CUSP 0 IN CHARACTERISTIC 0 AND PRIME LEVEL.                        *)
(* ========================================================================= *)

let CUSP_ZERO_BAR_ZERO_SIDE = prove
 (`!(k0:B ring) (hq:real->B) p.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime p
     ==> (!a. a IN ring_carrier k0
              ==> curve_ord (modular_function_field_bar k0 hq p)
                    (cusp_zero_bar k0 hq p)
                    (ring_sub (modular_function_field_bar k0 hq p)
                       (modular_jnbar k0 hq p) (laurent_const k0 a)) <= &0) /\
         ring_div (modular_function_field_bar k0 hq p) (modular_jbar k0 hq)
           (ring_pow (modular_function_field_bar k0 hq p)
              (modular_jnbar k0 hq p) p) IN cusp_zero_bar k0 hq p /\
         (ring_div (modular_function_field_bar k0 hq p) (modular_jbar k0 hq)
            (ring_pow (modular_function_field_bar k0 hq p)
               (modular_jnbar k0 hq p) p) =
          laurent_const k0 (ring_1 k0) \/
          &0 < curve_ord (modular_function_field_bar k0 hq p)
                 (cusp_zero_bar k0 hq p)
                 (ring_sub (modular_function_field_bar k0 hq p)
                    (ring_div (modular_function_field_bar k0 hq p)
                       (modular_jbar k0 hq)
                       (ring_pow (modular_function_field_bar k0 hq p)
                          (modular_jnbar k0 hq p) p))
                    (laurent_const k0 (ring_1 k0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC `p:num` IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the Fricke involution is an automorphism over the constants *)
  SUBGOAL_THEN
   `ring_automorphism (modular_function_field_bar k0 hq p)
                      (fricke_involution_bar (k0:B ring) hq p) /\
    (!c. c IN ring_carrier k0
         ==> fricke_involution_bar k0 hq p (laurent_const k0 c) =
             laurent_const k0 c)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `fricke_involution_bar (k0:B ring) hq p IN
      group_carrier(galois_group (k0,modular_function_field_bar k0 hq p)
                                 (laurent_const k0))`
    MP_TAC THENL
     [REWRITE_TAC[fricke_involution_bar; modular_function_field_bar] THEN
      MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`;
                     `x0_function_field_full rational_field p`;
                     `fricke_involution_full p`]
        BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[X0_FULL_SUBFIELD; FIELD_RATIONAL_FIELD;
                     X0_FULL_SUBRING_GENERATED] THEN
        REWRITE_TAC[fricke_involution_full] THEN COND_CASES_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
          REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SMT_TAC[];
          REWRITE_TAC[RING_AUTOMORPHISM_I]];
        SIMP_TAC[]];
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  (* j and j_p lie in the field and the involution exchanges them *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`]
    MODULAR_JBAR_IN_BASE_CHANGE) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`]
    MODULAR_JNBAR_IN_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `fricke_involution_bar (k0:B ring) hq p (modular_jbar k0 hq) =
    modular_jnbar k0 hq p /\
    fricke_involution_bar k0 hq p (modular_jnbar k0 hq p) =
    modular_jbar k0 hq`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_JBAR; MODULAR_JNBAR] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`; `1`; `p:num`]
      FRICKE_INVOLUTION_BAR_COEFFMAP_QEXPAND) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`; `p:num`; `1`]
      FRICKE_INVOLUTION_BAR_COEFFMAP_QEXPAND) THEN
    ASM_SIMP_TAC[MULT_CLAUSES; LAURENT_QEXPAND_1; MODULAR_JQ;
                 FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(modular_function_field_bar (k0:B ring) hq p)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (modular_function_field_bar k0 hq p,modular_function_field_bar k0 hq p)
     (fricke_involution_bar (k0:B ring) hq p)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* the image of j_p / j^p under the involution is j / j_p^p *)
  SUBGOAL_THEN
   `fricke_involution_bar (k0:B ring) hq p
      (ring_div (modular_function_field_bar k0 hq p) (modular_jnbar k0 hq p)
        (ring_pow (modular_function_field_bar k0 hq p)
           (modular_jbar k0 hq) p)) =
    ring_div (modular_function_field_bar k0 hq p) (modular_jbar k0 hq)
      (ring_pow (modular_function_field_bar k0 hq p)
         (modular_jnbar k0 hq p) p)`
  (LABEL_TAC "tz") THENL
   [MP_TAC(ISPECL
     [`modular_function_field_bar (k0:B ring) hq p`;
      `modular_function_field_bar (k0:B ring) hq p`;
      `fricke_involution_bar (k0:B ring) hq p`] FIELD_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`modular_jnbar (k0:B ring) hq p`;
      `ring_pow (modular_function_field_bar k0 hq p)
                (modular_jbar (k0:B ring) hq) p`]) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`modular_function_field_bar (k0:B ring) hq p`;
      `modular_function_field_bar (k0:B ring) hq p`;
      `fricke_involution_bar (k0:B ring) hq p`] RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`modular_jbar (k0:B ring) hq`; `p:num`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cusp_zero_bar] THEN
  (* the cusp at infinity: j - a has a pole, j_p / j^p has the value 1 *)
  MP_TAC(ISPECL
   [`k0:B ring`; `k0:B ring`; `hq:real->B`; `p:num`;
    `ring_carrier (k0:B ring)`; `I:B->B`] IS_INFTY_SIDE_CUSP_INFTY_BAR) THEN
  ASM_REWRITE_TAC[CARRIER_SUBRING_OF; SUBRING_GENERATED_RING_CARRIER;
                  RING_HOMOMORPHISM_I] THEN
  REWRITE_TAC[PLACE_SPEC_IS_INFTY_SIDE; PLACE_SPEC_IS_CUSPIDAL;
              PLACE_SPEC_T_INFTY; I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cus")
   (X_CHOOSE_THEN `t1:B` (fun th ->
      MP_TAC(REWRITE_RULE[CONJUNCT1(CONJUNCT2 th)]
              (CONJUNCT2(CONJUNCT2 th)))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tin") (LABEL_TAC "dj")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq p`;
      `laurent_const (k0:B ring)`; `fricke_involution_bar (k0:B ring) hq p`;
      `cusp_infty_bar (k0:B ring) hq p`; `modular_jbar (k0:B ring) hq`;
      `a:B`] CURVE_PLACE_IMAGE_VALUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "cus" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq p`;
    `laurent_const (k0:B ring)`; `fricke_involution_bar (k0:B ring) hq p`;
    `cusp_infty_bar (k0:B ring) hq p`;
    `ring_div (modular_function_field_bar k0 hq p)
       (modular_jnbar (k0:B ring) hq p)
       (ring_pow (modular_function_field_bar k0 hq p)
          (modular_jbar k0 hq) p)`;
    `ring_1 (k0:B ring)`] CURVE_PLACE_IMAGE_VALUE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; RING_DIV; RING_POW]; ALL_TAC] THEN
  USE_THEN "tz" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 5. THE PLACE MAP OF A PLACE SPECIALIZATION NEAR THE CUSPS.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* j and j_N are not 0 in the function field of X_0(N).                      *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_GENERATORS_NONZERO = prove
 (`!(k:A ring) N.
        field k /\ ~(N = 0)
        ==> ~(modular_jq k = ring_0 (x0_function_field k N)) /\
            ~(laurent_qexpand k N (modular_jq k) =
              ring_0 (x0_function_field k N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `ring_0 (k:A ring)`]
    MODULAR_JQ_NOT_CONST) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
  REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* A place w at which j - a has no zero for a in v and j_N / j^N has a value *)
(* t in v with red t not 0: its image under the place map is a place at      *)
(* which j has a pole and ord j_N = N ord j.                                 *)
(* ------------------------------------------------------------------------- *)

let PLACE_SPEC_INFTY_TYPE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic w t.
        field k /\ ~(N = 0) /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w /\
        t IN v /\ red t IN ring_carrier k /\ ~(red t = ring_0 k) /\
        ring_div (modular_function_field_bar k0 hq N) (modular_jnbar k0 hq N)
          (ring_pow (modular_function_field_bar k0 hq N)
             (modular_jbar k0 hq) N) IN w /\
        (!a. a IN v
             ==> curve_ord (modular_function_field_bar k0 hq N) w
                   (ring_sub (modular_function_field_bar k0 hq N)
                      (modular_jbar k0 hq) (laurent_const k0 a)) <= &0) /\
        (ring_div (modular_function_field_bar k0 hq N) (modular_jnbar k0 hq N)
           (ring_pow (modular_function_field_bar k0 hq N)
              (modular_jbar k0 hq) N) = laurent_const k0 t \/
         &0 < curve_ord (modular_function_field_bar k0 hq N) w
                (ring_sub (modular_function_field_bar k0 hq N)
                   (ring_div (modular_function_field_bar k0 hq N)
                      (modular_jnbar k0 hq N)
                      (ring_pow (modular_function_field_bar k0 hq N)
                         (modular_jbar k0 hq) N))
                   (laurent_const k0 t)))
        ==> curve_place (k,x0_function_field k N) (laurent_const k) (sp w) /\
            curve_ord (x0_function_field k N) (sp w) (modular_jq k) < &0 /\
            curve_ord (x0_function_field k N) (sp w)
                      (laurent_qexpand k N (modular_jq k)) =
            &N * curve_ord (x0_function_field k N) (sp w) (modular_jq k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk nz ps pw tv rt rt0 tin cus dj" THEN
  USE_THEN "ps" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [place_specialization]) THEN
  USE_THEN "pw" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `curve_place (k,x0_function_field k N) (laurent_const k)
     ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)) w)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (x0_function_field (k:A ring) N)
     ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)) w)
     (modular_jq k) < &0`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I
     [place_spec_d0_j_pole]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`w:(((1->num)->B)#((1->num)->B)->bool)->bool`; `t:B`] o
    GEN_REWRITE_RULE I [place_spec_d7_dict_infty]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "dj" (DISJ_CASES_THEN2
     (fun th -> DISJ1_TAC THEN SUBST1_TAC(SYM th) THEN
                MATCH_MP_TAC RING_SUB_REFL THEN ASM SET_TAC[])
     (fun th -> DISJ2_TAC THEN ACCEPT_TAC th));
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (x0_function_field (k:A ring) N)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] MODULAR_JQ_IN_X0_FUNCTION_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] MODULAR_JQN_IN_X0_FUNCTION_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    X0_FUNCTION_FIELD_GENERATORS_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)) w`;
    `laurent_qexpand k N (modular_jq (k:A ring))`;
    `ring_pow (x0_function_field k N) (modular_jq (k:A ring)) N`;
    `(red:B->A) t`] CURVE_ORD_OF_QUOTIENT_VALUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CURVE_ORD_POW THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `laurent_const (k:A ring)`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twin: a place w at which j_N - a has no zero for a in v and           *)
(* j / j_N^N has a value t in v with red t not 0: its image is a place at    *)
(* which j_N has a pole and ord j = N ord j_N.                               *)
(* ------------------------------------------------------------------------- *)

let PLACE_SPEC_ZERO_TYPE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic w t.
        field k /\ ~(N = 0) /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) w /\
        t IN v /\ red t IN ring_carrier k /\ ~(red t = ring_0 k) /\
        ring_div (modular_function_field_bar k0 hq N) (modular_jbar k0 hq)
          (ring_pow (modular_function_field_bar k0 hq N)
             (modular_jnbar k0 hq N) N) IN w /\
        (!a. a IN v
             ==> curve_ord (modular_function_field_bar k0 hq N) w
                   (ring_sub (modular_function_field_bar k0 hq N)
                      (modular_jnbar k0 hq N) (laurent_const k0 a)) <= &0) /\
        (ring_div (modular_function_field_bar k0 hq N) (modular_jbar k0 hq)
           (ring_pow (modular_function_field_bar k0 hq N)
              (modular_jnbar k0 hq N) N) = laurent_const k0 t \/
         &0 < curve_ord (modular_function_field_bar k0 hq N) w
                (ring_sub (modular_function_field_bar k0 hq N)
                   (ring_div (modular_function_field_bar k0 hq N)
                      (modular_jbar k0 hq)
                      (ring_pow (modular_function_field_bar k0 hq N)
                         (modular_jnbar k0 hq N) N))
                   (laurent_const k0 t)))
        ==> curve_place (k,x0_function_field k N) (laurent_const k) (sp w) /\
            curve_ord (x0_function_field k N) (sp w)
                      (laurent_qexpand k N (modular_jq k)) < &0 /\
            curve_ord (x0_function_field k N) (sp w) (modular_jq k) =
            &N * curve_ord (x0_function_field k N) (sp w)
                           (laurent_qexpand k N (modular_jq k))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk nz ps pw tv rt rt0 tin cus dj" THEN
  USE_THEN "ps" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [place_specialization]) THEN
  USE_THEN "pw" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `curve_place (k,x0_function_field k N) (laurent_const k)
     ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)) w)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (x0_function_field (k:A ring) N)
     ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)) w)
     (laurent_qexpand k N (modular_jq k)) < &0`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I
     [place_spec_d0_jn_pole]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`w:(((1->num)->B)#((1->num)->B)->bool)->bool`; `t:B`] o
    GEN_REWRITE_RULE I [place_spec_d7_dict_zero]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "dj" (DISJ_CASES_THEN2
     (fun th -> DISJ1_TAC THEN SUBST1_TAC(SYM th) THEN
                MATCH_MP_TAC RING_SUB_REFL THEN ASM SET_TAC[])
     (fun th -> DISJ2_TAC THEN ACCEPT_TAC th));
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (x0_function_field (k:A ring) N)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] MODULAR_JQ_IN_X0_FUNCTION_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] MODULAR_JQN_IN_X0_FUNCTION_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    X0_FUNCTION_FIELD_GENERATORS_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)) w`;
    `modular_jq (k:A ring)`;
    `ring_pow (x0_function_field k N)
              (laurent_qexpand k N (modular_jq (k:A ring))) N`;
    `(red:B->A) t`] CURVE_ORD_OF_QUOTIENT_VALUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CURVE_ORD_POW THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `laurent_const (k:A ring)`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Prime level: the images of the two cusps under the place map of a place   *)
(* specialization are places of the two types (IS_INFTY_SIDE_CUSP_INFTY_BAR  *)
(* at the cusp infinity, CUSP_ZERO_BAR_ZERO_SIDE at the cusp 0).             *)
(* ------------------------------------------------------------------------- *)

let PLACE_SPEC_PRIME_LEVEL_CUSPS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) p q v m (red:B->A) sp sppic.
        field k /\ field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        prime p /\ v subring_of k0 /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        place_specialization k k0 hq p q v m red sp sppic
        ==> (curve_place (k,x0_function_field k p) (laurent_const k)
               (sp (cusp_infty_bar k0 hq p)) /\
             curve_ord (x0_function_field k p)
               (sp (cusp_infty_bar k0 hq p)) (modular_jq k) < &0 /\
             curve_ord (x0_function_field k p)
               (sp (cusp_infty_bar k0 hq p))
               (laurent_qexpand k p (modular_jq k)) =
             &p * curve_ord (x0_function_field k p)
                    (sp (cusp_infty_bar k0 hq p)) (modular_jq k)) /\
            (curve_place (k,x0_function_field k p) (laurent_const k)
               (sp (cusp_zero_bar k0 hq p)) /\
             curve_ord (x0_function_field k p)
               (sp (cusp_zero_bar k0 hq p))
               (laurent_qexpand k p (modular_jq k)) < &0 /\
             curve_ord (x0_function_field k p)
               (sp (cusp_zero_bar k0 hq p)) (modular_jq k) =
             &p * curve_ord (x0_function_field k p)
                    (sp (cusp_zero_bar k0 hq p))
                    (laurent_qexpand k p (modular_jq k)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk fk0 hh pp vs hr ps" THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "r1" (el 2 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `ring_1 (k0:B ring) IN v /\ v SUBSET ring_carrier k0 /\
    ~(ring_1 (k:A ring) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`]
    CUSP_ZERO_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `p:num`; `v:B->bool`;
      `red:B->A`] IS_INFTY_SIDE_CUSP_INFTY_BAR) THEN
    ASM_REWRITE_TAC[PLACE_SPEC_IS_INFTY_SIDE; PLACE_SPEC_IS_CUSPIDAL;
                    PLACE_SPEC_T_INFTY] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t1:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `p:num`; `q:num`; `v:B->bool`;
      `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
      `cusp_infty_bar (k0:B ring) hq p`; `t1:B`]
     PLACE_SPEC_INFTY_TYPE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`]
      CUSP_ZERO_BAR_ZERO_SIDE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `p:num`; `q:num`; `v:B->bool`;
      `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
      `cusp_zero_bar (k0:B ring) hq p`; `ring_1 (k0:B ring)`]
     PLACE_SPEC_ZERO_TYPE) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[RING_1] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE CUSP RULE ON PLACES. Prime level p, a perfect residue field: a place  *)
(* w at which j - a has no zero for a in v and j_p / j^p has a value t in v  *)
(* with red t not 0 has the image of the cusp infinity under the place map;  *)
(* with j and j_p exchanged, the image of the cusp 0.                        *)
(* ------------------------------------------------------------------------- *)

let PLACE_SPEC_PRIME_LEVEL_CUSP_INFTY = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) p q v m (red:B->A) sp sppic w t.
        perfect_field k /\ field k0 /\
        ring_homomorphism(rational_field,k0) hq /\ prime p /\
        v subring_of k0 /\ ring_homomorphism(subring_generated k0 v,k) red /\
        place_specialization k k0 hq p q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq p)
                    (laurent_const k0) w /\
        t IN v /\ ~(red t = ring_0 k) /\
        ring_div (modular_function_field_bar k0 hq p) (modular_jnbar k0 hq p)
          (ring_pow (modular_function_field_bar k0 hq p)
             (modular_jbar k0 hq) p) IN w /\
        (!a. a IN v
             ==> curve_ord (modular_function_field_bar k0 hq p) w
                   (ring_sub (modular_function_field_bar k0 hq p)
                      (modular_jbar k0 hq) (laurent_const k0 a)) <= &0) /\
        (ring_div (modular_function_field_bar k0 hq p) (modular_jnbar k0 hq p)
           (ring_pow (modular_function_field_bar k0 hq p)
              (modular_jbar k0 hq) p) = laurent_const k0 t \/
         &0 < curve_ord (modular_function_field_bar k0 hq p) w
                (ring_sub (modular_function_field_bar k0 hq p)
                   (ring_div (modular_function_field_bar k0 hq p)
                      (modular_jnbar k0 hq p)
                      (ring_pow (modular_function_field_bar k0 hq p)
                         (modular_jbar k0 hq) p))
                   (laurent_const k0 t)))
        ==> sp w = sp (cusp_infty_bar k0 hq p)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "pf fk0 hh pp vs hr ps pw tv rt0 tin cus dj" THEN
  USE_THEN "pf" (ASSUME_TAC o MATCH_MP PERFECT_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `p:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`]
   PLACE_SPEC_PRIME_LEVEL_CUSPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `p:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`; `t:B`]
   PLACE_SPEC_INFTY_TYPE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC X0_PRIME_LEVEL_POLE_TYPE_INFTY THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `p:num`;
    `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (cusp_zero_bar k0 hq p)`] THEN
  ASM_REWRITE_TAC[]);;

let PLACE_SPEC_PRIME_LEVEL_CUSP_ZERO = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) p q v m (red:B->A) sp sppic w t.
        perfect_field k /\ field k0 /\
        ring_homomorphism(rational_field,k0) hq /\ prime p /\
        v subring_of k0 /\ ring_homomorphism(subring_generated k0 v,k) red /\
        place_specialization k k0 hq p q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq p)
                    (laurent_const k0) w /\
        t IN v /\ ~(red t = ring_0 k) /\
        ring_div (modular_function_field_bar k0 hq p) (modular_jbar k0 hq)
          (ring_pow (modular_function_field_bar k0 hq p)
             (modular_jnbar k0 hq p) p) IN w /\
        (!a. a IN v
             ==> curve_ord (modular_function_field_bar k0 hq p) w
                   (ring_sub (modular_function_field_bar k0 hq p)
                      (modular_jnbar k0 hq p) (laurent_const k0 a)) <= &0) /\
        (ring_div (modular_function_field_bar k0 hq p) (modular_jbar k0 hq)
           (ring_pow (modular_function_field_bar k0 hq p)
              (modular_jnbar k0 hq p) p) = laurent_const k0 t \/
         &0 < curve_ord (modular_function_field_bar k0 hq p) w
                (ring_sub (modular_function_field_bar k0 hq p)
                   (ring_div (modular_function_field_bar k0 hq p)
                      (modular_jbar k0 hq)
                      (ring_pow (modular_function_field_bar k0 hq p)
                         (modular_jnbar k0 hq p) p))
                   (laurent_const k0 t)))
        ==> sp w = sp (cusp_zero_bar k0 hq p)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "pf fk0 hh pp vs hr ps pw tv rt0 tin cus dj" THEN
  USE_THEN "pf" (ASSUME_TAC o MATCH_MP PERFECT_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `p:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`]
   PLACE_SPEC_PRIME_LEVEL_CUSPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `p:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`; `t:B`]
   PLACE_SPEC_ZERO_TYPE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC X0_PRIME_LEVEL_POLE_TYPE_ZERO THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0door_cusps_saved_interface;;
type_invention_error := mg_x0door_cusps_saved_tie;;
