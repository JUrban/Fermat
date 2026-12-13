(* ========================================================================= *)
(* The supersingular places of the modular curve X_0(N) over an              *)
(* algebraically closed field k of prime characteristic q: they are the      *)
(* zeros of the functions j - a, a a supersingular j-invariant; there is     *)
(* one; and their number is the sum over the supersingular invariants a of   *)
(* the numbers of the zeros of j - a.                                        *)
(*                                                                           *)
(* A place of the function field of X_0(N) over k has degree 1, and it is a  *)
(* zero of j - a exactly when j is regular at it with the value a            *)
(* (X0_PLACE_JQ_SUB_CONST); where j is regular so is j(q^N). So the          *)
(* supersingular places with the value a of j are the zeros of j - a         *)
(* (SS_PLACES_FIBRE, SS_PLACES_FIBRES). There is a supersingular invariant   *)
(* and j - a has a zero, so there is a supersingular place                   *)
(* (SS_PLACES_NONEMPTY). The fibres of j over distinct values are disjoint,  *)
(* which gives the count as a sum (CARD_SS_PLACES_NSUM_FIBRES).              *)
(*                                                                           *)
(* General lemmas:                                                           *)
(* CURVE_ZEROS_SUB_CONST_NONEMPTY, a function that is transcendental over    *)
(* an algebraically closed field of constants takes every value.             *)
(* ========================================================================= *)

let mg_genus_ssplaces_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Permutation/morelist.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ss_width.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();; prioritize_real();;
prioritize_complex();;
needs "FLT/ssplacesfinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_affineorjneg.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ssuniformiser.ml";;

let mg_genus_ssplaces_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A function x that is transcendental over an algebraically closed field    *)
(* of constants k, on a function field that is finite over k(x), takes       *)
(* every value: x - a has a zero.                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_ZEROS_SUB_CONST_NONEMPTY = prove
 (`!k l (h:A->B) x a.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        a IN ring_carrier k
        ==> ?w. curve_place (k,l) h w /\
                &0 < curve_ord l w (ring_sub l x (h a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(extension_degree
       (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
       I = 0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP EXTENSION_DEGREE_EQ_0 o CONJUNCT1 o
                GEN_REWRITE_RULE I [finite_extension]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`]
    CURVE_ZEROS_SUM_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_CASES_TAC `s:(B->bool)->bool = {}` THENL
   [ASM_REWRITE_TAC[ISUM_CLAUSES; INT_OF_NUM_EQ] THEN ASM_MESON_TAC[];
    DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* A place of the function field of X_0(N) over an algebraically closed      *)
(* field has degree 1, and it is a zero of j - a exactly when j is regular   *)
(* at it with the value a.                                                   *)
(* ------------------------------------------------------------------------- *)

let X0_PLACE_JQ_SUB_CONST = prove
 (`!(k:A ring) N w a.
        algebraically_closed_field k /\ ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) w /\
        a IN ring_carrier k
        ==> curve_place_degree (k,x0_function_field k N) (laurent_const k) w =
            1 /\
            (modular_jq k IN w /\
             curve_eval (k,x0_function_field k N) (laurent_const k) w
               (modular_jq k) = a <=>
             &0 < curve_ord (x0_function_field k N) w
                    (ring_sub (x0_function_field k N) (modular_jq k)
                              (laurent_const k a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `field_extension (k,x0_function_field k N) (laurent_const (k:A ring)) /\
    modular_jq k IN ring_carrier(x0_function_field k N) /\
    finite_extension
     (subfield_generated (x0_function_field k N)
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      x0_function_field k N) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION; MODULAR_JQ_IN_X0_FUNCTION_FIELD;
                 X0_FUNCTION_FIELD_FINITE_OVER_JQ];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RATIONAL_ALGCLOSED THEN
    EXISTS_TAC `modular_jq (k:A ring)` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC CURVE_EVAL_EQ_CONST THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL) THEN
  ASM_SIMP_TAC[transcendental_over; ALGEBRAIC_OVER_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The supersingular places at which j has the value a, a a supersingular    *)
(* j-invariant, are the zeros of j - a; so the supersingular places are the  *)
(* zeros of the functions j - a.                                             *)
(* ------------------------------------------------------------------------- *)

let SS_PLACES_FIBRE = prove
 (`!(k:A ring) q N a w.
        algebraically_closed_field k /\ ~(N = 0) /\ a IN ec_ssjset q k
        ==> (w IN ss_places q N k /\
             curve_eval (k,x0_function_field k N) (laurent_const k) w
               (modular_jq k) = a <=>
             curve_place (k,x0_function_field k N) (laurent_const k) w /\
             &0 < curve_ord (x0_function_field k N) w
                    (ring_sub (x0_function_field k N) (modular_jq k)
                              (laurent_const k a)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_EC_SSJSET]; ALL_TAC] THEN
  REWRITE_TAC[SS_PLACES; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `curve_place (k:A ring,x0_function_field k N) (laurent_const k) w` THEN
  ASM_REWRITE_TAC[IS_SUPERSINGULAR_PLACE; IS_AFFINE_GEOM_PLACE] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `a:A`] X0_PLACE_JQ_SUB_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   IS_AFFINE_GEOM_PLACE_OR_ORD_JQ_LT_ZERO) THEN
  ASM_REWRITE_TAC[IS_AFFINE_GEOM_PLACE] THEN
  MATCH_MP_TAC(TAUT `~q ==> (p \/ q ==> p)`) THEN
  REWRITE_TAC[INT_NOT_LT] THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `laurent_const (k:A ring)`] THEN
  ASM_REWRITE_TAC[]);;

let SS_PLACES_FIBRES = prove
 (`!(k:A ring) q N w.
        algebraically_closed_field k /\ ~(N = 0)
        ==> (w IN ss_places q N k <=>
             curve_place (k,x0_function_field k N) (laurent_const k) w /\
             ?a. a IN ec_ssjset q k /\
                 &0 < curve_ord (x0_function_field k N) w
                        (ring_sub (x0_function_field k N) (modular_jq k)
                                  (laurent_const k a)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_eval (k:A ring,x0_function_field k N) (laurent_const k) w
        (modular_jq k) IN ec_ssjset q k`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(w:(((1->num)->A)#((1->num)->A)->bool)->bool) IN ss_places q N k` THEN
      REWRITE_TAC[SS_PLACES; IN_ELIM_THM; IS_SUPERSINGULAR_PLACE] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `q:num`; `N:num`;
      `curve_eval (k:A ring,x0_function_field k N) (laurent_const k) w
         (modular_jq k)`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] SS_PLACES_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
     `curve_eval (k:A ring,x0_function_field k N) (laurent_const k) w
        (modular_jq k)` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `q:num`; `N:num`; `a:A`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] SS_PLACES_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* There is a supersingular place: a zero of j - a for a supersingular       *)
(* j-invariant a.                                                            *)
(* ------------------------------------------------------------------------- *)

let SS_PLACES_NONEMPTY = prove
 (`!(k:A ring) q N.
    field k /\ algebraically_closed_field k /\ prime q /\ ring_char k = q /\
    ~(N = 0) /\ ~(q divides N)
    ==> ~(ss_places q N k = {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  ASM_SIMP_TAC[SS_PLACES_FIBRES] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`] EC_SSJSET_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:A`) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_EC_SSJSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `modular_jq (k:A ring)`; `a:A`] CURVE_ZEROS_SUB_CONST_NONEMPTY) THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION; X0_FUNCTION_FIELD_FINITE_OVER_JQ;
               X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The number of the supersingular places is the sum over the supersingular  *)
(* j-invariants a of the numbers of the zeros of j - a.                      *)
(* ------------------------------------------------------------------------- *)

let CARD_SS_PLACES_NSUM_FIBRES = prove
 (`!(k:A ring) q N.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0)
        ==> CARD(ss_places q N k) =
            nsum (ec_ssjset q k)
             (\a. CARD {w | curve_place (k,x0_function_field k N)
                                        (laurent_const k) w /\
                            &0 < curve_ord (x0_function_field k N) w
                                   (ring_sub (x0_function_field k N)
                                      (modular_jq k) (laurent_const k a))})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `FINITE(ss_places q N (k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC SS_PLACES_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w:(((1->num)->A)#((1->num)->A)->bool)->bool.
        curve_eval (k:A ring,x0_function_field k N) (laurent_const k) w
          (modular_jq k)`;
    `\w:(((1->num)->A)#((1->num)->A)->bool)->bool. 1`;
    `ss_places q N (k:A ring)`; `ec_ssjset q (k:A ring)`] NSUM_GROUP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[SS_PLACES; IN_ELIM_THM; IS_SUPERSINGULAR_PLACE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM CARD_EQ_NSUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{x | x IN ss_places q N k /\
         curve_eval (k:A ring,x0_function_field k N) (laurent_const k) x
           (modular_jq k) = a} =
    {w | curve_place (k,x0_function_field k N) (laurent_const k) w /\
         &0 < curve_ord (x0_function_field k N) w
                (ring_sub (x0_function_field k N) (modular_jq k)
                          (laurent_const k a))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC SS_PLACES_FIBRE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_EQ_NSUM THEN
  MATCH_MP_TAC X0_FUNCTION_FIELD_JQ_SUB_ORD_POS_FINITE THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_EC_SSJSET]);;

the_interface := mg_genus_ssplaces_saved_interface;;
type_invention_error := mg_genus_ssplaces_saved_tie;;
