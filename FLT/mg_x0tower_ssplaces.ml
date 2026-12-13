(* ========================================================================= *)
(* THE SUPERSINGULAR PLACES OF THE TOWER X_0(N l) OVER X_0(N) IN             *)
(* CHARACTERISTIC q: THE RESTRICTION ALONG THE INCLUSION.                    *)
(*                                                                           *)
(* A place of the function field of X_0(M) over an algebraically closed      *)
(* field k of characteristic q is supersingular (ss_places of FLT/           *)
(* mf_fldefs.ml) when it has degree 1, is affine (j and j(q^M) lie in it)    *)
(* and the value of j at it is a supersingular j-invariant. For N prime to   *)
(* q and a prime l other than q, a place of X_0(N l) is supersingular        *)
(* exactly when its restriction to the function field of X_0(N) is           *)
(* (X0NQ_TOWER_SS_PLACES_INCL): the restriction is a place of degree 1, a    *)
(* place of any level is affine exactly when j lies in it                    *)
(* (X0_PLACE_AFFINE_IFF_JQ), and the value of j at a place and at its        *)
(* restriction is the same. This is the first of the two clauses on the      *)
(* supersingular places that the morphisms of the tower use; the second, on  *)
(* the restriction along the substitution f(q) -> f(q^l), compares the       *)
(* values of j at the two ends of the modular relation of level l and is     *)
(* not in this file.                                                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0tower_ssplaces_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0tower_residue.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/modcurve_affineorjneg.ml";;
type_invention_error := true;;

let mg_x0tower_ssplaces_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A place of X_0(M) over k is affine exactly when j lies in it: j(q^M) is   *)
(* integral over the ring of j.                                              *)
(* ------------------------------------------------------------------------- *)

let X0_PLACE_AFFINE_IFF_JQ = prove
 (`!(k:A ring) M w.
        field k /\ ~(M = 0) /\
        curve_place (k,x0_function_field k M) (laurent_const k) w
        ==> (is_affine_geom_place k M w <=> modular_jq k IN w)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [SIMP_TAC[IS_AFFINE_GEOM_PLACE]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   IS_AFFINE_GEOM_PLACE_OR_ORD_JQ_LT_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `~q ==> p \/ q ==> p`) THEN
  REWRITE_TAC[INT_NOT_LT] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) M`; `laurent_const (k:A ring)`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`; `modular_jq (k:A ring)`]
   CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD]);;

(* ========================================================================= *)
(* THE RESTRICTION ALONG THE INCLUSION.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A place y of X_0(N l) over an algebraically closed field of               *)
(* characteristic q (N prime to q, l a prime other than q) is supersingular  *)
(* exactly when its restriction to the function field of X_0(N) is: the      *)
(* restriction is a place (the inclusion is algebraic), both have degree 1,  *)
(* each is affine exactly when j lies in it, and j has the same value at     *)
(* both.                                                                     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TOWER_SS_PLACES_INCL = prove
 (`!(k:A ring) q N l y.
        field k /\ algebraically_closed_field k /\ prime q /\
        ring_char k = q /\ ~(N = 0) /\ ~(q divides N) /\ prime l /\
        ~(l = q) /\
        curve_place (k,x0_function_field k (N * l)) (laurent_const k) y
        ==> ({c | c IN ring_carrier(x0_function_field k N) /\ c IN y} IN
             ss_places q N k <=> y IN ss_places q (N * l) k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk ac pq ch n0 qn pl lq py" THEN
  SUBGOAL_THEN `~(N * l = 0)` (LABEL_TAC "nl") THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; `l:num`]
    X0NQ_TOWER_RESIDUE_MAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fi" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  ABBREV_TAC
   `y0 = {c | c IN ring_carrier(x0_function_field (k:A ring) N) /\
              c IN y}` THEN
  (* the restriction is a place of the level N                               *)
  SUBGOAL_THEN
   `curve_place (k,x0_function_field (k:A ring) N) (laurent_const k) y0`
  (LABEL_TAC "p0") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `x0_function_field (k:A ring) (N * l)`; `laurent_const (k:A ring)`;
      `I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     CURVE_PLACE_RESTRICT) THEN
    ASM_SIMP_TAC[I_O_ID; I_THM; FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  (* the degrees (the base field is algebraically closed), and affine places *)
  SUBGOAL_THEN
   `curve_place_degree (k,x0_function_field (k:A ring) (N * l))
      (laurent_const k) y = 1 /\
    curve_place_degree (k,x0_function_field k N) (laurent_const k) y0 = 1`
  (CONJUNCTS_THEN2 (LABEL_TAC "dy") (LABEL_TAC "d0")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION;
                 X0_FUNCTION_FIELD_PLACE_DEGREE_NONZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `y0:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0_PLACE_AFFINE_IFF_JQ) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N * l`; `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0_PLACE_AFFINE_IFF_JQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ay") THEN DISCH_THEN(LABEL_TAC "a0") THEN
  SUBGOAL_THEN `modular_jq (k:A ring) IN y0 <=> modular_jq k IN y`
  (LABEL_TAC "jy") THENL
   [EXPAND_TAC "y0" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[SS_PLACES; IN_ELIM_THM; IS_SUPERSINGULAR_PLACE] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `modular_jq (k:A ring) IN y` THEN ASM_REWRITE_TAC[] THEN
  (* the value of j at the place and at its restriction                      *)
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`;
    `x0_function_field (k:A ring) (N * l)`; `laurent_const (k:A ring)`;
    `I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `y0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`; `modular_jq (k:A ring)`]
   CURVE_EVAL_RESTRICT) THEN
  REWRITE_TAC[I_O_ID; I_THM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN EXPAND_TAC "y0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0tower_ssplaces_saved_interface;;
type_invention_error := mg_x0tower_ssplaces_saved_tie;;
