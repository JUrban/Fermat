(* ========================================================================= *)
(* THE SUPERSINGULAR PLACES OF THE TOWER X_0(N l) OVER X_0(N) IN             *)
(* CHARACTERISTIC q: THE RESTRICTION ALONG THE SUBSTITUTION q -> q^l.        *)
(*                                                                           *)
(* For an algebraically closed field k of characteristic q, N prime to q     *)
(* and a prime l other than q, a place y of the function field of X_0(N l)   *)
(* over k is supersingular exactly when its restriction along the            *)
(* substitution f(q) -> f(q^l) is a supersingular place of X_0(N)            *)
(* (X0NQ_TOWER_SS_PLACES_SUBST). The restriction is a place of degree 1      *)
(* (the substitution is finite: X0NQ_TOWER_RESIDUE_MAPS); it is affine       *)
(* exactly when j(q^l) lies in y, that is when j lies in y (each of j,       *)
(* j(q^l) is integral over the ring of the other); the value of j at the     *)
(* restriction is the value of j(q^l) at y (CURVE_EVAL_RESTRICT); and the    *)
(* values of j and of j(q^l) at y are supersingular together                 *)
(* (X0_PLACE_SUPERSINGULAR_VALUE_QEXPAND_IFF: the unit Delta / Delta(q^l)    *)
(* has no zero and no pole where j is finite). No elliptic curve is used.    *)
(* With X0NQ_TOWER_SS_PLACES_INCL (the restriction along the inclusion)      *)
(* this gives both clauses on the supersingular places that the morphisms    *)
(* of the tower use.                                                         *)
(*                                                                           *)
(* Through X0NQ_TOWER_RESIDUE_MAPS the theorem uses that the function field  *)
(* of a level prime to the characteristic is the full field.                 *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0tower_sssubst_saved_tie = !type_invention_error;;
(* The needs lines. The files of the tower come first (they bring the        *)
(* covering vocabulary, whose files of glued curves use the name places as a *)
(* variable and must be read before ANT/number_field_places.ml). The lines   *)
(* with priorities, and the lines for the files that FLT/mg_ss_hasse.ml      *)
(* needs, put the files into numeral priorities under which they have been   *)
(* read before.                                                              *)
type_invention_error := false;;
needs "FLT/mg_x0tower_ssplaces.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "FLT/unitserieschartalg.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesord.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
needs "FLT/localfield_topology.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
needs "FLT/padics_state.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
needs "FLT/modcurve_tateorigin.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/modcurve_deltajq.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ssjsmall.ml";;
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/curvepic0finite.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/mg_ss_hasse.ml";;
type_invention_error := true;;

let mg_x0tower_sssubst_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A place y of X_0(N l) over an algebraically closed field of               *)
(* characteristic q (N prime to q, l a prime other than q) is supersingular  *)
(* exactly when its restriction along the substitution q -> q^l is.          *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TOWER_SS_PLACES_SUBST = prove
 (`!(k:A ring) q N l y.
        field k /\ algebraically_closed_field k /\ prime q /\
        ring_char k = q /\ ~(N = 0) /\ ~(q divides N) /\ prime l /\
        ~(l = q) /\
        curve_place (k,x0_function_field k (N * l)) (laurent_const k) y
        ==> ({c | c IN ring_carrier(x0_function_field k N) /\
                  laurent_qexpand k l c IN y} IN
             ss_places q N k <=> y IN ss_places q (N * l) k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk ac pq ch n0 qn pl lq py" THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(N * l = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; `l:num`]
    X0NQ_TOWER_RESIDUE_MAPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fi" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  (* the substitution fixes the constants: places over k along either map    *)
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) (N * l)`;
    `laurent_qexpand k l o laurent_const (k:A ring)`;
    `laurent_const (k:A ring)`] CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "cg" o CONJUNCT1)] THEN
  ABBREV_TAC
   `y0 = {c | c IN ring_carrier(x0_function_field (k:A ring) N) /\
              laurent_qexpand k l c IN y}` THEN
  (* the restriction is a place of the level N                               *)
  SUBGOAL_THEN
   `curve_place (k,x0_function_field (k:A ring) N) (laurent_const k) y0`
  (LABEL_TAC "p0") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `x0_function_field (k:A ring) (N * l)`; `laurent_const (k:A ring)`;
      `laurent_qexpand (k:A ring) l`;
      `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     CURVE_PLACE_RESTRICT) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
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
  (* j lies in the restriction iff j(q^l) lies in y                          *)
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN y0 <=>
    laurent_qexpand k l (modular_jq k) IN y`
  (LABEL_TAC "jy0") THENL
   [EXPAND_TAC "y0" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD];
    ALL_TAC] THEN
  (* j(q^l) lies in the function field of the level N l                      *)
  SUBGOAL_THEN
   `laurent_qexpand k l (modular_jq (k:A ring)) IN
    ring_carrier(x0_function_field k (N * l))`
  (LABEL_TAC "jlf") THENL
   [MATCH_MP_TAC(ISPECL
     [`x0_function_field (k:A ring) N`;
      `x0_function_field (k:A ring) (N * l)`;
      `laurent_qexpand (k:A ring) l`; `modular_jq (k:A ring)`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
    ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* j(q^l) lies in y iff j does: each is integral over the ring of the      *)
  (* other                                                                   *)
  SUBGOAL_THEN
   `laurent_qexpand k l (modular_jq (k:A ring)) IN y <=> modular_jq k IN y`
  (LABEL_TAC "jly") THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`k:A ring`; `N * l`;
        `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
        `laurent_qexpand k l (modular_jq (k:A ring))`]
       X0_PLACE_MEM_OF_INTEGRAL_ADJOIN) THEN
      ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:num`]
        MODULAR_JQ_INTEGRAL_ADJOIN_JQN_PRIME) THEN
      ASM_REWRITE_TAC[SET_RULE `!s (a:B). s UNION {a} = a INSERT s`];
      MP_TAC(ISPECL
       [`k:A ring`; `q:num`; `N * l`; `l:num`;
        `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
       X0_PLACE_SUPERSINGULAR_VALUE_QEXPAND_IFF) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  REWRITE_TAC[SS_PLACES; IN_ELIM_THM; IS_SUPERSINGULAR_PLACE] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `modular_jq (k:A ring) IN y` THEN ASM_REWRITE_TAC[] THEN
  (* the values of j and of j(q^l) at y are supersingular together           *)
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N * l`; `l:num`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0_PLACE_SUPERSINGULAR_VALUE_QEXPAND_IFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> SUBST1_TAC(last(CONJUNCTS th))) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  (* the value of j at the restriction is the value of j(q^l) at y           *)
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`;
    `x0_function_field (k:A ring) (N * l)`; `laurent_const (k:A ring)`;
    `laurent_qexpand (k:A ring) l`;
    `y0:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`; `modular_jq (k:A ring)`]
   CURVE_EVAL_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN EXPAND_TAC "y0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC CURVE_EVAL_BASE_CONG THEN
  REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0tower_sssubst_saved_interface;;
type_invention_error := mg_x0tower_sssubst_saved_tie;;
