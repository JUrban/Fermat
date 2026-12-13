(* ========================================================================= *)
(* The genus equation of the modular curves X_0(N q) and X_0(N), q a prime   *)
(* not dividing N: with g the genus over an algebraic closure of the         *)
(* rationals and over an algebraically closed field k of characteristic q,   *)
(*                                                                           *)
(*   g(X_0(N q)) + 1 = 2 g(X_0(N) over k) + the number of the supersingular  *)
(*                                           places of X_0(N) over k.        *)
(*                                                                           *)
(* The genus over the algebraic closure of the rationals is the genus        *)
(* formula 1 + psi/12 - nu2/4 - nu3/3 - cusps/2 of Gamma_0                   *)
(* (GENUS_MODULAR_FUNCTION_FIELD_BAR_EQ_GENUS_FORMULA: by the theorem on     *)
(* the q-expansion function field of Gamma_0(M), which is the full           *)
(* field); the genus over k is the genus over the algebraic                  *)
(* closure of the rationals (GENUS_X0_FUNCTION_FIELD_FULL_EQ_GENUS_BAR of    *)
(* FLT/mg_genus_level.ml, with x0_function_field equal to                    *)
(* x0_function_field_full in characteristic q); the supersingular places     *)
(* number (q - 1) psi(N)/12 + (2 - nu2 q) nu2(N)/4 + (2 - nu3 q) nu3(N)/3    *)
(* (SS_PLACES_CARD of FLT/mg_genus_sscount.ml); and that count is            *)
(* formula(N q) -                                                            *)
(* 2 formula(N) + 1 (GAMMA0_SS_COUNT_FORMULA_EQ_GENUS).                      *)
(* ========================================================================= *)

let mg_genus_equation_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_genus_level.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_sscount.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_field.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_qexp_gamma0.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := false;;

let mg_genus_equation_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The genus of X_0(M) over an algebraic closure of the rationals.           *)
(* ------------------------------------------------------------------------- *)

let GENUS_MODULAR_FUNCTION_FIELD_BAR_EQ_GENUS_FORMULA =
 prove
 (`!(k0:B ring) (hq:real->B) M.
    field k0 /\ algebraically_closed_field k0 /\
    algebraic_extension(rational_field,k0) hq /\ ~(M = 0)
    ==> &(curve_genus (k0,modular_function_field_bar k0 hq M)
                      (laurent_const k0)):real =
        gamma0_genus_formula M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_function_field_bar] THEN
  MP_TAC(SPEC `M:num` CB1_QEXP_GAMMA0_RAT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC
    GENUS_LBC_QEXP_FIELD_GAMMA0_EQ_GENUS_FORMULA THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The genus equation.                                                       *)
(* ------------------------------------------------------------------------- *)

let GENUS_MODULAR_FUNCTION_FIELD_BAR_MUL_ADD_ONE_EQ_OF_SS_PLACES =
 prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N.
    field k0 /\ algebraically_closed_field k0 /\
    algebraic_extension(rational_field,k0) hq /\
    field k /\ algebraically_closed_field k /\ prime q /\ ring_char k = q /\
    ~(N = 0) /\ ~(q divides N)
    ==> curve_genus (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) + 1 =
        2 * curve_genus (k,x0_function_field k N) (laurent_const k) +
        CARD(ss_places q N k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num (k:A ring) N = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x0_function_field (k:A ring) N = x0_function_field_full k N`
  SUBST1_TAC THENL
   [MATCH_MP_TAC
     X0_FUNCTION_FIELD_EQ_FULL_RING_CHAR THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`]
    GENUS_X0_FUNCTION_FIELD_FULL_EQ_GENUS_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k0:B ring`; `hq:real->B`; `(N:num) * q`]
    GENUS_MODULAR_FUNCTION_FIELD_BAR_EQ_GENUS_FORMULA) THEN
  MP_TAC(SPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    GENUS_MODULAR_FUNCTION_FIELD_BAR_EQ_GENUS_FORMULA) THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`] SS_PLACES_CARD) THEN
  MP_TAC(SPECL [`N:num`; `q:num`] GAMMA0_SS_COUNT_FORMULA_EQ_GENUS) THEN
  ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL] THEN
  REAL_ARITH_TAC);;

the_interface := mg_genus_equation_saved_interface;;
type_invention_error := mg_genus_equation_saved_tie;;
