(* ========================================================================= *)
(* The Galois action on the regular differentials of X_1(M) in q-expansions, *)
(* and the real structure of the regular differentials over the complex      *)
(* numbers.                                                                  *)
(*                                                                           *)
(* Let k be a field with a homomorphism h from the rationals, l the function *)
(* field x1_function_field_bar k h M of X_1(M) over k (a subfield of the     *)
(* Laurent series over k) and sg a ring automorphism of k. The coefficient   *)
(* map laurent_coeffmap (k,k) sg is a ring automorphism of l that is         *)
(* semilinear over sg and fixes j = modular_jq k. The pullback of            *)
(* differentials along it (the map with a dx |-> sg(a) d(sg x)) maps regular *)
(* differentials to regular differentials, and on q-expansions               *)
(* (modular_diff_qexp: om = f dj |-> f * theta(j), theta = q d/dq) it is the *)
(* coefficient map: REGULAR_DIFFERENTIALS_X1_COEFFMAP. For k the complex     *)
(* numbers and sg the complex conjugation: for every regular differential    *)
(* of X_1(M) over the complex numbers the series with the complex conjugate  *)
(* q-coefficients is again the q-expansion of a regular differential:        *)
(* REGULAR_DIFFERENTIALS_X1_COMPLEX_CONJUGATE. (With the linearity and       *)
(* injectivity of the q-expansion it follows that the regular differentials  *)
(* with real q-coefficients span the space of all regular differentials;     *)
(* that consequence is not drawn in this file.)                              *)
(*                                                                           *)
(* The proofs are algebraic. A regular differential a dx of a function field *)
(* goes to a regular differential under every map of function fields that    *)
(* lies over a map of the fields of constants, which need not be the         *)
(* identity (CURVE_PULLBACK_D_REGULAR of FLT/curvepic0diff.ml; in the form   *)
(* with the set of regular differentials:                                    *)
(* CURVE_REGULAR_DIFFERENTIALS_SMUL_D_SQUARE). In characteristic zero j is   *)
(* transcendental over k and l is separable over k(j), because j has a pole  *)
(* at the q-adic place (X1_FUNCTION_FIELD_BAR_JQ_SETTING, for every field    *)
(* with a homomorphism from the rationals); so every differential is a dj    *)
(* with a unique a, and theta(j) has integer coefficients, which every       *)
(* coefficient map fixes (LAURENT_COEFFMAP_THETA_MODULAR_JQ).                *)
(*                                                                           *)
(*   CURVE_REGULAR_DIFFERENTIALS_SMUL_D_SQUARE   general function fields     *)
(*   LAURENT_COEFFMAP_THETA_MODULAR_JQ           theta(j) under coefficient  *)
(*                                               maps                        *)
(*   X1_FUNCTION_FIELD_BAR_JQ_SETTING            j is separating             *)
(*   X1_FUNCTION_FIELD_BAR_COEFFMAP_AUTOMORPHISM the automorphism            *)
(*   REGULAR_DIFFERENTIALS_X1_COEFFMAP           the Galois action           *)
(*   REGULAR_DIFFERENTIALS_X1_COEFFMAP_EXISTS    its existence form          *)
(*   REGULAR_DIFFERENTIALS_X1_COMPLEX_CONJUGATE  the real structure          *)
(* ========================================================================= *)

let mg_lat_real_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g1_defs.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvebcembed.ml";;
type_invention_error := false;;
needs "FLT/curvebcderiv.ml";;
type_invention_error := false;;
needs "FLT/curvebcdegree.ml";;
type_invention_error := false;;
needs "FLT/curvedifflifts.ml";;
type_invention_error := false;;
needs "FLT/tensorfield.ml";;
type_invention_error := false;;
needs "FLT/curvecfext.ml";;
type_invention_error := false;;
needs "FLT/ratfuncreduction.ml";;
type_invention_error := false;;
needs "FLT/ratfuncordinfty.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvebcreduction.ml";;
type_invention_error := false;;
needs "FLT/integralfinite.ml";;
type_invention_error := false;;
needs "FLT/curveintmodel.ml";;
type_invention_error := false;;
needs "FLT/curveprolong.ml";;
type_invention_error := false;;
needs "FLT/curveprolongord.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvereduction.ml";;
type_invention_error := false;;
needs "FLT/curvebcdivisible.ml";;
type_invention_error := false;;
needs "FLT/curvebcliesover.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/heckelocal.ml";;
type_invention_error := false;;
needs "FLT/heckereduced.ml";;
type_invention_error := false;;
needs "FLT/tensorreduced.ml";;
type_invention_error := false;;
needs "FLT/curveconstext.ml";;
type_invention_error := false;;
needs "FLT/curveconstaut.ml";;
type_invention_error := false;;
needs "FLT/curvefinitefield.ml";;
type_invention_error := false;;
needs "FLT/curveconstfieldext.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvepic0diff.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_g0ptrace.ml";;
type_invention_error := false;;
needs "FLT/jonefinite_alg.ml";;
type_invention_error := false;;
needs "FLT/jonefinite.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/green.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvepathintegral.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curveperiods.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/fieldcomplexembed.ml";;
type_invention_error := false;;
needs "FLT/curvecfdescent.ml";;
type_invention_error := false;;
needs "FLT/curvebcprincipal.ml";;
type_invention_error := false;;
needs "FLT/curvefrobdivisor.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsion.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsiongen.ml";;
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
type_invention_error := false;;
needs "FLT/jonetorsion.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1bar.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_cusps.ml";;
type_invention_error := true;;

let mg_lat_real_saved_interface = !the_interface;;
prioritize_num();;

new_type_abbrev("mglr_lb",`:((1->num)->B)#((1->num)->B)->bool`);;

(* ------------------------------------------------------------------------- *)
(* General function fields (CURVE_PULLBACK_D_REGULAR of                      *)
(* FLT/curvepic0diff.ml in terms of the set curve_regular_differentials).    *)
(* A map j of function fields over a map i of the fields of constants        *)
(* (j o h = h' o i; i need not be the identity: j may be semilinear) sends   *)
(* a regular differential a dx to the regular differential j(a) d(j x).      *)
(* ------------------------------------------------------------------------- *)

let CURVE_REGULAR_DIFFERENTIALS_SMUL_D_SQUARE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) x0 y0 a x.
        perfect_field k' /\
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        ring_homomorphism (k,k') i /\ ring_homomorphism (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        x0 IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l) I /\
        y0 IN ring_carrier l' /\
        finite_extension
         (subfield_generated l' (y0 INSERT IMAGE h' (ring_carrier k')),l') I /\
        a IN ring_carrier l /\ x IN ring_carrier l /\
        SND(kahler_module (k,l) h) a (kahler_d (k,l) h x) IN
        curve_regular_differentials (k,l) h
        ==> SND(kahler_module (k',l') h') (j a) (kahler_d (k',l') h' (j x)) IN
            curve_regular_differentials (k',l') h'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_regular_differentials; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(j:B->D) a IN ring_carrier l' /\ j x IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC KAHLER_MODULE_SMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC KAHLER_D_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_PULLBACK_D_REGULAR THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `i:A->C`; `x0:B`; `y0:D`;
    `SND(kahler_module (k,l) (h:A->B)) a (kahler_d (k,l) h x)`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A companion of MODULAR_JQ_COEFFMAP of FLT/modcurve_jq.ml. theta(j) = q    *)
(* dj/dq has integer coefficients: every coefficient map sends the series    *)
(* over k to the series over k'. (theta commutes with coefficient maps and   *)
(* j goes to j.)                                                             *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_THETA_MODULAR_JQ = prove
 (`!(k:A ring) (k':B ring) (h:A->B).
        field k /\ field k' /\ ring_homomorphism(k,k') h
        ==> laurent_coeffmap (k,k') h (laurent_theta k (modular_jq k)) =
            laurent_theta k' (modular_jq k')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_jq (k:A ring) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_theta k (modular_jq (k:A ring)) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_THETA]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`] MODULAR_JQ_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,k') (h:A->B) (modular_jq k) IN
    ring_carrier(laurent_field k')`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_COEFFMAP]; ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k':B ring` THEN
  ASM_SIMP_TAC[LAURENT_THETA; LAURENT_COEFFMAP] THEN GEN_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th; RING_OF_INT;
    LAURENT_COEFF_IN_CARRIER]));;

(* ------------------------------------------------------------------------- *)
(* The function field of X_1(M) over a field k with a homomorphism from the  *)
(* rationals: it is a field extension of k by the constants and a subfield   *)
(* of the Laurent series, j = modular_jq k lies in it, is transcendental     *)
(* over k, and the field is separable over k(j). (j has a simple pole at the *)
(* q-adic place, and the characteristic is zero.) No hypothesis that k is    *)
(* algebraically closed or algebraic over the rationals.                     *)
(* ------------------------------------------------------------------------- *)

let X1_FUNCTION_FIELD_BAR_JQ_SETTING = prove
 (`!(k:B ring) (h:real->B) M.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0)
        ==> field_extension (k,x1_function_field_bar k h M)
              (laurent_const k) /\
            ring_homomorphism
              (x1_function_field_bar k h M,laurent_field k) I /\
            modular_jq k IN ring_carrier(x1_function_field_bar k h M) /\
            transcendental_over (k,x1_function_field_bar k h M)
              (laurent_const k) (modular_jq k) /\
            separable_extension
             (subfield_generated (x1_function_field_bar k h M)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              x1_function_field_bar k h M) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:((1->num)->B)#((1->num)->B)->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN
   `field_extension (k,x1_function_field_bar (k:B ring) h M)
      (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR;
                 QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq k IN ring_carrier(x1_function_field_bar (k:B ring) h M)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; IN_UNION; MODULAR_JQ_IN_INT_FORM_RATIOS_C;
                 GAMMA1_SUBSET_SL2Z];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(x1_function_field_bar (k:B ring) h M)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SIMP_TAC[ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w. curve_place (k,x1_function_field_bar (k:B ring) h M)
          (laurent_const k) w /\
        ~(curve_ord (x1_function_field_bar k h M) w (modular_jq k) = &0)`
  (X_CHOOSE_THEN `w:(((1->num)->B)#((1->num)->B)->bool)->bool`
    STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
      `ring_carrier(x1_function_field_bar (k:B ring) h M)`;
      `modular_jq (k:B ring)`] LAURENT_QADIC_PLACE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LAURENT_ORD_MODULAR_JQ] THEN
      REWRITE_TAC[x1_function_field_bar; laurent_base_change;
                  SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      EXISTS_TAC(rand(concl(CONJUNCT1 th))) THEN
      REWRITE_TAC[CONJUNCT1 th] THEN
      MP_TAC(SPEC `modular_jq (k:B ring)` (CONJUNCT2 th))) THEN
    ASM_SIMP_TAC[LAURENT_ORD_MODULAR_JQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `laurent_const (k:B ring)`; `x0:((1->num)->B)#((1->num)->B)->bool`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `modular_jq (k:B ring)`] CURVE_ORD_NONZERO_SEPARATING_CHAR0) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[I_DEF] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:B ring)`;
    `ring_carrier(x1_function_field_bar (k:B ring) h M)`]
   RING_HOMOMORPHISM_INCLUSION) THEN
  REWRITE_TAC[x1_function_field_bar; laurent_base_change;
              SUBRING_GENERATED_BY_SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient map of a ring automorphism sg of k is a ring automorphism *)
(* of the function field of X_1(M) over k (the instance of                   *)
(* LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM of FLT/modcurve_coeffaut.ml at  *)
(* the field of X_1(M) over the rationals).                                  *)
(* ------------------------------------------------------------------------- *)

let X1_FUNCTION_FIELD_BAR_COEFFMAP_AUTOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M (sg:B->B).
        field k /\ ring_homomorphism(rational_field,k) h /\
        ring_automorphism k sg
        ==> ring_automorphism (x1_function_field_bar k h M)
                              (laurent_coeffmap (k,k) sg)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x1_function_field_bar] THEN
  MATCH_MP_TAC LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM THEN
  ASM_REWRITE_TAC[x1_function_field; x1_function_field_c;
                  QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
  SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Galois action on the regular differentials of X_1(M). For a ring      *)
(* automorphism sg of k the pullback of differentials along the coefficient  *)
(* map of sg (the additive map with a dx |-> sg(a) d(sg x); it is semilinear *)
(* over the coefficient map) sends a regular differential to a regular       *)
(* differential whose q-expansion is the coefficient image of the            *)
(* q-expansion.                                                              *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_COEFFMAP = prove
 (`!(k:B ring) (h:real->B) M (sg:B->B) om.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        ring_automorphism k sg /\
        om IN curve_regular_differentials
               (k,x1_function_field_bar k h M) (laurent_const k)
        ==> kahler_lift (k,x1_function_field_bar k h M) (laurent_const k)
             (restrict_scalars (laurent_coeffmap (k,k) sg)
               (kahler_module (k,x1_function_field_bar k h M)
                              (laurent_const k)))
             (\z. kahler_d (k,x1_function_field_bar k h M) (laurent_const k)
                    (laurent_coeffmap (k,k) sg z)) om IN
            curve_regular_differentials
             (k,x1_function_field_bar k h M) (laurent_const k) /\
            modular_diff_qexp k (x1_function_field_bar k h M)
             (kahler_lift (k,x1_function_field_bar k h M) (laurent_const k)
               (restrict_scalars (laurent_coeffmap (k,k) sg)
                 (kahler_module (k,x1_function_field_bar k h M)
                                (laurent_const k)))
               (\z. kahler_d (k,x1_function_field_bar k h M) (laurent_const k)
                      (laurent_coeffmap (k,k) sg z)) om) =
            laurent_coeffmap (k,k) sg
             (modular_diff_qexp k (x1_function_field_bar k h M) om)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field (k:B ring)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_char(k:B ring) = 0`
     (fun th -> ASM_SIMP_TAC[th; PERFECT_FIELD_CHAR_0]) THEN
    MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:mglr_lb` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_JQ_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `sg:B->B`]
    X1_FUNCTION_FIELD_BAR_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
    REWRITE_RULE[ring_automorphism]) THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
    GEN_REWRITE_RULE I [ring_automorphism]) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> laurent_coeffmap (k,k) sg (laurent_const (k:B ring) c) =
            laurent_const k (sg c)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,k) sg (modular_jq (k:B ring)) = modular_jq k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `om IN group_carrier
     (FST(kahler_module (k,x1_function_field_bar (k:B ring) h M)
                        (laurent_const k)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `om IN curve_regular_differentials
        (k,x1_function_field_bar (k:B ring) h M) (laurent_const k)` THEN
    SIMP_TAC[curve_regular_differentials; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `laurent_const (k:B ring)`; `modular_jq (k:B ring)`]
   CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `om:(mglr_lb->mglr_lb)->bool`) (LABEL_TAC "coeff")) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `a = curve_kahler_coeff (k,x1_function_field_bar (k:B ring) h M)
          (laurent_const k) (modular_jq k) om` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,k) sg a IN
    ring_carrier(x1_function_field_bar (k:B ring) h M)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `x1_function_field_bar (k:B ring) h M` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `laurent_const (k:B ring)`; `laurent_const (k:B ring)`;
    `sg:B->B`; `laurent_coeffmap (k:B ring,k) sg`;
    `a:mglr_lb`; `modular_jq (k:B ring)`]
   KAHLER_PULLBACK_SQUARE_SMUL_D) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[restrict_scalars; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
      `k:B ring`; `x1_function_field_bar (k:B ring) h M`;
      `laurent_const (k:B ring)`; `laurent_const (k:B ring)`;
      `sg:B->B`; `laurent_coeffmap (k:B ring,k) sg`;
      `x0:mglr_lb`; `x0:mglr_lb`; `a:mglr_lb`; `modular_jq (k:B ring)`]
     CURVE_REGULAR_DIFFERENTIALS_SMUL_D_SQUARE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a IN ring_carrier(laurent_field (k:B ring)) /\
    laurent_theta k (modular_jq k) IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[LAURENT_THETA; MODULAR_JQ]] THEN
    MP_TAC(ISPECL
     [`x1_function_field_bar (k:B ring) h M`; `laurent_field (k:B ring)`;
      `I:mglr_lb->mglr_lb`; `a:mglr_lb`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[modular_diff_qexp] THEN
  MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `sg:B->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_THETA_MODULAR_JQ]);;

(* The same as an existence statement.                                       *)

let REGULAR_DIFFERENTIALS_X1_COEFFMAP_EXISTS = prove
 (`!(k:B ring) (h:real->B) M (sg:B->B) om.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        ring_automorphism k sg /\
        om IN curve_regular_differentials
               (k,x1_function_field_bar k h M) (laurent_const k)
        ==> ?om'. om' IN curve_regular_differentials
                          (k,x1_function_field_bar k h M) (laurent_const k) /\
                  modular_diff_qexp k (x1_function_field_bar k h M) om' =
                  laurent_coeffmap (k,k) sg
                   (modular_diff_qexp k (x1_function_field_bar k h M) om)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP REGULAR_DIFFERENTIALS_X1_COEFFMAP) THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC(rand(rator(concl(CONJUNCT1 th)))) THEN ACCEPT_TAC th));;

(* ------------------------------------------------------------------------- *)
(* The real structure of the regular differentials of X_1(M) over the        *)
(* complex numbers: with a regular differential, the series with the complex *)
(* conjugate q-coefficients is the q-expansion of a regular differential.    *)
(* (The instance of the Galois action at the complex conjugation; in         *)
(* analytic terms: f(tau) |-> cnj(f(-cnj(tau))) on the cusp forms of weight  *)
(* two, the group of X_1(M) being stable under conjugation by diag(-1,1).)   *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_COMPLEX_CONJUGATE = prove
 (`!M om.
     ~(M = 0) /\
     om IN curve_regular_differentials
            (complex_ring,x1_function_field_bar complex_ring Cx M)
            (laurent_const complex_ring)
     ==> ?om'. om' IN curve_regular_differentials
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring) /\
               modular_diff_qexp complex_ring
                 (x1_function_field_bar complex_ring Cx M) om' =
               laurent_coeffmap (complex_ring,complex_ring) cnj
                 (modular_diff_qexp complex_ring
                    (x1_function_field_bar complex_ring Cx M) om)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REGULAR_DIFFERENTIALS_X1_COEFFMAP_EXISTS THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_AUTOMORPHISM_CNJ] THEN
  REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
              COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
              CX_MUL]);;

remove_type_abbrev "mglr_lb";;
the_interface := mg_lat_real_saved_interface;;
type_invention_error := mg_lat_real_saved_tie;;
