(* ========================================================================= *)
(* THE PLACES OF X_0(N q) OVER THE CUSPS OF X_0(q), q A PRIME, AND THE       *)
(* FUNCTION U j / j(q^q) FOR THE MODULAR UNIT U = Delta(z) / Delta(q z).     *)
(*                                                                           *)
(* Let k0 be a field with a homomorphism hq from the rationals, F the        *)
(* function field of X_0(N q) over k0 and L its subfield of level q. The     *)
(* field L has exactly two places at which j has a pole: the cusp at         *)
(* infinity, whose order is the order of the q-expansion, and its image      *)
(* under the Fricke involution, the cusp at zero. Here:                      *)
(*  - MODULAR_FUNCTION_FIELD_BAR_SUBLEVEL: F is a finite extension of L;     *)
(*  - X0NQ_POLE_PLACE_TRACE: the trace on L of a place W of F at which j     *)
(*    has a pole is one of the two cusps, and the orders at W of the         *)
(*    functions of L are e times their orders at the trace, e > 0;           *)
(*  - X0NQ_POLE_PLACE_LAURENT_ORD: so they are e times the q-expansion       *)
(*    orders, or e times the q-expansion orders of the images under the      *)
(*    Fricke involution of level q;                                          *)
(*  - X0_PRIME_LEVEL_CUSP_ORDS, X0NQ_POLE_PLACE_ORDS: the orders of j, of    *)
(*    j(q^q) and of U at the two cusps and at such a place W: e times        *)
(*    (-1, -q, 1 - q) or e times (-q, -1, q - 1);                            *)
(*  - X0NQ_CUSP_UNIT, X0NQ_CUSP_UNIT_ORD: the function U j / j(q^q) (the     *)
(*    cube of E_4(z) / E_4(q z)) lies in L, and it and q^12 divided by it    *)
(*    have order zero at every place of F at which j has a pole and at       *)
(*    every place at which j and j(q^q) have order zero: the three orders    *)
(*    cancel on either side, and U has order zero where j is regular.        *)
(* No statement is taken as given, and no automorphism of level N q is       *)
(* used.                                                                     *)
(*                                                                           *)
(* General lemmas: INT_OF_NUM_MUL_LT_0, CURVE_ORD_NONZERO and                *)
(* CURVE_ORD_MUL_DIV, MODULAR_FUNCTION_FIELD_BAR_OPS_LEVELS.                 *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 11 theorems of this file are kept.   *)

(* The needs lines. The first three load the libraries that add notation to  *)
(* the interface before every file that restores the interface around its    *)
(* own needs lines; the lines with priorities make the next file be read     *)
(* under the order of the numeral priorities under which it has been read    *)
(* before.                                                                   *)
let mg_x0model_cusptrace_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Permutation/morelist.ml";;
type_invention_error := false;;
needs "FLT/mg_x0cusp_class_fibre.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_extscalarsfull.ml";;
type_invention_error := true;;

let mg_x0model_cusptrace_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* A negative product of a natural number and an integer.                    *)
let INT_OF_NUM_MUL_LT_0 = prove
 (`!(n:num) (z:int). &n * z < &0 ==> 0 < n /\ z < &0`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[INT_MUL_LZERO; INT_LT_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LT_NZ; GSYM INT_NOT_LE; CONTRAPOS_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN
  ASM_REWRITE_TAC[INT_POS]);;

(* The fields of two levels are subfields of the field of Laurent series:    *)
(* they have the same zero, one and product, and a function that lies in     *)
(* both has the same inverse in both.                                        *)
let MODULAR_FUNCTION_FIELD_BAR_OPS_LEVELS = prove
 (`!(k0:B ring) (hq:real->B) m n.
        ring_0(modular_function_field_bar k0 hq m) =
        ring_0(modular_function_field_bar k0 hq n) /\
        ring_1(modular_function_field_bar k0 hq m) =
        ring_1(modular_function_field_bar k0 hq n) /\
        ring_mul(modular_function_field_bar k0 hq m) =
        ring_mul(modular_function_field_bar k0 hq n) /\
        (!x. field(modular_function_field_bar k0 hq m) /\
             field(modular_function_field_bar k0 hq n) /\
             x IN ring_carrier(modular_function_field_bar k0 hq m) /\
             x IN ring_carrier(modular_function_field_bar k0 hq n)
             ==> ring_inv (modular_function_field_bar k0 hq m) x =
                 ring_inv (modular_function_field_bar k0 hq n) x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[modular_function_field_bar; laurent_base_change;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x = ring_0(laurent_field (k0:B ring))` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!t. ring_inv (subfield_generated (laurent_field (k0:B ring)) t)
                   (ring_0(laurent_field k0)) = ring_0(laurent_field k0)`
     (fun th -> REWRITE_TAC[th]) THEN
    GEN_TAC THEN
    MP_TAC(ISPEC `subfield_generated (laurent_field (k0:B ring)) t`
      RING_INV_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    ASM_SIMP_TAC[RING_INV_SUBFIELD_GENERATED]]);;

(* A function with a nonzero order at a place is not zero.                   *)
let CURVE_ORD_NONZERO = prove
 (`!(l:B ring) w x. ~(curve_ord l w x = &0) ==> ~(x = ring_0 l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CURVE_ORD_0]);;

(* ------------------------------------------------------------------------- *)
(* The field of level q inside the field of level N q.                       *)
(* ------------------------------------------------------------------------- *)

(* The field of level N q is a finite extension of the field of level q.     *)
let MODULAR_FUNCTION_FIELD_BAR_SUBLEVEL = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ ~(q = 0)
        ==> ring_carrier(modular_function_field_bar k0 hq q) SUBSET
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            field_extension
             (modular_function_field_bar k0 hq q,
              modular_function_field_bar k0 hq (N * q)) I /\
            finite_extension
             (modular_function_field_bar k0 hq q,
              modular_function_field_bar k0 hq (N * q)) I /\
            algebraic_extension
             (modular_function_field_bar k0 hq q,
              modular_function_field_bar k0 hq (N * q)) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(modular_function_field_bar (k0:B ring) hq q) SUBSET
    ring_carrier(modular_function_field_bar k0 hq (N * q))`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar] THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD] THEN
    MATCH_MP_TAC X0_FUNCTION_FIELD_FULL_MONO THEN
    MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (modular_function_field_bar (k0:B ring) hq q,
      modular_function_field_bar k0 hq (N * q)) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `N:num`]
      FINITE_DIMENSIONAL_EXTEND_SCALARS_FULL_PRIME) THEN
    REWRITE_TAC[GSYM modular_function_field_bar] THEN
    SUBST1_TAC(ARITH_RULE `q * N = N * q`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finite_extension]) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The trace on the level q of a place of level N q at which j has a pole.   *)
(* ------------------------------------------------------------------------- *)

(* The trace is one of the two cusps of level q, and the orders at the place *)
(* of the functions of level q are one positive multiple of their orders at  *)
(* the trace.                                                                *)
let X0NQ_POLE_PLACE_TRACE = prove
 (`!(k0:B ring) (hq:real->B) N q W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ prime q /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        curve_ord (modular_function_field_bar k0 hq (N * q)) W
                  (modular_jbar k0 hq) < &0
        ==> ?w e. (w = cusp_infty_bar k0 hq q \/ w = cusp_zero_bar k0 hq q) /\
                  0 < e /\
                  curve_place (k0,modular_function_field_bar k0 hq q)
                              (laurent_const k0) w /\
                  (!x. x IN ring_carrier(modular_function_field_bar k0 hq q)
                       ==> (x IN w <=> x IN W)) /\
                  (!x. x IN ring_carrier(modular_function_field_bar k0 hq q)
                       ==> curve_ord
                             (modular_function_field_bar k0 hq (N * q)) W x =
                           &e * curve_ord (modular_function_field_bar k0 hq q)
                                          w x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    MODULAR_FUNCTION_FIELD_BAR_SUBLEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq q`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    CURVE_PLACE_TRACE_ORD) THEN
  ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION; I_O_ID; I_THM] THEN
  ABBREV_TAC
   `w = {y | y IN ring_carrier(modular_function_field_bar (k0:B ring) hq q) /\
             y IN W}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `e:num`)) THEN
  SUBGOAL_THEN
   `modular_jbar (k0:B ring) hq IN
    ring_carrier(modular_function_field_bar k0 hq q)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar] THEN
    ASM_SIMP_TAC[MODULAR_JBAR_IN_BASE_CHANGE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `modular_jbar (k0:B ring) hq`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "ej")] THEN
  MP_TAC(ISPECL [`e:num`;
    `curve_ord (modular_function_field_bar (k0:B ring) hq q) w
               (modular_jbar k0 hq)`] INT_OF_NUM_MUL_LT_0) THEN
  ANTS_TAC THENL
   [USE_THEN "ej" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`w:(((1->num)->B)#((1->num)->B)->bool)->bool`; `e:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EQ_CUSP_INFTY_BAR_OR_EQ_CUSP_ZERO_BAR THEN
    ASM_REWRITE_TAC[GSYM MODULAR_JBAR] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq q`;
      `laurent_const (k0:B ring)`;
      `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `modular_jbar (k0:B ring) hq`] CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    EXPAND_TAC "w" THEN SIMP_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The modular unit Delta(z) / Delta(q z), j and j(q^q) at the two cusps of  *)
(* level q and at the places of level N q over them.                         *)
(* ------------------------------------------------------------------------- *)

(* The three functions lie in the field of level q, are not zero, and have   *)
(* the orders 1 - q, -1, -q at the cusp at infinity and q - 1, -q, -1 at     *)
(* the cusp at zero.                                                         *)
let X0_PRIME_LEVEL_CUSP_ORDS = prove
 (`!(k0:B ring) (hq:real->B) q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q
        ==> laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) IN
            ring_carrier(modular_function_field_bar k0 hq q) /\
            modular_jbar k0 hq IN
            ring_carrier(modular_function_field_bar k0 hq q) /\
            modular_jnbar k0 hq q IN
            ring_carrier(modular_function_field_bar k0 hq q) /\
            ~(laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) =
              ring_0(modular_function_field_bar k0 hq q)) /\
            ~(modular_jbar k0 hq =
              ring_0(modular_function_field_bar k0 hq q)) /\
            ~(modular_jnbar k0 hq q =
              ring_0(modular_function_field_bar k0 hq q)) /\
            curve_ord (modular_function_field_bar k0 hq q)
              (cusp_infty_bar k0 hq q)
              (laurent_coeffmap (rational_field,k0) hq
                 (modular_unit_series q)) = &1 - &q /\
            curve_ord (modular_function_field_bar k0 hq q)
              (cusp_infty_bar k0 hq q) (modular_jbar k0 hq) = -- &1 /\
            curve_ord (modular_function_field_bar k0 hq q)
              (cusp_infty_bar k0 hq q) (modular_jnbar k0 hq q) = -- &q /\
            curve_ord (modular_function_field_bar k0 hq q)
              (cusp_zero_bar k0 hq q)
              (laurent_coeffmap (rational_field,k0) hq
                 (modular_unit_series q)) = &q - &1 /\
            curve_ord (modular_function_field_bar k0 hq q)
              (cusp_zero_bar k0 hq q) (modular_jbar k0 hq) = -- &q /\
            curve_ord (modular_function_field_bar k0 hq q)
              (cusp_zero_bar k0 hq q) (modular_jnbar k0 hq q) = -- &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPEC `q:num` MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD_FULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `q:num` MODULAR_UNIT_SERIES_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`] CUSP_BAR_PRIME_ORDS) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`]
    ORD_CUSP_INFTY_BAR_COEFFEMB_MODULAR_UNIT_SERIES) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`]
    ORD_CUSP_ZERO_BAR_COEFFEMB_MODULAR_UNIT_SERIES) THEN
  ASM_REWRITE_TAC[GSYM MODULAR_JBAR; GSYM MODULAR_JNBAR] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; IN_UNION; FIELD_RATIONAL_FIELD] THEN
    DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[modular_function_field_bar] THEN
    ASM_SIMP_TAC[MODULAR_JBAR_IN_BASE_CHANGE];
    REWRITE_TAC[modular_function_field_bar] THEN
    ASM_SIMP_TAC[MODULAR_JNBAR_IN_BASE_CHANGE];
    MATCH_MP_TAC CURVE_ORD_NONZERO THEN
    EXISTS_TAC `cusp_infty_bar (k0:B ring) hq q` THEN
    ASM_REWRITE_TAC[INT_SUB_0; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC CURVE_ORD_NONZERO THEN
    EXISTS_TAC `cusp_infty_bar (k0:B ring) hq q` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    MATCH_MP_TAC CURVE_ORD_NONZERO THEN
    EXISTS_TAC `cusp_infty_bar (k0:B ring) hq q` THEN
    ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The function U j / j(q^q), U the modular unit (it is the cube of          *)
(* E_4(z) / E_4(q z)).                                                       *)
(* ------------------------------------------------------------------------- *)

(* The order of a quotient x y / z.                                          *)
let CURVE_ORD_MUL_DIV = prove
 (`!k l (h:A->B) w x y z.
        curve_place (k,l) h w /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        y IN ring_carrier l /\ ~(y = ring_0 l) /\
        z IN ring_carrier l /\ ~(z = ring_0 l)
        ==> curve_ord l w (ring_div l (ring_mul l x y) z) =
            (curve_ord l w x + curve_ord l w y) - curve_ord l w z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_mul l x y:B`; `z:B`] CURVE_ORD_DIV) THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC CURVE_ORD_MUL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]);;

(* The function lies in the fields of level N q and of level q, where it is  *)
(* the same quotient, and it is not zero.                                    *)
let X0NQ_CUSP_UNIT = prove
 (`!(k0:B ring) (hq:real->B) N q u vt.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ prime q /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        vt = ring_div (modular_function_field_bar k0 hq (N * q))
               (ring_mul (modular_function_field_bar k0 hq (N * q)) u
                  (modular_jbar k0 hq))
               (modular_jnbar k0 hq q)
        ==> u IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            modular_jbar k0 hq IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            modular_jnbar k0 hq q IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ~(u = ring_0(modular_function_field_bar k0 hq (N * q))) /\
            ~(modular_jbar k0 hq =
              ring_0(modular_function_field_bar k0 hq (N * q))) /\
            ~(modular_jnbar k0 hq q =
              ring_0(modular_function_field_bar k0 hq (N * q))) /\
            vt IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ~(vt = ring_0(modular_function_field_bar k0 hq (N * q))) /\
            vt IN ring_carrier(modular_function_field_bar k0 hq q) /\
            vt = ring_div (modular_function_field_bar k0 hq q)
                   (ring_mul (modular_function_field_bar k0 hq q) u
                      (modular_jbar k0 hq))
                   (modular_jnbar k0 hq q)`,
  let ops = ISPECL [`k0:B ring`; `hq:real->B`; `N * q`; `q:num`]
              MODULAR_FUNCTION_FIELD_BAR_OPS_LEVELS in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    MODULAR_FUNCTION_FIELD_BAR_SUBLEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`]
    X0_PRIME_LEVEL_CUSP_ORDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(modular_function_field_bar (k0:B ring) hq q)
        ==> x IN ring_carrier(modular_function_field_bar k0 hq (N * q))`
  (LABEL_TAC "sub") THENL [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k0) (hq:real->B)
      (modular_unit_series q) IN
    ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
    modular_jbar (k0:B ring) hq IN
    ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
    modular_jnbar (k0:B ring) hq q IN
    ring_carrier(modular_function_field_bar k0 hq (N * q))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "sub" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_coeffmap (rational_field,k0) (hq:real->B)
        (modular_unit_series q) =
      ring_0(modular_function_field_bar k0 hq (N * q))) /\
    ~(modular_jbar (k0:B ring) hq =
      ring_0(modular_function_field_bar k0 hq (N * q))) /\
    ~(modular_jnbar (k0:B ring) hq q =
      ring_0(modular_function_field_bar k0 hq (N * q)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CONJUNCT1 ops] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (modular_function_field_bar k0 hq (N * q))
      (ring_mul (modular_function_field_bar k0 hq (N * q))
         (laurent_coeffmap (rational_field,k0) (hq:real->B)
            (modular_unit_series q))
         (modular_jbar (k0:B ring) hq))
      (modular_jnbar k0 hq q) IN
    ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
    ~(ring_div (modular_function_field_bar k0 hq (N * q))
        (ring_mul (modular_function_field_bar k0 hq (N * q))
           (laurent_coeffmap (rational_field,k0) (hq:real->B)
              (modular_unit_series q))
           (modular_jbar (k0:B ring) hq))
        (modular_jnbar k0 hq q) =
      ring_0(modular_function_field_bar k0 hq (N * q)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_MUL; FIELD_DIV_EQ_0; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_div; CONJUNCT1(CONJUNCT2(CONJUNCT2 ops))] THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 ops))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_DIV THEN
    ASM_SIMP_TAC[RING_MUL]]);;

(* The function, and the constant q^12 divided by it, have order zero at     *)
(* every place of level N q at which j has a pole, and at every place at     *)
(* which j and j(q^q) have order zero.                                       *)
let X0NQ_CUSP_UNIT_ORD = prove
 (`!(k0:B ring) (hq:real->B) N q u vt W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ prime q /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        vt = ring_div (modular_function_field_bar k0 hq (N * q))
               (ring_mul (modular_function_field_bar k0 hq (N * q)) u
                  (modular_jbar k0 hq))
               (modular_jnbar k0 hq q) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        (curve_ord (modular_function_field_bar k0 hq (N * q)) W
                   (modular_jbar k0 hq) < &0 \/
         curve_ord (modular_function_field_bar k0 hq (N * q)) W
                   (modular_jbar k0 hq) = &0 /\
         curve_ord (modular_function_field_bar k0 hq (N * q)) W
                   (modular_jnbar k0 hq q) = &0)
        ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W vt = &0 /\
            curve_ord (modular_function_field_bar k0 hq (N * q)) W
              (ring_mul (modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0 (hq(&q pow 12)))
                 (ring_inv (modular_function_field_bar k0 hq (N * q)) vt)) =
            &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l; el 3 l; el 6 l] THEN
    LABEL_TAC "ud" (SYM(el 4 l)) THEN LABEL_TAC "vd" (SYM(el 5 l)) THEN
    LABEL_TAC "cases" (el 7 l)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `u:((1->num)->B)#((1->num)->B)->bool`;
                 `vt:((1->num)->B)#((1->num)->B)->bool`] X0NQ_CUSP_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast l) THEN LABEL_TAC "vq" (SYM(last l))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`]
    X0_PRIME_LEVEL_CUSP_ORDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_ord (modular_function_field_bar k0 hq (N * q)) W
      (vt:((1->num)->B)#((1->num)->B)->bool) = &0`
  ASSUME_TAC THENL
   [REMOVE_THEN "cases" (DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
     [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                     `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        X0NQ_POLE_PLACE_TRACE) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC
       [`w:(((1->num)->B)#((1->num)->B)->bool)->bool`; `e:num`] THEN
      DISCH_THEN(fun th ->
        let l = CONJUNCTS th in
        MP_TAC(el 0 l) THEN ASSUME_TAC(el 2 l) THEN
        MP_TAC(SPEC `vt:((1->num)->B)#((1->num)->B)->bool` (el 4 l))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq q`;
        `laurent_const (k0:B ring)`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `u:((1->num)->B)#((1->num)->B)->bool`;
        `modular_jbar (k0:B ring) hq`; `modular_jnbar (k0:B ring) hq q`]
        CURVE_ORD_MUL_DIV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `modular_jbar (k0:B ring) hq`] CURVE_PLACE_MEM_ORD) THEN
      ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`; `q:num`;
                     `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        ORD_COEFF_EMB_MODULAR_UNIT_SERIES_EQ_0_OF_NOT_IS_CUSP) THEN
      ASM_REWRITE_TAC[MULT_EQ_0] THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL [`rational_field`; `q:num`; `N * q`]
          X0_FUNCTION_FIELD_FULL_MONO) THEN
        ANTS_TAC THENL [MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL]; ALL_TAC] THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD_FULL];
        DISCH_TAC] THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `u:((1->num)->B)#((1->num)->B)->bool`;
        `modular_jbar (k0:B ring) hq`; `modular_jnbar (k0:B ring) hq q`]
        CURVE_ORD_MUL_DIV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(hq:real->B)(&q pow 12) IN ring_carrier k0` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rational_field` THEN
    ASM_SIMP_TAC[IN_RATIONAL_FIELD; RATIONAL_CLOSED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_const k0 ((hq:real->B)(&q pow 12)) IN
    ring_carrier(modular_function_field_bar k0 hq (N * q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k0:B ring` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
    SIMP_TAC[ring_monomorphism];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `laurent_const k0 ((hq:real->B)(&q pow 12)) =
    ring_0(modular_function_field_bar k0 hq (N * q))`
  THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; CURVE_ORD_0]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ring_div] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `laurent_const k0 ((hq:real->B)(&q pow 12))`;
    `vt:((1->num)->B)#((1->num)->B)->bool`] CURVE_ORD_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `(hq:real->B)(&q pow 12)`] CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

the_interface := mg_x0model_cusptrace_saved_interface;;
type_invention_error := mg_x0model_cusptrace_saved_tie;;
