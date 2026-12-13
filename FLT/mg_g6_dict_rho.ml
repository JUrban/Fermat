(* ========================================================================= *)
(* The Kummer residue of torsion classes of J_1(M) at a prime q that divides *)
(* M exactly once: powers on the Kummer classes of the Igusa field.          *)
(*                                                                           *)
(* G6_KUMMER_POW_INJ: on the classes of nonzero functions of the Igusa field *)
(* modulo constants and n-th powers, raising to the power a is injective     *)
(* into the classes modulo constants and (n a)-th powers: if x^a = c w^a     *)
(* with a constant c, then (x / w)^a is a constant, so x / w is algebraic    *)
(* over the constants (ALGEBRAIC_OVER_POW_EQ), hence a constant: the         *)
(* constants are algebraically closed in the Igusa field.                    *)
(*                                                                           *)
(* The proof uses the theorem on the degree and the constants of the Igusa   *)
(* field (G6_IG_DEG of FLT/mg_g6_gauss_igdeg.ml).                            *)
(* ========================================================================= *)

let mg_g6_dict_rho_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_dgb.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_dict_local.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_dict_data.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_s3.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_lift_bundle1.ml";;
type_invention_error := false;;
needs "FLT/twochart.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_ig.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_kr.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_dg.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_igdeg.ml";;
type_invention_error := mg_g6_dict_rho_saved_tie;;

let mg_g6_dict_rho_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. Powers on Kummer classes of the Igusa field.                   *)
(* ========================================================================= *)

let G6_KUMMER_POW_INJ = prove
 (`!(kf:C ring) M q n a x y.
     perfect_field kf /\ ring_char kf = q /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q /\ ~(n = 0) /\ ~(a = 0)
     ==> let ig = x1_function_field_c kf M in
         x IN ring_carrier ig /\ ~(x = ring_0 ig) /\
         y IN ring_carrier ig /\ ~(y = ring_0 ig) /\
         kummer_equiv (n * a) (kf,ig) (ring_pow ig x a) (ring_pow ig y a)
         ==> kummer_equiv n (kf,ig) x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`; `q:num`] G6_IG_DEG) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `ig = x1_function_field_c (kf:C ring) M` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[kummer_equiv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c0:C` (X_CHOOSE_THEN `b:g6d_lc`
        STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [perfect_field])
  THEN
  MP_TAC(ISPECL [`kf:C ring`; `congruence_subgroup_1 M`]
    QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[GSYM x1_function_field_c] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `wv = ring_mul ig (ring_pow ig (b:g6d_lc) n) y` THEN
  SUBGOAL_THEN
   `(wv:g6d_lc) IN ring_carrier ig /\ ~(wv = ring_0 ig) /\
    ring_pow ig wv a IN ring_carrier ig /\
    ~(ring_pow ig wv a = ring_0 ig) /\
    laurent_const kf (c0:C) IN ring_carrier ig`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "wv" THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_MUL_EQ_0; FIELD_POW_EQ_0] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow ig (x:g6d_lc) a =
    ring_mul ig (laurent_const kf (c0:C)) (ring_pow ig wv a)`
  ASSUME_TAC THENL
   [EXPAND_TAC "wv" THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; GSYM RING_POW_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && free_in `b:g6d_lc` (concl th) &&
    free_in `c0:C` (concl th))) THEN
  ABBREV_TAC `z = ring_mul ig (x:g6d_lc) (ring_inv ig wv)` THEN
  SUBGOAL_THEN `(z:g6d_lc) IN ring_carrier ig /\ ~(z = ring_0 ig)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow ig (z:g6d_lc) a = laurent_const kf (c0:C)`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_INV; RING_POW_INV] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (kf,ig) (laurent_const (kf:C ring)) (z:g6d_lc)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_const (kf:C ring)`; `kf:C ring`;
                   `ig:g6d_lc ring`; `z:g6d_lc`; `a:num`]
      ALGEBRAIC_OVER_POW_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:g6d_lc` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:C` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
  THEN
  MAP_EVERY EXISTS_TAC [`a1:C`; `b:g6d_lc`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(z:g6d_lc = ring_0 ig)` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
    EXPAND_TAC "z" THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_dict_rho_saved_interface;;
type_invention_error := mg_g6_dict_rho_saved_tie;;
