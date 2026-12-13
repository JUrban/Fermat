(* ========================================================================= *)
(* Kahler differentials at the places of a function field.                   *)
(*                                                                           *)
(* The constants:                                                            *)
(* - curve_uniformizer l w, an element of order 1 at w;                      *)
(* - curve_kahler_coeff (k,l) h t om, the f with om = f dt;                  *)
(* - curve_has_canonical_divisor (k,l) h.                                    *)
(*                                                                           *)
(* Over a perfect k, a uniformizer t (or any t whose order is prime to the   *)
(* characteristic) is separating, also when l is only algebraic over some    *)
(* k(x) (CURVE_UNIFORMIZER_SEPARATING, CURVE_TAME_ORD_SEPARATING); then dt   *)
(* is nonzero, Omega = l dt and the coefficients are l-linear                *)
(* (CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER, _EQ_UNIFORMIZER, the chain rule     *)
(* CURVE_DERIVATION_CHAIN_RULE), so d(uniformizer) spans Omega at every      *)
(* place of a curve (CURVE_DCOORD_GENERATES). Local regularity: df/dt is     *)
(* integral at w for f integral (CURVE_KAHLER_COEFF_D_INTEGRAL), proved      *)
(* without completions: a uniform pole bound for d/dt on O_w, residue        *)
(* representatives with integral derivative (Newton steps), and a Taylor     *)
(* expansion in t. Hence ord(df) >= ord f - 1, with equality in the tame     *)
(* case, the logarithmic derivative, the change of uniformizer (dt' = u      *)
(* dt with u a unit), the independence of the order of a differential from   *)
(* the uniformizer (CURVE_ORD_COEFF_UNIFORMIZER_INDEP), ord(g om) = ord g +  *)
(* ord om, the two spaces of regular differentials, and the finiteness of    *)
(* the divisor of a differential (CURVE_HAS_CANONICAL_DIVISOR).              *)
(*                                                                           *)
(* Omega is kahler_module (k,l) h, df is kahler_d (k,l) h f, g om is         *)
(* SND(kahler_module (k,l) h) g om; the order of a differential om at w is   *)
(* curve_ord l w (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om).    *)
(*                                                                           *)
(* Three corollaries of KAHLER_D_BASIS_SEPARABLE right after it: for l       *)
(* separable over k(t) with t transcendental over k, dt is nonzero           *)
(* (KAHLER_D_NONZERO_SEPARABLE), the l-span of dt is Omega                   *)
(* (KAHLER_D_SPAN_SEPARABLE) and every om in Omega is g dt for a unique g in *)
(* l (KAHLER_D_EXISTS_UNIQUE_SEPARABLE).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 81 of the 92 theorems of this file are kept.  *)

needs "FLT/curveadeles.ml";;

(* ------------------------------------------------------------------------- *)
(* The constants: uniformizers, coefficients of differentials,               *)
(* canonical divisors                                                        *)
(* ------------------------------------------------------------------------- *)

let curve_uniformizer = new_definition
 `curve_uniformizer (l:B ring) (w:B->bool) =
        @t. t IN w /\ curve_ord l w t = &1`;;

let curve_kahler_coeff = new_definition
 `curve_kahler_coeff (k:A ring,l:B ring) (h:A->B) (t:B) (om:(B->B)->bool) =
        if ?f. f IN ring_carrier l /\
               om = SND(kahler_module (k,l) h) f (kahler_d (k,l) h t)
        then @f. f IN ring_carrier l /\
                 om = SND(kahler_module (k,l) h) f (kahler_d (k,l) h t)
        else ring_0 l`;;

let curve_has_canonical_divisor = new_definition
 `curve_has_canonical_divisor (k:A ring,l:B ring) (h:A->B) <=>
        !om. om IN group_carrier(FST(kahler_module (k,l) h)) /\
             ~(om = group_id(FST(kahler_module (k,l) h)))
             ==> ?d. d IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                     !w. curve_place (k,l) h w
                         ==> dest_frag d w =
                             curve_ord l w
                              (curve_kahler_coeff (k,l) h
                                (curve_uniformizer l w) om)`;;

(* ------------------------------------------------------------------------- *)
(* Uniformizers, and separability over k(t)                                  *)
(* ------------------------------------------------------------------------- *)

(* The uniformizer of a place is in w and has order 1                        *)
let CURVE_UNIFORMIZER = prove
 (`!k l (h:A->B) w.
        curve_place (k,l) h w
        ==> curve_uniformizer l w IN w /\
            curve_uniformizer l w IN ring_carrier l /\
            curve_ord l w (curve_uniformizer l w) = &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `curve_uniformizer l w IN w /\
    curve_ord l w (curve_uniformizer l (w:B->bool)) = &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[curve_uniformizer] THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_ORD_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `t:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

(* The order of a p-th power is divisible by the characteristic p of k       *)
let CURVE_ORD_POW_CHAR = prove
 (`!k l (h:A->B) w z.
        curve_place (k,l) h w /\ z IN ring_carrier l
        ==> ring_of_num k
             (num_of_int(abs(curve_ord l w (ring_pow l z (ring_char k))))) =
            ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`;
                 `ring_char(k:A ring)`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0; num_divides] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS] THEN
  CONV_TAC INTEGER_RULE);;

let CURVE_TAME_ORD_SEPARATING = prove
 (`!k l (h:A->B) x w t.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        ~(curve_ord l w t = &0) /\
        ~(ring_of_num k (num_of_int(abs(curve_ord l w t))) = ring_0 k)
        ==> separable_extension
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
  SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) t` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
      CURVE_ORD_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension
     (subfield_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `t:B`]
      FUNCTION_FIELD_ALGEBRAIC_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char (k:A ring) = 0` THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED] THEN
    ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[separable_extension] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ABBREV_TAC
   `K0 = subfield_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN `field_extension (K0:B ring,l) I` ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (K0:B ring,l) I y` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier K0`
  ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[INSERT_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `K0:B ring`; `l:B ring`; `y:B`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  ABBREV_TAC
   `E = subfield_generated l (y INSERT ring_carrier (K0:B ring))` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[separable_element] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
   `minimal_polynomial (K0:B ring,E:B ring) I y =
    minimal_polynomial (K0,l) I (y:B)`)) THEN
  REWRITE_TAC[GSYM separable_element] THEN
  SUBGOAL_THEN `ring_carrier (E:B ring) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (K0:B ring) SUBSET ring_carrier (E:B ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `(y:B) INSERT ring_carrier (K0:B ring)` THEN
    REWRITE_TAC[SET_RULE `(s:B->bool) SUBSET x INSERT s`] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    EXPAND_TAC "K0" THEN REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (E:B ring) (t INSERT IMAGE (h:A->B) (ring_carrier k))
    = K0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)`;
                   `(y:B) INSERT ring_carrier (K0:B ring)`]
      SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,E) (h:A->B)` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (E:B ring,l) I` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `transcendental_over (k:A ring,E) (h:A->B) t` ASSUME_TAC THENL
   [REWRITE_TAC[transcendental_over] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`; `E:B ring`; `l:B ring`;
                   `t:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[I_O_ID; I_THM] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   FIELD_EXTENSION_IMP_MONOMORPHISM] THEN ASM SET_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[transcendental_over]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow (E:B ring) = ring_pow l` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[RING_POW_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `E:B ring`; `h:A->B`; `t:B`; `t:B`]
    FUNCTION_FIELD_SEPARATING_NOT_POWER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`]
      CURVE_ORD_POW_CHAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `t = ring_pow l (z:B) (ring_char (k:A ring))`)) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[separable_extension] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CURVE_UNIFORMIZER_SEPARATING = prove
 (`!k l (h:A->B) x w t.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1
        ==> separable_extension
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_TAME_ORD_SEPARATING THEN
  MAP_EVERY EXISTS_TAC [`x:B`; `w:B->bool`] THEN
  ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; RING_OF_NUM_1;
                  INT_OF_NUM_EQ; ARITH_EQ] THEN
  ASM_MESON_TAC[field_extension; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Omega = l dt, and the coefficients                                        *)
(* ------------------------------------------------------------------------- *)

(* For l separable over k(t), t transcendental: dt is a nonzero vector       *)
(* spanning Omega, and g dt determines g                                     *)
let KAHLER_D_BASIS_SEPARABLE = prove
 (`!k l (h:A->B) t.
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        separable_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I
        ==> kahler_d (k,l) h t IN group_carrier(FST(kahler_module (k,l) h)) /\
            ~(kahler_d (k,l) h t = group_id(FST(kahler_module (k,l) h))) /\
            (!om. om IN group_carrier(FST(kahler_module (k,l) h))
                  ==> ?g. g IN ring_carrier l /\
                          om = SND(kahler_module (k,l) h) g
                                (kahler_d (k,l) h t)) /\
            (!g g'. g IN ring_carrier l /\ g' IN ring_carrier l /\
                    SND(kahler_module (k,l) h) g (kahler_d (k,l) h t) =
                    SND(kahler_module (k,l) h) g' (kahler_d (k,l) h t)
                    ==> g = g')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    DERIVATION_EXISTS_TRANSCENDENTAL_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_module (l:B ring)`;
                 `D:B->B`] KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  ABBREV_TAC `lf = kahler_lift (k,l) (h:A->B) (ring_module l) D` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `kahler_d (k,l) (h:A->B) t IN group_carrier(FST(kahler_module (k,l) h))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lf:((B->B)->bool)->B) (kahler_d (k,l) (h:A->B) t) = ring_1 l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `lf:((B->B)->bool)->B`)) THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier l
        ==> (lf:((B->B)->bool)->B)
             (SND(kahler_module (k,l) (h:A->B)) g (kahler_d (k,l) h t)) = g`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MODULE_FST_SND; RING_MUL_RID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(kahler_d (k,l) (h:A->B) t = group_id(FST(kahler_module (k,l) h)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
      check (fun th -> rand(concl th) = `lf:((B->B)->bool)->B`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
     `kahler_d (k,l) (h:A->B) t = group_id(FST(kahler_module (k,l) h))`)) THEN
    ASM_REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`g:B`; `g':B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `lf:((B->B)->bool)->B` o check (fun th ->
      is_eq(concl th) &&
      type_of(lhs(concl th)) = `:(B->B)->bool`)) THEN
    ASM_SIMP_TAC[]] THEN
  X_GEN_TAC `om:(B->B)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    KAHLER_MODULE_RANK_ONE_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; RING_MODULE_FST_SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:((B->B)->bool)->B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_monomorphism] o
    MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `f:((B->B)->bool)->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `f:((B->B)->bool)->B`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP]) THEN
  SUBGOAL_THEN
   `(f:((B->B)->bool)->B) om IN ring_carrier l /\
    f (kahler_d (k,l) (h:A->B) t) IN ring_carrier l /\
    ~(f (kahler_d (k,l) (h:A->B) t) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(kahler_d (k,l) (h:A->B) t = group_id(FST(kahler_module (k,l) h)))`
    THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
      check (fun th -> rand(concl th) = `f:((B->B)->bool)->B`)) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul l ((f:((B->B)->bool)->B) om)
     (ring_inv l (f(kahler_d (k,l) (h:A->B) t)))` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; GSYM RING_MUL_ASSOC; FIELD_MUL_LINV;
               RING_MUL_RID] THEN
  MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                 `SND(kahler_module (k,l) (h:A->B))`] MODULE_SMUL) THEN
  REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_INV]);;

let KAHLER_D_NONZERO_SEPARABLE = prove
 (`!k l (h:A->B) t.
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        separable_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I
        ==> ~(kahler_d (k,l) h t = group_id(FST(kahler_module (k,l) h)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP KAHLER_D_BASIS_SEPARABLE) THEN
  ASM_REWRITE_TAC[]);;

(* The coefficient of om with respect to such a t                            *)
let CURVE_KAHLER_COEFF_SEPARABLE = prove
 (`!k l (h:A->B) t.
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        separable_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I
        ==> (!om. om IN group_carrier(FST(kahler_module (k,l) h))
                  ==> curve_kahler_coeff (k,l) h t om IN ring_carrier l /\
                      SND(kahler_module (k,l) h)
                       (curve_kahler_coeff (k,l) h t om)
                       (kahler_d (k,l) h t) = om) /\
            (!g. g IN ring_carrier l
                 ==> curve_kahler_coeff (k,l) h t
                      (SND(kahler_module (k,l) h) g (kahler_d (k,l) h t)) =
                     g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KAHLER_D_BASIS_SEPARABLE) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `om:(B->B)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[curve_kahler_coeff] THEN
    COND_CASES_TAC THENL
     [POP_ASSUM(MP_TAC o SELECT_RULE) THEN MESON_TAC[];
      ASM_MESON_TAC[]];
    X_GEN_TAC `g:B` THEN DISCH_TAC THEN
    REWRITE_TAC[curve_kahler_coeff] THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `f:B` THEN BETA_TAC THEN
    EQ_TAC THENL
     [STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

(* An element of order 1 is transcendental and separating                    *)
let CURVE_ORD_ONE_SEPARATING = prove
 (`!k l (h:A->B) x w t.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1
        ==> transcendental_over (k,l) h t /\
            separable_extension
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
      CURVE_ORD_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    MATCH_MP_TAC CURVE_UNIFORMIZER_SEPARATING THEN
    MAP_EVERY EXISTS_TAC [`x:B`; `w:B->bool`] THEN ASM_REWRITE_TAC[]]);;

(* In characteristic 0 an element of nonzero order is transcendental         *)
(* and separating                                                            *)
let CURVE_ORD_NONZERO_SEPARATING_CHAR0 = prove
 (`!k l (h:A->B) x w t.
        ring_char k = 0 /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        ~(curve_ord l w t = &0)
        ==> transcendental_over (k,l) h t /\
            separable_extension
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
      CURVE_ORD_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_TAME_ORD_SEPARATING THEN
  MAP_EVERY EXISTS_TAC [`x:B`; `w:B->bool`] THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0] THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0;
                  NUMBER_RULE `0 divides (n:num) <=> n = 0`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  UNDISCH_TAC `~(curve_ord l w (t:B) = &0)` THEN INT_ARITH_TAC);;

let CURVE_KAHLER_D_UNIFORMIZER_NONZERO = prove
 (`!k l (h:A->B) x w t.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1
        ==> ~(kahler_d (k,l) h t = group_id(FST(kahler_module (k,l) h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`] CURVE_ORD_ONE_SEPARATING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    KAHLER_D_BASIS_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CURVE_KAHLER_D_NONZERO_CHAR0 = prove
 (`!k l (h:A->B) x w t.
        ring_char k = 0 /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        ~(curve_ord l w t = &0)
        ==> ~(kahler_d (k,l) h t = group_id(FST(kahler_module (k,l) h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`] CURVE_ORD_NONZERO_SEPARATING_CHAR0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    KAHLER_D_BASIS_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER = prove
 (`!k l (h:A->B) x w t om.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1 /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> SND(kahler_module (k,l) h) (curve_kahler_coeff (k,l) h t om)
            (kahler_d (k,l) h t) = om`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`] CURVE_ORD_ONE_SEPARATING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_SIMP_TAC[]);;

let CURVE_KAHLER_COEFF_EQ_UNIFORMIZER = prove
 (`!k l (h:A->B) x w t g.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1 /\
        g IN ring_carrier l
        ==> curve_kahler_coeff (k,l) h t
            (SND(kahler_module (k,l) h) g (kahler_d (k,l) h t)) = g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`] CURVE_ORD_ONE_SEPARATING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_SIMP_TAC[]);;

let CURVE_KAHLER_COEFF_SMUL_CHAR0 = prove
 (`!k l (h:A->B) x w t om.
        ring_char k = 0 /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        ~(curve_ord l w t = &0) /\ om IN
            group_carrier(FST(kahler_module (k,l) h))
        ==> SND(kahler_module (k,l) h) (curve_kahler_coeff (k,l) h t om)
            (kahler_d (k,l) h t) = om`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`] CURVE_ORD_NONZERO_SEPARATING_CHAR0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_SIMP_TAC[]);;

let CURVE_KAHLER_SMUL_D_EXISTS_CHAR0 = prove
 (`!k l (h:A->B) x w t om.
        ring_char k = 0 /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        ~(curve_ord l w t = &0) /\ om IN
            group_carrier(FST(kahler_module (k,l) h))
        ==> ?g. g IN ring_carrier l /\ om = SND(kahler_module (k,l) h) g
            (kahler_d (k,l) h t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`] CURVE_ORD_NONZERO_SEPARATING_CHAR0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    KAHLER_D_BASIS_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_exists(rand(snd(strip_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_KAHLER_D_NONZERO_EXISTS = prove
 (`!k l (h:A->B).
        field_extension (k,l) h /\ curve_over (k,l) h
        ==> ?t. t IN ring_carrier l
            /\ ~(kahler_d (k,l) h t = group_id(FST(kahler_module (k,l) h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [curve_over]) THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; RING_MODULE_FST_SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:((B->B)->bool)->B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(MESON[]
   `~(!t:B. P t ==> Q t) ==> ?t. P t /\ ~Q t`) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(FST(kahler_module (k,l) (h:A->B))) SUBSET
    {group_id(FST(kahler_module (k,l) h))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] MODULE_SPAN_KAHLER_D) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                   `SND(kahler_module (k,l) (h:A->B))`;
                   `{kahler_d (k,l) (h:A->B) x | x | x IN ring_carrier l}`;
                   `{group_id(FST(kahler_module (k,l) (h:A->B)))}`]
      MODULE_SPAN_MINIMAL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                   `SND(kahler_module (k,l) (h:A->B))`] SUBMODULE_TRIVIAL) THEN
    REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN DISCH_THEN(fun th ->
      REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  REWRITE_TAC[group_epimorphism; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 l:B`) THEN
  REWRITE_TAC[IN_IMAGE] THEN ASM_SIMP_TAC[RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(B->B)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `z = group_id(FST(kahler_module (k,l) (h:A->B)))`
  SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET] o check (fun th ->
      is_binary "SUBSET" (concl th))) THEN
    DISCH_THEN(MP_TAC o SPEC `z:(B->B)->bool`) THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> rand(concl th) = `f:((B->B)->bool)->B`)) THEN
  REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    lhs(concl th) = `ring_1 l:B`)) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The chain rule; d of a uniformizer generates Omega                        *)
(* ------------------------------------------------------------------------- *)

(* The chain rule                                                            *)
let CURVE_DERIVATION_CHAIN_RULE = prove
 (`!k l (h:A->B) x w t del f.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1 /\
        derivation (k,l) h (ring_module l) del /\ f IN ring_carrier l
        ==> del f = ring_mul l
            (curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f)) (del t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`] CURVE_ORD_ONE_SEPARATING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `kahler_d (k,l) (h:A->B) f` o CONJUNCT1) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `c = curve_kahler_coeff (k,l) (h:A->B) t (kahler_d (k,l) h f)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_module (l:B ring)`;
                 `del:B->B`] KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  ABBREV_TAC `lf = kahler_lift (k,l) (h:A->B) (ring_module l) del` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(del:B->B) f = lf (kahler_d (k,l) (h:A->B) f) /\
    (del:B->B) t = lf (kahler_d (k,l) (h:A->B) t)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) o
    check (fun th -> rand(concl th) = `kahler_d (k,l) (h:A->B) f`)) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
    [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `lf:((B->B)->bool)->B`)) THEN
  DISCH_THEN(MP_TAC o SPECL [`c:B`; `kahler_d (k,l) (h:A->B) t`]) THEN
  ASM_SIMP_TAC[RING_MODULE_FST_SND]);;

let CURVE_DCOORD_GENERATES = prove
 (`!k l (h:A->B) w.
        perfect_field k /\
        finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_place (k,l) h w
        ==> module_span l (kahler_module (k,l) h)
             {kahler_d (k,l) h (curve_uniformizer l w)} =
            group_carrier(FST(kahler_module (k,l) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u = curve_uniformizer l (w:B->bool)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) u` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`]
      CURVE_ORD_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated l (u INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:B`]
      CURVE_OVER_FINITE_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:B`; `w:B->bool`;
                 `u:B`] CURVE_ORD_ONE_SEPARATING) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:B`]
    KAHLER_D_BASIS_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                 `SND(kahler_module (k,l) (h:A->B))`;
                 `kahler_d (k,l) (h:A->B) u`] MODULE_SPAN_SING) THEN
  REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `om:(B->B)->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                   `SND(kahler_module (k,l) (h:A->B))`] MODULE_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `om:(B->B)->bool` o check (fun th ->
      is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Polynomials at a place: Taylor expansion and Newton steps                 *)
(* ------------------------------------------------------------------------- *)

(* The maximal ideal of a place is t w for t of order 1.                     *)
let CURVE_PLACE_MAXIMAL_IDEAL_UNIFORMIZER = prove
 (`!k l (h:A->B) w t z.
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1
        ==> (z IN {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} <=>
             ?c. c IN w /\ z = ring_mul l t c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `~(t = ring_0 (l:B ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CURVE_ORD_0]) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!u:B. u IN w ==> u IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_CASES_TAC `z = ring_0 (l:B ring)` THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `ring_0 (l:B ring)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      DISCH_TAC] THEN
    SUBGOAL_THEN `&0 < curve_ord l w (z:B)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`]
        CURVE_PLACE_UNIT_ORD) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul l (ring_inv l t) (z:B)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) CURVE_ORD_MUL o rand o snd) THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
        CURVE_ORD_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_INT_ARITH_TAC;
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV] THEN
      ASM_SIMP_TAC[RING_MUL_LID]];
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    ASM_CASES_TAC `ring_mul l t (c:B) = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~(c = ring_0 (l:B ring))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(ring_mul l t (ring_0 l) = ring_0 (l:B ring))` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_mul l t (c:B)`] CURVE_PLACE_UNIT_ORD) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `c:B`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN `ring_mul l t (c:B) IN w` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    INT_ARITH_TAC]);;

(* Second-order Taylor expansion of a polynomial over k at y in w.           *)
let POLY_EXTEND_TAYLOR_SUBRING = prove
 (`!k l (h:A->B) w p y e.
        ring_homomorphism(k,l) h /\ w subring_of l /\
        (!c. c IN ring_carrier k ==> h c IN w) /\
        p IN ring_carrier(poly_ring k (:1)) /\ y IN w /\ e IN w
        ==> poly_extend(k,l) h (\u. y) p IN w /\
            ?g. g IN w /\
                poly_extend(k,l) h (\u. ring_add l y e) p =
                ring_add l
                 (ring_add l (poly_extend(k,l) h (\u. y) p)
                   (ring_mul l (poly_extend(k,l) h (\u. y) (poly_deriv k p))
                     e))
                 (ring_mul l (ring_mul l e e) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l w) = (w:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,subring_generated l w) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q z. q IN ring_carrier(poly_ring k (:1)) /\ z IN w
          ==> poly_extend(k,l) (h:A->B) (\u:1. z) q =
              poly_evaluate (subring_generated l w) (h o q) (\u. z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `w:B->bool`; `h:A->B`; `(:1)`;
                   `(\u:1. (z:B))`; `q:(1->num)->A`]
      POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC POLY_EXTEND_EVALUATE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deriv k p IN ring_carrier(poly_ring k (:1)) /\
                ring_powerseries k (p:(1->num)->A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC POLY_DERIV_IN_CARRIER THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `(p:(1->num)->A) IN ring_carrier(poly_ring (k:A ring) (:1))` THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_IMP_POWERSERIES]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add l y (e:B) IN w` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[POLY_EVALUATE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`;
                 `(h:A->B) o (p:(1->num)->A)`; `y:B`; `e:B`]
    POLY_EVALUATE_TAYLOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[POLY_DERIV_HOMOMORPHIC_IMAGE] THEN
    REWRITE_TAC[SUBRING_GENERATED]]);;

(* p(y + t c) = p(y) + t d with d in w.                                      *)
let POLY_EXTEND_CONGRUENT_SUBRING = prove
 (`!k l (h:A->B) w t p y c.
        ring_homomorphism(k,l) h /\ w subring_of l /\
        (!c. c IN ring_carrier k ==> h c IN w) /\ t IN w /\
        p IN ring_carrier(poly_ring k (:1)) /\ y IN w /\ c IN w
        ==> ?d. d IN w /\
                poly_extend(k,l) h (\u. ring_add l y (ring_mul l t c)) p =
                ring_add l (poly_extend(k,l) h (\u. y) p) (ring_mul l t d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul l t (c:B) IN w` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `p:(1->num)->A`; `y:B`; `ring_mul l t (c:B)`]
    POLY_EXTEND_TAYLOR_SUBRING) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `poly_deriv k (p:(1->num)->A)`; `y:B`; `ring_mul l t (c:B)`]
    POLY_EXTEND_TAYLOR_SUBRING) THEN
  ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `ring_add l (ring_mul l (poly_extend(k,l) (h:A->B) (\u. y)
                             (poly_deriv k p)) c)
               (ring_mul l (ring_mul l c (ring_mul l t c)) (g:B))` THEN
  SUBGOAL_THEN `!z:B. z IN w ==> z IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `!(r:B ring) a d t c g.
      ring_add r (ring_add r a (ring_mul r d (ring_mul r t c)))
                 (ring_mul r (ring_mul r (ring_mul r t c) (ring_mul r t c)) g)
                     =
      ring_add r a (ring_mul r t (ring_add r (ring_mul r d c)
                     (ring_mul r (ring_mul r c (ring_mul r t c)) g)))`) THEN
  ASM_SIMP_TAC[]);;

(* Newton steps: p(g) in the maximal ideal and p'(g) a unit give p(g + t c)  *)
(* in t^(n+1) w, p'(g + t c) still a unit.                                   *)
let CURVE_PLACE_NEWTON_LIFT = prove
 (`!k l (h:A->B) w t p g.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        p IN ring_carrier(poly_ring k (:1)) /\ g IN w /\
        poly_extend (k,l) h (\u. g) p IN
        {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} /\
        ~(poly_extend (k,l) h (\u. g) (poly_deriv k p) IN
          {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})
        ==> !n. ?c d.
                c IN w /\ d IN w /\
                poly_extend (k,l) h (\u. ring_add l g (ring_mul l t c)) p =
                ring_mul l (ring_pow l t (SUC n)) d /\
                ~(poly_extend (k,l) h (\u. ring_add l g (ring_mul l t c))
                   (poly_deriv k p) IN
                  {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(t:B) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_PLACE_MAXIMAL_IDEAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `m = {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`
      THEN
  SUBGOAL_THEN `!c:B. c IN w ==> ring_mul l t c IN m` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "m2" o MATCH_MP (MESON[]
   `(!z:B. z IN m <=> ?c. c IN w /\ z = ring_mul l t c)
    ==> !z. z IN m ==> ?c. c IN w /\ z = ring_mul l t c`)) THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (m:B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_SMT_TAC[CURVE_PLACE_MAXIMAL_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    check (fun th -> concl th = `(w:B->bool) subring_of l`)) THEN
  SUBGOAL_THEN `!z:B. z IN w ==> z IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_deriv k (p:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow l (t:B) n IN w` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:B. c IN w
          ==> ~(poly_extend (k,l) (h:A->B) (\u. ring_add l g (ring_mul l t c))
                 (poly_deriv k p) IN m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `poly_deriv k (p:(1->num)->A)`; `g:B`; `c:B`]
      POLY_EXTEND_CONGRUENT_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
        THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~(poly_extend (k,l) (h:A->B) (\u:1. g) (poly_deriv k p) IN m)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `poly_extend (k,l) (h:A->B) (\u. g) (poly_deriv k p) =
      ring_sub l (ring_add l (poly_extend (k,l) h (\u. g) (poly_deriv k p))
                             (ring_mul l t d))
                 (ring_mul l t d)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
       `!(r:B ring) a b. ring_sub r (ring_add r a b) b = a`) THEN
      ASM_SIMP_TAC[POLY_EXTEND];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [EXISTS_TAC `ring_0 (l:B ring)` THEN
    SUBGOAL_THEN `ring_add l g (ring_mul l t (ring_0 l)) = (g:B)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO]; ALL_TAC] THEN
    USE_THEN "m2" (MP_TAC o SPEC `poly_extend (k,l) (h:A->B) (\u:1. g) p`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d:B` THEN ASM_REWRITE_TAC[ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC))
      THEN
  ABBREV_TAC `y = ring_add l g (ring_mul l t (c:B))` THEN
  SUBGOAL_THEN `(y:B) IN w` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `q = poly_extend (k,l) (h:A->B) (\u. y) (poly_deriv k p)` THEN
  SUBGOAL_THEN `(q:B) IN w /\ ~(q IN m)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "q" THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `poly_deriv k (p:(1->num)->A)`; `y:B`; `y:B`]
        POLY_EXTEND_TAYLOR_SUBRING) THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "q" THEN EXPAND_TAC "y" THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (q:B) IN w /\ ring_mul l q (ring_inv l q) = ring_1
      l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_inv l (q:B)` THEN
  ABBREV_TAC `e = ring_mul l (ring_pow l t (SUC n)) (ring_mul l u (d:B))` THEN

  SUBGOAL_THEN `(e:B) IN w` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `p:(1->num)->A`; `y:B`; `ring_neg l (e:B)`]
    POLY_EXTEND_TAYLOR_SUBRING) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC
   `ring_sub l c (ring_mul l (ring_pow l t n) (ring_mul l u (d:B)))` THEN
  EXISTS_TAC
   `ring_mul l (ring_pow l t n)
     (ring_mul l (ring_mul l (ring_mul l u d) (ring_mul l u d)) (G:B))` THEN
  SUBGOAL_THEN
   `ring_add l g
     (ring_mul l t
       (ring_sub l c (ring_mul l (ring_pow l t n) (ring_mul l u (d:B))))) =
    ring_add l y (ring_neg l e)`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN EXPAND_TAC "e" THEN REWRITE_TAC[ring_pow] THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:B ring) g t c p u d.
        ring_add r g (ring_mul r t (ring_sub r c (ring_mul r p
          (ring_mul r u d)))) =
        ring_add r (ring_add r g (ring_mul r t c))
          (ring_neg r (ring_mul r (ring_mul r t p) (ring_mul r u d)))`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l c (ring_mul l (ring_pow l t n) (ring_mul l u (d:B))) IN w`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l u (d:B) IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_mul l (ring_mul l u d) (ring_mul l u d)) (G:B) IN w`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_mul l q u = ring_1 (l:B ring)` THEN
  EXPAND_TAC "e" THEN REWRITE_TAC[ring_pow] THEN
  MATCH_MP_TAC(RING_RULE
   `!(r:B ring) t p d u q G.
      ring_mul r q u = ring_1 r
      ==> ring_add r (ring_add r (ring_mul r (ring_mul r t p) d)
               (ring_mul r q (ring_neg r (ring_mul r (ring_mul r t p)
                  (ring_mul r u d)))))
             (ring_mul r (ring_mul r (ring_neg r (ring_mul r (ring_mul r t p)
                  (ring_mul r u d)))
                  (ring_neg r (ring_mul r (ring_mul r t p) (ring_mul r u d))))
               G) =
          ring_mul r (ring_mul r t (ring_mul r t p))
           (ring_mul r p (ring_mul r (ring_mul r (ring_mul r u d)
             (ring_mul r u d)) G))`) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Derivations of integral elements, given a pole bound                      *)
(* ------------------------------------------------------------------------- *)

(* A derivation with D t = 1, a uniform pole bound t^N D(w) SUBSET w and     *)
(* residue classes with separable minimal polynomials give D(w) SUBSET w.    *)
let CURVE_DERIVATION_INTEGRAL_ABSTRACT = prove
 (`!k l (h:A->B) w t D N.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        derivation (k,l) h (ring_module l) D /\ D t = ring_1 l /\
        (!f. f IN w ==> ring_mul l (ring_pow l t N) (D f) IN w) /\
        (!g. g IN w
             ==> ?p. p IN ring_carrier(poly_ring k (:1)) /\
                     poly_extend (k,l) h (\u. g) p IN
                     {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} /\
                     ~(poly_extend (k,l) h (\u. g) (poly_deriv k p) IN
                       {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}))
        ==> !f. f IN w ==> D f IN w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "bd") (LABEL_TAC "res")))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(t:B) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    check (fun th -> concl th = `(w:B->bool) subring_of l`)) THEN
  SUBGOAL_THEN `!z:B. z IN w ==> z IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow l (t:B) n IN w` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> concl th = `derivation (k,l) (h:A->B) (ring_module l) D`))
  THEN
  (* D-closure of w *)
  SUBGOAL_THEN
   `!x y:B. x IN w /\ D x IN w /\ y IN w /\ D y IN w
            ==> D(ring_mul l x y) IN w /\ D(ring_add l x y) IN w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(D:B->B)(ring_0 l) IN w /\ D(ring_1 l) IN w`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_module (l:B ring)`;
                   `D:B->B`] DERIVATION_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_module (l:B ring)`;
                   `D:B->B`] DERIVATION_1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (D:B->B)(ring_pow l t n) IN w` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:B`; `ring_pow l (t:B) n`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `D(ring_mul l (x:B) y):B`))
                           (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* E1: t^(N+1) w consists of elements with integral derivative *)
  SUBGOAL_THEN
   `!g:B. g IN w ==> D(ring_mul l (ring_pow l t (SUC N)) g) IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_pow l t (SUC N)) ((D:B->B) g) =
      ring_mul l t (ring_mul l (ring_pow l t N) (D g))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_ASSOC]; ALL_TAC] THEN
    REMOVE_THEN "bd" (MP_TAC o SPEC `g:B`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* E2: residue representatives with integral derivative *)
  SUBGOAL_THEN
   `!g:B. g IN w
          ==> ?y c. y IN w /\ D y IN w /\ c IN w /\
                    g = ring_add l y (ring_mul l t c)`
  (LABEL_TAC "e2") THENL
   [X_GEN_TAC `g:B` THEN DISCH_TAC THEN
    REMOVE_THEN "res" (MP_TAC o SPEC `g:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `p:(1->num)->A`; `g:B`] CURVE_PLACE_NEWTON_LIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `N:num`) THEN
    ABBREV_TAC
     `m = {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}` THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`ring_add l g (ring_mul l t (c:B))`;
                          `ring_neg l (c:B)`] THEN
    ABBREV_TAC `y = ring_add l g (ring_mul l t (c:B))` THEN
    SUBGOAL_THEN `(y:B) IN w` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "y" THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:B ring) g t c.
          g = ring_add r (ring_add r g (ring_mul r t c))
                         (ring_mul r t (ring_neg r c))`) THEN
      ASM_SIMP_TAC[]] THEN
    ABBREV_TAC `q = poly_extend (k,l) (h:A->B) (\u. y) (poly_deriv k p)` THEN
    SUBGOAL_THEN `(q:B) IN w` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `poly_deriv k (p:(1->num)->A)`; `y:B`; `y:B`]
        POLY_EXTEND_TAYLOR_SUBRING) THEN
      ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `maximal_ideal (subring_generated l w) (m:B->bool)`
    ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN ASM_SMT_TAC[CURVE_PLACE_MAXIMAL_IDEAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `~(q = ring_0 l) /\ ring_inv l (q:B) IN w` STRIP_ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(D:B->B)(ring_mul l (ring_pow l t (SUC N)) d) IN w`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_module (l:B ring)`;
                   `D:B->B`; `y:B`; `p:(1->num)->A`]
      DERIVATION_POLY_EXTEND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_RING_MODULE]; ALL_TAC] THEN
    REWRITE_TAC[RING_MODULE_FST_SND] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(D:B->B) y = ring_mul l (ring_inv l (q:B)) (ring_mul l q (D y))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; FIELD_MUL_LINV; RING_INV; RING_MUL_LID];
      ALL_TAC] THEN
    UNDISCH_TAC
     `(D:B->B)(ring_mul l (ring_pow l t (SUC N)) d) = ring_mul l q (D y)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* E3: approximation to every order *)
  SUBGOAL_THEN
   `!n g:B. g IN w
            ==> ?a c. a IN w /\ D a IN w /\ c IN w /\
                      g = ring_add l a (ring_mul l (ring_pow l t n) c)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `g:B` THEN DISCH_TAC THENL
     [MAP_EVERY EXISTS_TAC [`ring_0 (l:B ring)`; `g:B`] THEN
      ASM_SIMP_TAC[ring_pow; RING_MUL_LID; RING_ADD_LZERO];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC)) THEN
    USE_THEN "e2" (MP_TAC o SPEC `c:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `c':B` STRIP_ASSUME_TAC))
        THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add l a (ring_mul l (ring_pow l t n) (y:B))`; `c':B`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `g = ring_add l a (ring_mul l (ring_pow l t n) (c:B))` THEN
    UNDISCH_TAC `c = ring_add l y (ring_mul l t (c':B))` THEN
    REWRITE_TAC[ring_pow] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:B ring) a p y t c.
        ring_add r a (ring_mul r p (ring_add r y (ring_mul r t c))) =
        ring_add r (ring_add r a (ring_mul r p y))
                   (ring_mul r (ring_mul r t p) c)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `f:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`SUC N`; `f:B`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN ASM_SIMP_TAC[]);;

(* Over a perfect k, each residue class has a minimal polynomial with a      *)
(* simple root there.                                                        *)
let CURVE_PLACE_RESIDUE_SEPARABLE_POLY = prove
 (`!k l (h:A->B) x w g.
        perfect_field k /\ field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ g IN w
        ==> ?p. p IN ring_carrier(poly_ring k (:1)) /\
                poly_extend (k,l) h (\u. g) p IN
                {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} /\
                ~(poly_extend (k,l) h (\u. g) (poly_deriv k p) IN
                  {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `m = {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`
      THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (m:B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_SMT_TAC[CURVE_PLACE_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension (k,quotient_ring (subring_generated l w) m)
      (ring_coset (subring_generated l w) m o (h:A->B)) /\
    field_extension (k,quotient_ring (subring_generated l w) m)
      (ring_coset (subring_generated l w) (m:B->bool) o (h:A->B))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
      CURVE_PLACE_FINITE_RESIDUE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`]
      CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
      CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l w) = (w:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,subring_generated l w) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN w
          ==> (ring_coset (subring_generated l w) m z =
               ring_0 (quotient_ring (subring_generated l w) m) <=>
               z IN m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
    MATCH_MP_TAC RING_COSET_EQ_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `R = quotient_ring (subring_generated l w) (m:B->bool)` THEN
  ABBREV_TAC `cs = ring_coset (subring_generated l w) (m:B->bool)` THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated l w,R) (cs:B->B->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cs"; "R"] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(cs:B->B->bool) g IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (k,R) ((cs:B->B->bool) o (h:A->B)) (cs g)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(cs:B->B->bool) o (h:A->B)`; `k:A ring`;
                   `R:(B->bool)ring`] FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    ASM_REWRITE_TAC[algebraic_extension] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* transport of polynomial values to the residue field *)
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring k (:1))
        ==> poly_extend (k,l) (h:A->B) (\u:1. g) q IN w /\
            poly_eval R (((cs:B->B->bool) o h) o q) (cs g) =
            cs (poly_extend (k,l) h (\u:1. g) q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(1->num)->A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `q:(1->num)->A`; `g:B`; `g:B`] POLY_EXTEND_TAYLOR_SUBRING)
                         THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `w:B->bool`; `h:A->B`; `(:1)`;
                   `(\u:1. (g:B))`; `q:(1->num)->A`]
      POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `subring_generated l (w:B->bool)`;
                   `R:(B->bool)ring`; `h:A->B`; `(:1)`; `\u:1. (g:B)`;
                   `cs:B->B->bool`; `q:(1->num)->A`]
      POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[poly_eval] THEN
    MP_TAC(ISPECL [`k:A ring`; `R:(B->bool)ring`;
                   `(cs:B->B->bool) o (h:A->B)`; `\u:1. (cs:B->B->bool) g`;
                   `q:(1->num)->A`] POLY_EXTEND_EVALUATE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subring_generated l (w:B->bool)` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM];
    ALL_TAC] THEN
  EXISTS_TAC `minimal_polynomial (k,R) ((cs:B->B->bool) o (h:A->B)) (cs g)`
      THEN
  MP_TAC(ISPECL [`(cs:B->B->bool) o (h:A->B)`; `k:A ring`; `R:(B->bool)ring`;
                 `(cs:B->B->bool) g`] MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `p = minimal_polynomial (k,R) ((cs:B->B->bool) o (h:A->B)) (cs g)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `poly_separable k (p:(1->num)->A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(cs:B->B->bool) o (h:A->B)`; `k:A ring`;
                   `R:(B->bool)ring`; `(cs:B->B->bool) g`]
      PERFECT_FIELD_IMP_SEPARABLE_ELEMENT) THEN
    ASM_REWRITE_TAC[separable_element];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(cs:B->B->bool) o (h:A->B)`; `k:A ring`; `R:(B->bool)ring`;
                 `p:(1->num)->A`; `(cs:B->B->bool) g`]
    POLY_SEPARABLE_ROOT_DERIV) THEN
  ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER] THEN
  SUBGOAL_THEN
   `poly_eval R (((cs:B->B->bool) o (h:A->B)) o p) (cs g) = ring_0 R`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[poly_eval] THEN
    MP_TAC(ISPECL [`k:A ring`; `R:(B->bool)ring`;
                   `(cs:B->B->bool) o (h:A->B)`; `\u:1. (cs:B->B->bool) g`;
                   `p:(1->num)->A`] POLY_EXTEND_EVALUATE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subring_generated l (w:B->bool)` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(cs:B->B->bool)(poly_extend (k,l) (h:A->B) (\u:1. g) p) = ring_0 R`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `p:(1->num)->A` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_conj(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[poly_eval] THEN
    MP_TAC(ISPECL [`k:A ring`; `R:(B->bool)ring`;
                   `(cs:B->B->bool) o (h:A->B)`; `\u:1. (cs:B->B->bool) g`;
                   `p:(1->num)->A`] POLY_EXTEND_EVALUATE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subring_generated l (w:B->bool)` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `poly_extend (k,l) (h:A->B) (\u:1. g) p IN w` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_extend (k,l) (h:A->B) (\u:1. g) p IN m` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A uniform pole bound for d/dt                                             *)
(* ------------------------------------------------------------------------- *)

(* Each element of l times a high power of t lies in w.                      *)
let CURVE_UNIFORMIZER_POW_BOUND = prove
 (`!k l (h:A->B) w t z.
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1 /\ z IN ring_carrier l
        ==> ?N. !M. N <= M ==> ring_mul l (ring_pow l t M) z IN w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(t:B) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow l (t:B) n IN w` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?N. ring_mul l (ring_pow l t N) (z:B) IN w`
  (X_CHOOSE_TAC `N:num`) THENL
   [ASM_CASES_TAC `z = ring_0 (l:B ring)` THENL
     [EXISTS_TAC `0` THEN ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `z:B`] CURVE_ORD_UNIT_MUL_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `&0 <= curve_ord l w (z:B)` THENL
     [EXISTS_TAC `0` THEN ASM_SIMP_TAC[ring_pow; RING_MUL_LID] THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `num_of_int(--(curve_ord l w (z:B)))` THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl) o
        check (fun th -> can (find_term ((=) `(<):int->int->bool`))
                             (concl th))) THEN
      ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul l (ring_pow l t (num_of_int(--(curve_ord l w z)))) z =
        ring_mul l z (ring_pow l t (num_of_int(--(curve_ord l w (z:B)))))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `M:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow l t M = ring_mul l (ring_pow l t (M - N)) (ring_pow l (t:B) N)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_MESON_TAC[]);;

(* A common power of t for finitely many elements.                           *)
let CURVE_UNIFORMIZER_POW_BOUND_FINITE = prove
 (`!k l (h:A->B) w t n (b:num->B).
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1 /\ (!i. i < n ==> b i IN ring_carrier l)
        ==> ?N. !i. i < n ==> ring_mul l (ring_pow l t N) (b i) IN w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!m. (!i. i < m ==> (b:num->B) i IN ring_carrier l)
        ==> ?N. !i M. i < m /\ N <= M
                      ==> ring_mul l (ring_pow l t M) (b i) IN w`
  (fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th)) THENL
   [INDUCT_TAC THEN REWRITE_TAC[LT] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `(b:num->B) m`] CURVE_UNIFORMIZER_POW_BOUND) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
    EXISTS_TAC `N1 + N2:num` THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MESON_TAC[LE_REFL]]);;

(* D maps w INTER k(z) into w for z in the maximal ideal with D z in w. As   *)
(* in the proof of CURVE_PLACE_TRANSCENDENTAL_RESIDUE (curveresidue.ml),     *)
(* each such y has b(z) y = a(z) with b(z) a unit.                           *)
let CURVE_DERIVATION_RATFUNC_INTEGRAL = prove
 (`!k l (h:A->B) w n z y D.
        field_extension (k,l) h /\ valuation_subring l w /\
        maximal_ideal (subring_generated l w) n /\
        (!c. c IN ring_carrier k ==> h c IN w) /\
        transcendental_over (k,l) h z /\ z IN w /\ ~(ring_inv l z IN w) /\
        y IN ring_carrier
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k))) /\
        y IN w /\
        derivation (k,l) h (ring_module l) D /\ D z IN w
        ==> D y IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring l (w:B->bool)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `n:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u:B. u IN w ==> u IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l /\ ~algebraic_over (k,l) (h:A->B) z`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `n:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = subfield_generated l (z INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN
   `(z:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier M`
  ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:B) IN ring_carrier M /\
    IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier M`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(M:B ring) subfield_of l /\
    ring_carrier(M:B ring) subring_of l /\
    field(M:B ring) /\ field_extension(k,M) (h:A->B) /\
    field_extension(M,l) (I:B->B) /\
    ring_carrier M SUBSET ring_carrier l /\
    ring_mul M = ring_mul (l:B ring) /\ ring_0 M = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_EXTENSION_SUBFIELD_GENERATED;
                 RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
                 SUBFIELD_SUBFIELD_GENERATED; SUBRING_SUBFIELD_GENERATED;
                 CONJUNCT2 SUBFIELD_GENERATED] THEN
    EXPAND_TAC "M" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  (* k[X] -> M is a field of fractions *)
  ABBREV_TAC `ev = poly_extend(k,M) (h:A->B) (\u:1. z)` THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k (:1))
        ==> (ev:((1->num)->A)->B) p = poly_extend(k,l) h (\u:1. z) p`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "ev" THEN
    SUBGOAL_THEN `(M:B ring) = subring_generated l (ring_carrier M)`
    SUBST1_TAC THENL
     [EXPAND_TAC "M" THEN REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MATCH_MP_TAC POLY_EXTEND_INTO_SUBRING_GENERATED THEN
    EXISTS_TAC `(:1)` THEN ASM_REWRITE_TAC[IN_UNIV] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k (:1),M) (ev:((1->num)->A)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_of_fractions(poly_ring k (:1),M) (ev:((1->num)->A)->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_of_fractions; RING_MONOMORPHISM_ALT] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
      REFUTE_THEN ASSUME_TAC THEN
      UNDISCH_TAC `~algebraic_over (k,l) (h:A->B) z` THEN
      REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `q:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(ev:((1->num)->A)->B) q = ring_0 l` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y':B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `z:B`; `y':B`]
      SUBFIELD_GENERATED_INSERT_FRACTIONS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `P0:(1->num)->A` (X_CHOOSE_THEN `Q0:(1->num)->A`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`P0:(1->num)->A`; `Q0:(1->num)->A`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~(poly_extend(k,l) (h:A->B) (\u:1. z)
           (ring_0(poly_ring k (:1))) = ring_0 l)` THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[IN_UNIV];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `P0:(1->num)->A`)) (concl th))) THEN
      MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_REWRITE_TAC[POLY_EXTEND] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  (* the contraction vz of w to M *)
  ABBREV_TAC `vz = {u:B | u IN ring_carrier M /\ u IN w}` THEN
  ABBREV_TAC `nz = {u:B | u IN ring_carrier M /\ u IN n}` THEN
  MP_TAC(ISPECL [`I:B->B`; `M:B ring`; `l:B ring`; `w:B->bool`; `n:B->bool`]
    VALUATION_SUBRING_PREIMAGE) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ev:((1->num)->A)->B) (ring_carrier(poly_ring k (:1))) SUBSET vz`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `q:(1->num)->A` THEN DISCH_TAC THEN EXPAND_TAC "vz" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "ev" THEN REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `n:B->bool`; `z:B`; `q:(1->num)->A`]
      CURVE_PLACE_POLY_EXTEND_RESIDUE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(vz = ring_carrier(M:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_inv l (z:B) IN ring_carrier M` MP_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN EXPAND_TAC "vz" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN vz` MP_TAC THENL
   [EXPAND_TAC "vz" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `M:B ring`;
                 `ev:((1->num)->A)->B`; `vz:B->bool`; `nz:B->bool`]
    DEDEKIND_VALUATION_SUBRING_LOCALIZATION) THEN
  ASM_SIMP_TAC[PID_IMP_DEDEKIND; PID_POLY_RING] THEN
  ABBREV_TAC
   `P = {a:(1->num)->A | a IN ring_carrier(poly_ring k (:1)) /\
                         (ev:((1->num)->A)->B) a IN nz}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `M:B ring`;
                 `ev:((1->num)->A)->B`; `P:((1->num)->A)->bool`; `y:B`]
    DEDEKIND_VALUATION_POS) THEN
  ASM_SIMP_TAC[PID_IMP_DEDEKIND; PID_POLY_RING] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  (* the residue of y is that of a constant *)
  SUBGOAL_THEN `~((ev:((1->num)->A)->B) b IN n)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(ev:((1->num)->A)->B) b IN ring_carrier M` MP_TAC THENL
     [EXPAND_TAC "ev" THEN REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
    UNDISCH_TAC `~((b:(1->num)->A) IN P)` THEN
    EXPAND_TAC "P" THEN EXPAND_TAC "nz" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `(b:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (poly_extend(k,l) (h:A->B) (\u:1. z) b) y =
    poly_extend(k,l) h (\u:1. z) a /\
    ~(poly_extend(k,l) (h:A->B) (\u:1. z) b IN n)`
  MP_TAC THENL
   [UNDISCH_TAC `ring_mul l ((ev:((1->num)->A)->B) b) y = ev a` THEN
    UNDISCH_TAC `~((ev:((1->num)->A)->B) b IN n)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring k (:1))
        ==> poly_extend(k,l) (h:A->B) (\u:1. z) q IN w /\
            (D:B->B)(poly_extend(k,l) h (\u:1. z) q) IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(1->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `n:B->bool`; `z:B`; `q:(1->num)->A`]
      CURVE_PLACE_POLY_EXTEND_RESIDUE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `n:B->bool`; `z:B`; `poly_deriv k (q:(1->num)->A)`]
      CURVE_PLACE_POLY_EXTEND_RESIDUE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_module (l:B ring)`;
                   `D:B->B`; `z:B`; `q:(1->num)->A`]
      DERIVATION_POLY_EXTEND) THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                 POLY_DERIV_IN_CARRIER] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_extend(k,l) (h:A->B) (\u:1. z) b IN w /\
                poly_extend(k,l) (h:A->B) (\u:1. z) a IN w /\
                (D:B->B)(poly_extend(k,l) h (\u:1. z) b) IN w /\
                (D:B->B)(poly_extend(k,l) h (\u:1. z) a) IN w`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `az = poly_extend(k,l) (h:A->B) (\u:1. z) a` THEN
  ABBREV_TAC `bz = poly_extend(k,l) (h:A->B) (\u:1. z) b` THEN
  SUBGOAL_THEN `~(bz = ring_0 l) /\ ring_inv l (bz:B) IN w`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> concl th = `derivation (k,l) (h:A->B) (ring_module l) D`))
  THEN
  SUBGOAL_THEN
   `(bz:B) IN ring_carrier l /\ (y:B) IN ring_carrier l /\
    (D:B->B) y IN ring_carrier l /\ D bz IN ring_carrier l /\
    ring_inv l bz IN ring_carrier l /\ ring_mul l (ring_inv l bz) bz = ring_1
        l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV] THEN MATCH_MP_TAC FIELD_MUL_LINV THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B) az = ring_add l (ring_mul l bz (D y)) (ring_mul l y (D bz))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_mul l bz (y:B) = az`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B) y =
    ring_mul l (ring_inv l bz) (ring_sub l (D az) (ring_mul l y (D bz)))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `(D:B->B) az =
       ring_add l (ring_mul l bz (D y)) (ring_mul l y (D bz))`
       then SUBST1_TAC th else NO_TAC) THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_inv l (bz:B)`; `bz:B`; `y:B`;
                   `(D:B->B) y`; `(D:B->B) bz`]
     (RING_RULE
      `!(r:B ring) ib bz y dy dbz.
        ring_mul r ib bz = ring_1 r
        ==> dy = ring_mul r ib (ring_sub r (ring_add r (ring_mul r bz dy)
                                           (ring_mul r y dbz))
                                (ring_mul r y dbz))`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_SUB]);;

(* A uniform pole bound for D on w, through the integral closure of w INTER  *)
(* k(t), free over it.                                                       *)
let CURVE_DERIVATION_POLE_BOUND = prove
 (`!k l (h:A->B) w t D.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        finite_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        derivation (k,l) h (ring_module l) D /\ D t = ring_1 l
        ==> ?N. !f. f IN w ==> ring_mul l (ring_pow l t N) (D f) IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!z:B. z IN w ==> z IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN w /\ ~(ring_inv l t IN w) /\
    transcendental_over (k,l) (h:A->B) t`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_inv l (t:B)`] CURVE_PLACE_ORD_NONNEG) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
        CURVE_ORD_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
      MATCH_MP_TAC CURVE_ORD_TRANSCENDENTAL THEN
      MAP_EVERY EXISTS_TAC [`w:B->bool`] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow l (t:B) n IN w` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> concl th = `derivation (k,l) (h:A->B) (ring_module l) D`))
  THEN
  ABBREV_TAC `m = {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`
      THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (m:B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_SMT_TAC[CURVE_PLACE_MAXIMAL_IDEAL]; ALL_TAC] THEN
  (* the rational derivative is integral on w meet k(t) *)
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier
                (subfield_generated l
                  (t INSERT IMAGE (h:A->B) (ring_carrier k))) /\
          y IN w ==> D y IN w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`; `t:B`; `y:B`; `D:B->B`]
                       CURVE_DERIVATION_RATFUNC_INTEGRAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Kt = subfield_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN
   `field_extension (Kt,l) (I:B->B) /\ field_extension (k,Kt) (h:A->B) /\
    ring_carrier Kt SUBSET ring_carrier l /\ algebraic_extension (Kt,l) I`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "Kt" THEN ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
      EXPAND_TAC "Kt" THEN
      MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      EXPAND_TAC "Kt" THEN
      REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `Kt:B ring`; `l:B ring`; `h:A->B`; `I:B->B`;
                 `w:B->bool`] CURVE_PLACE_RESTRICT) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
  ABBREV_TAC `v = {x:B | x IN ring_carrier Kt /\ x IN w}` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,Kt) (h:A->B) v`)) THEN
  SUBGOAL_THEN `!y:B. y IN ring_carrier Kt ==> (y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN v ==> y IN ring_carrier Kt /\ y IN w`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `S = {x:B | integral_element (subring_generated Kt v,l) I x}` THEN
  SUBGOAL_THEN `(S:B->bool) subring_of l /\ S SUBSET w` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "S" THEN
      MP_TAC(ISPECL [`I:B->B`; `Kt:B ring`; `l:B ring`; `v:B->bool`]
        CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `Kt:B ring`; `l:B ring`; `h:A->B`; `I:B->B`;
                     `v:B->bool`; `w:B->bool`] CURVE_PLACE_CENTRE) THEN
      ASM_REWRITE_TAC[I_O_ID; I_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `Kt:B ring`; `l:B ring`; `v:B->bool`]
    VALUATION_SUBRING_INTEGRAL_CLOSURE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `Kt:B ring`; `l:B ring`; `v:B->bool`]
    VALUATION_SUBRING_INTEGRAL_CLOSURE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[free_basis] THEN
  ABBREV_TAC `n = extension_degree (Kt,l) (I:B->B)` THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; I_THM] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
    SUBRING_GENERATED))))] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span") (K ALL_TAC)) o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `n:num`; `\i. (D:B->B)((g:num->B) i)`]
    CURVE_UNIFORMIZER_POW_BOUND_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N:num` THEN
  SUBGOAL_THEN `ring_pow l (t:B) N IN w /\ ring_pow l t N IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:B. s IN S ==> ring_mul l (ring_pow l t N) ((D:B->B) s) IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:B` THEN DISCH_TAC THEN
    REMOVE_THEN "span" (MP_TAC o SPEC `s:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->B`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`subring_generated l (S:B->bool)`;
      `\z:B. ring_mul l (ring_pow l (t:B) N) ((D:B->B) z) IN (w:B->bool)`]
     RING_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_ELIM_THM] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBRING_GENERATED);
                CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
                  SUBRING_GENERATED))))] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `ring_module (l:B ring)`; `D:B->B`] DERIVATION_0) THEN
      ASM_REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD_LDISTRIB] THEN
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SMT_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(c:num->B) i IN ring_carrier l /\ c i IN w /\ D(c i) IN w /\
        (g:num->B) i IN ring_carrier l /\ g i IN w /\
        D(c i) IN ring_carrier l /\ D(g i) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul l (ring_pow l t N)
         (ring_add l (ring_mul l ((c:num->B) i) (D(g i)))
                     (ring_mul l (g i) (D(c i)))) =
        ring_add l (ring_mul l (c i) (ring_mul l (ring_pow l t N) (D(g i))))
                   (ring_mul l (g i) (ring_mul l (ring_pow l t N) (D(c i))))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!(r:B ring) p c dg g dc.
            ring_mul r p (ring_add r (ring_mul r c dg) (ring_mul r g dc)) =
            ring_add r (ring_mul r c (ring_mul r p dg))
                       (ring_mul r g (ring_mul r p dc))`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]];
    ALL_TAC] THEN
  X_GEN_TAC `f:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `Kt:B ring`; `l:B ring`; `v:B->bool`; `w:B->bool`;
                 `m:B->bool`]
    VALUATION_SUBRING_INTEGRAL_CLOSURE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(MP_TAC o SPEC `f:B`) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(b:B) IN S /\ (s:B) IN S` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(s:B) IN w /\ s IN ring_carrier l /\ (f:B) IN ring_carrier l /\
    (D:B->B) f IN ring_carrier l /\ D s IN ring_carrier l /\
    ring_inv l s IN w /\ ring_inv l s IN ring_carrier l /\
    ring_mul l (ring_inv l s) s = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(s:B) IN w /\ ~(s = ring_0 l) /\ ring_inv l s IN w`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV] THEN MATCH_MP_TAC FIELD_MUL_LINV THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l t N) ((D:B->B) f) =
    ring_mul l (ring_inv l s)
     (ring_sub l (ring_mul l (ring_pow l t N) (D b))
                 (ring_mul l f (ring_mul l (ring_pow l t N) (D s))))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_mul l f (s:B) = b`)) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_inv l (s:B)`; `s:B`; `f:B`;
                   `(D:B->B) f`; `(D:B->B) s`; `ring_pow l (t:B) N`]
     (RING_RULE
      `!(r:B ring) is s f df ds p.
        ring_mul r is s = ring_1 r
        ==> ring_mul r p df =
            ring_mul r is (ring_sub r
              (ring_mul r p (ring_add r (ring_mul r f ds) (ring_mul r s df)))
              (ring_mul r f (ring_mul r p ds)))`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l t N) ((D:B->B) b) IN w /\
    ring_mul l (ring_pow l t N) ((D:B->B) s) IN w`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Local regularity: df/dt is integral for f integral                        *)
(* ------------------------------------------------------------------------- *)

(* The derivation with D t = 1 maps w into w.                                *)
let CURVE_DERIVATION_INTEGRAL = prove
 (`!k l (h:A->B) x w t D.
        perfect_field k /\ field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1 /\
        separable_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        derivation (k,l) h (ring_module l) D /\ D t = ring_1 l
        ==> !f. f IN w ==> D f IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) t` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_ORD_TRANSCENDENTAL THEN EXISTS_TAC `w:B->bool` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITE_TRANSCENDENTAL THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `D:B->B`] CURVE_DERIVATION_POLE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                       `D:B->B`; `N:num`] CURVE_DERIVATION_INTEGRAL_ABSTRACT)
                           THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                       `g:B`] CURVE_PLACE_RESIDUE_SEPARABLE_POLY) THEN
  ASM_REWRITE_TAC[]);;

(* Coefficients on dt lie in l.                                              *)
let CURVE_KAHLER_COEFF_IN_CARRIER = prove
 (`!k l (h:A->B) t om.
        curve_kahler_coeff (k,l) h t om IN ring_carrier l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_kahler_coeff] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[]);;

(* The derivation with D t = 1 computes the coefficient of df on dt          *)
let CURVE_KAHLER_COEFF_DERIVATION = prove
 (`!k l (h:A->B) x w t D f.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1 /\
        derivation (k,l) h (ring_module l) D /\ D t = ring_1 l /\
        f IN ring_carrier l
        ==> curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f) = D f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`; `D:B->B`; `f:B`] CURVE_DERIVATION_CHAIN_RULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(GSYM RING_MUL_RID) THEN
      REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER]);;

let CURVE_KAHLER_COEFF_D_INTEGRAL_SEPARABLE = prove
 (`!k l (h:A->B) x w t f.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1 /\
        separable_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        f IN ring_carrier l /\ &0 <= curve_ord l w f
        ==> &0 <= curve_ord l w
            (curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) t` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_ORD_TRANSCENDENTAL THEN EXISTS_TAC `w:B->bool` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    DERIVATION_EXISTS_TRANSCENDENTAL_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`; `D:B->B`; `f:B`] CURVE_KAHLER_COEFF_DERIVATION) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PLACE_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`; `D:B->B`] CURVE_DERIVATION_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[]);;

(* df/dt is integral at w for f integral and t a uniformizer                 *)
let CURVE_KAHLER_COEFF_D_INTEGRAL = prove
 (`!k l (h:A->B) x w t f.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1 /\
        f IN ring_carrier l /\ &0 <= curve_ord l w f
        ==> &0 <= curve_ord l w
            (curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                       `t:B`; `f:B`]
    CURVE_KAHLER_COEFF_D_INTEGRAL_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                       `t:B`] CURVE_UNIFORMIZER_SEPARATING) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* The order of df, and the logarithmic derivative                           *)
(* ------------------------------------------------------------------------- *)

(* t D(t^n) = n t^n.                                                         *)
let DERIVATION_POW_LOG = prove
 (`!k l (h:A->B) D t n.
        ring_homomorphism(k,l) h /\ derivation (k,l) h (ring_module l) D /\
        t IN ring_carrier l /\ D t = ring_1 l
        ==> ring_mul l t (D(ring_pow l t n)) =
            ring_mul l (ring_of_num l n) (ring_pow l t n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `ring_module (l:B ring)`; `D:B->B`] DERIVATION_1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP; ring_pow] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM_0; RING_MUL_LZERO; RING_1];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `D:B->B`; `t:B`;
                   `n':num`] DERIVATION_RING_MODULE_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_pow] THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:B ring) t c p.
        ring_mul r t (ring_mul r c (ring_mul r p (ring_1 r))) =
        ring_mul r c (ring_mul r t p)`) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_POW]]);;

(* t D f = f (ord f + t e) with e in w.                                      *)
let CURVE_DERIVATION_LOG = prove
 (`!k l (h:A->B) w t D f.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        derivation (k,l) h (ring_module l) D /\ D t = ring_1 l /\
        (!g. g IN w ==> D g IN w) /\
        f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> ?e. e IN w /\
                ring_mul l t (D f) =
                ring_mul l f
                 (ring_add l (ring_of_int l (curve_ord l w f))
                             (ring_mul l t e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> concl th = `derivation (k,l) (h:A->B) (ring_module l) D`))
  THEN
  SUBGOAL_THEN `!z:B. z IN w ==> z IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `f:B`] CURVE_ORD_UNIT_MUL_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "neg")))))) THEN
  SUBGOAL_THEN
   `(u:B) IN ring_carrier l /\ ring_inv l u IN ring_carrier l /\
    ring_mul l u (ring_inv l u) = ring_1 l /\
    (D:B->B) u IN w /\ D u IN ring_carrier l /\ D f IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul l ((D:B->B) u) (ring_inv l u)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= curve_ord l w (f:B)` THENL
   [REMOVE_THEN "pos" (MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?M. curve_ord l w (f:B) = &M` (X_CHOOSE_TAC `M:num`) THENL
     [EXISTS_TAC `num_of_int(curve_ord l w (f:B))` THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `D:B->B`; `t:B`; `M:num`]
      DERIVATION_POW_LOG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_pow l (t:B) M IN ring_carrier l /\
      (D:B->B)(ring_pow l t M) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW] THEN
    UNDISCH_TAC `ring_mul l u (ring_inv l u) = ring_1 (l:B ring)` THEN
    UNDISCH_TAC
     `ring_mul l t ((D:B->B)(ring_pow l t M)) =
      ring_mul l (ring_of_num l M) (ring_pow l t M)` THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:B ring) t u iu x p du c.
        ring_mul r t x = ring_mul r c p
        ==> ring_mul r u iu = ring_1 r
            ==> ring_mul r t (ring_add r (ring_mul r u x) (ring_mul r p du)) =
                ring_mul r (ring_mul r u p)
                 (ring_add r c (ring_mul r t (ring_mul r du iu)))`) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_INV];
    ALL_TAC] THEN
  REMOVE_THEN "neg" (MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?M. curve_ord l w (f:B) = --(&M)` (X_CHOOSE_TAC `M:num`) THENL
   [EXISTS_TAC `num_of_int(--(curve_ord l w (f:B)))` THEN
    MP_TAC(ISPEC `--(curve_ord l w (f:B))` INT_OF_NUM_OF_INT) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_NEG_NEG; NUM_OF_INT_OF_NUM] THEN DISCH_TAC THEN
  REWRITE_TAC[RING_OF_INT_CASES] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `D:B->B`; `t:B`; `M:num`]
    DERIVATION_POW_LOG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow l (t:B) M IN ring_carrier l /\
    (D:B->B)(ring_pow l t M) IN ring_carrier l /\
    ~(ring_pow l t M = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_mul l f (ring_pow l t M) = (u:B)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l (ring_pow l (t:B) M) IN ring_carrier l /\
    ring_mul l (ring_pow l t M) (ring_inv l (ring_pow l t M)) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV] THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B) u =
    ring_add l (ring_mul l f (D(ring_pow l t M)))
               (ring_mul l (ring_pow l t M) (D f))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_mul l f (ring_pow l t M) = (u:B)`)) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `t:B`; `f:B`; `ring_pow l (t:B) M`;
                 `ring_inv l (ring_pow l (t:B) M)`; `u:B`;
                 `ring_inv l (u:B)`; `(D:B->B)(ring_pow l t M)`;
                 `(D:B->B) f`; `(D:B->B) u`; `ring_of_num l M:B`]
   (RING_RULE
    `!(r:B ring) t f p ip u iu x df du c.
       ring_mul r p ip = ring_1 r
       ==> ring_mul r f p = u
       ==> du = ring_add r (ring_mul r f x) (ring_mul r p df)
       ==> ring_mul r t x = ring_mul r c p
       ==> ring_mul r u iu = ring_1 r
       ==> ring_mul r t df =
           ring_mul r f (ring_add r (ring_neg r c)
                          (ring_mul r t (ring_mul r du iu)))`)) THEN
  ASM_SIMP_TAC[RING_OF_NUM]);;

(* For t of order 1: a derivation D with D t = 1, df/dt = D f and D(w)       *)
(* SUBSET w.                                                                 *)
let CURVE_UNIFORMIZER_DERIVATION = prove
 (`!k l (h:A->B) x w t.
        perfect_field k /\ field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1
        ==> ?D. derivation (k,l) h (ring_module l) D /\ D t = ring_1 l /\
                (!f. f IN ring_carrier l
                     ==> curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f) =
                         D f) /\
                (!f. f IN w ==> D f IN w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `separable_extension
     (subfield_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                         `t:B`] CURVE_UNIFORMIZER_SEPARATING) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) t` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_ORD_TRANSCENDENTAL THEN EXISTS_TAC `w:B->bool` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    DERIVATION_EXISTS_TRANSCENDENTAL_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:B->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `D:B->B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                         `t:B`; `D:B->B`; `f:B`] CURVE_KAHLER_COEFF_DERIVATION)
                             THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                         `t:B`; `D:B->B`] CURVE_DERIVATION_INTEGRAL) THEN
    ASM_REWRITE_TAC[]]);;

(* t df/dt / f is integral with residue ord f, for any uniformizer t         *)
let CURVE_LOG_DERIVATIVE_COEFF = prove
 (`!k l (h:A->B) x w t f.
        perfect_field k /\ field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1 /\ f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> ?e. e IN w /\
                ring_mul l t
                 (curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f)) =
                ring_mul l f
                 (ring_add l (h(ring_of_int k (curve_ord l w f)))
                             (ring_mul l t e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `t:B`]
    CURVE_UNIFORMIZER_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:B->B` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th])
  THEN MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                            `t:B`; `D:B->B`; `f:B`] CURVE_DERIVATION_LOG) THEN
  ASM_REWRITE_TAC[]);;

(* The logarithmic derivative                                                *)
let CURVE_LOG_DERIVATIVE = prove
 (`!k l (h:A->B) x w t f.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1 /\
        f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> ring_div l
             (ring_mul l t
               (curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f)))
             f IN w /\
            curve_eval (k,l) h w
             (ring_div l
               (ring_mul l t
                 (curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f)))
               f) =
            ring_of_int k (curve_ord l w f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `t:B`;
                 `f:B`] CURVE_LOG_DERIVATIVE_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(t:B) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN w ==> z IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c = ring_of_int (k:A ring) (curve_ord l w (f:B))` THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier k /\ (h:A->B) c IN w /\ h c IN ring_carrier l /\
    (e:B) IN ring_carrier l /\
    ring_mul l f (ring_inv l f) = ring_1 l /\ ring_inv l f IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_OF_INT; RING_INV] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div l
     (ring_mul l t (curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f))) f =
    ring_add l ((h:A->B) c) (ring_mul l t e)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ring_div] THEN
    UNDISCH_TAC `ring_mul l f (ring_inv l f) = ring_1 (l:B ring)` THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:B ring) f fi a.
        ring_mul r f fi = ring_1 r
        ==> ring_mul r (ring_mul r f a) fi = a`) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_EVAL_UNIQUE THEN
  EXISTS_TAC `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    ASM_SMT_TAC[CURVE_PLACE_MAXIMAL_IDEAL];
    ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `ring_sub l ((h:A->B) c) (ring_add l (h c) (ring_mul l t e))`]
    CURVE_PLACE_MAXIMAL_IDEAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `ring_neg l (e:B)` THEN
  ASM_SIMP_TAC[IN_SUBRING_NEG] THEN
  MATCH_MP_TAC(RING_RULE
   `!(r:B ring) a t e.
      ring_sub r a (ring_add r a (ring_mul r t e)) =
      ring_mul r t (ring_neg r e)`) THEN
  ASM_SIMP_TAC[]);;

(* df nonzero: f and its coefficient on dt are nonzero                       *)
let CURVE_KAHLER_COEFF_D_NONZERO = prove
 (`!k l (h:A->B) x w t f.
        perfect_field k /\ field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1 /\ f IN ring_carrier l /\
        ~(kahler_d (k,l) h f = group_id(FST(kahler_module (k,l) h)))
        ==> ~(f = ring_0 l) /\
            ~(curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f) = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `kahler_module (k,l) (h:A->B)`; `kahler_d (k,l) (h:A->B)`]
    DERIVATION_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `kahler_module (k,l) (h:A->B)`; `kahler_d (k,l) (h:A->B)`]
    DERIVATION_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `SND(kahler_module (k,l) h)
     (curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f))
     (kahler_d (k,l) h t) = kahler_d (k,l) (h:A->B) f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                         `t:B`; `kahler_d (k,l) (h:A->B) f`]
      CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [UNDISCH_TAC
     `~(kahler_d (k,l) (h:A->B) f = group_id(FST(kahler_module (k,l) h)))` THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `~(kahler_d (k,l) (h:A->B) f = group_id(FST(kahler_module (k,l) h)))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      can (find_term ((=) `kahler_d (k,l) (h:A->B) t`)) (lhs(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                   `SND(kahler_module (k,l) (h:A->B))`] MODULE_0_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
    DISCH_THEN(MP_TAC o SPEC `kahler_d (k,l) (h:A->B) t`) THEN
    ASM_SIMP_TAC[]]);;

(* ord f - 1 <= ord(df/dt) for df nonzero, any t of order 1.                 *)
let CURVE_ORD_DIFF_D_LOWER_GEN = prove
 (`!k l (h:A->B) x w t f.
        perfect_field k /\ field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1 /\ f IN ring_carrier l /\
        ~(kahler_d (k,l) h f = group_id(FST(kahler_module (k,l) h)))
        ==> curve_ord l w f - &1 <=
            curve_ord l w
             (curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `t:B`;
                 `f:B`] CURVE_KAHLER_COEFF_D_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `t:B`;
                 `f:B`] CURVE_LOG_DERIVATIVE_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = curve_kahler_coeff (k,l) (h:A->B) t (kahler_d (k,l) h f)`
      THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(t:B) IN w /\ ~(t = ring_0 l)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[CURVE_ORD_0]) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `&0:int = &1`)) THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN w ==> z IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `z = ring_add l ((h:A->B)(ring_of_int k (curve_ord l w f)))
                   (ring_mul l t e)` THEN
  SUBGOAL_THEN `(z:B) IN w /\ (q:B) IN ring_carrier l` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN EXPAND_TAC "q" THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; RING_OF_INT;
                 CURVE_KAHLER_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0 (l:B ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul l t q = ring_mul l f (ring_0 (l:B ring))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `q:B`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`;
                 `z:B`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`]
    CURVE_PLACE_ORD_NONNEG) THEN
  ASM_SIMP_TAC[] THEN ASM_INT_ARITH_TAC);;

(* ord(df/dt) = ord f - 1 when ord f is nonzero in k.                        *)
let CURVE_ORD_DIFF_D_EQ_GEN = prove
 (`!k l (h:A->B) x w t f.
        perfect_field k /\ field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1 /\ f IN ring_carrier l /\
        ~(curve_ord l w f = &0) /\
        ~(ring_of_int k (curve_ord l w f) = ring_0 k)
        ==> curve_ord l w
             (curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f)) =
            curve_ord l w f - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(f = ring_0 (l:B ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[CURVE_ORD_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `t:B`;
                 `f:B`] CURVE_LOG_DERIVATIVE_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = curve_kahler_coeff (k,l) (h:A->B) t (kahler_d (k,l) h f)`
      THEN
  ABBREV_TAC `c = ring_of_int (k:A ring) (curve_ord l w (f:B))` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension (k,l) (h:A->B)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(t:B) IN w /\ ~(t = ring_0 l)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[CURVE_ORD_0]) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `&0:int = &1`)) THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN w ==> z IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier k /\ (h:A->B) c IN w /\ ~(h c = ring_0 l) /\
    ring_inv l (h c) IN w`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) c = ring_0 l)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `(h:A->B) c`] CURVE_PLACE_UNIT_ORD) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:A`]
      CURVE_ORD_CONST) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`
      THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (m:B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_SMT_TAC[CURVE_PLACE_MAXIMAL_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_mul l t (e:B) IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `ring_mul l t (e:B)`] CURVE_PLACE_MAXIMAL_IDEAL_UNIFORMIZER)
                       THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `e:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_add l ((h:A->B) c) (ring_mul l t e)` THEN
  SUBGOAL_THEN `(z:B) IN w /\ ~(z IN m)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL];
      DISCH_TAC] THEN
    SUBGOAL_THEN `(h:A->B) c IN m` MP_TAC THENL
     [SUBGOAL_THEN `(h:A->B) c = ring_sub l z (ring_mul l t e)` SUBST1_TAC
      THENL
       [EXPAND_TAC "z" THEN
        MATCH_MP_TAC(RING_RULE
         `!(r:B ring) a b. a = ring_sub r (ring_add r a b) b`) THEN
        ASM_SIMP_TAC[IN_SUBRING_MUL];
        ASM_SIMP_TAC[]];
      EXPAND_TAC "m" THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0 (l:B ring)) /\ curve_ord l w z = &0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(z = ring_0 (l:B ring)) /\ ring_inv l z IN w`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:B) IN ring_carrier l /\ ~(q = ring_0 l)` STRIP_ASSUME_TAC
  THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "q" THEN REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_mul l t (ring_0 l) = ring_mul l f (z:B)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_SIMP_TAC[FIELD_MUL_EQ_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `q:B`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`;
                 `z:B`] CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[] THEN INT_ARITH_TAC);;

let CURVE_KAHLER_COEFF_D_INTEGRAL_CHAR0 = prove
 (`!k l (h:A->B) x w t f.
        ring_char k = 0 /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1 /\
        f IN ring_carrier l /\ &0 <= curve_ord l w f
        ==> &0 <= curve_ord l w
            (curve_kahler_coeff (k,l) h t (kahler_d (k,l) h f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                       `t:B`; `f:B`] CURVE_KAHLER_COEFF_D_INTEGRAL) THEN
  ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0] THEN ASM_MESON_TAC[field_extension]);;

let CURVE_ORD_DIFF_D_LOWER = prove
 (`!k l (h:A->B) x w f.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\
        f IN ring_carrier l /\
        ~(kahler_d (k,l) h f = group_id(FST(kahler_module (k,l) h)))
        ==> curve_ord l w f - &1 <= curve_ord l w
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
              (kahler_d (k,l) h f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                       `curve_uniformizer l (w:B->bool)`; `f:B`]
    CURVE_ORD_DIFF_D_LOWER_GEN) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_ORD_DIFF_D_EQ_CHAR0 = prove
 (`!k l (h:A->B) x w f.
        ring_char k = 0 /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\
        f IN ring_carrier l /\ ~(curve_ord l w f = &0)
        ==> curve_ord l w
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
              (kahler_d (k,l) h f)) =
            curve_ord l w f - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                       `curve_uniformizer l (w:B->bool)`; `f:B`]
    CURVE_ORD_DIFF_D_EQ_GEN) THEN
  ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0; RING_OF_INT_EQ_0_CHAR_0] THEN
  ASM_MESON_TAC[field_extension]);;

let CURVE_ORD_DIFF_D_EQ_TAME = prove
 (`!k l (h:A->B) x w f c.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\
        f IN ring_carrier l /\ c IN ring_carrier k /\
        ~(curve_ord l w (ring_sub l f (h c)) = &0) /\
        ~(ring_of_num k (num_of_int(abs(curve_ord l w (ring_sub l f (h c)))))
          = ring_0 k)
        ==> curve_ord l w
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
              (kahler_d (k,l) h f)) =
            curve_ord l w (ring_sub l f (h c)) - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `kahler_d (k,l) (h:A->B) f = kahler_d (k,l) h (ring_sub l f (h c))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      DERIVATION_KAHLER_D) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `kahler_module (k,l) (h:A->B)`; `kahler_d (k,l) (h:A->B)`]
      DERIVATION_SUB) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `kahler_module (k,l) (h:A->B)`; `kahler_d (k,l) (h:A->B)`]
      DERIVATION_ALGEBRA_MAP) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `kahler_module (k,l) (h:A->B)`; `kahler_d (k,l) (h:A->B)`]
      DERIVATION_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                       `curve_uniformizer l (w:B->bool)`;
                       `ring_sub l f ((h:A->B) c)`]
    CURVE_ORD_DIFF_D_EQ_GEN) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  UNDISCH_TAC
   `~(ring_of_num k
       (num_of_int(abs(curve_ord l w (ring_sub l f ((h:A->B) c))))) =
      ring_0 (k:A ring))` THEN
  SPEC_TAC(`curve_ord l w (ring_sub l f ((h:A->B) c))`,`n:int`) THEN
  REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_CASES; INT_ABS_NEG; INT_ABS_NUM;
              NUM_OF_INT_OF_NUM] THEN
  SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The Kahler module: module laws and coefficients                           *)
(* ------------------------------------------------------------------------- *)

(* The coefficient of a differential is always in l                          *)
(* The Kahler module written as a pair                                       *)
let KAHLER_MODULE_PAIR = prove
 (`!k l (h:A->B).
        module l (FST(kahler_module (k,l) h),SND(kahler_module (k,l) h))`,
  REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE]);;

(* dt is a differential                                                      *)
let KAHLER_D_IN_CARRIER = prove
 (`!k l (h:A->B) t.
        field_extension (k,l) h /\ t IN ring_carrier l
        ==> kahler_d (k,l) h t IN group_carrier(FST(kahler_module (k,l) h))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN
  ASM_SIMP_TAC[]);;

(* The module laws of the Kahler module, as instances usable by SIMP_TAC     *)
let KAHLER_MODULE_SMUL = prove
 (`!k l (h:A->B) a om.
        a IN ring_carrier l /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> SND(kahler_module (k,l) h) a om IN
            group_carrier(FST(kahler_module (k,l) h))`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC(MATCH_MP MODULE_SMUL (SPEC_ALL KAHLER_MODULE_PAIR)));;

let KAHLER_MODULE_MUL_SMUL = prove
 (`!k l (h:A->B) a b om.
        a IN ring_carrier l /\ b IN ring_carrier l /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> SND(kahler_module (k,l) h) (ring_mul l a b) om =
            SND(kahler_module (k,l) h) a (SND(kahler_module (k,l) h) b om)`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC(MATCH_MP MODULE_MUL_SMUL (SPEC_ALL KAHLER_MODULE_PAIR)));;

let KAHLER_MODULE_ADD_SMUL = prove
 (`!k l (h:A->B) a b om.
        a IN ring_carrier l /\ b IN ring_carrier l /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> SND(kahler_module (k,l) h) (ring_add l a b) om =
            group_mul (FST(kahler_module (k,l) h))
             (SND(kahler_module (k,l) h) a om)
             (SND(kahler_module (k,l) h) b om)`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC(MATCH_MP MODULE_ADD_SMUL (SPEC_ALL KAHLER_MODULE_PAIR)));;

let KAHLER_MODULE_NEG_SMUL = prove
 (`!k l (h:A->B) a om.
        a IN ring_carrier l /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> SND(kahler_module (k,l) h) (ring_neg l a) om =
            group_inv (FST(kahler_module (k,l) h))
             (SND(kahler_module (k,l) h) a om)`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC(MATCH_MP MODULE_NEG_SMUL (SPEC_ALL KAHLER_MODULE_PAIR)));;

let KAHLER_MODULE_SMUL_1 = prove
 (`!k l (h:A->B) om.
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> SND(kahler_module (k,l) h) (ring_1 l) om = om`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC(MATCH_MP MODULE_1_SMUL (SPEC_ALL KAHLER_MODULE_PAIR)));;

let KAHLER_MODULE_SMUL_0 = prove
 (`!k l (h:A->B) om.
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> SND(kahler_module (k,l) h) (ring_0 l) om =
            group_id(FST(kahler_module (k,l) h))`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC(MATCH_MP MODULE_0_SMUL (SPEC_ALL KAHLER_MODULE_PAIR)));;

let KAHLER_MODULE_SMUL_ID = prove
 (`!k l (h:A->B) a.
        a IN ring_carrier l
        ==> SND(kahler_module (k,l) h) a (group_id(FST(kahler_module (k,l) h)))
            = group_id(FST(kahler_module (k,l) h))`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC(MATCH_MP MODULE_SMUL_ID (SPEC_ALL KAHLER_MODULE_PAIR)));;

(* ------------------------------------------------------------------------- *)
(* Change of uniformizer                                                     *)
(* ------------------------------------------------------------------------- *)

(* Change of uniformizer: dp' = u dp with u a unit (both coefficients        *)
(* are integral, by local regularity, and their product is 1)                *)
let CURVE_KAHLER_D_UNIFORMIZER_UNIT_GEN = prove
 (`!k l (h:A->B) x w p p'.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\
        p IN ring_carrier l /\ curve_ord l w p = &1 /\
        p' IN ring_carrier l /\ curve_ord l w p' = &1
        ==> ?u. u IN ring_carrier l /\ ~(u = ring_0 l) /\
                curve_ord l w u = &0 /\
                kahler_d (k,l) h p' = SND(kahler_module (k,l) h) u
                    (kahler_d (k,l) h p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B`] KAHLER_D_IN_CARRIER)
      THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p':B`]
    KAHLER_D_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `p:B`;
                 `kahler_d (k,l) (h:A->B) p'`]
    CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `p':B`;
                 `kahler_d (k,l) (h:A->B) p`]
    CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `p:B`;
                 `p':B`] CURVE_KAHLER_COEFF_D_INTEGRAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `p':B`;
                 `p:B`] CURVE_KAHLER_COEFF_D_INTEGRAL) THEN
  ASM_REWRITE_TAC[INT_POS] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B`;
                 `kahler_d (k,l) (h:A->B) p'`]
    CURVE_KAHLER_COEFF_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p':B`;
                 `kahler_d (k,l) (h:A->B) p`] CURVE_KAHLER_COEFF_IN_CARRIER)
                     THEN
  SPEC_TAC(`curve_kahler_coeff (k,l) (h:A->B) p (kahler_d (k,l) h p')`,
           `u:B`) THEN
  SPEC_TAC(`curve_kahler_coeff (k,l) (h:A->B) p' (kahler_d (k,l) h p)`,
           `u':B`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_mul l (u':B) u = ring_1 l` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `p:B`; `ring_mul l (u':B) u`]
      CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `p:B`; `ring_1 l:B`]
      CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
    ASM_SIMP_TAC[RING_MUL; RING_1; KAHLER_MODULE_MUL_SMUL;
        KAHLER_MODULE_SMUL_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u:B = ring_0 l) /\ ~(u':B = ring_0 l)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_mul l (u':B) u = ring_1 l` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u':B`;
                 `u:B`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_ORD_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `&0 <= curve_ord l w (u:B)` THEN
  UNDISCH_TAC `&0 <= curve_ord l w (u':B)` THEN INT_ARITH_TAC);;

(* The order of a coefficient does not depend on the uniformizer (l finite   *)
(* over k(x))                                                                *)
let CURVE_ORD_COEFF_UNIFORMIZER_INDEP_GEN = prove
 (`!k l (h:A->B) x w t t' om.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        t' IN ring_carrier l /\ curve_ord l w t' = &1 /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> curve_ord l w (curve_kahler_coeff (k,l) h t' om) =
            curve_ord l w (curve_kahler_coeff (k,l) h t om)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`; `t':B`] CURVE_KAHLER_D_UNIFORMIZER_UNIT_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`] KAHLER_D_IN_CARRIER)
      THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `t':B`;
                 `om:(B->B)->bool`] CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t':B`;
                 `om:(B->B)->bool`] CURVE_KAHLER_COEFF_IN_CARRIER) THEN
  SPEC_TAC(`curve_kahler_coeff (k,l) (h:A->B) t' om`, `b:B`) THEN
  X_GEN_TAC `b:B` THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `curve_kahler_coeff (k,l) (h:A->B) t
     (SND(kahler_module (k,l) h) b
       (SND(kahler_module (k,l) h) u (kahler_d (k,l) h t))) =
    ring_mul l b u`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM KAHLER_MODULE_MUL_SMUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `t:B`; `ring_mul l (b:B) u`]
      CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  ASM_CASES_TAC `b:B = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; CURVE_ORD_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `b:B`;
                 `u:B`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* A curve over a perfect k has an x with l finite over k(x)                 *)
let CURVE_OVER_PERFECT_FINITE_EXISTS = prove
 (`!k l (h:A->B).
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h
        ==> field_extension (k,l) h /\
            ?x. x IN ring_carrier l /\
                finite_extension
                 (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                 I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_IMP_FIELD_EXTENSION] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]);;

(* Characteristic 0 makes k perfect                                          *)
let FIELD_EXTENSION_CHAR0_PERFECT = prove
 (`!k l (h:A->B). ring_char k = 0 /\ field_extension (k,l) h
                  ==> perfect_field k`,
  SIMP_TAC[PERFECT_FIELD_CHAR_0; field_extension]);;

let CURVE_LOCAL_UNIT_DERIVATIVE_REGULAR = prove
 (`!k l (h:A->B).
        perfect_field k /\
        finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> module_span l (kahler_module (k,l) h)
                  {kahler_d (k,l) h (curve_uniformizer l w)} =
                 group_carrier(FST(kahler_module (k,l) h)))
        ==> !w u. curve_place (k,l) h w /\
                  u IN ring_carrier l /\ ~(u = ring_0 l) /\ curve_ord l w u =
                      &0
                  ==> curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                       (kahler_d (k,l) h u) = ring_0 l \/
                      &0 <= curve_ord l w
                             (curve_kahler_coeff (k,l) h
                              (curve_uniformizer l w)
                               (kahler_d (k,l) h u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`w:B->bool`; `u:B`] THEN STRIP_TAC THEN
  DISJ2_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `w:B->bool`;
                 `curve_uniformizer l (w:B->bool)`; `u:B`]
    CURVE_KAHLER_COEFF_D_INTEGRAL) THEN
  ASM_REWRITE_TAC[INT_LE_REFL]);;

(* The order of a differential does not depend on the uniformizer            *)
let CURVE_ORD_COEFF_UNIFORMIZER_INDEP = prove
 (`!k l (h:A->B) w t t' om.
        perfect_field k /\
        finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        t' IN ring_carrier l /\ curve_ord l w t' = &1 /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> curve_ord l w (curve_kahler_coeff (k,l) h t' om) =
            curve_ord l w (curve_kahler_coeff (k,l) h t om)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `w:B->bool`;
                 `t:B`; `t':B`; `om:(B->B)->bool`]
    CURVE_ORD_COEFF_UNIFORMIZER_INDEP_GEN) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Orders of differentials                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_DIFF_SMUL = prove
 (`!k l (h:A->B) x w g om.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\
        g IN ring_carrier l /\ ~(g = ring_0 l) /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om = group_id(FST(kahler_module (k,l) h)))
        ==> curve_ord l w
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
              (SND(kahler_module (k,l) h) g om)) =
            curve_ord l w g + curve_ord l w
                              (curve_kahler_coeff (k,l) h
                               (curve_uniformizer l w) om)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `t = curve_uniformizer l (w:B->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`] KAHLER_D_IN_CARRIER)
      THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `t:B`;
                 `om:(B->B)->bool`] CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`;
                 `om:(B->B)->bool`] CURVE_KAHLER_COEFF_IN_CARRIER) THEN
  SPEC_TAC(`curve_kahler_coeff (k,l) (h:A->B) t om`, `a:B`) THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ASM_CASES_TAC `a:B = ring_0 l` THENL
   [UNDISCH_TAC
     `~(SND(kahler_module (k,l) (h:A->B)) a (kahler_d (k,l) h t) =
        group_id(FST(kahler_module (k,l) h)))` THEN
    ASM_SIMP_TAC[KAHLER_MODULE_SMUL_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM KAHLER_MODULE_MUL_SMUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`; `ring_mul l (g:B) a`]
    CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`;
                 `a:B`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_ORD_DIFF_SMUL_CHAR0 = prove
 (`!k l (h:A->B) x w g om.
        ring_char k = 0 /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\
        g IN ring_carrier l /\ ~(g = ring_0 l) /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om = group_id(FST(kahler_module (k,l) h)))
        ==> curve_ord l w
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
              (SND(kahler_module (k,l) h) g om)) =
            curve_ord l w g + curve_ord l w
                              (curve_kahler_coeff (k,l) h
                               (curve_uniformizer l w) om)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_CHAR0_PERFECT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `g:B`; `om:(B->B)->bool`] CURVE_ORD_DIFF_SMUL) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_ORD_DIFF_ZERO = prove
 (`!k l (h:A->B) x w.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w
        ==> curve_ord l w
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
              (group_id(FST(kahler_module (k,l) h)))) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `t = curve_uniformizer l (w:B->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`] KAHLER_D_IN_CARRIER)
      THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP KAHLER_MODULE_SMUL_0) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`; `ring_0 l:B`] CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CURVE_ORD_0]);;

(* ------------------------------------------------------------------------- *)
(* Regular differentials                                                     *)
(* ------------------------------------------------------------------------- *)

(* The facts about a place used for the regular differentials                *)
let CURVE_PLACE_KAHLER_BASICS = prove
 (`!k l (h:A->B) w.
        field_extension (k,l) h /\ curve_place (k,l) h w
        ==> w subring_of l /\ w SUBSET ring_carrier l /\
            (!c. c IN ring_carrier k ==> h c IN w) /\
            curve_uniformizer l w IN ring_carrier l /\
            kahler_d (k,l) h (curve_uniformizer l w) IN
            group_carrier(FST(kahler_module (k,l) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[KAHLER_D_IN_CARRIER]);;

(* Regularity at w: ord of the coefficient >= 0 iff om = f dt_w with f in w  *)
let CURVE_REGULAR_DIFF_AT = prove
 (`!k l (h:A->B) x.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> !w om. curve_place (k,l) h w /\
                   om IN group_carrier(FST(kahler_module (k,l) h))
                   ==> (&0 <= curve_ord l w
                               (curve_kahler_coeff (k,l) h
                                 (curve_uniformizer l w) om) <=>
                        ?f. f IN w /\
                            om = SND(kahler_module (k,l) h) f
                                  (kahler_d (k,l) h
                                   (curve_uniformizer l w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`w:B->bool`; `om:(B->B)->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ABBREV_TAC `t = curve_uniformizer l (w:B->bool)` THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC `curve_kahler_coeff (k,l) (h:A->B) t om` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `curve_kahler_coeff (k,l) (h:A->B) t om`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                     `t:B`; `om:(B->B)->bool`]
        CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `f:B`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `t:B`; `f:B`] CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[]]);;

(* The two descriptions of the regular differentials agree                   *)
let CURVE_REGULAR_DIFFS_SET_EQ = prove
 (`!k l (h:A->B) x.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> {z | z IN group_carrier(FST(kahler_module (k,l) h)) /\
                 !w. curve_place (k,l) h w
                     ==> &0 <= curve_ord l w
                               (curve_kahler_coeff (k,l) h
                                (curve_uniformizer l w) z)} =
            {om | om IN group_carrier(FST(kahler_module (k,l) h)) /\
                  !w. curve_place (k,l) h w
                      ==> ?f. f IN w /\
                              om = SND(kahler_module (k,l) h) f
                                    (kahler_d (k,l) h
                                     (curve_uniformizer l w))}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_REGULAR_DIFF_AT) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `om:(B->B)->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `om IN group_carrier(FST(kahler_module (k,l) (h:A->B)))` THEN
  ASM_SIMP_TAC[]);;

(* The regular differentials form a k-submodule (k acting through h)         *)
let CURVE_REGULAR_DIFFS_SUBMODULE = prove
 (`!k l (h:A->B).
        field_extension (k,l) h
        ==> submodule k
             (FST(kahler_module (k,l) h),
              \c y. SND(kahler_module (k,l) h) (h c) y)
             {om | om IN group_carrier(FST(kahler_module (k,l) h)) /\
                   !w. curve_place (k,l) h w
                       ==> ?f. f IN w /\
                               om = SND(kahler_module (k,l) h) f
                                     (kahler_d (k,l) h
                                      (curve_uniformizer l w))}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM; GROUP_ID] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_PLACE_KAHLER_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `ring_0 l:B` THEN
    ASM_SIMP_TAC[IN_SUBRING_0; KAHLER_MODULE_SMUL_0];
    X_GEN_TAC `om:(B->B)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a")) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_PLACE_KAHLER_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "a" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
        THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_neg l (f:B)` THEN
    ASM_SIMP_TAC[IN_SUBRING_NEG; KAHLER_MODULE_NEG_SMUL];
    MAP_EVERY X_GEN_TAC [`om1:(B->B)->bool`; `om2:(B->B)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a1"))
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a2"))) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_PLACE_KAHLER_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "a1" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f1:B`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    REMOVE_THEN "a2" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f2:B`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `(f1:B) IN ring_carrier l /\ (f2:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_add l (f1:B) f2` THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD; KAHLER_MODULE_ADD_SMUL];
    MAP_EVERY X_GEN_TAC [`c:A`; `om:(B->B)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a"))) THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[KAHLER_MODULE_SMUL] THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_PLACE_KAHLER_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "a" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
        THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul l ((h:A->B) c) f` THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; KAHLER_MODULE_MUL_SMUL]]);;

(* The Kahler module is a k-module through h                                 *)
let KAHLER_MODULE_RESTRICT_SCALARS = prove
 (`!k l (h:A->B).
        field_extension (k,l) h
        ==> module k (FST(kahler_module (k,l) h),
                      \c y. SND(kahler_module (k,l) h) (h c) y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `l:B ring` THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; KAHLER_MODULE_PAIR]);;

(* The k-span of the regular differentials is the set itself                 *)
let CURVE_REGULAR_DIFFS_SPAN_SELF = prove
 (`!k l (h:A->B) x.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> module_span k
             (FST(kahler_module (k,l) h),
              \c y. SND(kahler_module (k,l) h) (h c) y)
             {z | z IN group_carrier(FST(kahler_module (k,l) h)) /\
                  !w. curve_place (k,l) h w
                      ==> &0 <= curve_ord l w
                                (curve_kahler_coeff (k,l) h
                                 (curve_uniformizer l w) z)} =
            {z | z IN group_carrier(FST(kahler_module (k,l) h)) /\
                 !w. curve_place (k,l) h w
                     ==> &0 <= curve_ord l w
                               (curve_kahler_coeff (k,l) h
                                (curve_uniformizer l w) z)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      KAHLER_MODULE_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP MODULE_SPAN_EQ_SELF th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_REGULAR_DIFFS_SET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC CURVE_REGULAR_DIFFS_SUBMODULE THEN ASM_REWRITE_TAC[]);;

let CURVE_REGULAR_DIFFS_EQ = prove
 (`!k l (h:A->B).
        perfect_field k /\
        finitely_generated_extension (k,l) h /\
        curve_over (k,l) h
        ==> module_span k
             (FST(kahler_module (k,l) h),
              \c y. SND(kahler_module (k,l) h) (h c) y)
             {z | z IN group_carrier(FST(kahler_module (k,l) h)) /\
                  !w. curve_place (k,l) h w
                      ==> &0 <= curve_ord l w
                                (curve_kahler_coeff (k,l) h
                                 (curve_uniformizer l w) z)} =
            {om | om IN group_carrier(FST(kahler_module (k,l) h)) /\
                  !w. curve_place (k,l) h w
                      ==> ?f. f IN w /\
                              om = SND(kahler_module (k,l) h) f
                                    (kahler_d (k,l) h
                                     (curve_uniformizer l w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`]
    CURVE_REGULAR_DIFFS_SPAN_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`]
    CURVE_REGULAR_DIFFS_SET_EQ) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_REGULAR_DIFFS_EQ_CHAR0 = prove
 (`!k l (h:A->B).
        ring_char k = 0 /\
        finitely_generated_extension (k,l) h /\
        curve_over (k,l) h
        ==> module_span k
             (FST(kahler_module (k,l) h),
              \c y. SND(kahler_module (k,l) h) (h c) y)
             {z | z IN group_carrier(FST(kahler_module (k,l) h)) /\
                  !w. curve_place (k,l) h w
                      ==> &0 <= curve_ord l w
                                (curve_kahler_coeff (k,l) h
                                 (curve_uniformizer l w) z)} =
            {om | om IN group_carrier(FST(kahler_module (k,l) h)) /\
                  !w. curve_place (k,l) h w
                      ==> ?f. f IN w /\
                              om = SND(kahler_module (k,l) h) f
                                    (kahler_d (k,l) h
                                     (curve_uniformizer l w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_CHAR0_PERFECT;
       FINITELY_GENERATED_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_REGULAR_DIFFS_EQ) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_REGULAR_DIFFS_MEM_CHAR0 = prove
 (`!k l (h:A->B) x om.
        ring_char k = 0 /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        algebraic_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> (om IN
             module_span k
              (FST(kahler_module (k,l) h),
               \c y. SND(kahler_module (k,l) h) (h c) y)
              {z | z IN group_carrier(FST(kahler_module (k,l) h)) /\
                   !w. curve_place (k,l) h w
                       ==> &0 <= curve_ord l w
                                 (curve_kahler_coeff (k,l) h
                                  (curve_uniformizer l w) z)} <=>
             !w. curve_place (k,l) h w
                 ==> &0 <= curve_ord l w
                           (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                            om))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_CHAR0_PERFECT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_REGULAR_DIFFS_SPAN_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The j-differential                                                        *)
(* ------------------------------------------------------------------------- *)

(* The integer arithmetic of the j-differential: with a = ord J and          *)
(* b = ord (J - 1728), ord g >= -7a/6 (a < 0), -2a/3 (a > 0) or -b/2         *)
(* (a = 0 < b)                                                               *)
let CURVE_J_DIFFERENTIAL_ARITH = prove
 (`!og a b dd:int.
        &0 <= &6 * og + &4 * a + &3 * b /\
        (a < &0 ==> b = a /\ a - &1 <= dd) /\
        (&0 < a ==> b = &0 /\ a - &1 <= dd) /\
        (a = &0 ==> &0 <= b /\ (b = &0 ==> &0 <= dd) /\
                    (&0 < b ==> b - &1 <= dd))
        ==> &0 <= og + dd`,
  INT_ARITH_TAC);;

let CURVE_J_DIFFERENTIAL_REGULAR = prove
 (`!k l (h:A->B) x w g J.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\
        g IN ring_carrier l /\ J IN ring_carrier l /\
        ~(ring_of_num k 1728 = ring_0 k) /\
        &0 <= curve_ord l w
               (ring_mul l (ring_mul l (ring_pow l g 6) (ring_pow l J 4))
                 (ring_pow l (ring_sub l J (h(ring_of_num k 1728))) 3))
        ==> &0 <= curve_ord l w
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
              (SND(kahler_module (k,l) h) g (kahler_d (k,l) h J)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `J:B`] KAHLER_D_IN_CARRIER)
      THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`]
    CURVE_ORD_DIFF_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `g:B = ring_0 l` THENL
   [ASM_SIMP_TAC[KAHLER_MODULE_SMUL_0; INT_LE_REFL]; ALL_TAC] THEN
  ASM_CASES_TAC
   `kahler_d (k,l) (h:A->B) J = group_id(FST(kahler_module (k,l) h))` THENL
   [ASM_SIMP_TAC[KAHLER_MODULE_SMUL_ID; INT_LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `g:B`;
                 `kahler_d (k,l) (h:A->B) J`] CURVE_ORD_DIFF_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(h:A->B)(ring_of_num k 1728) IN ring_carrier l` ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B)(ring_of_num k 1728) = ring_0 l)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_of_num k 1728:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)(ring_of_num k 1728) IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l w ((h:A->B)(ring_of_num k 1728)) = &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_of_num k 1728:A`] CURVE_ORD_CONST) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `kahler_d (k,l) (h:A->B) (h(ring_of_num k 1728)) =
    group_id(FST(kahler_module (k,l) h))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_ALGEBRA_MAP) THEN
    ASM_SIMP_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC `c = (h:A->B)(ring_of_num k 1728)` THEN
  SUBGOAL_THEN `~(J:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(kahler_d (k,l) (h:A->B) J = group_id(FST(kahler_module (k,l) h)))` THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM(ACCEPT_TAC o MATCH_MP DERIVATION_0);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (J:B) c IN ring_carrier l /\ ~(ring_sub l J c = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(kahler_d (k,l) (h:A->B) c = group_id(FST(kahler_module (k,l) h)))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg l (c:B) IN ring_carrier l /\ ~(ring_neg l c = ring_0 l) /\
    curve_ord l w (ring_neg l c) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:B`]
      CURVE_ORD_NEG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `kahler_d (k,l) (h:A->B) (ring_sub l J c) = kahler_d (k,l) h J`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP DERIVATION_SUB th]) THEN
    ASM_SIMP_TAC[group_div; GROUP_INV_ID; GROUP_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `J:B`]
    CURVE_ORD_DIFF_D_LOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= &6 * curve_ord l w (g:B) + &4 * curve_ord l w (J:B) +
          &3 * curve_ord l w (ring_sub l J c)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_pow l (g:B) 6 IN ring_carrier l /\ ~(ring_pow l g 6 = ring_0 l) /\
      ring_pow l (J:B) 4 IN ring_carrier l /\ ~(ring_pow l J 4 = ring_0 l) /\
      ring_pow l (ring_sub l (J:B) c) 3 IN ring_carrier l /\
      ~(ring_pow l (ring_sub l J c) 3 = ring_0 l) /\
      ring_mul l (ring_pow l (g:B) 6) (ring_pow l J 4) IN ring_carrier l /\
      ~(ring_mul l (ring_pow l g 6) (ring_pow l J 4) = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; RING_MUL; FIELD_POW_EQ_0; FIELD_MUL_EQ_0];
      ALL_TAC] THEN
    UNDISCH_TAC
     `&0 <= curve_ord l w
             (ring_mul l (ring_mul l (ring_pow l (g:B) 6) (ring_pow l J 4))
               (ring_pow l (ring_sub l J c) 3))` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_mul l (ring_pow l (g:B) 6) (ring_pow l J 4)`;
                   `ring_pow l (ring_sub l (J:B) c) 3`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_pow l (g:B) 6`; `ring_pow l (J:B) 4`]
      CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`;
                   `6:num`] CURVE_ORD_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `J:B`;
                   `4:num`] CURVE_ORD_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_sub l (J:B) c`; `3:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_J_DIFFERENTIAL_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`curve_ord l w (J:B)`; `curve_ord l w (ring_sub l (J:B) c)`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN ASM_REWRITE_TAC[ring_sub] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `J:B`;
                   `ring_neg l (c:B)`] CURVE_ORD_ADD_STRICT) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_REWRITE_TAC[ring_sub] THEN
    MP_TAC(ISPECL [`l:B ring`; `J:B`; `ring_neg l (c:B)`] RING_ADD_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_neg l (c:B)`; `J:B`] CURVE_ORD_ADD_STRICT) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `(J:B) IN w` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `J:B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[INT_LE_REFL];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_sub l (J:B) c`] CURVE_PLACE_ORD_NONNEG) THEN
      ASM_SIMP_TAC[IN_SUBRING_SUB];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                     `curve_uniformizer l (w:B->bool)`; `J:B`]
        CURVE_KAHLER_COEFF_D_INTEGRAL) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
        CURVE_UNIFORMIZER) THEN
      ASM_SIMP_TAC[INT_LE_REFL];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                     `ring_sub l (J:B) c`] CURVE_ORD_DIFF_D_LOWER) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Derivations map O_w into O_w at almost all places                         *)
(* ------------------------------------------------------------------------- *)

(* A coefficient is always in l (the @-term or ring_0 l)                     *)
(* A valuation ring w of l containing a Dedekind domain s with fraction      *)
(* field l is a localization of s: z = a / b with b a unit of w              *)
let DEDEKIND_VALUATION_SUBRING_FRACTION = prove
 (`!(l:B ring) s w z.
        s subring_of l /\ dedekind_domain (subring_generated l s) /\
        field_of_fractions (subring_generated l s,l) I /\
        valuation_subring l w /\ ~(w = ring_carrier l) /\ s SUBSET w /\
        z IN w
        ==> ?a b. a IN s /\ b IN s /\ ~(b = ring_0 l) /\
                  ring_inv l b IN w /\ ring_mul l b z = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `n = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (n:B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  MP_TAC(ISPECL [`subring_generated l (s:B->bool)`; `l:B ring`; `I:B->B`;
                 `w:B->bool`; `n:B->bool`]
    DEDEKIND_VALUATION_SUBRING_LOCALIZATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IMAGE_I]; ALL_TAC] THEN
  ASM_REWRITE_TAC[I_THM] THEN
  ABBREV_TAC `P = {a:B | a IN s /\ a IN n}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  MP_TAC(ISPECL [`subring_generated l (s:B->bool)`; `l:B ring`; `I:B->B`;
                 `P:B->bool`] DEDEKIND_VALUATION_RING_LOCALIZATION) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B#B->bool)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(MP_TAC o SPEC `z:B` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_multsys (subring_generated l s) ((s:B->bool) DIFF P)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; IN_IMAGE; IN_ELIM_THM;
               LEFT_IMP_EXISTS_THM; RIGHT_AND_EXISTS_THM; IN_DIFF] THEN
  MAP_EVERY X_GEN_TAC [`q:B#B->bool`; `a:B`; `b:B`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:B`; `b:B`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b:B) IN w` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(b:B = ring_0 l) /\ ring_inv l b IN w` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `~((b:B) IN P)` THEN EXPAND_TAC "P" THEN EXPAND_TAC "n" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC TAUT;
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`subring_generated l (s:B->bool)`; `(s:B->bool) DIFF P`;
                 `a:B`; `b:B`] LOCALEQUIV_MUL_RCANCEL) THEN
  ASM_REWRITE_TAC[IN_DIFF] THEN
  DISCH_THEN(MP_TAC o AP_TERM `g:(B#B->bool)->B`) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    RING_FRACTIONATE_IN_CARRIER; RING_LOCALEQUIV_IN_CARRIER; IN_DIFF]));;

(* A derivation mapping such an s into w maps w into w (quotient rule)       *)
let DERIVATION_DEDEKIND_VALUATION_SUBRING = prove
 (`!k l (h:A->B) D s w.
        derivation (k,l) h (ring_module l) D /\
        s subring_of l /\ dedekind_domain (subring_generated l s) /\
        field_of_fractions (subring_generated l s,l) I /\
        valuation_subring l w /\ ~(w = ring_carrier l) /\ s SUBSET w /\
        (!y. y IN s ==> D y IN w)
        ==> !z. z IN w ==> D z IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->bool`; `w:B->bool`; `z:B`]
    DEDEKIND_VALUATION_SUBRING_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [DERIVATION_RING_MODULE]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `(z:B) IN ring_carrier l /\ (b:B) IN ring_carrier l /\
    (a:B) IN ring_carrier l /\ (b:B) IN w /\ (D:B->B) a IN w /\ D b IN w`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B) z =
    ring_mul l (ring_inv l b) (ring_sub l (D a) (ring_mul l z (D b)))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
      (fun th -> rhs(concl th) = `a:B`)) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `b:B`] FIELD_MUL_LINV) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!r i b d z e:B. ring_mul r i b = ring_1 r
        ==> d = ring_mul r i (ring_sub r (ring_add r (ring_mul r b d)
                                                     (ring_mul r z e))
                                         (ring_mul r z e))`) THEN
    ASM_SIMP_TAC[RING_INV];
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]]);;

(* D(s) lies in w when s is spanned over r by g0 and D(f r), D(g0) do        *)
let DERIVATION_MODULE_SPAN_SUBSET = prove
 (`!k l (h:A->B) D (r:C ring) f s g0 w.
        derivation (k,l) h (ring_module l) D /\
        s subring_of l /\ (!a. a IN ring_carrier r ==> f a IN s) /\
        g0 SUBSET s /\
        module_span r (algebra_module (r,subring_generated l s) f) g0 = s /\
        w subring_of l /\ s SUBSET w /\
        (!a. a IN ring_carrier r ==> D(f a) IN w) /\
        (!y. y IN g0 ==> D y IN w)
        ==> !y. y IN s ==> D y IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->bool`]
    CARRIER_SUBRING_GENERATED_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_span r (algebra_module (r,subring_generated l s) (f:C->B)) g0
    SUBSET {y:B | y IN s /\ (D:B->B) y IN w}`
  MP_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[] THEN SET_TAC[]] THEN
  REWRITE_TAC[algebra_module] THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; CONJUNCT2 SUBRING_GENERATED] THEN
  CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [DERIVATION_RING_MODULE]) THEN
  SUBGOAL_THEN `!y:B. y IN s ==> y IN ring_carrier l /\ y IN w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP;
              CONJUNCT2 SUBRING_GENERATED; IN_ELIM_THM; SUBSET] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    ASM_SIMP_TAC[IN_SUBRING_0];
    FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_0) THEN
    REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0];
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_NEG] THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:B` o MATCH_MP DERIVATION_NEG) THEN
    ASM_SIMP_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP; IN_SUBRING_NEG];
    MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD];
    MAP_EVERY X_GEN_TAC [`a:C`; `y:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[]]);;

(* At a place w containing x and D x, D maps k[x] into w                     *)
let CURVE_DERIVATION_POLY_INTEGRAL = prove
 (`!k l (h:A->B) D w x.
        derivation (k,l) h (ring_module l) D /\ curve_place (k,l) h w /\
        x IN w /\ D x IN w
        ==> !z. z IN ring_carrier
                      (subring_generated l (x INSERT IMAGE h (ring_carrier k)))
                ==> z IN w /\ D z IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`l:B ring`; `{z:B | z IN w /\ (D:B->B) z IN w}`;
                 `(x:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
    SUBRING_GENERATED_MINIMAL) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [DERIVATION_RING_MODULE]) THEN
  SUBGOAL_THEN `!y:B. y IN w ==> y IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NEG; IN_SUBRING_ADD;
               IN_SUBRING_MUL] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_0) THEN
    REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_module (l:B ring)`;
                   `D:B->B`] DERIVATION_1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:B` o MATCH_MP DERIVATION_NEG) THEN
    ASM_SIMP_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP; IN_SUBRING_NEG]]);;

(* The image of a polynomial under a B1 tower map lies in k[x]               *)
let RATFUNC_TOWER_POLY_IMAGE = prove
 (`!k l (h:A->B) x g p.
        field k /\ ring_homomorphism (k,l) h /\ x IN ring_carrier l /\
        ring_homomorphism (fraction_ring(poly_ring k (:1)),l) g /\
        (!c. c IN ring_carrier k
             ==> (g o ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) c = h c) /\
        g(ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) = x /\
        p IN ring_carrier(poly_ring k (:1))
        ==> g(ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} p) IN
            ring_carrier
             (subring_generated l (x INSERT IMAGE h (ring_carrier k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    IMAGE_POLY_EXTEND_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `p:(1->num)->A` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `(:1)`; `h:A->B`; `\v:1. (x:B)`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring (k:A ring) (:1)) y}`;
    `p:(1->num)->A`] POLY_EXTEND_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
    ASM_SIMP_TAC[RATFUNC_BASICS; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ONCE_REWRITE_TAC[one] THEN ASM_REWRITE_TAC[]]);;

(* For l finite separable over k(x), any k-derivation of l maps the          *)
(* valuation ring of w into itself at all but finitely many places w         *)
let CURVE_DERIVATION_ALMOST_INTEGRAL = prove
 (`!k l (h:A->B) x D.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        derivation (k,l) h (ring_module l) D
        ==> FINITE {w | curve_place (k,l) h w /\
                        ~(!z. z IN w ==> D z IN w)}`,
  (* Proof-local copy of INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS (outside this   *)
  (* closure).                                                               *)
  let ffrac = prove
   (`!(r:A ring) (l:B ring) h.
          field_extension(fraction_ring r,l) h /\
          algebraic_extension(fraction_ring r,l) h
          ==> field_of_fractions
               (subring_generated l
                 {x | integral_element (r,l)
                        (h o ring_fractionate r {a | ring_regular r a}) x},
                l) I`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(r,l)
       ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                   RING_MONOMORPHISM_FRACTIONATE];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_CLOSURE_SUBRING) THEN
    REWRITE_TAC[field_of_fractions] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[field_extension];
      REWRITE_TAC[I_DEF; RING_MONOMORPHISM_INCLUSION];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `x:B`]
        FRACTION_RING_INTEGRAL_MULTIPLE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul l ((h:(A#A->bool)->B)
                      (ring_fractionate r {a:A | ring_regular r a} d)) x`;
        `(h:(A#A->bool)->B)
          (ring_fractionate r {a:A | ring_regular r a} d)`] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_ELIM_THM; I_THM] THEN
      REWRITE_TAC[SUBRING_GENERATED] THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[ring_regular]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `l:B ring`;
          `(h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}`;
          `d:A`] INTEGRAL_ELEMENT_IMAGE) THEN
        ASM_REWRITE_TAC[o_THM];
        ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
      MP_TAC(ISPECL [`fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                     `h:(A#A->bool)->B`;
                     `ring_fractionate r {a:A | ring_regular r a} d`]
        RING_MONOMORPHISM_EQ_0) THEN
      MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:(A#A->bool)ring`;
                     `ring_fractionate r {a:A | ring_regular r a}`; `d:A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE] THEN DISCH_TAC THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                     RING_MONOMORPHISM_FRACTIONATE];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `ring_regular r (d:A)` THEN
      ASM_REWRITE_TAC[RING_REGULAR_0] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `field(fraction_ring r:(A#A->bool)ring)` MP_TAC THENL
       [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
      ASM_SMT_TAC[FRACTION_FIELD; INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`] RATFUNC_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
    check (fun th -> rand(concl th) =
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`)) THEN
  SUBGOAL_THEN
   `ring_monomorphism (poly_ring k (:1),l)
     ((g:(((1->num)->A)#((1->num)->A)->bool)->B) o
      ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring (k:A ring) (:1)) y})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `l:B ring`;
                 `g:(((1->num)->A)#((1->num)->A)->bool)->B`]
    INTEGRAL_CLOSURE_FINITELY_GENERATED_SEPARABLE) THEN
  ASM_SIMP_TAC[DEDEKIND_IMP_NOETHERIAN; PID_IMP_INTEGRALLY_CLOSED] THEN
  ABBREV_TAC
   `S = {z:B | integral_element (poly_ring k (:1),l)
                ((g:(((1->num)->A)#((1->num)->A)->bool)->B) o
                 ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring (k:A ring) (:1)) y}) z}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(S:B->bool) subring_of l` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k (:1))
        ==> ((g:(((1->num)->A)#((1->num)->A)->bool)->B) o
             ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring (k:A ring) (:1)) y}) p IN S`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_domain (subring_generated l (S:B->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC DEDEKIND_INTEGRAL_CLOSURE_FINITE THEN
    ASM_REWRITE_TAC[finite_algebra] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                 CARRIER_SUBRING_GENERATED_SUBRING; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_of_fractions (subring_generated l (S:B->bool),l) I`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC ffrac THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `S:B->bool`]
    CARRIER_SUBRING_GENERATED_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[algebra_module;
    finitely_generated_module; RING_ADDITIVE_GROUP] o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                     "finitely_generated_module")) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G0:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [DERIVATION_RING_MODULE]) THEN
  SUBGOAL_THEN `!y:B. y IN S ==> y IN ring_carrier l` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `S:B->bool`] SUBRING_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier l
          ==> FINITE {w | curve_place (k,l) (h:A->B) w /\ ~(y IN w)}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{w | curve_place (k,l) (h:A->B) w /\ ~(x IN w)} UNION
    {w | curve_place (k,l) (h:A->B) w /\ ~((D:B->B) x IN w)} UNION
    UNIONS (IMAGE (\y. {w | curve_place (k,l) (h:A->B) w /\
                            ~((D:B->B) y IN w)}) G0)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNION; FINITE_UNIONS; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_UNION; UNIONS_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `w:B->bool` THEN
  ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(x:B) IN w` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(D:B->B) x IN w` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `D:B->B`; `w:B->bool`;
                 `x:B`] CURVE_DERIVATION_POLY_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k (:1))
        ==> ((g:(((1->num)->A)#((1->num)->A)->bool)->B) o
             ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring (k:A ring) (:1)) y}) p IN w /\
            (D:B->B)
             ((g o ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y}) p) IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC RATFUNC_TOWER_POLY_IMAGE THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:B->bool) SUBSET w` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:B` THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [SYM th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `S:B->bool` &&
                       is_abs(rand(lhs(concl th))))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `l:B ring`;
      `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
       ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y}`;
      `w:B->bool`; `z:B`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET; FORALL_IN_IMAGE]
    THEN DISCH_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `D:B->B`;
    `poly_ring (k:A ring) (:1)`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y}`;
    `S:B->bool`; `G0:B->bool`; `w:B->bool`] DERIVATION_MODULE_SPAN_SUBSET) THEN
  ASM_SIMP_TAC[algebra_module] THEN DISCH_TAC THEN
  MATCH_MP_TAC DERIVATION_DEDEKIND_VALUATION_SUBRING THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `S:B->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Canonical divisors exist                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_HAS_CANONICAL_DIVISOR = prove
 (`!k l (h:A->B).
        perfect_field k /\
        finitely_generated_extension (k,l) h /\
        curve_over (k,l) h
        ==> curve_has_canonical_divisor (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[curve_has_canonical_divisor] THEN
  X_GEN_TAC `om:(B->B)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_SEPARATING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
      THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] field_extension) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION o
   check (fun th -> rand(concl th) = `I:B->B`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    DERIVATION_EXISTS_TRANSCENDENTAL_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `D:B->B`]
    CURVE_DERIVATION_ALMOST_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_module (l:B ring)`;
                 `D:B->B`] KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  ABBREV_TAC `L = kahler_lift (k,l) (h:A->B) (ring_module l) D` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier(FST(kahler_module (k,l) (h:A->B)))
         ==> (L:((B->B)->bool)->B) y IN ring_carrier l) /\
    (!c y. c IN ring_carrier l /\
           y IN group_carrier(FST(kahler_module (k,l) (h:A->B)))
           ==> (L:((B->B)->bool)->B) (SND(kahler_module (k,l) h) c y) =
               ring_mul l c (L y))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                       "module_homomorphism")) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `G = (L:((B->B)->bool)->B) om` THEN
  SUBGOAL_THEN `(G:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> curve_uniformizer l w IN w /\
            (D:B->B)(curve_uniformizer l w) IN ring_carrier l /\
            ~(D(curve_uniformizer l w) = ring_0 l) /\
            curve_kahler_coeff (k,l) h (curve_uniformizer l w) om IN
            ring_carrier l /\
            ~(curve_kahler_coeff (k,l) h (curve_uniformizer l w) om =
              ring_0 l) /\
            curve_kahler_coeff (k,l) h (curve_uniformizer l w)
             (kahler_d (k,l) h x) IN ring_carrier l /\
            ~(G = ring_0 l) /\
            ring_mul l (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om)
             (D(curve_uniformizer l w)) = G /\
            ring_mul l (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                         (kahler_d (k,l) h x))
             (D(curve_uniformizer l w)) = ring_1 l /\
            (x IN w
             ==> &0 <= curve_ord l w (curve_kahler_coeff (k,l) h
                         (curve_uniformizer l w) (kahler_d (k,l) h x)))`
  (LABEL_TAC "pw") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_UNIFORMIZER) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `curve_uniformizer l (w:B->bool)`; `om:(B->B)->bool`]
      CURVE_KAHLER_COEFF_IN_CARRIER) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `curve_uniformizer l (w:B->bool)`;
                   `kahler_d (k,l) (h:A->B) x`]
      CURVE_KAHLER_COEFF_IN_CARRIER) THEN
    ABBREV_TAC `t = curve_uniformizer l (w:B->bool)` THEN
    ABBREV_TAC `c = curve_kahler_coeff (k,l) (h:A->B) t om` THEN
    ABBREV_TAC
     `c' = curve_kahler_coeff (k,l) (h:A->B) t (kahler_d (k,l) h x)` THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [DERIVATION_RING_MODULE] o
      check (fun th -> rand(concl th) = `D:B->B`)) THEN
    SUBGOAL_THEN `(D:B->B) t IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `t:B`; `D:B->B`; `x:B`] CURVE_DERIVATION_CHAIN_RULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `t:B`; `om:(B->B)->bool`]
      CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `kahler_d (k,l) (h:A->B) t IN group_carrier(FST(kahler_module (k,l) h))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        DERIVATION_KAHLER_D) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l c ((D:B->B) t) = G` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN
      FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
        [SYM th]) o check (fun th -> rand(concl th) = `om:(B->B)->bool`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((D:B->B) t = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `ring_mul l c' ((D:B->B) t) = ring_1 l` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN CONV_TAC(RAND_CONV SYM_CONV) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(c:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(om = group_id(FST(kahler_module (k,l) (h:A->B))))` THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `om:(B->B)->bool`)) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                     `SND(kahler_module (k,l) (h:A->B))`] MODULE_0_SMUL) THEN
      REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rhs(concl th) = `G:B`)) THEN
      ASM_SIMP_TAC[FIELD_MUL_EQ_0];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                     `t:B`; `x:B`] CURVE_KAHLER_COEFF_D_INTEGRAL) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `mk_frag (\w. if curve_place (k,l) (h:A->B) w
                 then curve_ord l w (curve_kahler_coeff (k,l) h
                                      (curve_uniformizer l w) om)
                 else &0)` THEN
  SUBGOAL_THEN
   `dest_frag (mk_frag (\w. if curve_place (k,l) (h:A->B) w
                            then curve_ord l w (curve_kahler_coeff (k,l) h
                                                 (curve_uniformizer l w) om)
                            else &0)) =
    (\w. if curve_place (k,l) (h:A->B) w
         then curve_ord l w (curve_kahler_coeff (k,l) h
                              (curve_uniformizer l w) om)
         else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN MATCH_MP_TAC FINITE_SUBSET
       THEN
    EXISTS_TAC
     `{w | curve_place (k,l) (h:A->B) w /\
           ~(!z. z IN w ==> (D:B->B) z IN w)} UNION
      {w | curve_place (k,l) (h:A->B) w /\ ~(x IN w)} UNION
      {w | curve_place (k,l) (h:A->B) w /\ ~((G:B) IN w)} UNION
      {w | curve_place (k,l) (h:A->B) w /\ ~(ring_inv l (G:B) IN w)}` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[FINITE_UNION] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
    X_GEN_TAC `w:B->bool` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[DE_MORGAN_THM; NOT_CLAUSES] THEN STRIP_TAC THEN
    REMOVE_THEN "pw" (MP_TAC o SPEC `w:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `t = curve_uniformizer l (w:B->bool)` THEN
    ABBREV_TAC `c = curve_kahler_coeff (k,l) (h:A->B) t om` THEN
    ABBREV_TAC
     `c' = curve_kahler_coeff (k,l) (h:A->B) t (kahler_d (k,l) h x)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(c':B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ring_mul l c' ((D:B->B) t) = ring_1 l` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN CONV_TAC(RAND_CONV SYM_CONV) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `(D:B->B) t`] CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `c':B`; `(D:B->B) t`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `c:B`; `(D:B->B) t`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `G:B`] CURVE_PLACE_UNIT_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_ORD_1) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "curve_ord"))
          (concl th) && not(is_forall(concl th))))) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
    X_GEN_TAC `w:B->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;
