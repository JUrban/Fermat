(* ========================================================================= *)
(* Diamond pullbacks over every field in which M is invertible, the kernel   *)
(* of a pullback, and two lemmas for the fixed field of the action of        *)
(* Gamma_0(M) on the q-expansion function field of Gamma_H(M).               *)
(*                                                                           *)
(* A pullback over the prime field is carried to every extension field by    *)
(* the coefficient map (DIAMOND_PULLBACK_TRANSPORT); in characteristic l it  *)
(* comes from the action over the integers modulo l, in characteristic 0     *)
(* from the action of Gamma_0(M) on the field over the rationals             *)
(* (FLT/mf_dazlevel.ml), read backwards. So a pullback for the trivial       *)
(* group exists as soon as M is invertible                                   *)
(* (EXISTS_DIAMOND_PULLBACK_MOD_L_BOT_OF_NATCAST_NE_ZERO).                   *)
(*                                                                           *)
(* The kernel of a pullback rho is a subgroup of SL_2(Z) between Gamma_H(M)  *)
(* and its product with +-1, and rho separates its cosets in Gamma_0(M)      *)
(* (DIAMOND_PULLBACK_KERNEL; two counting lemmas for such maps stand before  *)
(* it). FIXED_FIELD_EQ_OF_DEGREE_BOUNDS finds the fixed field of a finite    *)
(* group of automorphisms from bounds on degrees, and                        *)
(* DIAMOND_FIELD_TOWER_BASICS is the tower k(j) in the field of X_0(M) in    *)
(* the field of Gamma_H(M).                                                  *)
(* ========================================================================= *)

let mg_dia_field_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_dia_modl.ml";;
prioritize_int();; prioritize_real();;
prioritize_num();; prioritize_complex();;
needs "FLT/mg_ffk_galbc.ml";;
type_invention_error := true;;

let mg_dia_field_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* A variant of prove without its test on the hypotheses of the result (the  *)
(* theorems that are proved with it have none).                              *)

let mg_dia_field_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ ->
    failwith "mg_dia_field_prove: justification generated wrong theorem";;

(* ------------------------------------------------------------------------- *)
(* The coefficient map of a homomorphism of fields k0 -> k carries the       *)
(* q-expansion function field over k0 into the one over k, and the ratio of  *)
(* two reductions over k0 to the ratio of the reductions over k.             *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_IN_QEXP_FIELD = prove
 (`!(k0:A ring) (k:B ring) (u:A->B) G.
      field k0 /\ field k /\ ring_homomorphism (k0,k) u
      ==> !x. x IN ring_carrier(qexp_function_field_c k0 G)
              ==> laurent_coeffmap (k0,k) u x IN
                  ring_carrier(qexp_function_field_c k G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier (k0:A ring)
        ==> (u:A->B) c IN ring_carrier (k:B ring)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field (k0:A ring)) /\ field(laurent_field (k:B ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `k:B ring`; `u:A->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cmh") THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(laurent_field (k0:A ring))
        ==> laurent_coeffmap (k0,k:B ring) (u:A->B) x IN
            ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [USE_THEN "cmh" (MP_TAC o GEN_REWRITE_RULE I [RING_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:A ring)`;
    `\x. laurent_coeffmap (k0:A ring,k:B ring) u x IN
         ring_carrier
          (subfield_generated (laurent_field k)
            (IMAGE (laurent_const k) (ring_carrier k) UNION
             int_form_ratios_c k G))`;
    `IMAGE (laurent_const (k0:A ring)) (ring_carrier k0) UNION
     int_form_ratios_c k0 G`] SUBFIELD_GENERATED_INDUCT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "cmh" (fun th ->
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
      MATCH_MP RING_HOMOMORPHISM_0 th; MATCH_MP RING_HOMOMORPHISM_1 th;
      MATCH_MP RING_HOMOMORPHISM_NEG th; MATCH_MP RING_HOMOMORPHISM_ADD th;
      MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP FIELD_HOMOMORPHISM_INV
       (CONJ (ASSUME `field(laurent_field (k0:A ring))`) th);
      RING_0_IN_SUBFIELD_GENERATED; RING_1_IN_SUBFIELD_GENERATED;
      RING_NEG_IN_SUBFIELD_GENERATED; RING_ADD_IN_SUBFIELD_GENERATED;
      RING_MUL_IN_SUBFIELD_GENERATED; RING_INV_IN_SUBFIELD_GENERATED]) THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2
   (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
   ASSUME_TAC)) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN REWRITE_TAC[IN_UNION] THENL
   [ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; LAURENT_CONST] THEN
    DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`k0:A ring`; `k:B ring`; `u:A->B`; `G:mat2->bool`]
      LAURENT_COEFFMAP_INT_FORM_RATIOS_C) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

let LAURENT_COEFFMAP_INT_RATIO = prove
 (`!(k0:A ring) (k:B ring) (u:A->B) (p:(1->num)->int) (q:(1->num)->int).
      field k0 /\ field k /\ ring_homomorphism (k0,k) u
      ==> laurent_coeffmap (k0,k) u
            (ring_div (laurent_field k0) (int_series_c k0 p)
                      (int_series_c k0 q)) =
          ring_div (laurent_field k) (int_series_c k p) (int_series_c k q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:A ring`; `k:B ring`; `u:A->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(laurent_field (k0:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:A ring)`; `laurent_field (k:B ring)`;
    `laurent_coeffmap (k0:A ring,k:B ring) u`] FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`int_series_c (k0:A ring) p`; `int_series_c (k0:A ring) q`]) THEN
  ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER; LAURENT_COEFFMAP_INT_SERIES_C]);;

(* The ratio of the reductions of two forms lies in the field, also when     *)
(* the denominator vanishes (the ratio is then 0).                           *)

let INT_RATIO_IN_QEXP_FIELD = prove
 (`!(k:A ring) G w f f' (pf:(1->num)->int) (pg:(1->num)->int).
      field k /\ modular_form w G f /\ modular_form w G f' /\
      is_integral_qexp f pf /\ is_integral_qexp f' pg
      ==> ring_div (laurent_field k) (int_series_c k pf)
                   (int_series_c k pg) IN
          ring_carrier(qexp_function_field_c k G)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `int_series_c (k:A ring) pg = ring_0 (laurent_field k)` THENL
   [ASM_REWRITE_TAC[ring_div; RING_INV_0] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; INT_SERIES_C_IN_CARRIER] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_0_IN_SUBFIELD_GENERATED];
    MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2
     (MP (ISPECL [`k:A ring`; `G:mat2->bool`] QEXP_FIELD_LAURENT_BASICS)
         (ASSUME `field (k:A ring)`)))))) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`w:num`; `f:complex->complex`; `f':complex->complex`;
      `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Transport of a pullback along a homomorphism of fields k0 -> k: each      *)
(* rho0 gm has a unique extension to the field over k that commutes with     *)
(* the coefficient map.                                                      *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULLBACK_TRANSPORT = mg_dia_field_prove
 (`!(k0:A ring) (k:B ring) (u:A->B) M (H:num->bool) rho0.
     field k0 /\ field k /\ ring_homomorphism (k0,k) u /\
     zmod_unit_subgroup M H /\
     (!gm. gm IN congruence_subgroup_0 M
           ==> rho0 gm IN group_carrier
                 (galois_group (k0,qexp_function_field_c k0 (gammaH M H))
                               (laurent_const k0))) /\
     (!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
               ==> rho0 (ring_matrix_mul integer_ring gm gm') =
                   rho0 gm o rho0 gm') /\
     is_diamond_pullback_mod_l k0 M H rho0
     ==> ?rho. (!gm. gm IN congruence_subgroup_0 M
                     ==> rho gm IN group_carrier
                           (galois_group
                             (k,qexp_function_field_c k (gammaH M H))
                             (laurent_const k))) /\
               (!gm gm'. gm IN congruence_subgroup_0 M /\
                gm' IN congruence_subgroup_0 M
                         ==> rho (ring_matrix_mul integer_ring gm gm') =
                             rho gm o rho gm') /\
               is_diamond_pullback_mod_l k M H rho`,
  let gmul = CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP)) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gal0") (CONJUNCTS_THEN2 (LABEL_TAC "mul0")
     (LABEL_TAC "pb0"))))))) THEN
  SUBGOAL_THEN `gammaH M H subgroup_of modular_group` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GAMMAH_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
             ==> ring_matrix_mul integer_ring gm gm' IN
                 congruence_subgroup_0 M`
  (LABEL_TAC "g0mul") THENL
   [MESON_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SUBGROUP_SL2Z]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `k:B ring`; `u:A->B`; `gammaH M H`]
    LAURENT_COEFFMAP_IN_QEXP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cmF") THEN
  SUBGOAL_THEN
   `!gm x0. gm IN congruence_subgroup_0 M /\
            x0 IN ring_carrier
                   (qexp_function_field_c (k0:A ring) (gammaH M H))
            ==> rho0 gm x0 IN
                ring_carrier(qexp_function_field_c k0 (gammaH M H))`
  (LABEL_TAC "perm0") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "gal0" (fun th ->
      MP_TAC(MATCH_MP GALOIS_GROUP_PERMUTES
       (MATCH_MP th (ASSUME `gm IN congruence_subgroup_0 M`)))) THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN congruence_subgroup_0 M
         ==> ?sg. sg IN group_carrier
                    (galois_group
                      (k:B ring,qexp_function_field_c k (gammaH M H))
                      (laurent_const k)) /\
                  !x0. x0 IN ring_carrier
                              (qexp_function_field_c (k0:A ring)
                                                     (gammaH M H))
                       ==> sg (laurent_coeffmap (k0,k) (u:A->B) x0) =
                           laurent_coeffmap (k0,k) u (rho0 gm x0)`
  (LABEL_TAC "exi") THENL
   [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:A ring`; `k:B ring`; `u:A->B`; `gammaH M H`;
      `(rho0:mat2->(((1->num)->A)#((1->num)->A)->bool)->
             (((1->num)->A)#((1->num)->A)->bool)) gm`]
     EXISTS_UNIQUE_ALGEQUIV_QEXP_FIELD_COEFFMAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm sg sg'.
        gm IN congruence_subgroup_0 M /\
        sg IN group_carrier
               (galois_group (k:B ring,qexp_function_field_c k (gammaH M H))
                             (laurent_const k)) /\
        sg' IN group_carrier
                (galois_group (k,qexp_function_field_c k (gammaH M H))
                              (laurent_const k)) /\
        (!x0. x0 IN ring_carrier
                     (qexp_function_field_c (k0:A ring) (gammaH M H))
              ==> sg (laurent_coeffmap (k0,k) (u:A->B) x0) =
                  laurent_coeffmap (k0,k) u (rho0 gm x0)) /\
        (!x0. x0 IN ring_carrier(qexp_function_field_c k0 (gammaH M H))
              ==> sg' (laurent_coeffmap (k0,k) u x0) =
                  laurent_coeffmap (k0,k) u (rho0 gm x0))
        ==> sg = sg'`
  (LABEL_TAC "uniq") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k0:A ring`; `k:B ring`; `u:A->B`; `gammaH M H`;
      `(rho0:mat2->(((1->num)->A)#((1->num)->A)->bool)->
             (((1->num)->A)#((1->num)->A)->bool)) gm`]
     EXISTS_UNIQUE_ALGEQUIV_QEXP_FIELD_COEFFMAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "exi" (X_CHOOSE_THEN
    `rho:mat2->(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)` (LABEL_TAC "rho") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC
   `rho:mat2->(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`gm:mat2`; `gm':mat2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(rho:mat2->(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)) gm o rho gm' IN
      group_carrier
       (galois_group (k:B ring,qexp_function_field_c k (gammaH M H))
                     (laurent_const k))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`galois_group (k:B ring,qexp_function_field_c k (gammaH M H))
                      (laurent_const k)`;
        `(rho:mat2->(((1->num)->B)#((1->num)->B)->bool)->
              (((1->num)->B)#((1->num)->B)->bool)) gm`;
        `(rho:mat2->(((1->num)->B)#((1->num)->B)->bool)->
              (((1->num)->B)#((1->num)->B)->bool)) gm'`] GROUP_MUL) THEN
      REWRITE_TAC[gmul] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "uniq" MATCH_MP_TAC THEN
    EXISTS_TAC `ring_matrix_mul integer_ring (gm:mat2) (gm':mat2)` THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  REWRITE_TAC[IS_DIAMOND_PULLBACK_MOD_L] THEN
  MAP_EVERY X_GEN_TAC
   [`gm:mat2`; `w:num`; `f:complex->complex`; `f':complex->complex`;
    `f1:complex->complex`; `g1:complex->complex`; `pf:(1->num)->int`;
    `pg:(1->num)->int`; `pf1:(1->num)->int`; `pg1:(1->num)->int`;
    `x:((1->num)->B)#((1->num)->B)->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  SUBGOAL_THEN
   `~(int_series_c (k0:A ring) pg = ring_0 (laurent_field k0))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(int_series_c (k:B ring) pg = ring_0 (laurent_field k))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k0:A ring`; `k:B ring`; `u:A->B`; `pg:(1->num)->int`]
      LAURENT_COEFFMAP_INT_SERIES_C) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field (k0:A ring)) (int_series_c k0 pf1)
             (int_series_c k0 pg1) IN
    ring_carrier(qexp_function_field_c k0 (gammaH M H))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_RATIO_IN_QEXP_FIELD THEN
    MAP_EVERY EXISTS_TAC
     [`w:num`; `f1:complex->complex`; `g1:complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field (k:B ring)) (int_series_c k pf1)
             (int_series_c k pg1) =
    laurent_coeffmap (k0:A ring,k) (u:A->B)
     (ring_div (laurent_field k0) (int_series_c k0 pf1)
               (int_series_c k0 pg1))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_COEFFMAP_INT_RATIO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "pb0" (MP_TAC o SPECL
   [`gm:mat2`; `w:num`; `f:complex->complex`; `f':complex->complex`;
    `f1:complex->complex`; `g1:complex->complex`; `pf:(1->num)->int`;
    `pg:(1->num)->int`; `pf1:(1->num)->int`; `pg1:(1->num)->int`;
    `ring_div (laurent_field (k0:A ring)) (int_series_c k0 pf1)
              (int_series_c k0 pg1)`] o
   GEN_REWRITE_RULE I [IS_DIAMOND_PULLBACK_MOD_L]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_INT_RATIO THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 0. The action rho0 of Gamma_0(M) on the field of           *)
(* Gamma_H(M) sends the ratio of the reductions of f, g to that of f|gm,     *)
(* g|gm; it is trivial on Gamma_H(M), which contains the commutators of      *)
(* Gamma_0(M), so gm |-> rho0 (gm^-1) is again multiplicative, and it is a   *)
(* pullback.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_COMMUTATOR_IN_GAMMAH = prove
 (`!M (H:num->bool) P Q.
      zmod_unit_subgroup M H /\ P IN congruence_subgroup_0 M /\
          Q IN congruence_subgroup_0 M
      ==> ring_matrix_mul integer_ring (ring_matrix_mul integer_ring P Q)
          (mat2_adj (ring_matrix_mul integer_ring Q P)) IN gammaH M H /\
          ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring P Q)
               (mat2_adj (ring_matrix_mul integer_ring Q P)))
                   (ring_matrix_mul integer_ring Q P) =
                       ring_matrix_mul integer_ring P Q`,
  let matlem = prove
   (`!(P:mat2) R. ring_matrix_det integer_ring R = &1
           ==> ring_matrix_mul integer_ring
               (ring_matrix_mul integer_ring P (mat2_adj R)) R = P`,
    REWRITE_TAC[FORALL_MAT2; mat2_adj; INTEGER_MATRIX_MUL_MAT2;
                INTEGER_MATRIX_DET_MAT2; MAT2_EQ] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring P Q IN congruence_subgroup_0 M /\
       ring_matrix_mul integer_ring Q P IN congruence_subgroup_0 M /\
    ring_matrix_mul integer_ring Q P IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SUBGROUP_SL2Z;
                  GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMA1_SUBSET_GAMMAH) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GAMMA0_MUL_ADJ_GAMMA1 THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`M:num`; `P:mat2`; `Q:mat2`] MAT2_D_MUL_GAMMA0) THEN
    MP_TAC(SPECL [`M:num`; `Q:mat2`; `P:mat2`] MAT2_D_MUL_GAMMA0) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`(ring_matrix_mul integer_ring (P:mat2) (Q:mat2))$2$2`,`x:int`)
    THEN
    SPEC_TAC(`(ring_matrix_mul integer_ring (Q:mat2) (P:mat2))$2$2`,`y:int`)
    THEN
    SPEC_TAC(`(P:mat2)$2$2`,`p:int`) THEN SPEC_TAC(`(Q:mat2)$2$2`,`q:int`) THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC matlem THEN ASM_SIMP_TAC[SL2Z_DET]]);;

let DIAMOND_PULLBACK_CHAR_ZERO = mg_dia_field_prove
 (`!(k:A ring) M (H:num->bool).
     field k /\ ring_char k = 0 /\ ~(M = 0) /\ zmod_unit_subgroup M H
     ==> ?rho. (!gm. gm IN congruence_subgroup_0 M
                     ==> rho gm IN group_carrier
                           (galois_group
                             (k,qexp_function_field_c k (gammaH M H))
                             (laurent_const k))) /\
               (!gm gm'. gm IN congruence_subgroup_0 M /\
                gm' IN congruence_subgroup_0 M
                         ==> rho (ring_matrix_mul integer_ring gm gm') =
                             rho gm o rho gm') /\
               is_diamond_pullback_mod_l k M H rho`,
  let back_tac t =
    TRANS_TAC EQ_TRANS t THEN CONJ_TAC THENL
     [MATCH_MP_TAC SLASH_UHP_EQ THEN
      ASM_SIMP_TAC[MAT2_DET_ADJ; SL2Z_DET] THEN CONV_TAC INT_REDUCE_CONV;
      ASM_SIMP_TAC[SLASH_SLASH_ADJ]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num (k:A ring) M = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!gm. gm IN congruence_subgroup_0 M
     ==> mat2_adj gm IN congruence_subgroup_0 M /\
         gm IN group_carrier modular_group) /\
    (!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
              ==> ring_matrix_mul integer_ring gm gm' IN
                  congruence_subgroup_0 M)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_SL2Z
           (SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0)) THEN
    MESON_TAC[GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `H:num->bool`]
   EXISTS_MONOID_HOM_GAMMA0_ALG_EQUIV_QEXP_FUNCTION_FIELD_C_GAMMAH_OF_CHAR_ZERO
   ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `rho0:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "gal0") (CONJUNCTS_THEN2 (LABEL_TAC "comp0")
    (CONJUNCTS_THEN2 (LABEL_TAC "fixH") (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "fwd"))))))) THEN
  SUBGOAL_THEN
   `!gm x. gm IN congruence_subgroup_0 M
           ==> (x IN ring_carrier
                      (qexp_function_field_c (k:A ring) (gammaH M H))
                ==> rho0 gm x IN
                    ring_carrier(qexp_function_field_c k (gammaH M H))) /\
               (~(x IN ring_carrier(qexp_function_field_c k (gammaH M H)))
                ==> rho0 gm x = x)`
  (LABEL_TAC "perm0") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "gal0" (fun th ->
      MP_TAC(MATCH_MP GALOIS_GROUP_PERMUTES
       (MATCH_MP th (ASSUME `gm IN congruence_subgroup_0 M`)))) THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th] THEN MP_TAC th) THEN
    REWRITE_TAC[permutes] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P Q x. P IN congruence_subgroup_0 M /\ Q IN congruence_subgroup_0 M /\
            x IN ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H))
            ==> (rho0:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                      (((1->num)->A)#((1->num)->A)->bool))
                (ring_matrix_mul integer_ring P Q) x =
                rho0 (ring_matrix_mul integer_ring Q P) x`
  (LABEL_TAC "comm") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `H:num->bool`; `P:mat2`; `Q:mat2`]
      GAMMA0_COMMUTATOR_IN_GAMMAH) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [SYM th])) THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring (ring_matrix_mul integer_ring P Q)
         (mat2_adj (ring_matrix_mul integer_ring Q P)) IN
             congruence_subgroup_0 M /\
      ring_matrix_mul integer_ring Q P IN congruence_subgroup_0 M`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SUBSET_GAMMA0) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "comp0" (MP_TAC o SPECL
     [`ring_matrix_mul integer_ring (ring_matrix_mul integer_ring P Q)
      (mat2_adj (ring_matrix_mul integer_ring Q P))`;
      `ring_matrix_mul integer_ring (Q:mat2) (P:mat2)`;
      `x:((1->num)->A)#((1->num)->A)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "fixH" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\gm. (rho0:mat2->(((1->num)->A)#((1->num)->A)->bool)->
               (((1->num)->A)#((1->num)->A)->bool)) (mat2_adj gm)` THEN
  REWRITE_TAC[IS_DIAMOND_PULLBACK_MOD_L] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`gm:mat2`; `gm':mat2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `mat2_adj gm IN congruence_subgroup_0 M /\
         mat2_adj gm' IN congruence_subgroup_0 M`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring (mat2_adj gm') (mat2_adj gm) IN
        congruence_subgroup_0 M`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    REWRITE_TAC[o_THM; MAT2_ADJ_MUL] THEN
    X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_CASES_TAC
     `(x:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H))`
    THENL
     [USE_THEN "comm" (MP_TAC o SPECL
       [`mat2_adj gm'`; `mat2_adj gm`;
        `x:((1->num)->A)#((1->num)->A)->bool`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "comp0" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`gm:mat2`; `w:num`; `f:complex->complex`; `f':complex->complex`;
    `f1:complex->complex`; `g1:complex->complex`; `pf:(1->num)->int`;
    `pg:(1->num)->int`; `pf1:(1->num)->int`; `pg1:(1->num)->int`;
    `x:((1->num)->A)#((1->num)->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  SUBGOAL_THEN
   `~(int_series_c (k:A ring) pg1 = ring_0 (laurent_field k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`; `gm:mat2`; `w:num`;
      `f':complex->complex`; `pg:(1->num)->int`; `0`;
      `g1:complex->complex`; `pg1:(1->num)->int`]
     DIAMOND_SLASH_REDUCTION_ZERO_IFF) THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `gm IN group_carrier modular_group /\
      mat2_adj gm IN congruence_subgroup_0 M` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN upper_halfplane
         ==> (f:complex->complex) z =
             Cx(&1) * modular_slash (&w) (mat2_adj gm) f1 z) /\
    (!z. z IN upper_halfplane
         ==> (f':complex->complex) z =
             Cx(&1) * modular_slash (&w) (mat2_adj gm) g1 z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_LID] THEN CONJ_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THENL
     [back_tac `modular_slash (&w) (mat2_adj gm)
      (modular_slash (&w) gm (f:complex->complex)) z`;
      back_tac
       `modular_slash (&w) (mat2_adj gm)
           (modular_slash (&w) gm (f':complex->complex)) z`];
    ALL_TAC] THEN
  USE_THEN "fwd" (MP_TAC o SPECL
   [`mat2_adj gm`; `w:num`; `f1:complex->complex`; `g1:complex->complex`;
    `f:complex->complex`; `f':complex->complex`; `pf1:(1->num)->int`;
    `pg1:(1->num)->int`; `pf:(1->num)->int`; `pg:(1->num)->int`;
    `Cx(&1)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A pullback for the trivial group over every field in which M is           *)
(* invertible: in characteristic 0 by the theorem above, in characteristic   *)
(* l by transport from the integers modulo l.                                *)
(* ------------------------------------------------------------------------- *)

let EXISTS_DIAMOND_PULLBACK_MOD_L_BOT_OF_NATCAST_NE_ZERO =
 mg_dia_field_prove
 (`!(k:A ring) M.
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k)
     ==> ?rho. (!gm. gm IN congruence_subgroup_0 M
                     ==> rho gm IN group_carrier
                           (galois_group
                             (k,qexp_function_field_c k (gammaH M {1}))
                             (laurent_const k))) /\
               (!gm gm'. gm IN congruence_subgroup_0 M /\
                gm' IN congruence_subgroup_0 M
                         ==> rho (ring_matrix_mul integer_ring gm gm') =
                             rho gm o rho gm') /\
               is_diamond_pullback_mod_l k M {1} rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `ring_char (k:A ring) = 0` THENL
   [MATCH_MP_TAC DIAMOND_PULLBACK_CHAR_ZERO THEN
    ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime(ring_char (k:A ring)) /\ ~(ring_char k divides M)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
      ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ring_char (k:A ring)`; `M:num`; `{1}`]
    EXISTS_MONOIDHOM_GAMMA0_ALGEQUIV_QEXP_FIELD_ZMOD) THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `rho0:mat2->(((1->num)->int)#((1->num)->int)->bool)->
         (((1->num)->int)#((1->num)->int)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
       (K ALL_TAC)))))) THEN
  MATCH_MP_TAC(ISPECL
   [`integer_mod_ring (ring_char (k:A ring))`; `k:A ring`;
    `ring_of_int (k:A ring)`; `M:num`; `{1}`;
    `rho0:mat2->(((1->num)->int)#((1->num)->int)->bool)->
          (((1->num)->int)#((1->num)->int)->bool)`]
   DIAMOND_PULLBACK_TRANSPORT) THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; FIELD_INTEGER_MOD_RING;
                  RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Two counting lemmas for a map r on a subgroup G0 of SL_2(Z) that is       *)
(* constant on the cosets of a subgroup G1 and separates them: the image of  *)
(* r is finite, and the index of G1 is at most the index of G0 times the     *)
(* number of values of r (an injection of the cosets of G1 into the pairs    *)
(* of a coset of G0 and a value of r).                                       *)
(* ------------------------------------------------------------------------- *)

let FINITE_IMAGE_OF_SL2Z_COSETS = prove
 (`!G0 G1 (r:mat2->B).
      G1 subgroup_of modular_group /\ G0 SUBSET group_carrier modular_group /\
      FINITE(group_cosets modular_group G1) /\
      (!h t. h IN G1 /\ ring_matrix_mul integer_ring h t IN G0
       ==> r (ring_matrix_mul integer_ring h t) = r t)
      ==> FINITE(IMAGE r G0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\c. (r:mat2->B) (sl2z_coset_rep G1 c))
       (group_cosets modular_group G1)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `right_coset modular_group G1 x` THEN
  SUBGOAL_THEN `x IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[IN_GROUP_COSETS] THEN ASM_MESON_TAC[]] THEN
  MP_TAC(SPECL [`G1:mat2->bool`; `x:mat2`] SL2Z_COSET_REP_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`sl2z_coset_rep G1 (right_coset modular_group G1 x)`,`t:mat2`) THEN
  X_GEN_TAC `t:mat2` THEN
  DISCH_THEN(X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let SL2Z_INDEX_LE_INDEX_MUL_CARD_IMAGE = prove
 (`!G0 G1 (r:mat2->B).
      G0 subgroup_of modular_group /\ G1 subgroup_of modular_group /\
      FINITE(group_cosets modular_group G0) /\
          FINITE(group_cosets modular_group G1) /\
      FINITE(IMAGE r G0) /\
      (!x y. x IN G0 /\ y IN G0 /\ r x = r y
             ==> ring_matrix_mul integer_ring x (mat2_adj y) IN G1)
      ==> CARD (group_cosets modular_group G1) <=
          CARD (group_cosets modular_group G0) * CARD(IMAGE r G0)`,
  let matlem1 = prove
   (`!(P:mat2) R. ring_matrix_det integer_ring R = &1
           ==> ring_matrix_mul integer_ring (ring_matrix_mul integer_ring P R)
               (mat2_adj R) = P`,
    REWRITE_TAC[FORALL_MAT2; mat2_adj; INTEGER_MATRIX_MUL_MAT2;
                INTEGER_MATRIX_DET_MAT2; MAT2_EQ] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING)
  and matlem2 = prove
   (`!(P:mat2) Q R. ring_matrix_det integer_ring R = &1
             ==> ring_matrix_mul integer_ring
                 (ring_matrix_mul integer_ring P (mat2_adj R))
                          (mat2_adj
                           (ring_matrix_mul integer_ring Q (mat2_adj R))) =
                 ring_matrix_mul integer_ring P (mat2_adj Q)`,
    REWRITE_TAC[FORALL_MAT2; mat2_adj; INTEGER_MATRIX_MUL_MAT2;
                INTEGER_MATRIX_DET_MAT2; MAT2_EQ] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING) in
  let replem = prove
   (`!G0 s. G0 subgroup_of modular_group /\ s IN group_carrier modular_group
            ==> sl2z_coset_rep G0 (right_coset modular_group G0 s) IN
                group_carrier modular_group /\
                ring_matrix_mul integer_ring s
                 (mat2_adj
                   (sl2z_coset_rep G0 (right_coset modular_group G0 s))) IN
                       G0`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SL2Z_COSET_REP_COSET) THEN
    SPEC_TAC(`sl2z_coset_rep G0 (right_coset modular_group G0 s)`,`t:mat2`)
    THEN
    GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h:mat2` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    ASM_SIMP_TAC[matlem1; SL2Z_DET]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sep")))))) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?emb. (!c. c IN group_cosets modular_group G1
               ==> emb c IN
                   group_cosets modular_group G0 CROSS IMAGE (r:mat2->B) G0) /\
          (!c c'. c IN group_cosets modular_group G1 /\
           c' IN group_cosets modular_group G1 /\
                  emb c = emb c'
                  ==> c = c')`
  (X_CHOOSE_THEN `emb:(mat2->bool)->(mat2->bool)#B` STRIP_ASSUME_TAC)
  THENL
   [EXISTS_TAC
     `\c. (right_coset modular_group G0 (sl2z_coset_rep G1 c),
           (r:mat2->B)
            (ring_matrix_mul integer_ring (sl2z_coset_rep G1 c)
              (mat2_adj
                (sl2z_coset_rep G0
                  (right_coset modular_group G0 (sl2z_coset_rep G1 c))))))`
                  THEN
    REWRITE_TAC[IN_CROSS; PAIR_EQ] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:mat2->bool` THEN
      DISCH_THEN(MP_TAC o MATCH_MP SL2Z_COSET_REP) THEN
      SPEC_TAC(`sl2z_coset_rep G1 c`,`s:mat2`) THEN X_GEN_TAC `s:mat2` THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_GROUP_COSETS] THEN EXISTS_TAC `s:mat2` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[replem]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:mat2->bool`; `c':mat2->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP SL2Z_COSET_REP)
     (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP SL2Z_COSET_REP) MP_TAC)) THEN
    SPEC_TAC(`sl2z_coset_rep G1 c'`,`s':mat2`) THEN
    SPEC_TAC(`sl2z_coset_rep G1 c`,`s:mat2`) THEN
    MAP_EVERY X_GEN_TAC [`s:mat2`; `s':mat2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2")) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_SIMP_TAC[SL2Z_COSET_EQ] THEN
    MP_TAC(SPECL [`G0:mat2->bool`; `s:mat2`] replem) THEN
    MP_TAC(SPECL [`G0:mat2->bool`; `s':mat2`] replem) THEN
    REMOVE_THEN "e2" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`sl2z_coset_rep G0 (right_coset modular_group G0 s')`,`t:mat2`)
    THEN
    X_GEN_TAC `t:mat2` THEN REPEAT STRIP_TAC THEN
    REMOVE_THEN "sep" (MP_TAC o SPECL
     [`ring_matrix_mul integer_ring (s:mat2) (mat2_adj t)`; `ring_matrix_mul
      integer_ring (s':mat2) (mat2_adj t)`]) THEN
    ASM_SIMP_TAC[matlem2; SL2Z_DET];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD(IMAGE (emb:(mat2->bool)->(mat2->bool)#B)
         (group_cosets modular_group G1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GSYM CARD_CROSS] THEN MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_CROSS] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of a pullback rho: a subgroup of SL_2(Z) between Gamma_H(M)    *)
(* and its product with +-1, and rho separates its cosets in Gamma_0(M).     *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULLBACK_KERNEL = prove
 (`!(k:A ring) M (H:num->bool) rho.
     field k /\ ~(M = 0) /\ zmod_unit_subgroup M H /\
     (!gm. gm IN congruence_subgroup_0 M
           ==> rho gm IN group_carrier
                 (galois_group (k,qexp_function_field_c k (gammaH M H))
                               (laurent_const k))) /\
     (!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
               ==> rho (ring_matrix_mul integer_ring gm gm') =
                   rho gm o rho gm') /\
     is_diamond_pullback_mod_l k M H rho
     ==> rho (ring_matrix_1 integer_ring) = I /\
         {gm | gm IN congruence_subgroup_0 M /\ rho gm = I} subgroup_of
             modular_group /\
         gammaH M H SUBSET
             {gm | gm IN congruence_subgroup_0 M /\ rho gm = I} /\
         (!x. x IN {gm | gm IN congruence_subgroup_0 M /\ rho gm = I}
              ==> x IN gammaH M H \/ mat2_neg x IN gammaH M H) /\
         (!x y. x IN congruence_subgroup_0 M /\ y IN congruence_subgroup_0 M /\
          rho x = rho y
                ==> ring_matrix_mul integer_ring x (mat2_adj y) IN
                    {gm | gm IN congruence_subgroup_0 M /\ rho gm = I}) /\
         (!h t. h IN {gm | gm IN congruence_subgroup_0 M /\ rho gm = I} /\
                ring_matrix_mul integer_ring h t IN congruence_subgroup_0 M
                ==> rho (ring_matrix_mul integer_ring h t) = rho t)`,
  let dneg = prove
   (`!x. (mat2_neg x)$2$2 = -- (x$2$2)`,
    REWRITE_TAC[FORALL_MAT2; mat2_neg; RING_MAT2_COMPONENT])
  and matlem = prove
   (`!P (R:mat2). ring_matrix_det integer_ring P = &1
           ==> ring_matrix_mul integer_ring (mat2_adj P)
               (ring_matrix_mul integer_ring P R) = R`,
    REWRITE_TAC[FORALL_MAT2; mat2_adj; INTEGER_MATRIX_MUL_MAT2;
                INTEGER_MATRIX_DET_MAT2; MAT2_EQ] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gal")
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "pb")))))) THEN
  SUBGOAL_THEN
   `ring_matrix_1 integer_ring IN congruence_subgroup_0 M /\
    (!gm. gm IN congruence_subgroup_0 M
     ==> mat2_adj gm IN congruence_subgroup_0 M /\
         gm IN group_carrier modular_group) /\
    (!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
              ==> ring_matrix_mul integer_ring gm gm' IN
                  congruence_subgroup_0 M)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_SL2Z
           (SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0)) THEN
    MESON_TAC[GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)) (ring_matrix_1 integer_ring) = I`
  (LABEL_TAC "one") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`;
           `(ring_matrix_1 integer_ring:mat2)`]
     DIAMOND_PULLBACK_EQ_I) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `1` THEN
    REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[zmod_unit_subgroup];
      DISJ1_TAC THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  USE_THEN "one" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GAMMA0_IN_SL2Z];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:mat2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rx")) THEN
    SUBGOAL_THEN `mat2_adj x IN congruence_subgroup_0 M /\
        x IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`mat2_adj x`; `x:mat2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring (mat2_adj x) x =
        ring_matrix_1 integer_ring` SUBST1_TAC THENL
     [MATCH_MP_TAC MAT2_MUL_ADJ_LEFT THEN ASM_SIMP_TAC[SL2Z_DET];
      ALL_TAC] THEN
    USE_THEN "one" SUBST1_TAC THEN USE_THEN "rx" SUBST1_TAC THEN
    REWRITE_TAC[I_O_ID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:mat2`; `y:mat2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rx"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ry"))) THEN
    USE_THEN "mul" (MP_TAC o SPECL [`x:mat2`; `y:mat2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "rx" SUBST1_TAC THEN USE_THEN "ry" SUBST1_TAC THEN
    REWRITE_TAC[I_O_ID] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[gammaH; IN_ELIM_THM] THEN X_GEN_TAC `x:mat2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`; `x:mat2`]
     DIAMOND_PULLBACK_EQ_I) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:mat2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`; `x:mat2`]
     DIAMOND_PULLBACK_APPLY_EQ_ONE_IFF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:num`
     (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC)) THENL
     [DISJ1_TAC THEN REWRITE_TAC[gammaH; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN REWRITE_TAC[gammaH; IN_ELIM_THM; dneg] THEN
      ASM_SIMP_TAC[GAMMA0_NEG] THEN EXISTS_TAC `h:num` THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
      CONV_TAC INTEGER_RULE];
    MAP_EVERY X_GEN_TAC [`x:mat2`; `y:mat2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rxy"))) THEN
    SUBGOAL_THEN `mat2_adj y IN congruence_subgroup_0 M /\
        y IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`x:mat2`; `mat2_adj y`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "rxy" SUBST1_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL [`y:mat2`; `mat2_adj y`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring y (mat2_adj y) =
        ring_matrix_1 integer_ring` SUBST1_TAC THENL
     [MATCH_MP_TAC MAT2_MUL_ADJ_RIGHT THEN ASM_SIMP_TAC[SL2Z_DET];
      USE_THEN "one" ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`h:mat2`; `t:mat2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rh")) ASSUME_TAC) THEN
    SUBGOAL_THEN `mat2_adj h IN congruence_subgroup_0 M /\
        h IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `t IN congruence_subgroup_0 M` ASSUME_TAC THENL
     [SUBGOAL_THEN `(t:mat2) =
      ring_matrix_mul integer_ring (mat2_adj h)
          (ring_matrix_mul integer_ring h t)` SUBST1_TAC
      THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC matlem THEN
        ASM_SIMP_TAC[SL2Z_DET];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`h:mat2`; `t:mat2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "rh" SUBST1_TAC THEN REWRITE_TAC[I_O_ID]]);;

(* ------------------------------------------------------------------------- *)
(* A fixed field from degree bounds. Inside a field L let K_J, K_X, K_F be   *)
(* the subfields generated by sJ, sX, sF with K_J in K_X in K_F, and let Gr  *)
(* be a finite group of automorphisms of K_F that fixes K_X. If              *)
(* [K_F : K_J] <= i1 <= i0 |Gr| and i0 <= [K_X : K_J] then K_X is the fixed  *)
(* field of Gr (Artin's theorem and the multiplicativity of degrees).        *)
(* ------------------------------------------------------------------------- *)

let FIXED_FIELD_EQ_OF_DEGREE_BOUNDS = prove
 (`!(L:A ring) sJ sX sF Gr p0 i0 i1.
     field L /\
     sJ SUBSET ring_carrier(subfield_generated L sX) /\
     ring_carrier(subfield_generated L sX) SUBSET
     ring_carrier(subfield_generated L sF) /\
     FINITE Gr /\
     Gr subgroup_of symmetric_group(ring_carrier(subfield_generated L sF)) /\
     (!f. f IN Gr ==> ring_automorphism (subfield_generated L sF) f) /\
     (!f x. f IN Gr /\ x IN ring_carrier(subfield_generated L sX)
            ==> f x = x) /\
     finite_extension
      (subfield_generated (subfield_generated L sF) sJ,
       subfield_generated L sF) I /\
     extension_degree
      (subfield_generated (subfield_generated L sF) sJ,
       subfield_generated L sF) I <= i1 /\
     extension_degree
      (subfield_generated (subfield_generated L sX) sJ,
       subfield_generated L sX) I = p0 /\
     i1 <= i0 * CARD Gr /\ i0 <= p0
     ==> fixed_field (subfield_generated L sF) Gr =
         ring_carrier(subfield_generated L sX) /\
         galois_extension
          (subfield_generated (subfield_generated L sF)
             (fixed_field (subfield_generated L sF) Gr),
           subfield_generated L sF) I /\
         group_carrier
          (galois_group
            (subfield_generated (subfield_generated L sF)
               (fixed_field (subfield_generated L sF) Gr),
             subfield_generated L sF) I) = Gr`,
  let arithlem = prove
   (`!c a p0 b n i1 i0.
        a = p0 * b /\ b = c * n /\ a <= i1 /\ i1 <= i0 * n /\ i0 <= p0 /\
        ~(a = 0)
        ==> c = 1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `~(p0 = 0) /\ ~(c = 0) /\ ~(n = 0)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(p0 * c * n = 0)` THEN
      REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `p0 * c * n <= p0 * 1 * n` MP_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN
      TRANS_TAC LE_TRANS `i1:num` THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC LE_TRANS `i0 * n:num` THEN
      ASM_REWRITE_TAC[LE_MULT_RCANCEL];
      ASM_REWRITE_TAC[LE_MULT_LCANCEL; LE_MULT_RCANCEL] THEN
      ASM_ARITH_TAC]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(subfield_generated (L:A ring) sF)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (L:A ring) sF`; `Gr:(A->A)->bool`]
    ARTIN_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `fixed_field (subfield_generated (L:A ring) sF) Gr subfield_of
    subfield_generated L sF`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
    ASM_SIMP_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (L:A ring) sX) SUBSET
    fixed_field (subfield_generated L sF) Gr`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_FIXED_FIELD] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_carrier(subfield_generated (L:A ring) sX) SUBSET
        ring_carrier(subfield_generated L sF)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated (L:A ring) sF) sJ =
    subfield_generated L sJ`
  (LABEL_TAC "e1") THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(subfield_generated (L:A ring) sX)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated (L:A ring) sX) sJ =
    subfield_generated L sJ`
  (LABEL_TAC "e2") THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated (L:A ring) sF)
      (fixed_field (subfield_generated L sF) Gr) =
    subfield_generated L (fixed_field (subfield_generated L sF) Gr)`
  (LABEL_TAC "e3") THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier
     (subfield_generated (L:A ring)
       (fixed_field (subfield_generated L sF) Gr)) =
    fixed_field (subfield_generated L sF) Gr`
  (LABEL_TAC "cF") THENL
   [USE_THEN "e3" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (L:A ring) sJ) SUBSET
    ring_carrier(subfield_generated L sX)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated (L:A ring) sJ,subfield_generated L sX) I = p0`
  ASSUME_TAC THENL
   [USE_THEN "e2" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated (L:A ring) sJ,subfield_generated L sF) I <= i1`
  ASSUME_TAC THENL
   [USE_THEN "e1" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated (L:A ring) sJ,subfield_generated L sF) I`
  ASSUME_TAC THENL
   [USE_THEN "e1" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated (L:A ring)
        (fixed_field (subfield_generated L sF) Gr),
      subfield_generated L sF) I = CARD(Gr:(A->A)->bool)`
  ASSUME_TAC THENL
   [USE_THEN "e3" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(extension_degree
       (subfield_generated (L:A ring) sJ,subfield_generated L sF) I = 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:A ring`; `sJ:A->bool`; `sF:A->bool`]
      FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `ring_carrier(subfield_generated (L:A ring) sX)` THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`I:A->A`; `subfield_generated (L:A ring) sJ`;
      `subfield_generated (L:A ring) sF`] EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated (L:A ring) sX,
      subfield_generated L (fixed_field (subfield_generated L sF) Gr)) I =
    1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC arithlem THEN
    MAP_EVERY EXISTS_TAC
     [`extension_degree
        (subfield_generated (L:A ring) sJ,subfield_generated L sF) I`;
      `p0:num`;
      `extension_degree
        (subfield_generated (L:A ring) sX,subfield_generated L sF) I`;
      `CARD(Gr:(A->A)->bool)`; `i1:num`; `i0:num`] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`L:A ring`; `sJ:A->bool`; `sX:A->bool`; `sF:A->bool`]
        EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`L:A ring`; `sX:A->bool`;
        `fixed_field (subfield_generated (L:A ring) sF) Gr`; `sF:A->bool`]
        EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) sX`;
    `subfield_generated (L:A ring)
       (fixed_field (subfield_generated L sF) Gr)`]
   EXTENSION_DEGREE_EQ_1) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[IMAGE_I] THEN USE_THEN "cF" SUBST1_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The tower k(j) in the field of X_0(M) in the field of Gamma_H(M).         *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_FIELD_TOWER_BASICS = mg_dia_field_prove
 (`!(k:A ring) M (H:num->bool).
     field k /\ ~(M = 0) /\ zmod_unit_subgroup M H
     ==> field(laurent_field k) /\
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)) SUBSET
         ring_carrier(x0_function_field_full k M) /\
         ring_carrier(x0_function_field_full k M) SUBSET
         ring_carrier(qexp_function_field_c k (gammaH M H)) /\
         modular_jq k IN ring_carrier(qexp_function_field_c k (gammaH M H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(MATCH_MP LAURENT_FIELD (ASSUME `field (k:A ring)`)))
  THEN
  STRIP_ASSUME_TAC(MATCH_MP LAURENT_CONST (ASSUME `field (k:A ring)`)) THEN
  ASSUME_TAC(CONJUNCT1(MATCH_MP MODULAR_JQ (ASSUME `field (k:A ring)`))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; x0_function_field_full] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
      EXISTS_TAC `1` THEN
      ASM_SIMP_TAC[ARITH_EQ; DIVIDES_1; LAURENT_QEXPAND_1];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION] THEN DISJ1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
    `ring_carrier(qexp_function_field_c (k:A ring) (congruence_subgroup_0 M))`
    THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `M:num`]
        X0_FULL_SUBSET_QEXP_FIELD_GAMMA0) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN
      REWRITE_TAC[GAMMAH_SUBSET_GAMMA0]];
    MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2
     (MP (ISPECL [`k:A ring`; `gammaH M H`] QEXP_FIELD_LAURENT_BASICS)
         (ASSUME `field (k:A ring)`)))))) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC MODULAR_JQ_IN_INT_FORM_RATIOS_C THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET] THEN
    MESON_TAC[GAMMAH_SUBSET_GAMMA0; GAMMA0_IN_SL2Z; SUBSET]]);;

the_interface := mg_dia_field_saved_interface;;
type_invention_error := mg_dia_field_saved_tie;;
