(* ========================================================================= *)
(* The Galois action on the Jacobian of X_H(M) commutes with the Hecke and   *)
(* diamond operators.                                                        *)
(*                                                                           *)
(* An automorphism sg of the field k of constants acts on the base change of *)
(* a subfield of the rational Laurent series through the coefficients, and   *)
(* so on places and on divisor classes. The two degeneracy maps commute with *)
(* this action, so the Hecke correspondence does                             *)
(* (HECKE_PIC0_H_BAR_COEFFMAP); an automorphism of the base change that      *)
(* covers a rational automorphism commutes with it                           *)
(* (BASE_CHANGE_AUT_OF_COEFFMAP_COMM), and a diamond automorphism covers the *)
(* rational slash automorphism (DIAMOND_AUT_H_BAR_COEFFMAP_COMM). Together:  *)
(* GALOIS_SMUL_GEN_OP_H_COMM.                                                *)
(* ========================================================================= *)

let mg_ops_galois_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ops_inputs_h.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/cohcarrier.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/cohlevelmaps.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/cohlower.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/heckeinst.ml";;
type_invention_error := true;;

let mg_ops_galois_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Coefficient automorphisms of base changes.                                *)
(* ------------------------------------------------------------------------- *)

(* The rational q-expansion function field is a subfield of the Laurent      *)
(* series.                                                                   *)

let QEXP_FUNCTION_FIELD_C_RAT_SUBFIELD = prove
 (`!G. ring_carrier(qexp_function_field_c rational_field G) subfield_of
       laurent_field rational_field`,
  GEN_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
  SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]);;

(* An automorphism s of the base change of f0 that covers an automorphism    *)
(* s0 of f0 commutes with the coefficient map of an automorphism sg of the   *)
(* constants.                                                                *)

let BASE_CHANGE_AUT_OF_COEFFMAP_COMM = prove
 (`!(l:B ring) (h:real->B) f0 s0 (sg:B->B) s x.
     field l /\ ring_homomorphism(rational_field,l) h /\
     ring_carrier f0 subfield_of laurent_field rational_field /\
     (!y. y IN ring_carrier f0 ==> s0 y IN ring_carrier f0) /\
     ring_automorphism l sg /\
     s IN group_carrier
           (galois_group (l,laurent_base_change (rational_field,l) h f0)
                         (laurent_const l)) /\
     is_base_change_aut_of l h f0 s0 s /\
     x IN ring_carrier(laurent_base_change (rational_field,l) h f0)
     ==> s (laurent_coeffmap (l,l) sg x) = laurent_coeffmap (l,l) sg (s x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; is_base_change_aut_of] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
                 `f0:(((1->num)->real)#((1->num)->real)->bool)ring`;
                 `sg:B->B`] LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(l:B ring,l) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[laurent_base_change]) THEN
  MP_TAC(ISPECL
   [`(s:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) o
     laurent_coeffmap (l:B ring,l) sg`;
    `laurent_coeffmap (l:B ring,l) sg o
     (s:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool))`;
    `subfield_generated (laurent_field (l:B ring))
      (IMAGE (laurent_const l) (ring_carrier l) UNION
         IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
               (ring_carrier f0))`;
    `subfield_generated (laurent_field (l:B ring))
      (IMAGE (laurent_const l) (ring_carrier l) UNION
         IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
               (ring_carrier f0))`;
    `(IMAGE (laurent_const l) (ring_carrier l) UNION
         IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
               (ring_carrier f0))`]
   RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT; o_THM] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier l ==> (sg:B->B) c IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST];
    MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
                   `f0:(((1->num)->real)#((1->num)->real)->bool)ring`;
                   `sg:B->B`] LAURENT_ARITHMETIC_GALOIS_COEFFEMB) THEN
    ASM_SIMP_TAC[]]);;

(* The coefficient map of an automorphism of the constants is an             *)
(* automorphism of the base change of a rational q-expansion function field. *)

let QEXP_FUNCTION_FIELD_C_BAR_COEFFMAP_AUTOMORPHISM = prove
 (`!(k:B ring) (h:real->B) G (sg:B->B).
     field k /\ ring_homomorphism(rational_field,k) h /\
     ring_automorphism k sg
     ==> ring_automorphism
          (laurent_base_change (rational_field,k) h
             (qexp_function_field_c rational_field G))
          (laurent_coeffmap (k,k) sg)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM THEN
  ASM_REWRITE_TAC[QEXP_FUNCTION_FIELD_C_RAT_SUBFIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence of X_H(M) commutes with the Galois action.       *)
(* ------------------------------------------------------------------------- *)

let HECKE_BETA_H_BAR_COEFFMAP = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) m sg x.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(m = 0) /\
     ring_automorphism k sg /\
     x IN ring_carrier
           (laurent_base_change (rational_field,k) h (xh_function_field M H))
     ==> laurent_coeffmap (k,k) sg (hecke_beta_h_bar k M H m x) =
         hecke_beta_h_bar k M H m (laurent_coeffmap (k,k) sg x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_beta_h_bar; hecke_beta_h_bar_of;
              hecke_beta_h_bar_ring_hom_of; hecke_alpha_h_bar] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ring_automorphism (k:B ring) sg` THEN
    SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    UNDISCH_TAC
     `x IN ring_carrier
            (laurent_base_change (rational_field,k) (h:real->B)
               (xh_function_field M H))` THEN
    REWRITE_TAC[laurent_base_change] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]]);;

let HECKE_PIC0_H_BAR_COEFFMAP = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) m (sg:B->B)
    (cl:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
     hecke_inputs_h_along k h M H m /\ ring_automorphism k sg /\
     cl IN group_carrier
            (curve_pic0
              (k,laurent_base_change (rational_field,k) h
                   (xh_function_field M H))
              (laurent_const k))
     ==> hecke_pic0_h_bar k h M H m
          (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                 cl) =
         IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
          (hecke_pic0_h_bar k h M H m cl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_inputs_h_along] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,k) sg` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `laurent_base_change (rational_field,k) (h:real->B)
       (xh_function_field M H)`;
    `laurent_base_change (rational_field,k) (h:real->B)
      (xh_top_function_field_c rational_field M H (M * m))`;
    `laurent_const (k:B ring)`;
    `hecke_beta_h_bar (k:B ring) M H m`; `hecke_alpha_h_bar (k:B ring) M H m`;
    `hecke_beta_h_bar (k:B ring) M H m`; `hecke_alpha_h_bar (k:B ring) M H m`;
    `laurent_coeffmap (k:B ring,k) sg`; `sg:B->B`;
    `laurent_coeffmap (k:B ring,k) sg`;
    `cl:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   CURVE_PIC0_CORRESPONDENCE_IMAGE) THEN
  REWRITE_TAC[hecke_pic0_h_bar; hecke_div_h_bar] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
   [REWRITE_TAC[hecke_alpha_h_bar] THEN NO_TAC;
    REWRITE_TAC[xh_function_field; xh_function_field_c;
                xh_top_function_field_c] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_BAR_COEFFMAP_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN NO_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_BETA_H_BAR_COEFFMAP THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[hecke_alpha_h_bar; hecke_beta_h_bar;
                hecke_beta_h_bar_of; hecke_beta_h_bar_ring_hom_of] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN NO_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operators of X_H(M) commute with the Galois action.           *)
(* ------------------------------------------------------------------------- *)

(* The diamond automorphism of the function field of X_H(M) over k commutes  *)
(* with the coefficient maps: it covers a rational slash automorphism.       *)

let DIAMOND_AUT_H_BAR_COEFFMAP_COMM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d (sg:B->B) x.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     zmod_unit_subgroup M {n | &n IN H} /\ ring_automorphism k sg /\
     x IN ring_carrier
           (laurent_base_change (rational_field,k) h (xh_function_field M H))
     ==> diamond_aut_h_bar k h M H d (laurent_coeffmap (k,k) sg x) =
         laurent_coeffmap (k,k) sg (diamond_aut_h_bar k h M H d x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `?s. s IN group_carrier(galois_group (k,laurent_base_change
            (rational_field,k) (h:real->B) (xh_function_field M H))
            (laurent_const k)) /\
        is_diamond_aut_h_bar k h M H d s`
  THENL [ALL_TAC; ASM_SIMP_TAC[DIAMOND_AUT_H_BAR_OF_NOT; I_THM]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
  ABBREV_TAC `sb = diamond_aut_h_bar k (h:real->B) M H d` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `coprime(d:num,M)` ASSUME_TAC THENL
   [UNDISCH_TAC `is_diamond_aut_h_bar (k:B ring) (h:real->B) M H d sb` THEN
    SIMP_TAC[is_diamond_aut_h_bar];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 IN {n | &n IN (H:int->bool)}` ASSUME_TAC THENL
   [ASM_SMT_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `d:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gd:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`M:num`; `{n | &n IN (H:int->bool)}`; `gd:mat2`]
    EXISTS_SLASH_AUT_XH_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sg0:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgf"))) THEN
  SUBGOAL_THEN
   `ring_carrier(xh_function_field M H) subfield_of
    laurent_field rational_field`
  ASSUME_TAC THENL
   [REWRITE_TAC[xh_function_field; xh_function_field_c;
                QEXP_FUNCTION_FIELD_C_RAT_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(xh_function_field M H)
        ==> (sg0:(((1->num)->real)#((1->num)->real)->bool)->
                 (((1->num)->real)#((1->num)->real)->bool)) y IN
            ring_carrier(xh_function_field M H)`
  ASSUME_TAC THENL
   [REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
    ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_base_change_aut_of (k:B ring) (h:real->B) (xh_function_field M H)
      (sg0:(((1->num)->real)#((1->num)->real)->bool)->
           (((1->num)->real)#((1->num)->real)->bool))
      (sb:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIAMOND_AUT_H_BAR_COVERS_SLASH_AUT THEN
    MAP_EVERY EXISTS_TAC [`d:num`; `gd:mat2`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "sgf" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC BASE_CHANGE_AUT_OF_COEFFMAP_COMM THEN
  MAP_EVERY EXISTS_TAC
   [`h:real->B`; `xh_function_field M H`;
    `sg0:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)`] THEN
  ASM_REWRITE_TAC[]);;

(* The places in the support of a divisor of a class lie in the field.       *)

let XH_PIC0_DIVISOR_PLACES = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) x e p.
     field k /\
     x IN group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) /\
     e IN x /\ p IN frag_support e
     ==> p SUBSET
         ring_carrier
          (laurent_base_change (rational_field,k) h (xh_function_field M H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `fb = laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H)` THEN
  SUBGOAL_THEN
   `field(fb:(((1->num)->B)#((1->num)->B)->bool)ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[XH_FUNCTION_FIELD_BAR_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `e IN group_carrier(free_abelian_group
          {w | curve_place
                (k:B ring,fb:(((1->num)->B)#((1->num)->B)->bool)ring)
                (laurent_const k) w})`
  MP_TAC THENL
   [UNDISCH_TAC
     `x IN group_carrier
            (curve_pic0
              (k:B ring,fb:(((1->num)->B)#((1->num)->B)->bool)ring)
              (laurent_const k))` THEN
    ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC `(e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) IN x` THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`,
             `e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`) THEN
    REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RIGHT_COSET THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `curve_principal_divisors
        (k:B ring,fb:(((1->num)->B)#((1->num)->B)->bool)ring)
        (laurent_const k)` THEN
    REWRITE_TAC[INTER_SUBSET] THEN
    MP_TAC(ISPECL [`k:B ring`;
                   `fb:(((1->num)->B)#((1->num)->B)->bool)ring`;
                   `laurent_const (k:B ring)`]
           CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
    ASM_SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `p:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
  ASM_REWRITE_TAC[curve_place; valuation_subring; subring_of; SUBSET] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT1 o CONJUNCT1));;

(* The diamond operator commutes with the Galois action on divisor classes.  *)

let DIAMOND_H_BAR_COEFFMAP_COMM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d (sg:B->B) x.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     zmod_unit_subgroup M {n | &n IN H} /\ ring_automorphism k sg /\
     x IN group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))
     ==> diamond_h_bar k h M H d
          (IMAGE (frag_extend
            (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x) =
         IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
          (diamond_h_bar k h M H d x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[diamond_h_bar; GSYM IMAGE_o;
              GSYM FRAG_EXTEND_IMAGE_COMPOSE] THEN
  MATCH_MP_TAC(SET_RULE
   `(!y. y IN s ==> (f:A->B) y = gg y) ==> IMAGE f s = IMAGE gg s`) THEN
  X_GEN_TAC `e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
  DISCH_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  X_GEN_TAC `p:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(!y. y IN s ==> (f:A->B) y = gg y) ==> IMAGE f s = IMAGE gg s`) THEN
  X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN MATCH_MP_TAC DIAMOND_AUT_H_BAR_COEFFMAP_COMM THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                 `x:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`;
                 `e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
                 `p:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    XH_PIC0_DIVISOR_PLACES) THEN
  ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Galois action commutes with the operator of every generator.          *)
(* ------------------------------------------------------------------------- *)

let GALOIS_SMUL_GEN_OP_H_COMM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) (sp:num->bool) sg gn P.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     sg IN group_carrier(galois_group (rational_field,k) h) /\
     gn IN cohcarrier_gens M sp /\
     P IN group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))
     ==> IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
               (gen_op_h k h M H gn P) =
         gen_op_h k h M H gn
           (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                  P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism (k:B ring) sg` ASSUME_TAC THENL
   [UNDISCH_TAC
     `sg IN group_carrier(galois_group (rational_field,k) (h:real->B))` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,k) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (curve_pic0
       (k,laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H))
       (laurent_const k),
      curve_pic0
       (k,laurent_base_change (rational_field,k) h (xh_function_field M H))
       (laurent_const k))
     (IMAGE (frag_extend
       (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN
    EXISTS_TAC `sg:B->B` THEN
    ASM_SIMP_TAC[XH_FUNCTION_FIELD_BAR_FIELD_EXTENSION;
                 LAURENT_COEFFMAP_CONST] THEN
    REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_BAR_COEFFMAP_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  DISJ_CASES_THEN (CHOOSE_THEN SUBST_ALL_TAC)
   (ISPEC `gn:num+int` sum_CASES) THEN
  REWRITE_TAC[gen_op_h] THENL
   [REWRITE_TAC[hecke_operator_h_along] THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC HECKE_PIC0_H_BAR_COEFFMAP THEN
    ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIAMOND_H_BAR_COEFFMAP_COMM THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_ops_galois_saved_interface;;
type_invention_error := mg_ops_galois_saved_tie;;
