(* ========================================================================= *)
(* The Jacobian J_1(M) over an algebraically closed field k that is          *)
(* algebraic over the rationals, compared with J_1(M) over the complex       *)
(* numbers: an injective homomorphism of the groups of divisor classes of    *)
(* degree 0, onto the elements of finite order, that commutes with the       *)
(* action of the Hecke algebra (JONE_COMPLEX_COMPARISON_HECKE_EQUIVARIANT).  *)
(*                                                                           *)
(* The function field of X_1(M) over the complex numbers is a constant field *)
(* extension of the one over k along the coefficient map of a homomorphism   *)
(* sg : k -> C (QEXP_FIELD_CONSTANT_EXTENSION, for the q-expansion field of  *)
(* any congruence subgroup). The map is the conorm of that extension: its    *)
(* class formula, injectivity and the image of the torsion are               *)
(* CURVE_PIC0_CONORM_TORSION_ALGCLOSED; every divisor has a lift             *)
(* (CURVE_BASE_CHANGE_DIVISOR_LIFT). It commutes with the Hecke              *)
(* correspondences by CURVE_PIC0_CONORM_CORRESPONDENCE (the degeneracy maps  *)
(* commute with the coefficient map: X1_HECKE_MAPS_COEFFMAP; their           *)
(* properties over any field: X1_HECKE_CORRESPONDENCE_MAPS) and with the     *)
(* diamond operators by CURVE_PIC0_CONORM_SEMILINEAR_COMPAT (the diamond     *)
(* automorphisms over k and over C are base changes of one rational          *)
(* automorphism: X1_DIAMOND_AUT_BAR_COEFFMAP). These are the generators of   *)
(* the Hecke algebra (JONE_COMPLEX_COMPARISON_GENERATORS), and the module    *)
(* structure is an evaluation, so the map commutes with every element.       *)
(* ========================================================================= *)

let mg_lat_compare_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_module.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/complexpowersums.ml";;
needs "FLT/finabelian.ml";;
needs "FLT/polyresultant.ml";;
needs "FLT/curveconstfibre.ml";;
needs "FLT/curveconstdescent.ml";;
needs "FLT/curvefrobfixed.ml";;
needs "FLT/curvefrobendo.ml";;
needs "FLT/curvepic0finite.ml";;
needs "FLT/curvedegreeone.ml";;
needs "FLT/curvecovers.ml";;
needs "FLT/curvebombieri.ml";;
needs "FLT/curvefinitegenus.ml";;
needs "FLT/curveclassnumber.ml";;
needs "FLT/curvezeta.ml";;
needs "FLT/curvecharpoly.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/curvepic0conorm.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_joins.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "100/perfect.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/modcurve_jfibres.ml";;
needs "FLT/modcurve_x0degree.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_fieldgen.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/mg_ffk_deg.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_bc.ml";;
type_invention_error := true;;

let mg_lat_compare_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgcp_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("mgcp_lq",`:((1->num)->real)#((1->num)->real)->bool`);;
new_type_abbrev("mgcp_lc",`:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion function field of a congruence subgroup under a           *)
(* homomorphism of algebraically closed fields of constants. The coefficient *)
(* map makes the field over k' a constant field extension of the field over  *)
(* k: this is the setting of the theorems on places, divisors and classes    *)
(* under constant field extensions (FLT/curvepic0conorm.ml,                  *)
(* FLT/curvecharpoly.ml), conjunct by conjunct.                              *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_CONSTANT_EXTENSION = prove
 (`!(k:A ring) (k':B ring) (h:real->A) (h':real->B) (f:A->B) G N.
        algebraically_closed_field k /\ algebraically_closed_field k' /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (rational_field,k') h' /\
        ring_homomorphism (k,k') f /\
        G subgroup_of modular_group /\ ~(N = 0) /\
            principal_congruence_subgroup N SUBSET G /\
        sl2_t IN G
        ==> field_extension (k,qexp_function_field_c k G) (laurent_const k) /\
            field_extension (k',qexp_function_field_c k' G)
                            (laurent_const k') /\
            field_extension (k,k') f /\
            field_extension
             (qexp_function_field_c k G,qexp_function_field_c k' G)
             (laurent_coeffmap (k,k') f) /\
            (!c. c IN ring_carrier k
                 ==> laurent_coeffmap (k,k') f (laurent_const k c) =
                     laurent_const k' (f c)) /\
            algebraically_closed_field k /\ ring_char k = 0 /\
            (?x. transcendental_over (k,qexp_function_field_c k G)
                   (laurent_const k) x /\
                 finite_extension
                  (subfield_generated (qexp_function_field_c k G)
                    (x INSERT IMAGE (laurent_const k) (ring_carrier k)),
                   qexp_function_field_c k G) I) /\
            (?x. transcendental_over (k',qexp_function_field_c k' G)
                   (laurent_const k') x /\
                 finite_extension
                  (subfield_generated (qexp_function_field_c k' G)
                    (x INSERT IMAGE (laurent_const k') (ring_carrier k')),
                   qexp_function_field_c k' G) I) /\
            subfield_generated (qexp_function_field_c k' G)
             (IMAGE (laurent_const k') (ring_carrier k') UNION
              IMAGE (laurent_coeffmap (k,k') f)
                    (ring_carrier (qexp_function_field_c k G))) =
            qexp_function_field_c k' G /\
            algebraically_closed_field k' /\
            curve_over (k,qexp_function_field_c k G) (laurent_const k) /\
            curve_over (k',qexp_function_field_c k' G) (laurent_const k')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (k':B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k:A ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `G:mat2->bool`; `N:num`]
    QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    X_CHOOSE_THEN `x0:((1->num)->A)#((1->num)->A)->bool`
      STRIP_ASSUME_TAC th) THEN
  MP_TAC(ISPECL [`k':B ring`; `h':real->B`; `G:mat2->bool`; `N:num`]
    QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    X_CHOOSE_THEN `x1:((1->num)->B)#((1->num)->B)->bool`
      STRIP_ASSUME_TAC th) THEN
  SUBGOAL_THEN
   `field_extension (k,qexp_function_field_c k G)
      (laurent_const (k:A ring)) /\
    field_extension (k',qexp_function_field_c k' G)
      (laurent_const (k':B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FIELD_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `f:A->B`; `G:mat2->bool`]
    QEXP_FIELD_COEFFMAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    REWRITE_TAC[field_extension] THEN
    UNDISCH_TAC
     `field_extension (k',qexp_function_field_c k' G)
        (laurent_const (k':B ring))` THEN
    UNDISCH_TAC
     `field_extension (k,qexp_function_field_c k G)
        (laurent_const (k:A ring))` THEN
    REWRITE_TAC[field_extension] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST];
    MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `f:A->B`; `G:mat2->bool`]
      QEXP_FUNCTION_FIELD_C_LAURENT_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[laurent_base_change; SUBFIELD_GENERATED_IDEMPOT];
    MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `x0:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `x1:((1->num)->B)#((1->num)->B)->bool` THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]]);;

(* Along a constant field extension of curves over algebraically closed      *)
(* fields every divisor of l has a lift to l': a divisor of the same         *)
(* degree with the values of d at the places over the places of l and the    *)
(* value 0 at the other places (the conorm of d). The second clause is       *)
(* the form in which CURVE_PIC0_CONORM_SEMILINEAR_COMPAT and                 *)
(* CURVE_PIC0_CONORM_CORRESPONDENCE take it.                                 *)

let CURVE_BASE_CHANGE_DIVISOR_LIFT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h'
        ==> (!d. d IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w})
                 ==> ?d'. d' IN group_carrier
                                (free_abelian_group
                                  {w | curve_place (k',l') h' w}) /\
                          curve_divisor_degree (k',l') h' d' =
                          curve_divisor_degree (k,l) h d /\
                          (!w v. curve_place (k',l') h' w /\
                                 curve_place (k,l) h v /\
                                 {y | y IN ring_carrier l /\ j y IN w} = v
                                 ==> dest_frag d' w = dest_frag d v) /\
                          (!w. curve_place (k',l') h' w /\
                               (!v. curve_place (k,l) h v
                                    ==> ~({y | y IN ring_carrier l /\
                                               j y IN w} = v))
                               ==> dest_frag d' w = &0)) /\
            (!d. d IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                 curve_divisor_degree (k,l) h d = &0
                 ==> ?d'. d' IN group_carrier
                                (free_abelian_group
                                  {w | curve_place (k',l') h' w}) /\
                          curve_divisor_degree (k',l') h' d' = &0 /\
                          (!w v. curve_place (k',l') h' w /\
                                 curve_place (k,l) h v /\
                                 {y | y IN ring_carrier l /\ j y IN w} = v
                                 ==> dest_frag d' w = dest_frag d v) /\
                          (!w. curve_place (k',l') h' w /\
                               (!v. curve_place (k,l) h v
                                    ==> ~({y | y IN ring_carrier l /\
                                               j y IN w} = v))
                               ==> dest_frag d' w = &0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
    CURVE_BASE_CHANGE_CANONICAL_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lp:(B->bool)->(D->bool)` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
    EXISTS_TAC
     `frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v)) d` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                   `lp:(B->bool)->(D->bool)`; `d:(B->bool)frag`]
      CURVE_BASE_CHANGE_LIFT_DEGREE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                         `h:A->B`; `h':C->D`; `j:B->D`;
                         `lp:(B->bool)->(D->bool)`; `d:(B->bool)frag`]
      C8CU_LIFT_DESCRIBED) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "gen") THEN
    X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
    USE_THEN "gen" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence of X_1(M) along p over a field k with a          *)
(* homomorphism from the rationals, between the q-expansion fields of        *)
(* Gamma_1(M) and of Gamma_1(M) INTER Gamma_0(M p): both degeneracy maps are *)
(* finite and fix the constants, the fundamental identity holds along the    *)
(* second and principal divisors push forward to principal divisors along    *)
(* the first.                                                                *)
(* ------------------------------------------------------------------------- *)

let X1_HECKE_CORRESPONDENCE_MAPS = prove
 (`!(k:B ring) (h:real->B) M p.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     ~(p = 0)
     ==> finite_extension
          (qexp_function_field_c k (congruence_subgroup_1 M),
           qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * p)))
          (hecke_beta_one_bar k M p) /\
         algebraic_extension
          (qexp_function_field_c k (congruence_subgroup_1 M),
           qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * p)))
          (hecke_beta_one_bar k M p) /\
         finite_extension
          (qexp_function_field_c k (congruence_subgroup_1 M),
           qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * p)))
          (hecke_alpha_one_bar k M p) /\
         algebraic_extension
          (qexp_function_field_c k (congruence_subgroup_1 M),
           qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * p)))
          (hecke_alpha_one_bar k M p) /\
         (!c. c IN ring_carrier k
              ==> hecke_beta_one_bar k M p (laurent_const k c) =
                  laurent_const k c) /\
         (!c. c IN ring_carrier k
              ==> hecke_alpha_one_bar k M p (laurent_const k c) =
                  laurent_const k c) /\
         (!v. curve_place (k,qexp_function_field_c k (congruence_subgroup_1 M))
                (laurent_const k) v
              ==> nsum {w | curve_place
                             (k,qexp_function_field_c k
                                 (congruence_subgroup_1 M INTER
                                  congruence_subgroup_0 (M * p)))
                             (hecke_beta_one_bar k M p o laurent_const k) w /\
                            !x. x IN ring_carrier
                                      (qexp_function_field_c k
                                       (congruence_subgroup_1 M))
                                ==> (hecke_beta_one_bar k M p x IN w <=>
                                     x IN v)}
                       (\w. ramification_index
                             (subring_generated
                               (qexp_function_field_c k
                                (congruence_subgroup_1 M)) v,
                              subring_generated
                               (qexp_function_field_c k
                                 (congruence_subgroup_1 M INTER
                                  congruence_subgroup_0 (M * p))) w)
                             (hecke_beta_one_bar k M p)
                             {y | y IN w /\
                                  (y = ring_0
                                        (qexp_function_field_c k
                                          (congruence_subgroup_1 M INTER
                                              congruence_subgroup_0 (M * p)))
                                                  \/
                                   ~(ring_inv
                                      (qexp_function_field_c k
                                        (congruence_subgroup_1 M INTER
                                            congruence_subgroup_0 (M * p))) y
                                                IN
                                     w))} *
                            curve_place_degree
                             (k,qexp_function_field_c k
                                 (congruence_subgroup_1 M INTER
                                  congruence_subgroup_0 (M * p)))
                             (hecke_beta_one_bar k M p o laurent_const k) w) =
                  extension_degree
                   (qexp_function_field_c k (congruence_subgroup_1 M),
                    qexp_function_field_c k
                        (congruence_subgroup_1 M INTER
                         congruence_subgroup_0 (M * p)))
                   (hecke_beta_one_bar k M p) *
                  curve_place_degree
                      (k,qexp_function_field_c k (congruence_subgroup_1 M))
                   (laurent_const k) v) /\
         (!d. d IN curve_principal_divisors
                    (k,qexp_function_field_c k
                        (congruence_subgroup_1 M INTER
                         congruence_subgroup_0 (M * p)))
                    (hecke_alpha_one_bar k M p o laurent_const k)
              ==> curve_divisor_pushforward
                   (qexp_function_field_c k (congruence_subgroup_1 M),
                    qexp_function_field_c k
                        (congruence_subgroup_1 M INTER
                         congruence_subgroup_0 (M * p)))
                   (hecke_alpha_one_bar k M p) d IN
                  curve_principal_divisors
                   (k,qexp_function_field_c k (congruence_subgroup_1 M))
                       (laurent_const k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_beta_one_defined M p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_BETA_ONE_DEFINED_OF_NE_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_alpha_one_bar (k:B ring) M p = I /\
    hecke_beta_one_bar (k:B ring) M p = laurent_qexpand k p`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; hecke_alpha_one_bar; hecke_beta_one_bar;
                    hecke_beta_one_bar_of; hecke_beta_one_bar_ring_hom_of;
                    I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M),
      qexp_function_field_c k
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * p))) I /\
    finite_extension
     (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M),
      qexp_function_field_c k
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * p)))
     (laurent_qexpand k p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_FINITE_INCLUSION THEN
      MAP_EVERY EXISTS_TAC [`h:real->B`; `M:num`; `M * p:num`] THEN
      ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                   GAMMAN_SUBSET_GAMMA1; GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0;
                   MULT_EQ_0; IN_INTER; GSYM MAT2_TPOW_1;
                   CONGRUENCE_SUBGROUP_1_TRANSLATION;
                   CONGRUENCE_SUBGROUP_0_TRANSLATION; INTER_SUBSET];
      MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_FINITE_QEXPAND THEN
      MAP_EVERY EXISTS_TAC [`h:real->B`; `M:num`; `M * p:num`] THEN
      ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                   GAMMAN_SUBSET_GAMMA1; GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0;
                   MULT_EQ_0; GSYM MAT2_TPOW_1; IN_INTER;
                   CONGRUENCE_SUBGROUP_1_TRANSLATION;
                   CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
      X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMA1_INTER_GAMMA0_STRETCH THEN
      ASM_REWRITE_TAC[IN_INTER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
       (k:B ring,qexp_function_field_c k (congruence_subgroup_1 M))
                    (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * p))`;
    `laurent_const (k:B ring)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `laurent_qexpand (k:B ring) p`]
   CURVE_CORRESPONDENCE_INPUTS_CHAR0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; I_THM;
               LAURENT_QEXPAND_CONST]);;

(* The degeneracy maps commute with the coefficient map of a homomorphism    *)
(* of the fields of constants.                                               *)

let X1_HECKE_MAPS_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (f:A->B) M p x.
     field k /\ field k' /\ ring_homomorphism (k,k') f /\ ~(p = 0) /\
     x IN ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))
     ==> hecke_beta_one_bar k' M p (laurent_coeffmap (k,k') f x) =
         laurent_coeffmap (k,k') f (hecke_beta_one_bar k M p x) /\
         hecke_alpha_one_bar k' M p (laurent_coeffmap (k,k') f x) =
         laurent_coeffmap (k,k') f (hecke_alpha_one_bar k M p x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_beta_one_bar; hecke_beta_one_bar_of;
              hecke_beta_one_bar_ring_hom_of; hecke_alpha_one_bar] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `x IN
       ring_carrier
           (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))` THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The diamond automorphisms of the function field of X_1(M) over k and over *)
(* the complex numbers are base changes of the same rational automorphism,   *)
(* so they commute with the coefficient map of a homomorphism k -> C: the    *)
(* two composites are ring homomorphisms that agree on the constants and on  *)
(* the coefficient images of the rational function field.                    *)
(* ------------------------------------------------------------------------- *)

let X1_DIAMOND_AUT_BAR_COEFFMAP = prove
 (`!(k:B ring) (h:real->B) (sg:B->complex) M d x.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ring_homomorphism (k,complex_ring) sg /\
     (!q. q IN ring_carrier rational_field ==> sg (h q) = Cx q) /\
     x IN ring_carrier (x1_function_field_bar k h M)
     ==> diamond_aut_bar complex_ring Cx M d
          (laurent_coeffmap (k,complex_ring) sg x) =
         laurent_coeffmap (k,complex_ring) sg (diamond_aut_bar k h M d x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sgh")
     ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `field complex_ring /\ ring_homomorphism (rational_field,complex_ring) Cx`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier (laurent_field rational_field)
        ==> laurent_coeffmap (k:B ring,complex_ring) sg
             (laurent_coeffmap (rational_field,k) (h:real->B) z) =
            laurent_coeffmap (rational_field,complex_ring) Cx z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:mgcp_lq` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[laurent_coeffmap] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:int` THEN
    MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`; `z:mgcp_lq`]
      LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    USE_THEN "sgh" MATCH_MP_TAC THEN
    MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `d:num`] DIAMOND_AUT_IN_GALOIS_GROUP) THEN
  REWRITE_TAC[x1_function_field; x1_function_field_c] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
         [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M`; `diamond_aut M
          d`]
    BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C) THEN
  MP_TAC(ISPECL
         [`complex_ring`; `Cx`; `congruence_subgroup_1 M`; `diamond_aut M d`]
    BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `x IN ring_carrier (x1_function_field_bar (k:B ring) h M)` THEN
  REWRITE_TAC[diamond_aut_bar; x1_function_field_bar; x1_function_field;
              x1_function_field_c] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (laurent_base_change (rational_field,k) (h:real->B)
        (qexp_function_field_c rational_field (congruence_subgroup_1 M)),
      laurent_base_change (rational_field,complex_ring) Cx
        (qexp_function_field_c rational_field (congruence_subgroup_1 M)))
     (laurent_coeffmap (k:B ring,complex_ring) sg)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 QEXP_FIELD_COEFFMAP_HOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN
       ring_carrier
           (qexp_function_field_c rational_field (congruence_subgroup_1 M))
        ==> y IN ring_carrier (laurent_field rational_field) /\
            diamond_aut M d y IN
            ring_carrier
                (qexp_function_field_c rational_field
                 (congruence_subgroup_1 M)) /\
            diamond_aut M d y IN ring_carrier (laurent_field rational_field)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:mgcp_lq` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `diamond_aut M d (y:mgcp_lq) IN
      ring_carrier
          (qexp_function_field_c rational_field (congruence_subgroup_1 M))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`laurent_const rational_field`; `diamond_aut M d`; `rational_field`;
        `qexp_function_field_c rational_field (congruence_subgroup_1 M)`;
        `y:mgcp_lq`]
       GALOIS_GROUP_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `diamond_aut M d (y:mgcp_lq) IN
      ring_carrier
          (qexp_function_field_c rational_field (congruence_subgroup_1 M))`
          THEN
    UNDISCH_TAC
     `(y:mgcp_lq) IN
      ring_carrier
          (qexp_function_field_c rational_field (congruence_subgroup_1 M))`
          THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `s0 = diamond_aut M d` THEN
  ABBREV_TAC `f0 =
      qexp_function_field_c rational_field (congruence_subgroup_1 M)` THEN
  ABBREV_TAC `s = base_change_aut (k:B ring) h f0 s0` THEN
  ABBREV_TAC `s' = base_change_aut complex_ring Cx f0 s0` THEN
  REWRITE_TAC[IN_GALOIS_GROUP; is_base_change_aut_of; laurent_base_change] THEN
  DISCH_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[laurent_base_change]) THEN
  MP_TAC(ISPECL
   [`(s':mgcp_lc->mgcp_lc) o laurent_coeffmap (k:B ring,complex_ring) sg`;
    `laurent_coeffmap (k:B ring,complex_ring) sg o (s:mgcp_lb->mgcp_lb)`;
    `subfield_generated (laurent_field (k:B ring))
      (IMAGE (laurent_const k) (ring_carrier k) UNION
       IMAGE (laurent_coeffmap (rational_field,k) (h:real->B))
             (ring_carrier (f0:mgcp_lq ring)))`;
    `subfield_generated (laurent_field complex_ring)
      (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
       IMAGE (laurent_coeffmap (rational_field,complex_ring) Cx)
             (ring_carrier (f0:mgcp_lq ring)))`;
    `IMAGE (laurent_const (k:B ring)) (ring_carrier k) UNION
     IMAGE (laurent_coeffmap (rational_field,k) (h:real->B))
           (ring_carrier (f0:mgcp_lq ring))`]
   RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT; o_THM] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN X_GEN_TAC `z:mgcp_lb` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2
   (X_CHOOSE_THEN `c:B` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
   (X_CHOOSE_THEN `y:mgcp_lq`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THENL
   [ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; COMPLEX_RING_CLAUSES; IN_UNIV];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The comparison map on the generators. For k algebraically closed and      *)
(* algebraic over the rationals there is a homomorphism sg : k -> C; the     *)
(* conorm io of the constant field extension along its coefficient map is an *)
(* injective homomorphism of J_1(M) over k into J_1(M) over C, onto the      *)
(* elements of finite order, and it commutes with the Hecke correspondences  *)
(* (CURVE_PIC0_CONORM_CORRESPONDENCE) and with the diamond operators         *)
(* (CURVE_PIC0_CONORM_SEMILINEAR_COMPAT).                                    *)
(* ------------------------------------------------------------------------- *)

let JONE_COMPLEX_COMPARISON_GENERATORS = prove
 (`!(k:B ring) (h:real->B) M.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0)
        ==> ?io. group_homomorphism
                  (jone k h M,jone complex_ring Cx M) io /\
                 (!x y. x IN group_carrier (jone k h M) /\
                        y IN group_carrier (jone k h M) /\ io x = io y
                        ==> x = y) /\
                 (!z n. z IN group_carrier (jone complex_ring Cx M) /\
                        ~(n = 0) /\
                        group_pow (jone complex_ring Cx M) z n =
                        group_id (jone complex_ring Cx M)
                        ==> ?x. x IN group_carrier (jone k h M) /\
                                io x = z) /\
                 (!p x. ~(p = 0) /\ x IN group_carrier (jone k h M)
                        ==> io (hecke_pic0_one_bar k h M p x) =
                            hecke_pic0_one_bar complex_ring Cx M p (io x)) /\
                 (!d x. x IN group_carrier (jone k h M)
                        ==> io (diamond_one_bar k h M d x) =
                            diamond_one_bar complex_ring Cx M d (io x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field complex_ring /\
    ring_homomorphism (rational_field,complex_ring) Cx /\
    algebraically_closed_field complex_ring`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_COMPLEX_RING;
                ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k:B ring`; `complex_ring`; `h:real->B`;
                 `Cx`] ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:B->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `h:real->B`; `Cx`;
                 `sg:B->complex`; `congruence_subgroup_1 M`; `M:num`]
    QEXP_FIELD_CONSTANT_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMAN_SUBSET_GAMMA1;
                    SL2_T_IN_CONGRUENCE_SUBGROUP_1];
    DISCH_THEN(LABEL_TAC "set1")] THEN
  SUBGOAL_THEN
   `jone (k:B ring) h M =
    curve_pic0 (k,qexp_function_field_c k (congruence_subgroup_1 M))
        (laurent_const k) /\
    jone complex_ring Cx M =
    curve_pic0
        (complex_ring,qexp_function_field_c complex_ring
         (congruence_subgroup_1 M))
               (laurent_const complex_ring)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[jone; X1_FUNCTION_FIELD_BAR]; ALL_TAC] THEN
  USE_THEN "set1" (MP_TAC o MATCH_MP CURVE_PIC0_CONORM_TORSION_ALGCLOSED) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `iota:((mgcp_lb->bool)frag->bool)->(mgcp_lc->bool)frag->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2
   (LABEL_TAC "inj") (CONJUNCTS_THEN2 (LABEL_TAC "val") (LABEL_TAC "tor"))))
  THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `complex_ring`; `qexp_function_field_c complex_ring
        (congruence_subgroup_1 M)`;
    `laurent_const (k:B ring)`; `laurent_const complex_ring`;
    `sg:B->complex`; `laurent_coeffmap (k:B ring,complex_ring) sg`]
   CURVE_BASE_CHANGE_DIVISOR_LIFT) THEN
  ANTS_TAC THENL
   [USE_THEN "set1" (fun th -> REWRITE_TAC[th]);
    DISCH_THEN(LABEL_TAC "lift0" o CONJUNCT2)] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "hom" ACCEPT_TAC;
    USE_THEN "inj" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`z:(mgcp_lc->bool)frag->bool`; `n:num`] THEN
    STRIP_TAC THEN
    USE_THEN "tor" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:(mgcp_lc->bool)frag->bool` o MATCH_MP
     (SET_RULE `IMAGE (f:X->Y) s = t
                ==> !z. z IN t ==> ?x. x IN s /\ f x = z`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    X_GEN_TAC `p:num` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `h:real->B`; `Cx`;
                   `sg:B->complex`; `congruence_subgroup_1 M INTER
                       congruence_subgroup_0 (M * p)`;
                   `M * p:num`] QEXP_FIELD_CONSTANT_EXTENSION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                   GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0; MULT_EQ_0; IN_INTER;
                   GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                   CONGRUENCE_SUBGROUP_0_TRANSLATION];
      DISCH_THEN(LABEL_TAC "set2")] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
      X1_HECKE_CORRESPONDENCE_MAPS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "mk")] THEN
    MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `p:num`]
      X1_HECKE_CORRESPONDENCE_MAPS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "mc")] THEN
    SUBGOAL_THEN
     `(!f. f IN
       ring_carrier
           (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M))
           ==> hecke_beta_one_bar complex_ring M p
                (laurent_coeffmap (k,complex_ring) sg f) =
               laurent_coeffmap (k,complex_ring) sg
                (hecke_beta_one_bar k M p f)) /\
      (!f. f IN
       ring_carrier
           (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M))
           ==> hecke_alpha_one_bar complex_ring M p
                (laurent_coeffmap (k,complex_ring) sg f) =
               laurent_coeffmap (k,complex_ring) sg
                (hecke_alpha_one_bar k M p f))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `f:mgcp_lb` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `sg:B->complex`; `M:num`;
                     `p:num`; `f:mgcp_lb`] X1_HECKE_MAPS_COEFFMAP) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!G. laurent_base_change (rational_field,k) (h:real->B)
             (qexp_function_field_c rational_field G) =
           qexp_function_field_c k G) /\
      (!G. laurent_base_change (rational_field,complex_ring) Cx
             (qexp_function_field_c rational_field G) =
           qexp_function_field_c complex_ring G)`
    (fun th -> REWRITE_TAC[hecke_pic0_one_bar; hecke_div_one_bar;
                           x1_function_field; x1_function_field_c;
                           x1x0_function_field_c; th]) THENL
     [CONJ_TAC THEN GEN_TAC THEN
      MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
      `qexp_function_field_c (k:B ring)
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * p))`;
      `complex_ring`; `qexp_function_field_c complex_ring
          (congruence_subgroup_1 M)`;
      `qexp_function_field_c complex_ring
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * p))`;
      `laurent_const (k:B ring)`; `laurent_const (k:B ring)`;
      `hecke_beta_one_bar (k:B ring) M p`;
      `hecke_alpha_one_bar (k:B ring) M p`; `sg:B->complex`;
      `laurent_const complex_ring`; `laurent_const complex_ring`;
      `laurent_coeffmap (k:B ring,complex_ring) sg`;
      `laurent_coeffmap (k:B ring,complex_ring) sg`;
      `hecke_beta_one_bar complex_ring M p`;
      `hecke_alpha_one_bar complex_ring M p`;
      `iota:((mgcp_lb->bool)frag->bool)->(mgcp_lc->bool)frag->bool`]
     CURVE_PIC0_CONORM_CORRESPONDENCE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(MATCH_ACCEPT_TAC o BETA_RULE)];
    X_GEN_TAC `d:num` THEN REWRITE_TAC[diamond_one_bar] THEN
    MATCH_MP_TAC(ISPECL
     [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
      `complex_ring`; `qexp_function_field_c complex_ring
          (congruence_subgroup_1 M)`;
      `laurent_const (k:B ring)`; `laurent_const complex_ring`;
      `laurent_coeffmap (k:B ring,complex_ring) sg`;
      `iota:((mgcp_lb->bool)frag->bool)->(mgcp_lc->bool)frag->bool`;
      `diamond_aut_bar (k:B ring) h M d`; `I:B->B`;
      `diamond_aut_bar complex_ring Cx M d`; `I:complex->complex`]
     CURVE_PIC0_CONORM_SEMILINEAR_COMPAT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
        DIAMOND_AUT_BAR_IN_GALOIS_GROUP) THEN
      ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR; IN_GALOIS_GROUP;
                   IN_CURVE_SEMILINEAR_GROUP; FST; SND; PERMUTES_I;
                   RING_AUTOMORPHISM_I; I_THM];
      MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `d:num`]
        DIAMOND_AUT_BAR_IN_GALOIS_GROUP) THEN
      ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR; IN_GALOIS_GROUP;
                   IN_CURVE_SEMILINEAR_GROUP; FST; SND; PERMUTES_I;
                   RING_AUTOMORPHISM_I; I_THM];
      X_GEN_TAC `f:mgcp_lb` THEN DISCH_TAC THEN
      MATCH_MP_TAC X1_DIAMOND_AUT_BAR_COEFFMAP THEN
      ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR]]]);;

(* ------------------------------------------------------------------------- *)
(* The comparison of J_1(M) over k with J_1(M) over the complex numbers, for *)
(* the Hecke module structure: the map of the generators commutes with every *)
(* element of the Hecke algebra, by induction over the polynomial ring       *)
(* (integers act by powers, sums by products of values, products by          *)
(* composition, the generators by the Hecke maps and the diamond operators). *)
(* ------------------------------------------------------------------------- *)

(* The comparison for the trivial subgroup.                                  *)
let JONE_COMPLEX_COMPARISON_HECKE_EQUIVARIANT = prove
 (`!(k:B ring) (h:real->B) M.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0)
        ==> ?io. group_homomorphism
                  (jone k h M,jone complex_ring Cx M) io /\
                 (!x y. x IN group_carrier (jone k h M) /\
                        y IN group_carrier (jone k h M) /\ io x = io y
                        ==> x = y) /\
                 (!z n. z IN group_carrier (jone complex_ring Cx M) /\
                        ~(n = 0) /\
                        group_pow (jone complex_ring Cx M) z n =
                        group_id (jone complex_ring Cx M)
                        ==> ?x. x IN group_carrier (jone k h M) /\
                                io x = z) /\
                 (!t x. t IN ring_carrier hecke_alg_one /\
                        x IN group_carrier (jone k h M)
                        ==> io (hecke_module_one_bar k h M t x) =
                            hecke_module_one_bar complex_ring Cx M t (io x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JONE_COMPLEX_COMPARISON_GENERATORS) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `io:((mgcp_lb->bool)frag->bool)->(mgcp_lc->bool)frag->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hk")
     (LABEL_TAC "dm"))))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    JONE_HECKE_MODULE_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kc") (CONJUNCTS_THEN2
   (LABEL_TAC "ka") (CONJUNCTS_THEN2 (LABEL_TAC "km") (CONJUNCTS_THEN2
    (LABEL_TAC "kh") (CONJUNCTS_THEN2 (LABEL_TAC "kd")
      (LABEL_TAC "ke")))))) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`] JONE_HECKE_MODULE_RULES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cc") (CONJUNCTS_THEN2
   (LABEL_TAC "ca") (CONJUNCTS_THEN2 (LABEL_TAC "cm") (CONJUNCTS_THEN2
    (LABEL_TAC "ch") (CONJUNCTS_THEN2 (LABEL_TAC "cd")
      (K ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier (jone (k:B ring) h M)
         ==> (io:((mgcp_lb->bool)frag->bool)->(mgcp_lc->bool)frag->bool) x IN
             group_carrier (jone complex_ring Cx M)) /\
    (!x n. x IN group_carrier (jone (k:B ring) h M)
           ==> io (group_zpow (jone k h M) x n) =
               group_zpow (jone complex_ring Cx M) (io x) n) /\
    (!x y. x IN group_carrier (jone (k:B ring) h M) /\
           y IN group_carrier (jone k h M)
           ==> io (group_mul (jone k h M) x y) =
               group_mul (jone complex_ring Cx M) (io x) (io y)) /\
    (!t x. t IN ring_carrier hecke_alg_one /\
           x IN group_carrier (jone (k:B ring) h M)
           ==> hecke_module_one_bar k h M t x IN group_carrier (jone k h M))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "hom" (fun th ->
      REWRITE_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th;
                  MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
    USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    USE_THEN "ke" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[hecke_alg_one] THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
  REWRITE_TAC[GSYM hecke_alg_one] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:int` THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `i:num+num` THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     (X_CHOOSE_THEN `d:num` SUBST1_TAC)) THENL
     [REWRITE_TAC[GSYM hecke_gen_one] THEN GEN_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ];
      REWRITE_TAC[GSYM diamond_gen] THEN GEN_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC
     [`t1:((num+num)->num)->int`; `t2:((num+num)->num)->int`] THEN
    STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
     [`t1:((num+num)->num)->int`; `t2:((num+num)->num)->int`] THEN
    STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

the_interface := mg_lat_compare_saved_interface;;
type_invention_error := mg_lat_compare_saved_tie;;
