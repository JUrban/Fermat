(* ========================================================================= *)
(* Langlands-Tunnell: the statement A1_THETA_FORM (the theta lift as a       *)
(* smooth cusp realization with level, central character, unitary invariance *)
(* and the weak Casimir equation at every infinite place), derived from the  *)
(* theorems listed below.                                                    *)
(*                                                                           *)
(* A1_THETA_FORM                                                             *)
(*     from LT_DIHEDRAL_THETA_LIFT (FLT/cbd_a1_dihedral.ml),                 *)
(*     THETA_WEIL_CENTRAL_CHARACTER_HECKE, THETA_WEIL_CENTRAL_CHARACTER_     *)
(*     IDELE_NORM, THETA_WEIL_LIFT_UNITARY_INVARIANT (FLT/                   *)
(*     cbd_a1_lift.ml), THETA_WEIL_LIFT_CASIMIR_WEAK (FLT/                   *)
(*     cbd_a1_casimir.ml) and the theorems THETA_KERNEL_DATUM_EXISTS,        *)
(*     THRZ_DATUM_LEVEL, THETA_LEVEL_LIFT_INVARIANT, THETA_LEVEL_LIFT_       *)
(*     CENTRAL of the tree.                                                  *)
(*                                                                           *)
(* Load order: FLT/cbd_a1_lift.ml, FLT/cbd_a1_dihedral.ml,                   *)
(* FLT/cbd_a1_casimir.ml, this file. The proved forms of the statements      *)
(* that the last of them reads are taken from its list cbd_a1_casimir_proved *)
(* and, for LT_DIHEDRAL_THETA_LIFT, kept here before its needs line; the     *)
(* hypotheses of THETA_WEIL_LIFT_CASIMIR_WEAK that are proved statements are *)
(* removed with them.                                                        *)
(* ========================================================================= *)

let cbd_a1_theta_form_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_a1_lift.ml";;
type_invention_error := false;;
needs "FLT/cbd_a1_dihedral.ml";;
let cbd_a1_theta_form_dihedral = LT_DIHEDRAL_THETA_LIFT;;
type_invention_error := false;;
needs "FLT/cbd_a1_casimir.ml";;
type_invention_error := true;;

let cbd_a1_theta_form_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

new_type_abbrev("a1tf_adele",
 `:((B->complex)->complex)#
   ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;

(* THETA_WEIL_LIFT_CASIMIR_WEAK with its proved hypotheses removed.          *)

let A1TF_CASIMIR =
  itlist (PROVE_HYP o snd) cbd_a1_casimir_proved
         THETA_WEIL_LIFT_CASIMIR_WEAK;;

let A1_THETA_FORM = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) N0 a0 b0.
   number_field L /\
   galois_extension(subfield_generated L {},L) I /\
   group_isomorphism
     (galois_group(subfield_generated L {},L) I,
      general_linear_group(integer_mod_ring 3)) e /\
   lt_det_dictionary_row L e /\
   lt_lift_trace_seed L e (lt_quat_h L e) = (N0,a0,b0)
   ==> ?N t f xc.
         (\k. ring_ideal (ring_of_integers k) N /\ ~(N = {ring_0 k}) /\
              FINITE t /\
              (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN t)
                   ==> ~(N SUBSET P)) /\
              hecke_character k xc /\
             (!z. ring_unit (adele_ring k) z ==> xc z = Cx(idele_norm k z)) /\
              (!reps c u d1 d2 pm pd pz pu pgen pn.
            FINITE reps /\ reps SUBSET
                group_carrier(general_linear_group(adele_ring k)) /\
            &0 < c /\ &0 < d1 /\
            production_pins k (siegel_union k reps c u d1 d2)
                (pm,pd,pz,pu,pgen,pn)
            ==> smooth_cusp_realization_at k (pm,pd,pz,pu,pgen,pn)
                  (to_raw_central k (eigensystem_map lt_iota (N,a0,b0)))
                  (f,xc,t) /\
                (!alpha gg.
                   alpha IN ring_carrier k /\ gg IN
                       group_carrier(general_linear_group(adele_ring k))
                   ==> measure_integrable pn
                         (\x. f
                                (ring_matrix_mul (adele_ring k)
                                  (ring_mat2 (ring_1(adele_ring k)) x
                                     (ring_0(adele_ring k)) (ring_1(adele_ring
                                         k))) gg) *
                              standard_adelic_character k
                                (ring_neg (adele_ring k)
                                  (ring_mul (adele_ring k) (adele_map k alpha)
                                      x)))) /\
                (!gg. gg IN group_carrier(general_linear_group(adele_ring k))
                     ==> ?bd. !tk. FINITE tk /\ tk SUBSET ring_carrier k
                                  ==> sum tk
                                        (\alpha. norm(whittaker_coefficient
                                            (adele_ring k) pn
                                                   (standard_adelic_character
                                                       k)
                                                   f (adele_map k alpha) gg))
                                      <= bd)) /\
         continuous_map
           (general_linear_topology (adele_ring k) (adele_topology
               k),euclidean)
           f /\
         (!c u d1 d2 reps.
            FINITE reps /\ reps SUBSET
                group_carrier(general_linear_group(adele_ring k)) /\
            &0 < c /\ &0 < d1
        ==> ?cb. !gg. gg IN UNIONS {IMAGE (\gg. ring_matrix_mul (adele_ring k)
                gg x)
                                           (centre_cut_siegel_set k c u d1 d2)
                                               | x IN reps}
                        ==> norm(f gg) <= cb) /\
            (!gg y. gg IN group_carrier(general_linear_group(adele_ring k)) /\
                     y IN adelic_level_one k N INTER finite_adelic_gl_subgroup
                         k
                    ==> f (ring_matrix_mul (adele_ring k) (gg) (y)) = f gg) /\
              (!z gg. ring_unit (adele_ring k) z /\ gg IN
                  group_carrier(general_linear_group(adele_ring k))
                     ==> f (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                         (adele_ring k) z) (gg)) =
                         xc z * f gg) /\
              (!w. w IN infinite_places k
                   ==> has_arch_character_at0 k w (\u:complex^2^2. Cx(&1)) f)
                       /\
           (!w fa gg. w IN infinite_places k /\ is_arch_test_factor k fa /\ gg
                  IN group_carrier(general_linear_group(adele_ring k))
                        ==> measure_integral (arch_haar_gl2 k)
           (\y. (f) (ring_matrix_mul (adele_ring k) (gg) (arch_gl_embedding k
               y)) *
               (if y IN group_carrier(general_linear_group(infinite_adele_ring
                    k))
                 then arch_left_casimir k (w) (fa) y else Cx(&0))) =
         Cx(&1 / &4) *
         measure_integral (arch_haar_gl2 k)
           (\y. (f) (ring_matrix_mul (adele_ring k) (gg) (arch_gl_embedding k
               y)) * (fa) y)))
         (subfield_generated L (fixed_field L (lt_quat_h L e)))`,
  let hecke = assoc "THETA_WEIL_CENTRAL_CHARACTER_HECKE" cbd_a1_casimir_proved
  and inorm =
    assoc "THETA_WEIL_CENTRAL_CHARACTER_IDELE_NORM" cbd_a1_casimir_proved
  and unitary =
    assoc "THETA_WEIL_LIFT_UNITARY_INVARIANT" cbd_a1_casimir_proved
  and datum_tms =
   [`k:B ring`; `m:B ring`; `chi:a1tf_adele->complex`; `s:B->B`;
    `ms:a1tf_adele measure_space`; `d:a1tf_adele->bool`;
    `theta_weil_space (k:B ring,m:B ring)`;
    `theta_weil_act (k:B ring,m:B ring)`;
    `theta_weil_ev (k:B ring,m:B ring)`;
    `theta_weil_eps (k:B ring,m:B ring)`;
    `theta_weil_vector (k:B ring,m:B ring) chi`;
    `theta_weil_level (k:B ring,m:B ring) chi`;
    `theta_weil_bad (k:B ring,m:B ring) chi`; `R:a1tf_adele->bool`] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP cbd_a1_theta_form_dihedral) THEN
  ABBREV_TAC
   `k = subfield_generated (L:B ring) (fixed_field L (lt_quat_h L e))` THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`m:B ring`; `chi:a1tf_adele->complex`; `s:B->B`;
    `ms:a1tf_adele measure_space`; `d:a1tf_adele->bool`;
    `R:a1tf_adele->bool`; `t:(B->bool)->bool`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`theta_weil_level (k:B ring,m:B ring) chi`; `t:(B->bool)->bool`;
    `theta_level_lift (k:B ring,m:B ring) chi s ms d
       (theta_weil_act (k,m),theta_weil_ev (k,m))
       (theta_weil_vector (k,m) chi) R`;
    `theta_central_character (k:B ring,m:B ring) chi
       (theta_weil_eps (k,m))`] THEN
  SUBGOAL_THEN
   `theta_kernel_datum (k:B ring,m:B ring) chi
      (theta_weil_space (k,m),theta_weil_act (k,m),theta_weil_ev (k,m),
       theta_weil_eps (k,m),theta_weil_vector (k,m) chi,
       theta_weil_level (k,m) chi,theta_weil_bad (k,m) chi)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THETA_KERNEL_DATUM_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THRZ_DATUM_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o el 17 o CONJUNCTS o
      GEN_REWRITE_RULE I [theta_kernel_datum]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] hecke) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] inorm) THEN
    EXISTS_TAC `t:(B->bool)->bool` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`gg:a1tf_adele^2^2`; `y:a1tf_adele^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL (datum_tms @ [`gg:a1tf_adele^2^2`; `y:a1tf_adele^2^2`])
      THETA_LEVEL_LIFT_INVARIANT) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`z:a1tf_adele`; `gg:a1tf_adele^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL (datum_tms @ [`z:a1tf_adele`; `gg:a1tf_adele^2^2`])
      THETA_LEVEL_LIFT_CENTRAL) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] unitary) THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`w:B->real`; `fa:((B->complex)->complex)^2^2->complex`;
      `gg:a1tf_adele^2^2`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] A1TF_CASIMIR) THEN
    ASM_REWRITE_TAC[]]);;

remove_type_abbrev "a1tf_adele";;
the_interface := cbd_a1_theta_form_saved_interface;;
type_invention_error := cbd_a1_theta_form_saved_tie;;
