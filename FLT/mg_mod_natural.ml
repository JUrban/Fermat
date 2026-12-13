(* ========================================================================= *)
(* The curve with transcendental j over any field kf above an algebraically  *)
(* closed field K in which M is invertible, and any field om above kf over   *)
(* which the points killed by M number M^2: a map from the points P of       *)
(* exact order M over om to the homomorphisms of the q-expansion function    *)
(* field of Gamma_1(M) into om that send j to the j-invariant of the curve,  *)
(* natural for the automorphisms of om over kf and for the diamond action    *)
(* on the function field, equal at P and -P and nowhere else; and every      *)
(* such homomorphism into an algebraic closure of om comes from a point.     *)
(*                                                                           *)
(* First the universal case kf = K(j), om an algebraic closure: the          *)
(* embedding em with its point P0 is carried to every point Q of order M by  *)
(* an automorphism sg with sg P0 = Q, and sg o em depends on Q only, since   *)
(* an automorphism fixes em exactly when it carries P0 to P0 or -P0. Then    *)
(* the general case: the curve has a model E1 over k1 = K(j) inside kf; in   *)
(* an algebraic closure omb of om the two curves differ by a change of       *)
(* variables, which carries the points over om of order M into those of E1   *)
(* over the algebraic closure of k1 inside omb, compatibly with the          *)
(* automorphisms of omb over kf up to a sign. The values of the resulting    *)
(* homomorphisms into omb are fixed by the automorphisms over om, and the    *)
(* function field is separable over K(j), so they lie in om.                 *)
(*                                                                           *)
(* Numeral priorities: complex, real, num, int from the top, pinned after    *)
(* the needs lines; the interface is restored at the end.                    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/mg_mod_embed_h.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tateslots.ml";;
type_invention_error := false;;
needs "FLT/xhdrdiamondfrob.ml";;
type_invention_error := false;;
needs "FLT/mg_dia_field_x0.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_mod_galois.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_mod_basics.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_laurentsep.ml";;
type_invention_error := false;;
needs "FLT/mg_ffk_sep.ml";;

let mg_mod_natural_saved_interface = !the_interface;;
let mg_mod_natural_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The universal case: kf = K(j) and om an algebraic closure of kf. The      *)
(* embedding em and the point P0 of the embedding theorem; Ps Q = sg o em    *)
(* for an automorphism sg with sg P0 = Q.                                    *)
(* ------------------------------------------------------------------------- *)

let MGNT_UNIVERSAL = prove
 (`!(k0:A ring) M (kf:B ring) (om:C ring) (i1:A->B) (i2:B->C)
    a1 a2 a3 a4 a6.
       algebraically_closed_field k0 /\ ~(M = 0) /\
       ~(ring_of_num k0 M = ring_0 k0) /\
       field kf /\ ring_homomorphism (k0,kf) i1 /\
       algebraic_extension (kf,om) i2 /\ algebraically_closed_field om /\
       a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
       a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
       a6 IN ring_carrier kf /\
       ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
       transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
       subfield_generated kf
        (ec_jinv (kf,a1,a2,a3,a4,a6) INSERT IMAGE i1 (ring_carrier k0)) = kf
       ==> ?Ps.
            (!P. P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M
                 ==> ring_homomorphism
                      (qexp_function_field_c k0 (gammaH M {1}),om) (Ps P) /\
                     (!c. c IN ring_carrier k0
                          ==> Ps P (laurent_const k0 c) = i2 (i1 c)) /\
                     Ps P (modular_jq k0) =
                     i2 (ec_jinv (kf,a1,a2,a3,a4,a6))) /\
            (!sg P y.
                 sg IN group_carrier (galois_group (kf,om) i2) /\
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN ring_carrier (qexp_function_field_c k0 (gammaH M {1}))
                 ==> Ps (ec_map sg P) y = sg (Ps P y)) /\
            (!rho gm P y.
                 (!gm. gm IN congruence_subgroup_0 M
                       ==> rho gm IN group_carrier
                             (galois_group
                               (k0,qexp_function_field_c k0 (gammaH M {1}))
                               (laurent_const k0))) /\
                 (!gm gm'. gm IN congruence_subgroup_0 M /\
                  gm' IN congruence_subgroup_0 M
                           ==> rho (ring_matrix_mul integer_ring gm gm') =
                               rho gm o rho gm') /\
                 is_diamond_pullback_mod_l k0 M {1} rho /\
                     gm IN congruence_subgroup_0 M /\
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN ring_carrier (qexp_function_field_c k0 (gammaH M {1}))
                 ==> Ps (group_zpow
                          (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                          P (gm$1$1)) y = Ps P (rho gm y)) /\
            (!P y.
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN ring_carrier (qexp_function_field_c k0 (gammaH M {1}))
                 ==> Ps (group_inv
                          (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P) y =
                     Ps P y) /\
            (!P P'.
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 P' IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P' = M /\
                 (!y. y IN ring_carrier
                           (qexp_function_field_c k0 (gammaH M {1}))
                      ==> Ps P' y = Ps P y)
                 ==> P' = P \/
                     P' = group_inv
                           (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P) /\
            (!(m:D ring) ka psi.
                 algebraically_closed_field m /\ ring_homomorphism (om,m) ka /\
                 ring_homomorphism
                  (qexp_function_field_c k0 (gammaH M {1}),m) psi /\
                 (!c. c IN ring_carrier k0
                      ==> psi (laurent_const k0 c) = ka (i2 (i1 c))) /\
                 psi (modular_jq k0) = ka (i2 (ec_jinv (kf,a1,a2,a3,a4,a6)))
                 ==> ?P. P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                         group_element_order
                          (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                          P = M /\
                         !y. y IN ring_carrier
                                   (qexp_function_field_c k0 (gammaH M {1}))
                             ==> psi y = ka (Ps P y))`,
  let lty = `:((1->num)->A)#((1->num)->A)->bool` in
  let gen_tac hm =
    MP_TAC(ISPECL
     [`kf:B ring`; `om:C ring`;
      list_mk_icomb "o" [hm; mk_var("ee",mk_fun_ty `:B` lty)];
      `i2:B->C`;
      `ec_jinv (kf:B ring,a1:B,a2,a3,a4,a6) INSERT
       IMAGE (i1:A->B) (ring_carrier k0)`]
     RING_HOMOMORPHISMS_EQ_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN X_GEN_TAC `z:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THENL
     [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k0:A ring) /\
    ec_jinv (kf:B ring,a1,a2,a3,a4,a6) IN ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (kf:B ring) M = ring_0 kf)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:A ring`; `kf:B ring`; `i1:A->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN DISCH_TAC THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_NUM;
                  RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:B ring`; `om:C ring`; `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
    `a6:B`; `M:num`] MGTR_CURVE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `gro = ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)` THEN
  DISCH_THEN(fun t ->
    let l = CONJUNCTS t in
    MAP_EVERY ASSUME_TAC (butlast l) THEN LABEL_TAC "mono" (last l)) THEN
  SUBGOAL_THEN
   `!s t. s IN group_carrier (galois_group (kf:B ring,om:C ring) i2) /\
          t IN group_carrier (galois_group (kf,om) i2)
          ==> s o t IN group_carrier (galois_group (kf,om) i2)`
   (LABEL_TAC "gcomp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* what an element of the Galois group does *)
  SUBGOAL_THEN
   `!s. s IN group_carrier (galois_group (kf:B ring,om:C ring) i2)
        ==> ring_homomorphism (om,om) s /\
            (!x. x IN ring_carrier kf ==> s ((i2:B->C) x) = i2 x) /\
            inverse s IN group_carrier (galois_group (kf,om) i2) /\
            (!Q. ec_map s (ec_map (inverse s) Q) = Q) /\
            (!Q. ec_map (inverse s) (ec_map s Q) = Q) /\
            (!x. s (inverse s x) = x) /\ (!x. inverse s (s x) = x) /\
            (!Q. Q IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)
                 ==> ec_map s Q IN
                     ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) /\
            (!Q. Q IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)
                 ==> ec_map s (group_inv gro Q) =
                     group_inv gro (ec_map s Q)) /\
            (!Q n. Q IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)
                   ==> ec_map s (group_zpow gro Q n) =
                       group_zpow gro (ec_map s Q) n)`
   (LABEL_TAC "gel") THENL
   [X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    USE_THEN "mono" (MP_TAC o SPEC `s:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`i2:B->C`; `s:C->C`; `kf:B ring`; `om:C ring`]
      GALOIS_GROUP_PERMUTES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th) THEN
      MP_TAC(GEN_REWRITE_RULE I [group_homomorphism] th)) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; GALOIS_GROUP_FIXES;
                  GALOIS_GROUP_INVERSE; EC_MAP_INVERSES];
    ALL_TAC] THEN
  (* the embedding and its point; the transitivity *)
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`; `i1:A->B`; `i2:B->C`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`]
   EXISTS_ALGEQUIV_MAP_EQ_OF_ORDER_EQ_OF_TRANSC_J) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "trans") THEN
  MP_TAC(ISPECL [`k0:A ring`; `gammaH M {1}`]
    QEXP_FIELD_CONSTANTS_BASICS) THEN
  ASM_REWRITE_TAC[GAMMAH_SUBSET_SL2Z] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`; `i1:A->B`; `i2:B->C`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`]
   EXISTS_ALGHOM_QEXP_FIELD_GAMMAH_BOT_COMP_EQ_IFF_AND_COMP_DIAMOND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `gal = group_carrier (galois_group (kf:B ring,om:C ring) i2)` THEN
  ABBREV_TAC `ffd = qexp_function_field_c (k0:A ring) (gammaH M {1})` THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`P0:(C#C)option`; `em:(((1->num)->A)#((1->num)->A)->bool)->C`] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC (el i l)) [0;1;2;3;4] THEN
    LABEL_TAC "iff" (el 5 l) THEN LABEL_TAC "pull" (el 6 l)) THEN
  (* ee: kf into the function field, compatible with em *)
  SUBGOAL_THEN `field_extension (k0:A ring,kf:B ring) i1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `kf:B ring`;
    `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `i1:A->B`;
    `laurent_const (k0:A ring)`; `ec_jinv (kf:B ring,a1:B,a2,a3,a4,a6)`;
    `modular_jq (k0:A ring)`]
   CURVE_SUBFIELD_TRANSCENDENTAL_MAP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `ee:B->((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension
     (kf:B ring,ffd:(((1->num)->A)#((1->num)->A)->bool)ring) ee`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN ring_carrier kf
        ==> (em:(((1->num)->A)#((1->num)->A)->bool)->C)
             ((ee:B->((1->num)->A)#((1->num)->A)->bool) v) = (i2:B->C) v`
  ASSUME_TAC THENL
   [gen_tac `em:(((1->num)->A)#((1->num)->A)->bool)->C`; ALL_TAC] THEN
  (* two automorphisms that agree on P0 up to sign agree on the image *)
  SUBGOAL_THEN
   `!s1 s2. s1 IN gal /\ s2 IN gal /\
            (ec_map s1 P0 = ec_map (s2:C->C) (P0:(C#C)option) \/
             ec_map s1 P0 = group_inv gro (ec_map s2 P0))
            ==> !y. y IN ring_carrier ffd
                    ==> (s1:C->C)
                         ((em:(((1->num)->A)#((1->num)->A)->bool)->C) y) =
                        s2 (em y)`
   (LABEL_TAC "key") THENL
   [MAP_EVERY X_GEN_TAC [`s1:C->C`; `s2:C->C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "alt"))) THEN
    USE_THEN "gel" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(s2:C->C) IN gal`))) THEN
    SUBGOAL_THEN `inverse (s2:C->C) o (s1:C->C) IN gal` ASSUME_TAC THENL
     [USE_THEN "gcomp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_map (inverse (s2:C->C)) (ec_map (s1:C->C) (P0:(C#C)option)) = P0 \/
      ec_map (inverse s2) (ec_map s1 P0) = group_inv gro P0`
    ASSUME_TAC THENL
     [REMOVE_THEN "alt" (DISJ_CASES_THEN SUBST1_TAC) THENL
       [ASM_REWRITE_TAC[];
        DISJ2_TAC THEN
        USE_THEN "gel" (fun th ->
          STRIP_ASSUME_TAC(MATCH_MP th
           (ASSUME `inverse (s2:C->C) IN gal`))) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "iff" (MP_TAC o SPEC `inverse (s2:C->C) o (s1:C->C)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM EC_MAP_COMPOSE; o_THM] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "fx") THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "fx" (MP_TAC o
      SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `s2:C->C`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* conversely, automorphisms that agree on the image agree on P0 up to    *)
  (* sign                                                                    *)
  SUBGOAL_THEN
   `!s1 s2. s1 IN gal /\ s2 IN gal /\
            (!y. y IN ring_carrier ffd
                 ==> (s1:C->C)
                      ((em:(((1->num)->A)#((1->num)->A)->bool)->C) y) =
                     s2 (em y))
            ==> ec_map s1 P0 = ec_map (s2:C->C) (P0:(C#C)option) \/
                ec_map s1 P0 = group_inv gro (ec_map s2 P0)`
   (LABEL_TAC "keyc") THENL
   [MAP_EVERY X_GEN_TAC [`s1:C->C`; `s2:C->C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "eq"))) THEN
    USE_THEN "gel" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(s2:C->C) IN gal`))) THEN
    SUBGOAL_THEN `inverse (s2:C->C) o (s1:C->C) IN gal` ASSUME_TAC THENL
     [USE_THEN "gcomp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "iff" (MP_TAC o SPEC `inverse (s2:C->C) o (s1:C->C)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM EC_MAP_COMPOSE; o_THM] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier ffd
          ==> inverse (s2:C->C)
               ((s1:C->C)
                 ((em:(((1->num)->A)#((1->num)->A)->bool)->C) y)) = em y`
     (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      REMOVE_THEN "eq" (MP_TAC o
        SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN (MP_TAC o AP_TERM `ec_map (s2:C->C)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the choice of an automorphism carrying P0 to a given point *)
  ABBREV_TAC
   `cho = \Q:(C#C)option.
           @s:C->C. s IN gal /\ ec_map s (P0:(C#C)option) = Q` THEN
  SUBGOAL_THEN
   `!Q s. s IN gal /\ ec_map (s:C->C) (P0:(C#C)option) = Q
          ==> (cho Q:C->C) IN gal /\ ec_map (cho Q) P0 = Q`
   (LABEL_TAC "chs") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "cho" THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `s:C->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN ec_points (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
        group_element_order gro Q = M
        ==> (cho Q:C->C) IN gal /\ ec_map (cho Q) (P0:(C#C)option) = Q`
   (LABEL_TAC "chm") THENL
   [X_GEN_TAC `Q:(C#C)option` THEN STRIP_TAC THEN
    REMOVE_THEN "trans" (MP_TAC o
      SPECL [`P0:(C#C)option`; `Q:(C#C)option`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:C->C` STRIP_ASSUME_TAC) THEN
    USE_THEN "chs" MATCH_MP_TAC THEN EXISTS_TAC `s:C->C` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the map and its six properties *)
  EXISTS_TAC
   `\(Q:(C#C)option) (y:((1->num)->A)#((1->num)->A)->bool).
        (cho Q:C->C) ((em:(((1->num)->A)#((1->num)->A)->bool)->C) y)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `Q:(C#C)option` THEN STRIP_TAC THEN
    USE_THEN "chm" (MP_TAC o SPEC `Q:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "gel" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th
       (ASSUME `(cho (Q:(C#C)option):C->C) IN gal`))) THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\y. (cho (Q:(C#C)option):C->C)
              ((em:(((1->num)->A)#((1->num)->A)->bool)->C) y)) =
        cho Q o em`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `om:C ring` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(i1:A->B) c IN ring_carrier kf` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]];
    (* natural *)
    MAP_EVERY X_GEN_TAC
     [`sg:C->C`; `Q:(C#C)option`;
      `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "chm" (MP_TAC o SPEC `Q:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "chs" (MP_TAC o SPECL
     [`ec_map (sg:C->C) (Q:(C#C)option)`;
      `(sg:C->C) o (cho (Q:(C#C)option):C->C)`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "gcomp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[GSYM EC_MAP_COMPOSE]];
      STRIP_TAC] THEN
    USE_THEN "key" (MP_TAC o SPECL
     [`(cho (ec_map (sg:C->C) (Q:(C#C)option)):C->C)`;
      `(sg:C->C) o (cho (Q:(C#C)option):C->C)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM EC_MAP_COMPOSE] THEN
      USE_THEN "gcomp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
      ASM_REWRITE_TAC[o_THM]];
    (* the diamond action *)
    MAP_EVERY X_GEN_TAC
     [`rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
               (((1->num)->A)#((1->num)->A)->bool)`;
      `gm:mat2`; `Q:(C#C)option`;
      `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "pull" (MP_TAC o SPECL
     [`rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
               (((1->num)->A)#((1->num)->A)->bool)`; `gm:mat2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sgg:C->C` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comm")))) THEN
    USE_THEN "chm" (MP_TAC o SPEC `Q:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "gel" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th
       (ASSUME `(cho (Q:(C#C)option):C->C) IN gal`))) THEN
    ABBREV_TAC `Q' = group_zpow gro (Q:(C#C)option) ((gm:mat2)$1$1)` THEN
    USE_THEN "chs" (MP_TAC o SPECL
     [`Q':(C#C)option`; `(cho (Q:(C#C)option):C->C) o (sgg:C->C)`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "gcomp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GSYM EC_MAP_COMPOSE]];
      STRIP_TAC] THEN
    USE_THEN "key" (MP_TAC o SPECL
     [`(cho (Q':(C#C)option):C->C)`;
      `(cho (Q:(C#C)option):C->C) o (sgg:C->C)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GSYM EC_MAP_COMPOSE] THEN
      USE_THEN "gcomp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* the sign *)
    MAP_EVERY X_GEN_TAC
     [`Q:(C#C)option`; `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "chm" (MP_TAC o SPEC `Q:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "chm" (MP_TAC o SPEC `group_inv gro (Q:(C#C)option)`) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`gro:((C#C)option)group`; `Q:(C#C)option`]
        GROUP_INV) THEN
      MP_TAC(ISPECL [`gro:((C#C)option)group`; `Q:(C#C)option`]
        GROUP_ELEMENT_ORDER_INV) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      STRIP_TAC] THEN
    USE_THEN "key" (MP_TAC o SPECL
     [`(cho (group_inv gro (Q:(C#C)option)):C->C)`;
      `(cho (Q:(C#C)option):C->C)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
      ASM_REWRITE_TAC[]];
    (* equal maps: the points agree up to sign *)
    MAP_EVERY X_GEN_TAC [`Q:(C#C)option`; `Q':(C#C)option`] THEN
    STRIP_TAC THEN
    USE_THEN "chm" (MP_TAC o SPEC `Q:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "chm" (MP_TAC o SPEC `Q':(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "keyc" (MP_TAC o SPECL
     [`(cho (Q':(C#C)option):C->C)`; `(cho (Q:(C#C)option):C->C)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    (* every normalised homomorphism into an algebraically closed field     *)
    (* above om is one of these followed by the embedding                    *)
    MAP_EVERY X_GEN_TAC
     [`m:D ring`; `ka:C->D`;
      `psi:(((1->num)->A)#((1->num)->A)->bool)->D`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `field (m:D ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `field_extension
       (ffd:(((1->num)->A)#((1->num)->A)->bool)ring,om:C ring) em`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `algebraic_extension
       (ffd:(((1->num)->A)#((1->num)->A)->bool)ring,om:C ring) em`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`ee:B->((1->num)->A)#((1->num)->A)->bool`;
        `em:(((1->num)->A)#((1->num)->A)->bool)->C`; `kf:B ring`;
        `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `om:C ring`]
       ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> r`) THEN
      MATCH_MP_TAC ALGEBRAIC_EXTENSION_EQ THEN EXISTS_TAC `i2:B->C` THEN
      ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `om:C ring`;
      `m:D ring`; `em:(((1->num)->A)#((1->num)->A)->bool)->C`;
      `psi:(((1->num)->A)#((1->num)->A)->bool)->D`]
     ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `hh:C->D`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hhem"))) THEN
    (* the extension agrees with ka on the image of kf *)
    SUBGOAL_THEN
     `!v. v IN ring_carrier kf
          ==> (hh:C->D) ((i2:B->C) v) = (ka:C->D) (i2 v)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`kf:B ring`; `m:D ring`; `(hh:C->D) o (i2:B->C)`;
        `(ka:C->D) o (i2:B->C)`;
        `ec_jinv (kf:B ring,a1:B,a2,a3,a4,a6) INSERT
         IMAGE (i1:A->B) (ring_carrier k0)`]
       RING_HOMOMORPHISMS_EQ_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN X_GEN_TAC `z:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THENL
       [USE_THEN "hhem" (MP_TAC o SPEC `modular_jq (k0:A ring)`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `(em:(((1->num)->A)#((1->num)->A)->bool)->C)
           (laurent_const (k0:A ring) c) = (i2:B->C) ((i1:A->B) c) /\
          (psi:(((1->num)->A)#((1->num)->A)->bool)->D)
           (laurent_const k0 c) = (ka:C->D) (i2 (i1 c)) /\
          laurent_const k0 c IN ring_carrier ffd`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
          ALL_TAC] THEN
        USE_THEN "hhem" (MP_TAC o SPEC `laurent_const (k0:A ring) c`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    (* so it is ka after an automorphism of om over kf *)
    MP_TAC(ISPECL
     [`i2:B->C`; `ka:C->D`; `kf:B ring`; `om:C ring`; `m:D ring`]
     GALOIS_GROUP_BIJ_RING_HOMOMORPHISM_EXTENSIONS_NORMAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[BIJ; SURJ] THEN
    DISCH_THEN(MP_TAC o SPEC `RESTRICTION (ring_carrier om) (hh:C->D)` o
      CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
      ASM_REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:C->C`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "req"))) THEN
    EXISTS_TAC `ec_map (s:C->C) (P0:(C#C)option)` THEN
    USE_THEN "gel" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(s:C->C) IN gal`))) THEN
    USE_THEN "mono" (MP_TAC o SPEC `s:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "chs" (MP_TAC o SPECL
     [`ec_map (s:C->C) (P0:(C#C)option)`; `s:C->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`ec_map (s:C->C)`; `gro:((C#C)option)group`;
        `gro:((C#C)option)group`; `P0:(C#C)option`]
       GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      USE_THEN "key" (MP_TAC o SPECL
       [`(cho (ec_map (s:C->C) (P0:(C#C)option)):C->C)`; `s:C->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "hhem" (MP_TAC o
        SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `(em:(((1->num)->A)#((1->num)->A)->bool)->C) y IN ring_carrier om`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      REMOVE_THEN "req" (MP_TAC o C AP_THM
       `(em:(((1->num)->A)#((1->num)->A)->bool)->C) y`) THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
      DISCH_THEN(ACCEPT_TAC o SYM)]]);;

(* ------------------------------------------------------------------------- *)
(* The general case, with an algebraic closure omb of om: the map Ps on the  *)
(* points of order M over om, its six properties, and every normalised       *)
(* homomorphism into omb as the image of some Ps P.                          *)
(* ------------------------------------------------------------------------- *)

let MGNT_MAIN = prove
 (`!(k0:A ring) M (kf:B ring) (om:C ring) (i1:A->B) (i2:B->C)
    a1 a2 a3 a4 a6.
       algebraically_closed_field k0 /\ ~(M = 0) /\
       ~(ring_of_num k0 M = ring_0 k0) /\
       field kf /\ field om /\
       ring_homomorphism (k0,kf) i1 /\ ring_homomorphism (kf,om) i2 /\
       a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
       a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
       a6 IN ring_carrier kf /\
       ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
       transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
       FINITE {P | P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                   group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                             P M = NONE} /\
       CARD {P | P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                           P M = NONE} = M EXP 2
       ==> ?(omb:(C#num)ring) ib Ps.
            algebraic_extension (om,omb) ib /\
            algebraically_closed_field omb /\
            (!P. P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M
                 ==> ring_homomorphism
                      (qexp_function_field_c k0 (gammaH M {1}),om) (Ps P) /\
                     (!c. c IN ring_carrier k0
                          ==> Ps P (laurent_const k0 c) = i2 (i1 c)) /\
                     Ps P (modular_jq k0) =
                     i2 (ec_jinv (kf,a1,a2,a3,a4,a6))) /\
            (!sg P y.
                 sg IN group_carrier (galois_group (kf,om) i2) /\
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN ring_carrier (qexp_function_field_c k0 (gammaH M {1}))
                 ==> Ps (ec_map sg P) y = sg (Ps P y)) /\
            (!rho gm P y.
                 (!gm. gm IN congruence_subgroup_0 M
                       ==> rho gm IN group_carrier
                             (galois_group
                               (k0,qexp_function_field_c k0 (gammaH M {1}))
                               (laurent_const k0))) /\
                 (!gm gm'. gm IN congruence_subgroup_0 M /\
                  gm' IN congruence_subgroup_0 M
                           ==> rho (ring_matrix_mul integer_ring gm gm') =
                               rho gm o rho gm') /\
                 is_diamond_pullback_mod_l k0 M {1} rho /\
                     gm IN congruence_subgroup_0 M /\
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN ring_carrier (qexp_function_field_c k0 (gammaH M {1}))
                 ==> Ps (group_zpow
                          (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                          P (gm$1$1)) y = Ps P (rho gm y)) /\
            (!P y.
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN ring_carrier (qexp_function_field_c k0 (gammaH M {1}))
                 ==> Ps (group_inv
                          (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P) y =
                     Ps P y) /\
            (!P P'.
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 P' IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P' = M /\
                 (!y. y IN ring_carrier
                           (qexp_function_field_c k0 (gammaH M {1}))
                      ==> Ps P' y = Ps P y)
                 ==> P' = P \/
                     P' = group_inv
                           (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P) /\
            (!psi. ring_homomorphism
                    (qexp_function_field_c k0 (gammaH M {1}),omb) psi /\
                   (!c. c IN ring_carrier k0
                        ==> psi (laurent_const k0 c) = ib (i2 (i1 c))) /\
                   psi (modular_jq k0) =
                   ib (i2 (ec_jinv (kf,a1,a2,a3,a4,a6)))
                   ==> ?P. P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                           group_element_order
                            (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                            P = M /\
                           !y. y IN ring_carrier
                                     (qexp_function_field_c k0 (gammaH M {1}))
                               ==> psi y = ib (Ps P y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k0:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  ABBREV_TAC `jv = ec_jinv (kf:B ring,a1:B,a2,a3,a4,a6)` THEN
  SUBGOAL_THEN `(jv:B) IN ring_carrier kf` ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (k0:A ring,kf:B ring) i1 /\
    ring_monomorphism (kf,om:C ring) i2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k0:A ring,kf:B ring) i1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
  (* k1 = K(j) inside kf *)
  ABBREV_TAC `gs = (jv:B) INSERT IMAGE (i1:A->B) (ring_carrier k0)` THEN
  SUBGOAL_THEN `(gs:B->bool) SUBSET ring_carrier kf` ASSUME_TAC THENL
   [EXPAND_TAC "gs" THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `k1 = subfield_generated (kf:B ring) gs` THEN
  SUBGOAL_THEN
   `field (k1:B ring) /\ gs SUBSET ring_carrier k1 /\
    ring_carrier k1 SUBSET ring_carrier kf /\
    field_extension (k1,kf) I`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k1" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET;
                 RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
                 FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(jv:B) IN ring_carrier k1 /\
    (!c. c IN ring_carrier k0 ==> (i1:A->B) c IN ring_carrier k1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(gs:B->bool) SUBSET ring_carrier k1` THEN
    EXPAND_TAC "gs" THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k0:A ring,k1:B ring) i1 /\
    ring_homomorphism (k1,om:C ring) i2 /\
    ring_monomorphism (k1,kf) I`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "k1" THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      EXPAND_TAC "k1" THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[field_extension]];
    ALL_TAC] THEN
  (* k1 is generated by j and the constants (stated after the uses of the  *)
  (* definition of k1: it is a second equation with k1 on the right)       *)
  SUBGOAL_THEN `subfield_generated (k1:B ring) gs = k1` ASSUME_TAC THENL
   [EXPAND_TAC "k1" THEN MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `transcendental_over (k0:A ring,k1:B ring) i1 jv`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[transcendental_over] THEN
    MP_TAC(ISPECL
     [`i1:A->B`; `I:B->B`; `k0:A ring`; `k1:B ring`; `kf:B ring`; `jv:B`]
     ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (k0:A ring,k1:B ring) i1 /\
    ~(ring_of_num (k1:B ring) M = ring_0 k1) /\
    ~(ring_of_num (kf:B ring) M = ring_0 kf) /\
    ~(ring_of_num (om:C ring) M = ring_0 om)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `a /\ (a ==> b) /\ c /\ (c ==> d) ==> a /\ b /\ c /\ d`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k0:A ring`; `k1:B ring`; `i1:A->B`; `M:num`]
        RING_OF_NUM_NONZERO_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k0:A ring`; `kf:B ring`; `i1:A->B`; `M:num`]
        RING_OF_NUM_NONZERO_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`kf:B ring`; `om:C ring`; `i2:B->C`; `M:num`]
        RING_OF_NUM_NONZERO_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* a curve E1 over k1 with the same j; its coefficients lie in kf *)
  MP_TAC(ISPECL [`k1:B ring`; `jv:B`] EC_JINV_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(b1:B) IN ring_carrier kf /\ b2 IN ring_carrier kf /\
    b3 IN ring_carrier kf /\ b4 IN ring_carrier kf /\
    b6 IN ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_carrier (k1:B ring) SUBSET ring_carrier kf`) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  (* algebraic closures om1 of k1 and omb of om; ka from om1 into omb *)
  MP_TAC(ISPEC `k1:B ring` EXISTS_ALGEBRAIC_CLOSURE) THEN
  MP_TAC(ISPEC `om:C ring` EXISTS_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[algebraic_closure; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`omb:(C#num)ring`; `ib:C->C#num`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`om1:(B#num)ring`; `i3:B->B#num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (k1:B ring,om1:(B#num)ring) i3 /\
    field_extension (om:C ring,omb:(C#num)ring) ib`
  MP_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (k1:B ring,om1:(B#num)ring) i3 /\
    ring_homomorphism (om:C ring,omb:(C#num)ring) ib`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k1:B ring`; `om1:(B#num)ring`; `omb:(C#num)ring`; `i3:B->B#num`;
    `(ib:C->C#num) o (i2:B->C)`] ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `om:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ka:B#num->C#num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kai"))) THEN
  SUBGOAL_THEN
   `ring_monomorphism (om1:(B#num)ring,omb:(C#num)ring) ka /\
    ~(ring_of_num (om1:(B#num)ring) M = ring_0 om1) /\
    ~(ring_of_num (omb:(C#num)ring) M = ring_0 omb)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ c ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      MP_TAC(ISPECL
       [`k1:B ring`; `om1:(B#num)ring`; `i3:B->B#num`; `M:num`]
       RING_OF_NUM_NONZERO_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`om:C ring`; `omb:(C#num)ring`; `ib:C->C#num`; `M:num`]
       RING_OF_NUM_NONZERO_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ka:B#num->C#num) ((i3:B->B#num) jv) = (ib:C->C#num) ((i2:B->C) jv)`
  ASSUME_TAC THENL
   [USE_THEN "kai" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* an endomorphism of omb that fixes kf fixes the coefficients of E1 *)
  SUBGOAL_THEN
   `!ta. (!z. z IN ring_carrier kf
              ==> (ta:C#num->C#num) ((ib:C->C#num) ((i2:B->C) z)) =
                  ib (i2 z))
         ==> ta ((ka:B#num->C#num) ((i3:B->B#num) b1)) = ka (i3 b1) /\
             ta (ka (i3 b2)) = ka (i3 b2) /\
             ta (ka (i3 b3)) = ka (i3 b3) /\
             ta (ka (i3 b4)) = ka (i3 b4) /\
             ta (ka (i3 b6)) = ka (i3 b6)`
   (LABEL_TAC "wfix") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "kai" (fun th ->
      MAP_EVERY (fun b -> MP_TAC(SPEC b th))
       [`b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the universal case for E1 over k1 with the closure om1 *)
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `k1:B ring`; `om1:(B#num)ring`; `i1:A->B`;
    `i3:B->B#num`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
   (INST_TYPE [`:B#num`,`:C`; `:C#num`,`:D`] MGNT_UNIVERSAL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(i3:B->B#num) b1 IN ring_carrier om1 /\ i3 b2 IN ring_carrier om1 /\
    i3 b3 IN ring_carrier om1 /\ i3 b4 IN ring_carrier om1 /\
    i3 b6 IN ring_carrier om1 /\
    (i2:B->C) a1 IN ring_carrier om /\ i2 a2 IN ring_carrier om /\
    i2 a3 IN ring_carrier om /\ i2 a4 IN ring_carrier om /\
    i2 a6 IN ring_carrier om`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k1:B ring`; `om1:(B#num)ring`; `i3:B->B#num`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    MP_TAC(ISPECL [`kf:B ring`; `om:C ring`; `i2:B->C`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`p1 = (i3:B->B#num) b1`; `p2 = (i3:B->B#num) b2`;
    `p3 = (i3:B->B#num) b3`; `p4 = (i3:B->B#num) b4`;
    `p6 = (i3:B->B#num) b6`;
    `q1 = (i2:B->C) a1`; `q2 = (i2:B->C) a2`; `q3 = (i2:B->C) a3`;
    `q4 = (i2:B->C) a4`; `q6 = (i2:B->C) a6`] THEN
  ABBREV_TAC `gr1 = ec_group (om1:(B#num)ring,p1,p2,p3,p4,p6)` THEN
  ABBREV_TAC `gro = ec_group (om:C ring,q1,q2,q3,q4,q6)` THEN
  ABBREV_TAC `ffd = qexp_function_field_c (k0:A ring) (gammaH M {1})` THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `Ps1:((B#num)#(B#num))option->
        (((1->num)->A)#((1->num)->A)->bool)->B#num`
   (fun th ->
      let l = CONJUNCTS th in
      MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
       ["u1",0; "unat",1; "udia",2; "uneg",3; "uinj",4; "ufull",5])) THEN
  (* the two curves over omb: invariants *)
  SUBGOAL_THEN
   `ec_jinv (om1:(B#num)ring,p1,p2,p3,p4,p6) = (i3:B->B#num) jv /\
    ~(ec_disc (om1,p1,p2,p3,p4,p6) = ring_0 om1) /\
    ec_jinv (om:C ring,q1,q2,q3,q4,q6) = (i2:B->C) jv /\
    ~(ec_disc (om,q1,q2,q3,q4,q6) = ring_0 om)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k1:B ring`; `om1:(B#num)ring`; `i3:B->B#num`; `b1:B`; `b2:B`; `b3:B`;
      `b4:B`; `b6:B`] EC_JINV_HOMOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL
     [`k1:B ring`; `om1:(B#num)ring`; `i3:B->B#num`; `b1:B`; `b2:B`; `b3:B`;
      `b4:B`; `b6:B`] EC_DISC_MONOMORPHISM) THEN
    MP_TAC(ISPECL
     [`kf:B ring`; `om:C ring`; `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
      `a6:B`] EC_JINV_HOMOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL
     [`kf:B ring`; `om:C ring`; `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
      `a6:B`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ka:B#num->C#num) p1 IN ring_carrier omb /\
    ka p2 IN ring_carrier omb /\ ka p3 IN ring_carrier omb /\
    ka p4 IN ring_carrier omb /\ ka p6 IN ring_carrier omb /\
    (ib:C->C#num) q1 IN ring_carrier omb /\
    ib q2 IN ring_carrier omb /\ ib q3 IN ring_carrier omb /\
    ib q4 IN ring_carrier omb /\ ib q6 IN ring_carrier omb`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`om1:(B#num)ring`; `omb:(C#num)ring`; `ka:B#num->C#num`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    MP_TAC(ISPECL [`om:C ring`; `omb:(C#num)ring`; `ib:C->C#num`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_jinv (omb:(C#num)ring,(ka:B#num->C#num) p1,ka p2,ka p3,ka p4,ka p6) =
    (ib:C->C#num) ((i2:B->C) jv) /\
    ~(ec_disc (omb,ka p1,ka p2,ka p3,ka p4,ka p6) = ring_0 omb) /\
    ec_jinv (omb,(ib:C->C#num) q1,ib q2,ib q3,ib q4,ib q6) = ib (i2 jv) /\
    ~(ec_disc (omb,ib q1,ib q2,ib q3,ib q4,ib q6) = ring_0 omb)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`om1:(B#num)ring`; `omb:(C#num)ring`; `ka:B#num->C#num`; `p1:B#num`;
      `p2:B#num`; `p3:B#num`; `p4:B#num`; `p6:B#num`]
     EC_JINV_HOMOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL
     [`om1:(B#num)ring`; `omb:(C#num)ring`; `ka:B#num->C#num`; `p1:B#num`;
      `p2:B#num`; `p3:B#num`; `p4:B#num`; `p6:B#num`]
     EC_DISC_MONOMORPHISM) THEN
    MP_TAC(ISPECL
     [`om:C ring`; `omb:(C#num)ring`; `ib:C->C#num`; `q1:C`; `q2:C`; `q3:C`;
      `q4:C`; `q6:C`] EC_JINV_HOMOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL
     [`om:C ring`; `omb:(C#num)ring`; `ib:C->C#num`; `q1:C`; `q2:C`; `q3:C`;
      `q4:C`; `q6:C`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_c4 (omb:(C#num)ring,(ka:B#num->C#num) p1,ka p2,ka p3,ka p4,ka p6) =
      ring_0 omb) /\
    ~(ec_c6 (omb,ka p1,ka p2,ka p3,ka p4,ka p6) = ring_0 omb)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC EC_C4_C6_NONZERO_OF_JINV THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k0:A ring`; `kf:B ring`; `omb:(C#num)ring`; `i1:A->B`;
      `(ib:C->C#num) o (i2:B->C)`; `jv:B`]
     TRANSCENDENTAL_OVER_IMAGE_NOT_NUM) THEN
    ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `om:C ring` THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* the change of variables from the image of E1 to the image of E *)
  MP_TAC(ISPECL
   [`omb:(C#num)ring`;
    `(ka:B#num->C#num) p1`; `(ka:B#num->C#num) p2`; `(ka:B#num->C#num) p3`;
    `(ka:B#num->C#num) p4`; `(ka:B#num->C#num) p6`;
    `(ib:C->C#num) q1`; `(ib:C->C#num) q2`; `(ib:C->C#num) q3`;
    `(ib:C->C#num) q4`; `(ib:C->C#num) q6`] EC_JINV_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[ec_isomorphic; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:C#num`; `r:C#num`; `s:C#num`; `t:C#num`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
  ABBREV_TAC
   `grw = ec_group (omb:(C#num)ring,(ka:B#num->C#num) p1,ka p2,ka p3,ka p4,
                    ka p6)` THEN
  ABBREV_TAC
   `grv = ec_group (omb:(C#num)ring,(ib:C->C#num) q1,ib q2,ib q3,ib q4,
                    ib q6)` THEN
  SUBGOAL_THEN
   `group_homomorphism (gr1,grw) (ec_map (ka:B#num->C#num)) /\
    group_isomorphism (grw,grv) (ec_cov_point omb (u:C#num,r,s,t)) /\
    group_homomorphism (gro,grv) (ec_map (ib:C->C#num))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`om1:(B#num)ring`; `omb:(C#num)ring`; `ka:B#num->C#num`;
        `p1:B#num`; `p2:B#num`; `p3:B#num`; `p4:B#num`; `p6:B#num`]
       EC_MAP_GROUP_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`omb:(C#num)ring`;
        `(ka:B#num->C#num) p1`; `(ka:B#num->C#num) p2`;
        `(ka:B#num->C#num) p3`; `(ka:B#num->C#num) p4`;
        `(ka:B#num->C#num) p6`;
        `u:C#num`; `r:C#num`; `s:C#num`; `t:C#num`]
       EC_COV_GROUP_ISOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`om:C ring`; `omb:(C#num)ring`; `ib:C->C#num`; `q1:C`; `q2:C`;
        `q3:C`; `q4:C`; `q6:C`] EC_MAP_GROUP_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_carrier gr1 = ec_points (om1:(B#num)ring,p1,p2,p3,p4,p6) /\
     group_id gr1 = NONE) /\
    (group_carrier grw =
     ec_points (omb:(C#num)ring,(ka:B#num->C#num) p1,ka p2,ka p3,ka p4,
                ka p6) /\
     group_id grw = NONE) /\
    (group_carrier grv =
     ec_points (omb,(ib:C->C#num) q1,ib q2,ib q3,ib q4,ib q6) /\
     group_id grv = NONE) /\
    (group_carrier gro = ec_points (om:C ring,q1,q2,q3,q4,q6) /\
     group_id gro = NONE)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`om1:(B#num)ring`; `p1:B#num`; `p2:B#num`; `p3:B#num`; `p4:B#num`;
      `p6:B#num`] EC_GROUP) THEN
    MP_TAC(ISPECL
     [`omb:(C#num)ring`;
      `(ka:B#num->C#num) p1`; `(ka:B#num->C#num) p2`;
      `(ka:B#num->C#num) p3`; `(ka:B#num->C#num) p4`;
      `(ka:B#num->C#num) p6`] EC_GROUP) THEN
    MP_TAC(ISPECL
     [`omb:(C#num)ring`;
      `(ib:C->C#num) q1`; `(ib:C->C#num) q2`; `(ib:C->C#num) q3`;
      `(ib:C->C#num) q4`; `(ib:C->C#num) q6`] EC_GROUP) THEN
    MP_TAC(ISPECL
     [`om:C ring`; `q1:C`; `q2:C`; `q3:C`; `q4:C`; `q6:C`] EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the Galois group of om1 over k1 on the points; the torsion over omb *)
  MP_TAC(ISPECL
   [`k1:B ring`; `om1:(B#num)ring`; `i3:B->B#num`; `b1:B`; `b2:B`; `b3:B`;
    `b4:B`; `b6:B`; `M:num`] MGTR_CURVE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "mono1") THEN
  MP_TAC(ISPECL
   [`om:C ring`; `omb:(C#num)ring`; `ib:C->C#num`; `q1:C`; `q2:C`; `q3:C`;
    `q4:C`; `q6:C`; `M:num`] MGTR_CURVE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in MP_TAC(el 6 l) THEN MP_TAC(el 5 l)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`om1:(B#num)ring`; `omb:(C#num)ring`; `ka:B#num->C#num`; `p1:B#num`;
    `p2:B#num`; `p3:B#num`; `p4:B#num`; `p6:B#num`; `M:num`]
   MGGN_TORSION_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lift") THEN
  (* the three monomorphisms and what they do *)
  SUBGOAL_THEN
   `group_monomorphism (gr1,grw) (ec_map (ka:B#num->C#num)) /\
    group_monomorphism (grw,grv) (ec_cov_point omb (u:C#num,r,s,t)) /\
    group_monomorphism (gro,grv) (ec_map (ib:C->C#num))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[group_monomorphism] THEN
      MAP_EVERY X_GEN_TAC
       [`x:((B#num)#(B#num))option`; `y:((B#num)#(B#num))option`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`om1:(B#num)ring`; `omb:(C#num)ring`; `ka:B#num->C#num`;
        `p1:B#num`; `p2:B#num`; `p3:B#num`; `p4:B#num`; `p6:B#num`;
        `x:((B#num)#(B#num))option`; `y:((B#num)#(B#num))option`]
       EC_MAP_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC EC_POINTS_IN_IMP_CURVE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_MONOMORPHISM THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[group_monomorphism] THEN
      MAP_EVERY X_GEN_TAC [`x:(C#C)option`; `y:(C#C)option`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`om:C ring`; `omb:(C#num)ring`; `ib:C->C#num`; `q1:C`; `q2:C`;
        `q3:C`; `q4:C`; `q6:C`; `x:(C#C)option`; `y:(C#C)option`]
       EC_MAP_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC EC_POINTS_IN_IMP_CURVE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. R IN ec_points (omb:(C#num)ring,(ib:C->C#num) q1,ib q2,ib q3,
                        ib q4,ib q6)
        ==> ?R'. R' IN ec_points (omb,(ka:B#num->C#num) p1,ka p2,ka p3,
                                  ka p4,ka p6) /\
                 ec_cov_point omb (u:C#num,r,s,t) R' = R`
   (LABEL_TAC "covsur") THENL
   [UNDISCH_TAC
     `group_isomorphism (grw,grv) (ec_cov_point omb (u:C#num,r,s,t))` THEN
    ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `cm = \Q:((B#num)#(B#num))option.
           ec_cov_point (omb:(C#num)ring) (u:C#num,r,s,t)
            (ec_map (ka:B#num->C#num) Q)` THEN
  SUBGOAL_THEN
   `group_monomorphism (gr1,grv)
     (cm:((B#num)#(B#num))option->((C#num)#(C#num))option)`
  ASSUME_TAC THENL
   [EXPAND_TAC "cm" THEN
    MP_TAC(ISPECL
     [`gr1:(((B#num)#(B#num))option)group`;
      `grw:(((C#num)#(C#num))option)group`;
      `grv:(((C#num)#(C#num))option)group`;
      `ec_map (ka:B#num->C#num)`;
      `ec_cov_point (omb:(C#num)ring) (u:C#num,r,s,t)`]
     GROUP_MONOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_map (ka:B#num->C#num)`; `gr1:(((B#num)#(B#num))option)group`;
    `grw:(((C#num)#(C#num))option)group`] GROUP_MONOMORPHISM_CLAUSES) THEN
  MP_TAC(ISPECL
   [`ec_cov_point (omb:(C#num)ring) (u:C#num,r,s,t)`;
    `grw:(((C#num)#(C#num))option)group`;
    `grv:(((C#num)#(C#num))option)group`] GROUP_MONOMORPHISM_CLAUSES) THEN
  MP_TAC(ISPECL
   [`ec_map (ib:C->C#num)`; `gro:((C#C)option)group`;
    `grv:(((C#num)#(C#num))option)group`] GROUP_MONOMORPHISM_CLAUSES) THEN
  MP_TAC(ISPECL
   [`cm:((B#num)#(B#num))option->((C#num)#(C#num))option`;
    `gr1:(((B#num)#(B#num))option)group`;
    `grv:(((C#num)#(C#num))option)group`] GROUP_MONOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
     ["cmin",0; "cminv",1; "cmz",2; "cminj",3; "cmord",4]) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
     ["ibin",0; "ibinv",1; "ibz",2; "ibinj",3; "ibord",4]) THEN
  DISCH_THEN(LABEL_TAC "covord" o el 4 o CONJUNCTS) THEN
  DISCH_THEN(LABEL_TAC "kain" o el 0 o CONJUNCTS) THEN
  SUBGOAL_THEN `!z:B. z IN ring_carrier k1 ==> z IN ring_carrier kf`
   (LABEL_TAC "k1kf") THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the point av P of E1 over om1 that corresponds to a point P over om *)
  ABBREV_TAC
   `av = \P:(C#C)option.
           @Q. Q IN ec_points (om1:(B#num)ring,p1,p2,p3,p4,p6) /\
               (cm:((B#num)#(B#num))option->((C#num)#(C#num))option) Q =
               ec_map (ib:C->C#num) P` THEN
  SUBGOAL_THEN
   `!P Q. Q IN ec_points (om1:(B#num)ring,p1,p2,p3,p4,p6) /\
          (cm:((B#num)#(B#num))option->((C#num)#(C#num))option) Q =
          ec_map (ib:C->C#num) P
          ==> (av:(C#C)option->((B#num)#(B#num))option) P = Q`
   (LABEL_TAC "avs") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "av" THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `Q':((B#num)#(B#num))option` THEN REWRITE_TAC[] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      USE_THEN "cminj" (MP_TAC o SPECL
       [`Q':((B#num)#(B#num))option`; `Q:((B#num)#(B#num))option`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ec_points (om:C ring,q1,q2,q3,q4,q6) /\
        group_element_order gro P = M
        ==> (av:(C#C)option->((B#num)#(B#num))option) P IN
            ec_points (om1:(B#num)ring,p1,p2,p3,p4,p6) /\
            (cm:((B#num)#(B#num))option->((C#num)#(C#num))option) (av P) =
            ec_map (ib:C->C#num) P /\
            group_element_order gr1 (av P) = M`
   (LABEL_TAC "avm") THENL
   [X_GEN_TAC `P:(C#C)option` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_map (ib:C->C#num) P IN
      ec_points (omb:(C#num)ring,ib q1,ib q2,ib q3,ib q4,ib q6) /\
      group_element_order grv (ec_map ib P) = M`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "ibin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "ibord" (MP_TAC o SPEC `P:(C#C)option`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "covsur" (MP_TAC o SPEC `ec_map (ib:C->C#num) P`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `R':((C#num)#(C#num))option`
      STRIP_ASSUME_TAC) THEN
    USE_THEN "covord" (MP_TAC o SPEC `R':((C#num)#(C#num))option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`grw:(((C#num)#(C#num))option)group`; `R':((C#num)#(C#num))option`]
     GROUP_POW_ELEMENT_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "lift" (MP_TAC o SPEC `R':((C#num)#(C#num))option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:((B#num)#(B#num))option`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(cm:((B#num)#(B#num))option->((C#num)#(C#num))option) Q =
      ec_map (ib:C->C#num) P`
    ASSUME_TAC THENL [EXPAND_TAC "cm" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "avs" (MP_TAC o SPECL
     [`P:(C#C)option`; `Q:((B#num)#(B#num))option`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cmord" (MP_TAC o SPEC `Q:((B#num)#(B#num))option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  (* an endomorphism ta of omb over kf that carries P to P1: the            *)
  (* homomorphisms of the two points differ by ta                           *)
  SUBGOAL_THEN
   `!ta P P1 y.
        ring_homomorphism (omb:(C#num)ring,omb) ta /\
        (!z. z IN ring_carrier kf
             ==> ta ((ib:C->C#num) ((i2:B->C) z)) = ib (i2 z)) /\
        P IN ec_points (om:C ring,q1,q2,q3,q4,q6) /\
        group_element_order gro P = M /\
        P1 IN ec_points (om,q1,q2,q3,q4,q6) /\
        group_element_order gro P1 = M /\
        ec_map ib P1 = ec_map ta (ec_map ib P) /\
        y IN ring_carrier ffd
        ==> (ka:B#num->C#num)
             ((Ps1:((B#num)#(B#num))option->
                   (((1->num)->A)#((1->num)->A)->bool)->B#num)
               ((av:(C#C)option->((B#num)#(B#num))option) P1) y) =
            ta (ka (Ps1 (av P) y))`
   (LABEL_TAC "nat") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "tafix") STRIP_ASSUME_TAC)) THEN
    USE_THEN "avm" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "avm" (MP_TAC o SPEC `P1:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `Q = (av:(C#C)option->((B#num)#(B#num))option) P` THEN
    ABBREV_TAC `Q1 = (av:(C#C)option->((B#num)#(B#num))option) P1` THEN
    (* ta restricts to an element sg0 of the Galois group of om1 over k1 *)
    MP_TAC(ISPECL
     [`k1:B ring`; `om1:(B#num)ring`; `omb:(C#num)ring`; `i3:B->B#num`;
      `ka:B#num->C#num`; `ta:C#num->C#num`] MGGN_GALOIS_LIFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      USE_THEN "kai" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(z:B) IN ring_carrier k1`)]) THEN
      USE_THEN "tafix" MATCH_MP_TAC THEN
      USE_THEN "k1kf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg0:B#num->B#num`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgka"))) THEN
    (* the change of variables commutes with ta up to one sign *)
    MP_TAC(ISPECL
     [`omb:(C#num)ring`; `ta:C#num->C#num`;
      `(ka:B#num->C#num) p1`; `(ka:B#num->C#num) p2`;
      `(ka:B#num->C#num) p3`; `(ka:B#num->C#num) p4`;
      `(ka:B#num->C#num) p6`;
      `(ib:C->C#num) q1`; `(ib:C->C#num) q2`; `(ib:C->C#num) q3`;
      `(ib:C->C#num) q4`; `(ib:C->C#num) q6`;
      `u:C#num`; `r:C#num`; `s:C#num`; `t:C#num`] MGGN_COV_GALOIS_SIGN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "wfix" (MP_TAC o SPEC `ta:C#num->C#num`) THEN
      ANTS_TAC THENL [USE_THEN "tafix" ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REMOVE_THEN "tafix" (fun th ->
        MAP_EVERY (fun a -> MP_TAC(SPEC a th))
         [`a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `eps:int`
     (CONJUNCTS_THEN2 (LABEL_TAC "epsd") (LABEL_TAC "sign"))) THEN
    (* sg0 on the points of E1 *)
    USE_THEN "mono1" (MP_TAC o SPEC `sg0:B#num->B#num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_MONOMORPHISM_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      LABEL_TAC "s0in" (el 0 l) THEN LABEL_TAC "s0ord" (el 4 l)) THEN
    SUBGOAL_THEN
     `ec_map (sg0:B#num->B#num) (Q:((B#num)#(B#num))option) IN
      ec_points (om1:(B#num)ring,p1,p2,p3,p4,p6) /\
      group_element_order gr1 (ec_map sg0 Q) = M`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "s0in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "s0ord" (MP_TAC o SPEC `Q:((B#num)#(B#num))option`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(Ps1:((B#num)#(B#num))option->
           (((1->num)->A)#((1->num)->A)->bool)->B#num)
        (ec_map (sg0:B#num->B#num) Q) y = sg0 (Ps1 Q y) /\
      Ps1 Q y IN ring_carrier om1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "unat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "u1" (MP_TAC o SPEC `Q:((B#num)#(B#num))option`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th ->
          ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
           (CONJ (CONJUNCT1 th)
             (ASSUME `(y:((1->num)->A)#((1->num)->A)->bool) IN
                      ring_carrier ffd`))))];
      ALL_TAC] THEN
    ABBREV_TAC
     `Qs = ec_map (sg0:B#num->B#num) (Q:((B#num)#(B#num))option)` THEN
    SUBGOAL_THEN
     `ec_map (ta:C#num->C#num)
       (ec_map (ka:B#num->C#num) (Q:((B#num)#(B#num))option)) =
      ec_map ka (Qs:((B#num)#(B#num))option)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`om1:(B#num)ring`; `ka:B#num->C#num`; `sg0:B#num->B#num`;
        `ta:C#num->C#num`; `p1:B#num`; `p2:B#num`; `p3:B#num`; `p4:B#num`;
        `p6:B#num`; `Q:((B#num)#(B#num))option`]
       EC_MAP_COMPOSE_COMMUTE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "sgka" ACCEPT_TAC;
          MATCH_MP_TAC EC_POINTS_IN_IMP_CURVE THEN ASM_REWRITE_TAC[]];
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_cov_point (omb:(C#num)ring) (u:C#num,r,s,t)
       (ec_map (ka:B#num->C#num) (Q:((B#num)#(B#num))option)) =
      ec_map (ib:C->C#num) P`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME
       `(cm:((B#num)#(B#num))option->((C#num)#(C#num))option) Q =
        ec_map (ib:C->C#num) P`) THEN
      EXPAND_TAC "cm" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    (* so av P1 is plus or minus the image of av P under sg0 *)
    SUBGOAL_THEN
     `(Q1:((B#num)#(B#num))option) = group_zpow gr1 Qs eps`
    SUBST_ALL_TAC THENL
     [SUBGOAL_THEN
       `group_zpow gr1 (Qs:((B#num)#(B#num))option) eps IN
        ec_points (om1:(B#num)ring,p1,p2,p3,p4,p6)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`gr1:(((B#num)#(B#num))option)group`;
          `Qs:((B#num)#(B#num))option`; `eps:int`] GROUP_ZPOW) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "cminj" (MP_TAC o SPECL
       [`Q1:((B#num)#(B#num))option`;
        `group_zpow gr1 (Qs:((B#num)#(B#num))option) eps`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "cmz" (MP_TAC o SPECL
       [`Qs:((B#num)#(B#num))option`; `eps:int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "cm" THEN
      USE_THEN "sign" (MP_TAC o SPEC
       `ec_map (ka:B#num->C#num) (Q:((B#num)#(B#num))option)`) THEN
      ANTS_TAC THENL
       [USE_THEN "kain" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    (* the homomorphism of plus or minus Qs is that of Qs *)
    SUBGOAL_THEN
     `(Ps1:((B#num)#(B#num))option->
           (((1->num)->A)#((1->num)->A)->bool)->B#num)
        (group_zpow gr1 Qs eps) y = Ps1 Qs y`
    SUBST1_TAC THENL
     [REMOVE_THEN "epsd" (DISJ_CASES_THEN SUBST1_TAC) THENL
       [ASM_SIMP_TAC[GROUP_ZPOW_1];
        ASM_SIMP_TAC[GROUP_ZPOW_NEG; GROUP_ZPOW_1] THEN
        USE_THEN "uneg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "sgka" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the values lie in the image of om: the function field is separable     *)
  (* over K(j) and the values are fixed by the Galois group of omb over om  *)
  MP_TAC(ISPECL [`k0:A ring`; `gammaH M {1}`]
    QEXP_FIELD_CONSTANTS_BASICS) THEN
  ASM_REWRITE_TAC[GAMMAH_SUBSET_SL2Z] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:A ring`; `M:num`]
    SEPARABLE_ADJOIN_JQ_QEXP_FIELD_GAMMA1) THEN
  ASM_REWRITE_TAC[GSYM GAMMAH_TRIVIAL] THEN
  ABBREV_TAC
   `kx = subfield_generated ffd
          (modular_jq (k0:A ring) INSERT
           IMAGE (laurent_const k0) (ring_carrier k0))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!ta. ta IN group_carrier (galois_group (om:C ring,omb:(C#num)ring) ib)
         ==> ring_homomorphism (omb,omb) ta /\
             (!x. x IN ring_carrier om ==> ta (ib x) = ib x)`
   (LABEL_TAC "galb") THENL
   [SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; GALOIS_GROUP_FIXES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier kf ==> (i2:B->C) z IN ring_carrier om`
   (LABEL_TAC "i2om") THENL
   [MP_TAC(ISPECL [`kf:B ring`; `om:C ring`; `i2:B->C`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ta P. (!x. x IN ring_carrier om
                ==> (ta:C#num->C#num) ((ib:C->C#num) x) = ib x) /\
           P IN ec_points (om:C ring,q1,q2,q3,q4,q6)
           ==> ec_map ib P = ec_map ta (ec_map ib P)`
   (LABEL_TAC "tafixp") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`om:C ring`; `ib:C->C#num`; `I:C->C`; `ta:C#num->C#num`; `q1:C`;
      `q2:C`; `q3:C`; `q4:C`; `q6:C`; `P:(C#C)option`]
     EC_MAP_COMPOSE_COMMUTE) THEN
    REWRITE_TAC[I_THM; EC_MAP_I] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:C` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_POINTS_IN_IMP_CURVE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ec_points (om:C ring,q1,q2,q3,q4,q6) /\
        group_element_order gro P = M
        ==> ?hp. ring_homomorphism (ffd,om) hp /\
                 !y. y IN ring_carrier ffd
                     ==> (ib:C->C#num) (hp y) =
                         (ka:B#num->C#num)
                          ((Ps1:((B#num)#(B#num))option->
                                (((1->num)->A)#((1->num)->A)->bool)->B#num)
                            ((av:(C#C)option->((B#num)#(B#num))option) P)
                            y)`
   (LABEL_TAC "fac") THENL
   [X_GEN_TAC `P:(C#C)option` THEN STRIP_TAC THEN
    USE_THEN "avm" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `Q = (av:(C#C)option->((B#num)#(B#num))option) P` THEN
    USE_THEN "u1" (MP_TAC o SPEC `Q:((B#num)#(B#num))option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "qc") ASSUME_TAC)) THEN
    ABBREV_TAC
     `w = (ka:B#num->C#num) o
          ((Ps1:((B#num)#(B#num))option->
                (((1->num)->A)#((1->num)->A)->bool)->B#num) Q)` THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (ffd,omb:(C#num)ring)
       (w:(((1->num)->A)#((1->num)->A)->bool)->C#num) /\
      (!y. w y = (ka:B#num->C#num) (Ps1 (Q:((B#num)#(B#num))option) y))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `om1:(B#num)ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`w:(((1->num)->A)#((1->num)->A)->bool)->C#num`; `ib:C->C#num`;
      `kx:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `om:C ring`;
      `omb:(C#num)ring`] SEPARABLE_HOMOMORPHISM_FIXED_IMAGE_IN_BASE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "kx" THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_IMAGE_SUBSET THEN
        EXISTS_TAC `omb:(C#num)ring` THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
          ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
          REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
          ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL
           [`k0:A ring`; `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`;
            `laurent_const (k0:A ring)`] RING_HOMOMORPHISM_IN_CARRIER) THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_INSERT] THEN
          ASM_REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
           [EXISTS_TAC `(i2:B->C) jv` THEN ASM_REWRITE_TAC[] THEN
            USE_THEN "i2om" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            X_GEN_TAC `c:A` THEN DISCH_TAC THEN
            EXISTS_TAC `(i2:B->C) ((i1:A->B) c)` THEN
            SUBGOAL_THEN `(i1:A->B) c IN ring_carrier k1` ASSUME_TAC THENL
             [ASM_SIMP_TAC[]; ALL_TAC] THEN
            SUBGOAL_THEN `(i1:A->B) c IN ring_carrier kf` ASSUME_TAC THENL
             [USE_THEN "k1kf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              ALL_TAC] THEN
            CONJ_TAC THENL
             [USE_THEN "qc" (fun th ->
                REWRITE_TAC[MATCH_MP th
                 (ASSUME `(c:A) IN ring_carrier k0`)]) THEN
              USE_THEN "kai" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              USE_THEN "i2om" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]];
        MAP_EVERY X_GEN_TAC
         [`ta:C#num->C#num`; `y:((1->num)->A)#((1->num)->A)->bool`] THEN
        STRIP_TAC THEN
        USE_THEN "galb" (fun th ->
          STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
           `(ta:C#num->C#num) IN
            group_carrier (galois_group (om:C ring,omb:(C#num)ring) ib)`)))
        THEN
        USE_THEN "nat" (MP_TAC o SPECL
         [`ta:C#num->C#num`; `P:(C#C)option`; `P:(C#C)option`;
          `y:((1->num)->A)#((1->num)->A)->bool`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
            FIRST_X_ASSUM MATCH_MP_TAC THEN
            USE_THEN "i2om" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            USE_THEN "tafixp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`w:(((1->num)->A)#((1->num)->A)->bool)->C#num`; `ib:C->C#num`;
      `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `om:C ring`;
      `omb:(C#num)ring`] RING_HOMOMORPHISM_MONOMORPHISM_FACTOR) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the map Ps *)
  ABBREV_TAC
   `Ps = \P:(C#C)option.
           @hp:(((1->num)->A)#((1->num)->A)->bool)->C.
              ring_homomorphism (ffd,om:C ring) hp /\
              !y. y IN ring_carrier ffd
                  ==> (ib:C->C#num) (hp y) =
                      (ka:B#num->C#num)
                       ((Ps1:((B#num)#(B#num))option->
                             (((1->num)->A)#((1->num)->A)->bool)->B#num)
                         ((av:(C#C)option->((B#num)#(B#num))option) P)
                         y)` THEN
  SUBGOAL_THEN
   `!P. P IN ec_points (om:C ring,q1,q2,q3,q4,q6) /\
        group_element_order gro P = M
        ==> ring_homomorphism (ffd,om)
             ((Ps:(C#C)option->
                  (((1->num)->A)#((1->num)->A)->bool)->C) P) /\
            !y. y IN ring_carrier ffd
                ==> (ib:C->C#num) (Ps P y) =
                    (ka:B#num->C#num)
                     ((Ps1:((B#num)#(B#num))option->
                           (((1->num)->A)#((1->num)->A)->bool)->B#num)
                       ((av:(C#C)option->((B#num)#(B#num))option) P) y)`
   (LABEL_TAC "pss") THENL
   [X_GEN_TAC `P:(C#C)option` THEN DISCH_TAC THEN
    REMOVE_THEN "fac" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "Ps" THEN DISCH_THEN(ACCEPT_TAC o SELECT_RULE);
    ALL_TAC] THEN
  (* injectivity of ib and ka, the constants, and the torsion over om       *)
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier om /\ y IN ring_carrier om /\
           (ib:C->C#num) x = ib y ==> x = y) /\
    (!x y. x IN ring_carrier om1 /\ y IN ring_carrier om1 /\
           (ka:B#num->C#num) x = ka y ==> x = y)`
   (CONJUNCTS_THEN2 (LABEL_TAC "ibm") (LABEL_TAC "kam")) THENL
   [MP_TAC(ASSUME `ring_monomorphism (om:C ring,omb:(C#num)ring) ib`) THEN
    MP_TAC(ASSUME
     `ring_monomorphism (om1:(B#num)ring,omb:(C#num)ring) ka`) THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      ACCEPT_TAC(CONJ (CONJUNCT2 th2) (CONJUNCT2 th1))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier (k0:A ring)
        ==> laurent_const k0 c IN
            ring_carrier (ffd:(((1->num)->A)#((1->num)->A)->bool)ring)`
   (LABEL_TAC "cin") THENL
   [MP_TAC(ISPECL
     [`k0:A ring`; `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `laurent_const (k0:A ring)`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. R IN ec_points (omb:(C#num)ring,(ib:C->C#num) q1,ib q2,ib q3,
                        ib q4,ib q6) /\
        group_pow grv R M = NONE
        ==> ?P. P IN ec_points (om:C ring,q1,q2,q3,q4,q6) /\
                group_pow gro P M = NONE /\ ec_map ib P = R`
   (LABEL_TAC "tsur") THENL
   [SUBGOAL_THEN
     `IMAGE (ec_map (ib:C->C#num))
            {P | P IN ec_points (om:C ring,q1,q2,q3,q4,q6) /\
                 group_pow gro P M = NONE} =
      {R | R IN ec_points (omb:(C#num)ring,ib q1,ib q2,ib q3,ib q4,
                           ib q6) /\
           group_pow grv R M = NONE}`
    MP_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `P:(C#C)option` THEN STRIP_TAC THEN CONJ_TAC THENL
         [USE_THEN "ibin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[GSYM GROUP_NPOW] THEN
        USE_THEN "ibz" (fun th ->
          REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
           `(P:(C#C)option) IN ec_points (om:C ring,q1,q2,q3,q4,q6)`))])
        THEN ASM_REWRITE_TAC[GROUP_NPOW; ec_map];
        MP_TAC(ISPECL
         [`ec_map (ib:C->C#num)`;
          `{P | P IN ec_points (om:C ring,q1,q2,q3,q4,q6) /\
                group_pow gro P M = NONE}`] CARD_IMAGE_INJ) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`x:(C#C)option`; `y:(C#C)option`] THEN
        STRIP_TAC THEN
        USE_THEN "ibinj" (MP_TAC o SPECL
         [`x:(C#C)option`; `y:(C#C)option`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  (* the witnesses and the six properties *)
  MAP_EVERY EXISTS_TAC
   [`omb:(C#num)ring`; `ib:C->C#num`;
    `Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* a homomorphism, normalised at the constants and at j *)
    X_GEN_TAC `P:(C#C)option` THEN STRIP_TAC THEN
    USE_THEN "pss" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pv")) THEN
    USE_THEN "avm" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "u1" (MP_TAC o SPEC
     `(av:(C#C)option->((B#num)#(B#num))option) P`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "qc") ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `om:C ring`;
      `(Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C) P`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pin") THEN
    CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `laurent_const (k0:A ring) c IN
        ring_carrier (ffd:(((1->num)->A)#((1->num)->A)->bool)ring) /\
        (i1:A->B) c IN ring_carrier k1`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "cin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      USE_THEN "ibm" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "pin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "i2om" MATCH_MP_TAC THEN USE_THEN "k1kf" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "pv" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
         `laurent_const (k0:A ring) c IN
          ring_carrier (ffd:(((1->num)->A)#((1->num)->A)->bool)ring)`)]) THEN
        USE_THEN "qc" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `(c:A) IN ring_carrier k0`)]) THEN
        USE_THEN "kai" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      USE_THEN "ibm" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "pin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "i2om" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "pv" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
         `modular_jq (k0:A ring) IN
          ring_carrier (ffd:(((1->num)->A)#((1->num)->A)->bool)ring)`)]) THEN
        ASM_REWRITE_TAC[]]];
    (* natural for the Galois group of om over kf *)
    MAP_EVERY X_GEN_TAC
     [`sg:C->C`; `P:(C#C)option`; `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    MAP_EVERY (fun a -> MP_TAC(ISPECL
      [`i2:B->C`; `sg:C->C`; `kf:B ring`; `om:C ring`; a]
      GALOIS_GROUP_FIXES))
     [`a6:B`; `a4:B`; `a3:B`; `a2:B`; `a1:B`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`i2:B->C`; `sg:C->C`; `kf:B ring`; `om:C ring`]
      GALOIS_GROUP_RING_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_monomorphism (gro,gro) (ec_map (sg:C->C))`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_monomorphism] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`om:C ring`; `om:C ring`; `sg:C->C`; `q1:C`; `q2:C`; `q3:C`;
          `q4:C`; `q6:C`] EC_MAP_GROUP_HOMOMORPHISM) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY X_GEN_TAC [`x:(C#C)option`; `z:(C#C)option`] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL
         [`om:C ring`; `om:C ring`; `sg:C->C`; `q1:C`; `q2:C`; `q3:C`;
          `q4:C`; `q6:C`; `x:(C#C)option`; `z:(C#C)option`]
         EC_MAP_INJECTIVE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
        MATCH_MP_TAC EC_POINTS_IN_IMP_CURVE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ec_map (sg:C->C)`; `gro:((C#C)option)group`; `gro:((C#C)option)group`]
     GROUP_MONOMORPHISM_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      LABEL_TAC "sgin" (el 0 l) THEN LABEL_TAC "sgord" (el 4 l)) THEN
    SUBGOAL_THEN
     `ec_map (sg:C->C) P IN ec_points (om:C ring,q1,q2,q3,q4,q6) /\
      group_element_order gro (ec_map sg P) = M`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "sgin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "sgord" (MP_TAC o SPEC `P:(C#C)option`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC `P' = ec_map (sg:C->C) (P:(C#C)option)` THEN
    MP_TAC(ISPECL
     [`i2:B->C`; `ib:C->C#num`; `kf:B ring`; `om:C ring`;
      `omb:(C#num)ring`; `sg:C->C`]
     GALOIS_GROUP_EXTEND_ALGEBRAIC_CLOSURE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sgb:C#num->C#num`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgb"))) THEN
    MP_TAC(ISPECL
     [`(ib:C->C#num) o (i2:B->C)`; `sgb:C#num->C#num`; `kf:B ring`;
      `omb:(C#num)ring`] GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier kf
          ==> (sgb:C#num->C#num) ((ib:C->C#num) ((i2:B->C) z)) = ib (i2 z)`
     (LABEL_TAC "sgbfix") THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`(ib:C->C#num) o (i2:B->C)`; `sgb:C#num->C#num`; `kf:B ring`;
        `omb:(C#num)ring`; `z:B`] GALOIS_GROUP_FIXES) THEN
      ASM_REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    USE_THEN "nat" (MP_TAC o SPECL
     [`sgb:C#num->C#num`; `P:(C#C)option`; `P':(C#C)option`;
      `y:((1->num)->A)#((1->num)->A)->bool`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      TRY(CONJ_TAC THENL [USE_THEN "sgbfix" ACCEPT_TAC; ALL_TAC]) THEN
      EXPAND_TAC "P'" THEN
      MP_TAC(ISPECL
       [`om:C ring`; `ib:C->C#num`; `sg:C->C`; `sgb:C#num->C#num`; `q1:C`;
        `q2:C`; `q3:C`; `q4:C`; `q6:C`; `P:(C#C)option`]
       EC_MAP_COMPOSE_COMMUTE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `x:C` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
          USE_THEN "sgb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC EC_POINTS_IN_IMP_CURVE THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[]];
      DISCH_TAC] THEN
    USE_THEN "pss" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pv")) THEN
    USE_THEN "pss" (MP_TAC o SPEC `P':(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pv'")) THEN
    SUBGOAL_THEN
     `(Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C) P y IN
      ring_carrier om /\
      Ps (P':(C#C)option) y IN ring_carrier om`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ffd:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "ibm" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`i2:B->C`; `sg:C->C`; `kf:B ring`; `om:C ring`;
        `(Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C) P y`]
       GALOIS_GROUP_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "sgb" (MP_TAC o SPEC
       `(Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C) P y`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "pv" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier ffd`)]) THEN
      USE_THEN "pv'" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier ffd`)]) THEN
      ASM_REWRITE_TAC[]];
    (* the diamond action *)
    MAP_EVERY X_GEN_TAC
     [`rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
               (((1->num)->A)#((1->num)->A)->bool)`;
      `gm:mat2`; `P:(C#C)option`; `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `gm:mat2`] GAMMA0_DIAGONAL_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    SUBGOAL_THEN
     `group_zpow gro (P:(C#C)option) ((gm:mat2)$1$1) IN
      ec_points (om:C ring,q1,q2,q3,q4,q6) /\
      group_element_order gro (group_zpow gro P (gm$1$1)) = M`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
               [`gro:((C#C)option)group`; `P:(C#C)option`; `(gm:mat2)$1$1`]
          GROUP_ZPOW) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`gro:((C#C)option)group`; `P:(C#C)option`; `(gm:mat2)$1$1`; `d:int`]
         GROUP_ELEMENT_ORDER_ZPOW_UNIT) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "avm" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(av:(C#C)option->((B#num)#(B#num))option)
       (group_zpow gro P ((gm:mat2)$1$1)) =
      group_zpow gr1 (av P) (gm$1$1)`
    ASSUME_TAC THENL
     [USE_THEN "avs" MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`gr1:(((B#num)#(B#num))option)group`;
          `(av:(C#C)option->((B#num)#(B#num))option) P`;
          `(gm:mat2)$1$1`] GROUP_ZPOW) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "cmz" (MP_TAC o SPECL
         [`(av:(C#C)option->((B#num)#(B#num))option) P`;
          `(gm:mat2)$1$1`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN USE_THEN "ibz" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
               (((1->num)->A)#((1->num)->A)->bool)) gm y IN
      ring_carrier (ffd:(((1->num)->A)#((1->num)->A)->bool)ring)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`laurent_const (k0:A ring)`;
        `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                  (((1->num)->A)#((1->num)->A)->bool)) gm`;
        `k0:A ring`; `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`;
        `y:((1->num)->A)#((1->num)->A)->bool`] GALOIS_GROUP_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "udia" (MP_TAC o SPECL
     [`rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
               (((1->num)->A)#((1->num)->A)->bool)`;
      `gm:mat2`;
      `(av:(C#C)option->((B#num)#(B#num))option) P`;
      `y:((1->num)->A)#((1->num)->A)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "pss" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pv")) THEN
    USE_THEN "pss" (MP_TAC o SPEC
     `group_zpow gro (P:(C#C)option) ((gm:mat2)$1$1)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pv'")) THEN
    USE_THEN "ibm" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ffd:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ffd:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "pv'" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier ffd`)]) THEN
      USE_THEN "pv" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)) gm y IN
        ring_carrier (ffd:(((1->num)->A)#((1->num)->A)->bool)ring)`)]) THEN
      ASM_REWRITE_TAC[]];
    (* the sign *)
    MAP_EVERY X_GEN_TAC
     [`P:(C#C)option`; `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `group_inv gro (P:(C#C)option) IN ec_points (om:C ring,q1,q2,q3,q4,q6) /\
      group_element_order gro (group_inv gro P) = M`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`gro:((C#C)option)group`; `P:(C#C)option`] GROUP_INV) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`gro:((C#C)option)group`; `P:(C#C)option`]
          GROUP_ELEMENT_ORDER_INV) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "avm" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(av:(C#C)option->((B#num)#(B#num))option)
       (group_inv gro P) = group_inv gr1 (av P)`
    ASSUME_TAC THENL
     [USE_THEN "avs" MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`gr1:(((B#num)#(B#num))option)group`;
          `(av:(C#C)option->((B#num)#(B#num))option) P`] GROUP_INV) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "cminv" (MP_TAC o SPEC
         `(av:(C#C)option->((B#num)#(B#num))option) P`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN USE_THEN "ibinv" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "uneg" (MP_TAC o SPECL
     [`(av:(C#C)option->((B#num)#(B#num))option) P`;
      `y:((1->num)->A)#((1->num)->A)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "pss" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pv")) THEN
    USE_THEN "pss" (MP_TAC o SPEC `group_inv gro (P:(C#C)option)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pv'")) THEN
    USE_THEN "ibm" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ffd:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ffd:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "pv'" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier ffd`)]) THEN
      USE_THEN "pv" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier ffd`)]) THEN
      ASM_REWRITE_TAC[]];
    (* injective up to the sign *)
    MAP_EVERY X_GEN_TAC [`P:(C#C)option`; `P':(C#C)option`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "eqp"))))) THEN
    USE_THEN "avm" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "cq") ASSUME_TAC)) THEN
    USE_THEN "avm" (MP_TAC o SPEC `P':(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "cq'") ASSUME_TAC)) THEN
    USE_THEN "pss" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pv")) THEN
    USE_THEN "pss" (MP_TAC o SPEC `P':(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pv'")) THEN
    USE_THEN "u1" (MP_TAC o SPEC
     `(av:(C#C)option->((B#num)#(B#num))option) P`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "u1" (MP_TAC o SPEC
     `(av:(C#C)option->((B#num)#(B#num))option) P'`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "uinj" (MP_TAC o SPECL
     [`(av:(C#C)option->((B#num)#(B#num))option) P`;
      `(av:(C#C)option->((B#num)#(B#num))option) P'`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      USE_THEN "kam" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `ffd:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `ffd:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
        ASM_REWRITE_TAC[];
        USE_THEN "pv'" (MP_TAC o SPEC
         `y:((1->num)->A)#((1->num)->A)->bool`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "pv" (MP_TAC o SPEC
         `y:((1->num)->A)#((1->num)->A)->bool`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        AP_TERM_TAC THEN USE_THEN "eqp" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [DISJ1_TAC THEN
      USE_THEN "ibinj" (MP_TAC o SPECL
       [`P':(C#C)option`; `P:(C#C)option`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "cq'" (SUBST1_TAC o SYM) THEN
      USE_THEN "cq" (SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN
      SUBGOAL_THEN
       `group_inv gro (P:(C#C)option) IN ec_points (om:C ring,q1,q2,q3,q4,q6)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`gro:((C#C)option)group`; `P:(C#C)option`] GROUP_INV) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "ibinj" (MP_TAC o SPECL
       [`P':(C#C)option`; `group_inv gro (P:(C#C)option)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "ibinv" (MP_TAC o SPEC `P:(C#C)option`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "cq'" (SUBST1_TAC o SYM) THEN
      USE_THEN "cq" (SUBST1_TAC o SYM) THEN
      USE_THEN "cminv" (MP_TAC o SPEC
       `(av:(C#C)option->((B#num)#(B#num))option) P`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* every normalised homomorphism into the closure is one of them *)
    X_GEN_TAC `psi:(((1->num)->A)#((1->num)->A)->bool)->C#num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "psc") ASSUME_TAC)) THEN
    USE_THEN "ufull" (MP_TAC o SPECL
     [`omb:(C#num)ring`; `ka:B#num->C#num`;
      `psi:(((1->num)->A)#((1->num)->A)->bool)->C#num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      USE_THEN "psc" (MP_TAC o SPEC `c:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "kai" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:((B#num)#(B#num))option`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "psq")))) THEN
    USE_THEN "cmin" (MP_TAC o SPEC `Q:((B#num)#(B#num))option`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "cmord" (MP_TAC o SPEC `Q:((B#num)#(B#num))option`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "tsur" (MP_TAC o SPEC
     `(cm:((B#num)#(B#num))option->((C#num)#(C#num))option) Q`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`grv:(((C#num)#(C#num))option)group`;
        `(cm:((B#num)#(B#num))option->((C#num)#(C#num))option) Q`]
       GROUP_POW_ELEMENT_ORDER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(C#C)option` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `group_element_order gro (P:(C#C)option) = M` ASSUME_TAC THENL
     [USE_THEN "ibord" (MP_TAC o SPEC `P:(C#C)option`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "avs" (MP_TAC o SPECL
     [`P:(C#C)option`; `Q:((B#num)#(B#num))option`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    EXISTS_TAC `P:(C#C)option` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    USE_THEN "pss" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `y:((1->num)->A)#((1->num)->A)->bool` o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "psq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The two statements over om itself: for the group Gamma_H with H trivial   *)
(* (the map, natural for the automorphisms of om over kf and for the         *)
(* diamond action, equal at P and -P only), and for Gamma_1(M), which is     *)
(* the same group.                                                           *)
(* ------------------------------------------------------------------------- *)

let EXISTS_NATURAL_DIAMOND_ALGHOM_QEXP_FIELD_GAMMAH_BOT_OF_TRANSC_J =
 prove
 (`!(k0:A ring) M (kf:B ring) (om:C ring) (i1:A->B) (i2:B->C)
    a1 a2 a3 a4 a6.
       algebraically_closed_field k0 /\ ~(M = 0) /\
       ~(ring_of_num k0 M = ring_0 k0) /\
       modular_jq k0 IN
       ring_carrier (qexp_function_field_c k0 (gammaH M {1})) /\
       field kf /\ field om /\
       ring_homomorphism (k0,kf) i1 /\ ring_homomorphism (kf,om) i2 /\
       a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
       a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
       a6 IN ring_carrier kf /\
       ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
       transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
       FINITE {P | P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                   group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                             P M = NONE} /\
       CARD {P | P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                           P M = NONE} = M EXP 2
       ==> ?Ps.
            (!P. P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M
                 ==> ring_homomorphism
                      (qexp_function_field_c k0 (gammaH M {1}),om) (Ps P) /\
                     (!c. c IN ring_carrier k0
                          ==> Ps P (laurent_const k0 c) = i2 (i1 c)) /\
                     Ps P (modular_jq k0) =
                     i2 (ec_jinv (kf,a1,a2,a3,a4,a6))) /\
            (!sg P y.
                 sg IN group_carrier (galois_group (kf,om) i2) /\
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN ring_carrier (qexp_function_field_c k0 (gammaH M {1}))
                 ==> Ps (ec_map sg P) y = sg (Ps P y)) /\
            (!rho gm P y.
                 (!gm. gm IN congruence_subgroup_0 M
                       ==> rho gm IN group_carrier
                             (galois_group
                               (k0,qexp_function_field_c k0 (gammaH M {1}))
                               (laurent_const k0))) /\
                 (!gm gm'. gm IN congruence_subgroup_0 M /\
                  gm' IN congruence_subgroup_0 M
                           ==> rho (ring_matrix_mul integer_ring gm gm') =
                               rho gm o rho gm') /\
                 is_diamond_pullback_mod_l k0 M {1} rho /\
                     gm IN congruence_subgroup_0 M /\
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN ring_carrier (qexp_function_field_c k0 (gammaH M {1}))
                 ==> Ps (group_zpow
                          (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                          P (gm$1$1)) y = Ps P (rho gm y)) /\
            (!P y.
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN ring_carrier (qexp_function_field_c k0 (gammaH M {1}))
                 ==> Ps (group_inv
                          (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P) y =
                     Ps P y) /\
            (!P P'.
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 P' IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P' = M /\
                 (!y. y IN ring_carrier
                           (qexp_function_field_c k0 (gammaH M {1}))
                      ==> Ps P' y = Ps P y)
                 ==> P' = P \/
                     P' = group_inv
                           (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`; `i1:A->B`; `i2:B->C`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`] MGNT_MAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `omb:(C#num)ring`
   (X_CHOOSE_THEN `ib:C->C#num` (X_CHOOSE_THEN
     `Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C`
     (fun th ->
        EXISTS_TAC
         `Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C` THEN
        ACCEPT_TAC(end_itlist CONJ
         (map (fun i -> el i (CONJUNCTS th)) [2; 3; 4; 5; 6])))))));;

let EXISTS_NATURAL_ALGHOM_QEXP_FIELD_GAMMA1_OF_TRANSC_J =
 prove
 (`!(k0:A ring) M (kf:B ring) (om:C ring) (i1:A->B) (i2:B->C)
    a1 a2 a3 a4 a6.
       algebraically_closed_field k0 /\ ~(M = 0) /\
       ~(ring_of_num k0 M = ring_0 k0) /\
       modular_jq k0 IN
       ring_carrier (qexp_function_field_c k0 (congruence_subgroup_1 M)) /\
       field kf /\ field om /\
       ring_homomorphism (k0,kf) i1 /\ ring_homomorphism (kf,om) i2 /\
       a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
       a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
       a6 IN ring_carrier kf /\
       ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
       transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
       FINITE {P | P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                   group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                             P M = NONE} /\
       CARD {P | P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                           P M = NONE} = M EXP 2
       ==> ?Ps.
            (!P. P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M
                 ==> ring_homomorphism
                      (qexp_function_field_c k0 (congruence_subgroup_1 M),om)
                          (Ps P) /\
                     (!c. c IN ring_carrier k0
                          ==> Ps P (laurent_const k0 c) = i2 (i1 c)) /\
                     Ps P (modular_jq k0) =
                     i2 (ec_jinv (kf,a1,a2,a3,a4,a6))) /\
            (!sg P y.
                 sg IN group_carrier (galois_group (kf,om) i2) /\
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN
                     ring_carrier
                         (qexp_function_field_c k0 (congruence_subgroup_1 M))
                 ==> Ps (ec_map sg P) y = sg (Ps P y)) /\
            (!P y.
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN
                     ring_carrier
                         (qexp_function_field_c k0 (congruence_subgroup_1 M))
                 ==> Ps (group_inv
                          (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P) y =
                     Ps P y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM GAMMAH_TRIVIAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`; `i1:A->B`; `i2:B->C`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`]
   EXISTS_NATURAL_DIAMOND_ALGHOM_QEXP_FIELD_GAMMAH_BOT_OF_TRANSC_J) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C`
   (fun th ->
      EXISTS_TAC
       `Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C` THEN
      ACCEPT_TAC(end_itlist CONJ
       (map (fun i -> el i (CONJUNCTS th)) [0; 1; 3])))));;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_mod_natural_saved_interface;;
type_invention_error := mg_mod_natural_saved_tie;;
