(* ========================================================================= *)
(* The curve with transcendental j over kf, a field om above kf with full    *)
(* M-torsion, and a subgroup H of the units modulo M: the map from the       *)
(* points P of exact order M over om to the homomorphisms of the             *)
(* q-expansion function field of Gamma_H(M) into om that send j to the       *)
(* j-invariant of the curve. It is natural for the automorphisms of om over  *)
(* kf and for the diamond action, constant exactly on the classes of P       *)
(* under multiplication by +-H, and onto.                                    *)
(*                                                                           *)
(* The map is the restriction of the map for the trivial group. A pullback   *)
(* for H agrees with the one for the trivial group on the field of           *)
(* Gamma_H(M); that field is the fixed field of the pullbacks by the         *)
(* matrices of Gamma_H(M), a finite group, so two of the homomorphisms that  *)
(* agree on it differ by such a pullback (Artin), and a homomorphism from    *)
(* it extends to the field of Gamma_1(M) with values in an algebraic         *)
(* closure of om, where it is one of the known ones.                         *)
(*                                                                           *)
(* Numeral priorities: complex, real, num, int from the top, pinned after    *)
(* the needs lines; the interface is restored at the end.                    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/mg_mod_natural.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tateslots.ml";;
type_invention_error := false;;
needs "FLT/xhdrdiamondfrob.ml";;
type_invention_error := false;;
needs "FLT/mg_dia_field_x0.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
type_invention_error := false;;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/mf_frickedenom.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Multivariate/poisson_summation.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "Multivariate/qseries.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_theta2.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Modular/modular_group.ml";;
type_invention_error := false;;
needs "Multivariate/periodic_holomorphic.ml";;
type_invention_error := false;;
needs "Modular/modular_forms.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/mellin.ml";;
type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
type_invention_error := false;;
needs "Modular/eisenstein.ml";;
type_invention_error := false;;
needs "Modular/discriminant.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Library/dedekind_sums.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Modular/eta.ml";;
type_invention_error := false;;
needs "FLT/modcurve_siegelfun.ml";;
type_invention_error := false;;
needs "FLT/mg_siegel.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_siegel_qexp.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_siegelunit_bernoulli.ml";;
type_invention_error := false;;
needs "FLT/mf_siegelunit_exponent.ml";;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_eisbernoulli.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_siegel_forms.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_qorder.ml";;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_peakedaux.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_qexp_cusps.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/xhbasechange.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_x0full.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_dia_modl.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_galbc.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_dia_field.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_mod_pullback.ml";;

let mg_mod_descent_saved_interface = !the_interface;;
let mg_mod_descent_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The main statement: the map for the trivial group, restricted.            *)
(* ------------------------------------------------------------------------- *)

let EXISTS_NATURAL_DIAMOND_ALGHOM_QEXP_FIELD_GAMMAH_OF_TRANSC_J =
 prove
 (`!(k0:A ring) M (H:num->bool) (kf:B ring) (om:C ring) (i1:A->B) (i2:B->C)
    a1 a2 a3 a4 a6.
       algebraically_closed_field k0 /\ ~(M = 0) /\
       ~(ring_of_num k0 M = ring_0 k0) /\ zmod_unit_subgroup M H /\
       modular_jq k0 IN ring_carrier(qexp_function_field_c k0 (gammaH M H)) /\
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
                      (qexp_function_field_c k0 (gammaH M H),om) (Ps P) /\
                     (!c. c IN ring_carrier k0
                          ==> Ps P (laurent_const k0 c) = i2 (i1 c)) /\
                     Ps P (modular_jq k0) =
                     i2 (ec_jinv (kf,a1,a2,a3,a4,a6))) /\
            (!sg P y.
                 sg IN group_carrier(galois_group (kf,om) i2) /\
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN ring_carrier(qexp_function_field_c k0 (gammaH M H))
                 ==> Ps (ec_map sg P) y = sg (Ps P y)) /\
            (!rho gm P y.
                 (!gm. gm IN congruence_subgroup_0 M
                       ==> rho gm IN group_carrier
                             (galois_group
                               (k0,qexp_function_field_c k0 (gammaH M H))
                               (laurent_const k0))) /\
                 (!gm gm'. gm IN congruence_subgroup_0 M /\
                  gm' IN congruence_subgroup_0 M
                           ==> rho (ring_matrix_mul integer_ring gm gm') =
                               rho gm o rho gm') /\
                 is_diamond_pullback_mod_l k0 M H rho /\
                     gm IN congruence_subgroup_0 M /\
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN ring_carrier(qexp_function_field_c k0 (gammaH M H))
                 ==> Ps (group_zpow
                          (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                          P (gm$1$1)) y = Ps P (rho gm y)) /\
            (!u P y.
                 (?h. h IN H /\
                      ((&u:int == &h) (mod &M) \/
                       (&u:int == -- &h) (mod &M))) /\
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 y IN ring_carrier(qexp_function_field_c k0 (gammaH M H))
                 ==> Ps (group_pow
                         (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P u) y =
                     Ps P y) /\
            (!P P'.
                 P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
                 P' IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 group_element_order
                  (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P' = M /\
                 (!y. y IN ring_carrier(qexp_function_field_c k0 (gammaH M H))
                      ==> Ps P' y = Ps P y)
                 ==> ?u h. h IN H /\
                           ((&u:int == &h) (mod &M) \/
                            (&u:int == -- &h) (mod &M)) /\
                           P' = group_pow
                                 (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                                 P u) /\
            (!psi. ring_homomorphism
                    (qexp_function_field_c k0 (gammaH M H),om) psi /\
                   (!c. c IN ring_carrier k0
                        ==> psi (laurent_const k0 c) = i2 (i1 c)) /\
                   psi (modular_jq k0) = i2 (ec_jinv (kf,a1,a2,a3,a4,a6))
                   ==> ?P. P IN ec_points
                                 (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                           group_element_order
                            (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                            P = M /\
                           !y. y IN ring_carrier
                                     (qexp_function_field_c k0 (gammaH M H))
                               ==> Ps P y = psi y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k0:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `1 IN (H:num->bool) /\ gammaH M {1} SUBSET gammaH M H /\
    gammaH M H SUBSET congruence_subgroup_0 M /\
        gammaH M H subgroup_of modular_group /\
    gammaH M {1} SUBSET group_carrier modular_group /\
        gammaH M H SUBSET group_carrier modular_group /\
    zmod_unit_subgroup M {1}`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `1 IN (H:num->bool)` ASSUME_TAC THENL
     [UNDISCH_TAC `zmod_unit_subgroup M H` THEN
      SIMP_TAC[zmod_unit_subgroup];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GAMMAH_SUBSET_GAMMA0; GAMMAH_SUBGROUP; GAMMAH_SUBSET_SL2Z;
                 ZMOD_UNIT_SUBGROUP_TRIVIAL] THEN
    ONCE_REWRITE_TAC[GAMMAH_TRIVIAL] THEN
    MATCH_MP_TAC GAMMA1_SUBSET_GAMMAH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `M:num`]
    EXISTS_DIAMOND_PULLBACK_MOD_L_BOT_FORALL_COE_MEM_GAMMAH_IFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`; `i1:A->B`; `i2:B->C`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`] MGNT_MAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(i2:B->C) a1 IN ring_carrier om /\ i2 a2 IN ring_carrier om /\
    i2 a3 IN ring_carrier om /\ i2 a4 IN ring_carrier om /\
    i2 a6 IN ring_carrier om`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kf:B ring`; `om:C ring`; `i2:B->C`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `jv = ec_jinv (kf:B ring,a1:B,a2,a3,a4,a6)` THEN
  MAP_EVERY ABBREV_TAC
   [`q1 = (i2:B->C) a1`; `q2 = (i2:B->C) a2`; `q3 = (i2:B->C) a3`;
    `q4 = (i2:B->C) a4`; `q6 = (i2:B->C) a6`] THEN
  ABBREV_TAC `gro = ec_group (om:C ring,q1,q2,q3,q4,q6)` THEN
  ABBREV_TAC `ffd = qexp_function_field_c (k0:A ring) (gammaH M {1})` THEN
  ABBREV_TAC `ffh = qexp_function_field_c (k0:A ring) (gammaH M H)` THEN
  DISCH_THEN(X_CHOOSE_THEN `omb:(C#num)ring` (X_CHOOSE_THEN `ib:C->C#num`
   (X_CHOOSE_THEN
     `Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C`
     (fun th ->
        let l = CONJUNCTS th in
        ASSUME_TAC(el 0 l) THEN ASSUME_TAC(el 1 l) THEN
        MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
         ["m1c",2; "mnat",3; "mdia",4; "mneg",5; "minj",6; "mfull",7])))) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `rho1:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)`
   (fun th ->
      let l = CONJUNCTS th in
      MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
       ["g1",0; "m1",1; "p1",2; "fx",3])) THEN
  REMOVE_THEN "fx" (MP_TAC o SPEC `H:num->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fxh") THEN
  (* the two fields, the embedding into the closure, the group of points *)
  SUBGOAL_THEN
   `!y:((1->num)->A)#((1->num)->A)->bool.
        y IN ring_carrier ffh ==> y IN ring_carrier ffd`
   (LABEL_TAC "hin") THENL
   [MP_TAC(ISPECL [`k0:A ring`; `gammaH M H`; `gammaH M {1}`]
      QEXP_FUNCTION_FIELD_C_MONO) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `gammaH M {1}`]
    QEXP_FIELD_CONSTANTS_BASICS) THEN
  MP_TAC(ISPECL [`k0:A ring`; `gammaH M H`] QEXP_FIELD_CONSTANTS_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier (k0:A ring)
        ==> laurent_const k0 c IN
            ring_carrier (ffh:(((1->num)->A)#((1->num)->A)->bool)ring)`
   (LABEL_TAC "cinh") THENL
   [MP_TAC(ISPECL
     [`k0:A ring`; `ffh:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `laurent_const (k0:A ring)`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (om:C ring,omb:(C#num)ring) ib`
  MP_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (om:C ring,omb:(C#num)ring) ib`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier om /\ y IN ring_carrier om /\
          (ib:C->C#num) x = ib y ==> x = y`
   (LABEL_TAC "ibm") THENL
   [MP_TAC(ASSUME `ring_monomorphism (om:C ring,omb:(C#num)ring) ib`) THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier gro = ec_points (om:C ring,q1,q2,q3,q4,q6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`om:C ring`; `q1:C`; `q2:C`; `q3:C`; `q4:C`; `q6:C`] EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the pullbacks by Gamma_H(M): a finite group with fixed field ffh *)
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `{1}`;
    `rho1:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)`;
    `gammaH M H`] DIAMOND_PULLBACK_IMAGE_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `fixed_field ffd
     (IMAGE (rho1:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))
            (gammaH M H)) = ring_carrier ffh`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_FIXED_FIELD; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_CASES_TAC
     `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier ffd` THENL
     [USE_THEN "fxh" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier ffd`)]) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC
       `~((y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier ffd)` THEN
      REWRITE_TAC[] THEN USE_THEN "hin" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated ffd (ring_carrier ffh) =
    (ffh:(((1->num)->A)#((1->num)->A)->bool)ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:A ring`; `gammaH M H`; `gammaH M {1}`]
      QEXP_FIELD_SUBFIELD_GENERATED_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension (ffh:(((1->num)->A)#((1->num)->A)->bool)ring,ffd) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    MP_TAC(ISPECL
     [`ffd:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `IMAGE (rho1:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))
             (gammaH M H)`] ARTIN_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C` THEN
  REPEAT CONJ_TAC THENL
   [(* a homomorphism, normalised at the constants and at j *)
    X_GEN_TAC `P:(C#C)option` THEN STRIP_TAC THEN
    USE_THEN "m1c" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MP_TAC(ISPECL
     [`k0:A ring`; `gammaH M H`; `gammaH M {1}`; `om:C ring`;
      `(Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C) P`]
     QEXP_FIELD_HOMOMORPHISM_RESTRICT) THEN
    ASM_REWRITE_TAC[];
    (* natural for the Galois group of om over kf *)
    MAP_EVERY X_GEN_TAC
     [`sg:C->C`; `P:(C#C)option`; `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN USE_THEN "mnat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* the diamond action: a pullback for H is the one for the trivial *)
    (* group on the smaller field                                      *)
    MAP_EVERY X_GEN_TAC
     [`rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)`;
      `gm:mat2`; `P:(C#C)option`; `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gh")
     (CONJUNCTS_THEN2 (LABEL_TAC "mh")
       (CONJUNCTS_THEN2 (LABEL_TAC "ph") STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier ffd`
    ASSUME_TAC THENL
     [USE_THEN "hin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k0:A ring`; `M:num`; `{1}`; `H:num->bool`;
      `rho1:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)`;
      `gm:mat2`] DIAMOND_PULLBACKS_AGREE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "g1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "gh" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`)] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "mdia" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    (* multiplication by an element of +-H: a matrix of Gamma_H(M) with *)
    (* upper left entry h, whose pullback fixes the smaller field       *)
    MAP_EVERY X_GEN_TAC
     [`u:num`; `P:(C#C)option`; `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `h:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uc")))
     STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier ffd`
    ASSUME_TAC THENL
     [USE_THEN "hin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(P:(C#C)option) IN group_carrier gro` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `H:num->bool`; `h:num`]
      GAMMAH_EXISTS_UPPER_LEFT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `gm IN congruence_subgroup_0 M` ASSUME_TAC THENL
     [MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SUBSET_GAMMA0) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(rho1:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) gm y = y`
    ASSUME_TAC THENL
     [USE_THEN "fxh" (MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "mdia" (MP_TAC o SPECL
     [`rho1:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)`;
      `gm:mat2`; `P:(C#C)option`; `y:((1->num)->A)#((1->num)->A)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[GROUP_NPOW] THEN DISCH_THEN(LABEL_TAC "hp") THEN
    MP_TAC(SPECL [`M:num`; `gm:mat2`] GAMMA0_DIAGONAL_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    SUBGOAL_THEN
     `group_pow gro (P:(C#C)option) h IN
      ec_points (om:C ring,q1,q2,q3,q4,q6) /\
      group_element_order gro (group_pow gro P h) = M`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`gro:((C#C)option)group`; `P:(C#C)option`; `h:num`]
          GROUP_POW) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`gro:((C#C)option)group`; `P:(C#C)option`; `&h:int`; `d:int`]
         GROUP_ELEMENT_ORDER_ZPOW_UNIT) THEN
        ASM_REWRITE_TAC[GROUP_NPOW]];
      ALL_TAC] THEN
    USE_THEN "uc" (DISJ_CASES_THEN ASSUME_TAC) THENL
     [SUBGOAL_THEN `group_pow gro (P:(C#C)option) u = group_pow gro P h`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM GROUP_NPOW] THEN ASM_SIMP_TAC[GROUP_ZPOW_EQ];
        USE_THEN "hp" ACCEPT_TAC];
      SUBGOAL_THEN
       `group_pow gro (P:(C#C)option) u = group_inv gro (group_pow gro P h)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM GROUP_NPOW] THEN
        ASM_SIMP_TAC[GSYM GROUP_ZPOW_NEG; GROUP_ZPOW_EQ];
        ALL_TAC] THEN
      USE_THEN "mneg" (MP_TAC o SPECL
       [`group_pow gro (P:(C#C)option) h`;
        `y:((1->num)->A)#((1->num)->A)->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "hp" ACCEPT_TAC];
    (* equal on the smaller field: the two homomorphisms differ by the *)
    (* pullback of a matrix of Gamma_H(M)                              *)
    MAP_EVERY X_GEN_TAC [`P:(C#C)option`; `P':(C#C)option`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "eqp"))))) THEN
    SUBGOAL_THEN `(P:(C#C)option) IN group_carrier gro` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "m1c" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "m1c" (MP_TAC o SPEC `P':(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `om:C ring`;
      `IMAGE (rho1:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))
             (gammaH M H)`;
      `(Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C) P`;
      `(Ps:(C#C)option->(((1->num)->A)#((1->num)->A)->bool)->C) P'`]
     FIXED_FIELD_CONJUGATE_EMBEDDINGS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      TRY(USE_THEN "eqp" ACCEPT_TAC);
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `gm:mat2`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cj"))) THEN
    SUBGOAL_THEN `gm IN congruence_subgroup_0 M` ASSUME_TAC THENL
     [MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SUBSET_GAMMA0) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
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
    USE_THEN "minj" (MP_TAC o SPECL
     [`group_zpow gro (P:(C#C)option) ((gm:mat2)$1$1)`; `P':(C#C)option`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      USE_THEN "cj" (MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "mdia" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `H:num->bool`; `gm:mat2`]
      GAMMAH_UPPER_LEFT_CONG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
     [MAP_EVERY EXISTS_TAC [`h:num`; `h:num`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [DISJ1_TAC THEN CONV_TAC INTEGER_RULE;
        REWRITE_TAC[GSYM GROUP_NPOW] THEN ASM_SIMP_TAC[GROUP_ZPOW_EQ]];
      MAP_EVERY EXISTS_TAC [`h * (M - 1)`; `h:num`] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`M:num`; `h:num`] INT_OF_NUM_MUL_PRED_CONG_NEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      CONJ_TAC THENL [DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM GROUP_NPOW] THEN
      ASM_SIMP_TAC[GSYM GROUP_ZPOW_NEG; GROUP_ZPOW_EQ] THEN
      MAP_EVERY UNDISCH_TAC
       [`(&(h * (M - 1)):int == -- &h) (mod &M)`;
        `((gm:mat2)$1$1 == &h) (mod &M)`] THEN
      SPEC_TAC(`&(h * (M - 1)):int`,`v:int`) THEN
      SPEC_TAC(`(gm:mat2)$1$1`,`a:int`) THEN SPEC_TAC(`&h:int`,`x:int`) THEN
      SPEC_TAC(`&M:int`,`m:int`) THEN CONV_TAC INTEGER_RULE];
    (* onto: a homomorphism from the smaller field extends to the larger *)
    (* one with values in the closure, where it is one of the known ones *)
    X_GEN_TAC `psi:(((1->num)->A)#((1->num)->A)->bool)->C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "psc") ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`ffh:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `ffd:(((1->num)->A)#((1->num)->A)->bool)ring`; `omb:(C#num)ring`;
      `I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `(ib:C->C#num) o (psi:(((1->num)->A)#((1->num)->A)->bool)->C)`]
     ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `om:C ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[I_THM; o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `psx:(((1->num)->A)#((1->num)->A)->bool)->C#num`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ext"))) THEN
    USE_THEN "mfull" (MP_TAC o SPEC
     `psx:(((1->num)->A)#((1->num)->A)->bool)->C#num`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
        USE_THEN "ext" (MP_TAC o SPEC `laurent_const (k0:A ring) c`) THEN
        ANTS_TAC THENL
         [USE_THEN "cinh" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN SUBST1_TAC] THEN
        AP_TERM_TAC THEN USE_THEN "psc" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "ext" (MP_TAC o SPEC `modular_jq (k0:A ring)`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
        AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(C#C)option`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pq")))) THEN
    EXISTS_TAC `P:(C#C)option` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier ffd`
    ASSUME_TAC THENL
     [USE_THEN "hin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "m1c" (MP_TAC o SPEC `P:(C#C)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "ibm" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ffd:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ffh:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "pq" (MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "ext" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_mod_descent_saved_interface;;
type_invention_error := mg_mod_descent_saved_tie;;
