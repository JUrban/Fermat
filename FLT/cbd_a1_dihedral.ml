(* ========================================================================= *)
(* Langlands-Tunnell: the theta lift for the seed over K6, with its function *)
(* (no new definition).                                                      *)
(*                                                                           *)
(* LT_DIHEDRAL_THETA_LIFT                                                    *)
(*     Setting of FLT/ltdihedralform.ml: L a number field, Galois over       *)
(*     its prime subfield, e an isomorphism of its Galois group onto         *)
(*     GL2(F3), lt_det_dictionary_row L e, K6 = subfield_generated L         *)
(*     (fixed_field L (lt_quat_h L e)) and (N0,a0,b0) the seed               *)
(*     lt_lift_trace_seed L e (lt_quat_h L e). Then there are a number field *)
(*     M of degree 2 over K6, a Hecke character chi of M of finite order,    *)
(*     the conjugation s, a Haar measure mu, a fundamental domain d, a       *)
(*     transversal R and a finite set t of primes of K6 that contains        *)
(*     theta_weil_bad (K6,M) chi such that: chi(P1) chi(P2) = 1 at two       *)
(*     different primes of M above a prime outside t and chi(Q) = -1 at a    *)
(*     prime of residue degree 2 above it; and the level lift F of the       *)
(*     concrete datum (FLT/cbd_a1_lift.ml) with the central character        *)
(*     XI is a smooth cuspidal realization, with the exceptional set t, of   *)
(*     to_raw_central K6 (eigensystem_map lt_iota (theta_weil_level (K6,M)   *)
(*     chi,a0,b0)) at the production pins of every Siegel union, with        *)
(*     integrable Whittaker integrands and summable Whittaker coefficients;  *)
(*     F is continuous and bounded on the finite unions of translates of     *)
(*     centre cut Siegel sets.                                               *)
(*                                                                           *)
(* Route. LTDF_HECKE_CHARACTER and LT_DIHEDRAL_FORM hide M, chi and the      *)
(* function, and drop the clause "b w = (&1,&0)" of LT_DIHEDRAL_GALOIS       *)
(* (FLT/ltdihedralgalois.ml). So the proofs run again and keep them:         *)
(* A1L_DIHEDRAL_HECKE_CHARACTER is LTDF_HECKE_CHARACTER with that clause in  *)
(* the table; then, as in LTDF_SEED_REALIZABLE and DIHEDRAL_THETA_CUSP_      *)
(* REALIZABLE_OF_DATUM (FLT/thetarealization.ml): K6 has no real             *)
(* embedding (LT_K6_NO_REAL_EMBEDDING), s, mu, d, R exist, chi is not fixed  *)
(* by s (THRZ_SPLIT_PRIME_NOT_FIXED), the eigenvalues a, b of the theta      *)
(* table exist (THRZ_EIGENVALUES_EXIST) and agree with lt_iota of the seed   *)
(* outside t = the bad primes with the exceptional set of the table          *)
(* (LTDF_EIGENVALUES_AGREE), THETA_LEVEL_LIFT_REALIZATION gives the          *)
(* realization of (N,a,b) and SMOOTH_CUSP_REALIZATION_AT_AGREE that of the   *)
(* seed. The determinant condition: lt_iota(b0 w) = lt_iota(&1,&0) = 1 is    *)
(* chi(P1) chi(P2) resp. -chi(Q) by the table, and a prime of residue degree *)
(* 2 is the only one above (TLVL_RESIDUE_DEGREE_TWO_UNIQUE).                 *)
(*                                                                           *)
(* Loading: FLT/cbd_a1_lift.ml first (its chain begins with FLT/             *)
(* thetadihedral.ml), then FLT/ltdihedralform.ml; the file sets its          *)
(* numeral priorities and restores the interface at its end; a1l_adeleb is   *)
(* a type abbreviation for this file only.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back. cbd_a1_lift.ml comes    *)
(* first (its chain begins with thetadihedral.ml).                           *)
(* ------------------------------------------------------------------------- *)

let cbd_a1_dihedral_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_a1_lift.ml";;
type_invention_error := false;;
needs "FLT/ltdihedralform.ml";;
type_invention_error := cbd_a1_dihedral_saved_tie;;

let cbd_a1_dihedral_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The type of an adele of a field on the type B (an abbreviation for this   *)
(* file only: it is removed at the end), and the standing objects of the     *)
(* theorems on a theta kernel datum at the concrete datum (type B).          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("a1l_adeleb",
 `:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;

let a1l_datum_b =
  [`theta_weil_space (k:B ring,m:B ring)`;
   `theta_weil_act (k:B ring,m:B ring)`;
   `theta_weil_ev (k:B ring,m:B ring)`;
   `theta_weil_eps (k:B ring,m:B ring)`;
   `theta_weil_vector (k:B ring,m:B ring) chi`;
   `theta_weil_level (k:B ring,m:B ring) chi`;
   `theta_weil_bad (k:B ring,m:B ring) chi`];;

let a1l_dat_b =
  [`k:B ring`; `m:B ring`; `chi:a1l_adeleb->complex`] @ a1l_datum_b;;

let a1l_std_b =
  [`k:B ring`; `m:B ring`; `chi:a1l_adeleb->complex`; `s:B->B`;
   `ms:a1l_adeleb measure_space`; `d:a1l_adeleb->bool`] @ a1l_datum_b;;

(* ------------------------------------------------------------------------- *)
(* LTDF_HECKE_CHARACTER of FLT/ltdihedralform.ml with its proof, and         *)
(* with the clause "b w = (&1,&0)" of LT_DIHEDRAL_GALOIS kept in the table   *)
(* (there it is dropped): the determinant of the seed is 1 outside a finite  *)
(* set of primes.                                                            *)
(* ------------------------------------------------------------------------- *)

let A1L_DIHEDRAL_HECKE_CHARACTER = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) (N:B->bool) a b.
     let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_lift_trace_seed L e (lt_quat_h L e) = (N,a,b)
     ==> ?(M:B ring) chi.
           number_field K6 /\ number_field M /\
           ring_homomorphism(K6,M) I /\
           extension_degree(K6,M) I = 2 /\
           finite_order_hecke_character M chi /\
           (?s. FINITE s /\
                !w. prime_ideal (ring_of_integers K6) w /\
                    ~(w = {ring_0 K6}) /\ ~(w IN s)
                    ==> b w = (&1,&0) /\
                        (!P1 P2.
                           prime_ideal (ring_of_integers M) P1 /\
                           IMAGE I w SUBSET P1 /\
                           prime_ideal (ring_of_integers M) P2 /\
                           IMAGE I w SUBSET P2 /\ ~(P1 = P2)
                           ==> lt_iota(a w) =
                               chi(uniformizer_idele M P1) +
                               chi(uniformizer_idele M P2) /\
                               lt_iota(b w) =
                               chi(uniformizer_idele M P1) *
                               chi(uniformizer_idele M P2)) /\
                        (!Q. prime_ideal (ring_of_integers M) Q /\
                             IMAGE I w SUBSET Q /\
                             (!Q'. prime_ideal (ring_of_integers M) Q' /\
                                   IMAGE I w SUBSET Q'
                                   ==> Q' = Q)
                             ==> residue_degree
                                   (ring_of_integers K6,ring_of_integers M)
                                   I Q = 2 /\
                                 lt_iota(a w) = Cx(&0) /\
                                 lt_iota(b w) =
                                 --chi(uniformizer_idele M Q))) /\
           (!s. FINITE s
                ==> ?w P1 P2.
                      prime_ideal (ring_of_integers K6) w /\
                      ~(w = {ring_0 K6}) /\ ~(w IN s) /\
                      prime_ideal (ring_of_integers M) P1 /\
                      IMAGE I w SUBSET P1 /\
                      prime_ideal (ring_of_integers M) P2 /\
                      IMAGE I w SUBSET P2 /\ ~(P1 = P2) /\
                      hecke_unramified_at M chi P1 /\
                      hecke_unramified_at M chi P2 /\
                      ~(chi(uniformizer_idele M P1) =
                        chi(uniformizer_idele M P2)))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `N:B->bool`;
                `a:(B->bool)->int#int`; `b:(B->bool)->int#int`]
    (LTDG_UNLET LT_DIHEDRAL_GALOIS)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `K6 = subfield_generated (L:B ring) (fixed_field L (lt_quat_h L e))` THEN
  DISCH_THEN(X_CHOOSE_THEN `M:B ring`
   (X_CHOOSE_THEN `theta:(B->B)->complex` (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (fst(chop_list 8 ths)) THEN
      X_CHOOSE_THEN `t:(B->bool)->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "table")) (el 8 ths) THEN
      LABEL_TAC "split" (el 9 ths)))) THEN
  MP_TAC(ISPECL [`K6:B ring`; `M:B ring`; `L:B ring`;
                 `theta:(B->B)->complex`]
    HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `chi:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`
   (X_CHOOSE_THEN `s0:(B->bool)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hecke"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`M:B ring`;
    `chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w Q. prime_ideal (ring_of_integers (K6:B ring)) w /\
          ~(w = {ring_0 K6}) /\
          prime_ideal (ring_of_integers (M:B ring)) Q
          ==> (IMAGE I w SUBSET Q <=>
               Q INTER ring_carrier(ring_of_integers K6) = w)`
   (LABEL_TAC "bridge") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_OF_INTEGERS_PRIME_IDEAL_ABOVE_INTER THEN
    EXISTS_TAC `M:B ring` THEN ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `(t:(B->bool)->bool) UNION s0` THEN
    ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "table" (MP_TAC o SPEC `w:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (fun th -> CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC])
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "two") (LABEL_TAC "one")))) THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`P1:B->bool`; `P2:B->bool`] THEN STRIP_TAC THEN
      LTDG_USE_TAC "bridge" [`w:B->bool`; `P1:B->bool`] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      LTDG_USE_TAC "bridge" [`w:B->bool`; `P2:B->bool`] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      LTDG_USE_TAC "hecke" [`w:B->bool`; `P1:B->bool`] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      LTDG_USE_TAC "hecke" [`w:B->bool`; `P2:B->bool`] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REMOVE_THEN "two" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
      LTDG_USE_TAC "bridge" [`w:B->bool`; `Q:B->bool`] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      LTDG_USE_TAC "hecke" [`w:B->bool`; `Q:B->bool`] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REMOVE_THEN "one" (MP_TAC o SPEC `Q:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        LTDG_USE_TAC "bridge" [`w:B->bool`; `Q':B->bool`] THEN
        ASM_REWRITE_TAC[];
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[lt_iota; FST; SND; int_of_num_th; COMPLEX_MUL_LZERO;
                    COMPLEX_ADD_LID]]];
    X_GEN_TAC `s:(B->bool)->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "split" (MP_TAC o SPEC `(s:(B->bool)->bool) UNION s0`) THEN
    ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:B->bool` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P1:B->bool` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P2:B->bool` THEN
    STRIP_TAC THEN
    LTDG_USE_TAC "hecke" [`w:B->bool`; `P1:B->bool`] THEN STRIP_TAC THEN
    LTDG_USE_TAC "hecke" [`w:B->bool`; `P2:B->bool`] THEN STRIP_TAC THEN
    LTDG_USE_TAC "bridge" [`w:B->bool`; `P1:B->bool`] THEN
    LTDG_USE_TAC "bridge" [`w:B->bool`; `P2:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* LT_DIHEDRAL_THETA_LIFT: the theta lift with its function. For (L,e) with  *)
(* the seed (N0,a0,b0) there are M of degree 2 over K6, a Hecke character    *)
(* chi of M of finite order, the conjugation s, a Haar measure, a            *)
(* fundamental domain, a transversal R and a finite set t of primes          *)
(* containing the bad primes such that chi(P1) chi(P2) = 1 and chi(Q) = -1   *)
(* at the primes outside t, and the level lift of the concrete datum with    *)
(* its central character is a realization, with the exceptional set t, of    *)
(* the image under lt_iota of (theta_weil_level,a0,b0) at the production     *)
(* pins of every Siegel union, with the further clauses of                   *)
(* arith_bounded_genuine_cusp_realizable. The proofs of                      *)
(* LTDF_SEED_REALIZABLE (FLT/ltdihedralform.ml) and of                       *)
(* DIHEDRAL_THETA_CUSP_REALIZABLE_OF_DATUM (FLT/thetarealization.ml)         *)
(* run again and keep M, chi and the function.                               *)
(* ------------------------------------------------------------------------- *)

let LT_DIHEDRAL_THETA_LIFT = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) N0 a0 b0.
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e /\
     lt_lift_trace_seed L e (lt_quat_h L e) = (N0,a0,b0)
     ==> ?(m:B ring) chi s mu d R t.
          (\k. number_field k /\ number_field m /\
               ring_homomorphism (k,m) I /\
               extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
               finite_order_hecke_character m chi /\
               s IN group_carrier(galois_group (k,m) I) /\
               ~(!x. x IN ring_carrier m ==> s x = x) /\
               haar_measure (unit_group(adele_ring m)) (idele_topology m)
                            mu /\
               fundamental_domain (principal_ideles m)
                                  (ring_mul (adele_ring m)) mu d /\
               theta_unit_transversal (k,m) (theta_weil_bad (k,m) chi) R /\
               FINITE t /\ theta_weil_bad (k,m) chi SUBSET t /\
               (!P. prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\ ~(P IN t)
                    ==> (!P1 P2. prime_ideal (ring_of_integers m) P1 /\
                                 IMAGE I P SUBSET P1 /\
                                 prime_ideal (ring_of_integers m) P2 /\
                                 IMAGE I P SUBSET P2 /\
                                 ~(P1 = P2)
                                 ==> chi(uniformizer_idele m P1) *
                                     chi(uniformizer_idele m P2) = Cx(&1)) /\
                        (!Q. prime_ideal (ring_of_integers m) Q /\
                             IMAGE I P SUBSET Q /\
                             residue_degree
                              (ring_of_integers k,ring_of_integers m) I Q = 2
                             ==> chi(uniformizer_idele m Q) = --Cx(&1))) /\
               (!reps c u d1 d2 pm pd pz pu pgen pn.
                    FINITE reps /\
                    reps SUBSET
                    group_carrier(general_linear_group(adele_ring k)) /\
                    &0 < c /\ &0 < d1 /\
                    production_pins k (siegel_union k reps c u d1 d2)
                                    (pm,pd,pz,pu,pgen,pn)
                    ==> smooth_cusp_realization_at k (pm,pd,pz,pu,pgen,pn)
                          (to_raw_central k
                            (eigensystem_map lt_iota
                              (theta_weil_level (k,m) chi,a0,b0)))
                          (theta_level_lift (k,m) chi s mu d
                             (theta_weil_act (k,m),theta_weil_ev (k,m))
                             (theta_weil_vector (k,m) chi) R,
                           theta_central_character (k,m) chi
                             (theta_weil_eps (k,m)),
                           t) /\
                        (!alpha g.
                           alpha IN ring_carrier k /\
                           g IN group_carrier
                                 (general_linear_group(adele_ring k))
                           ==> measure_integrable pn
                                (\x. theta_level_lift (k,m) chi s mu d
                                       (theta_weil_act (k,m),
                                        theta_weil_ev (k,m))
                                       (theta_weil_vector (k,m) chi) R
                                       (ring_matrix_mul (adele_ring k)
                                         (ring_mat2 (ring_1(adele_ring k)) x
                                            (ring_0(adele_ring k))
                                            (ring_1(adele_ring k))) g) *
                                     standard_adelic_character k
                                       (ring_neg (adele_ring k)
                                         (ring_mul (adele_ring k)
                                           (adele_map k alpha) x)))) /\
                        (!g. g IN group_carrier
                                   (general_linear_group(adele_ring k))
                             ==> ?B. !tk. FINITE tk /\
                                          tk SUBSET ring_carrier k
                                          ==> sum tk
                                               (\alpha.
                                                  norm(whittaker_coefficient
                                                   (adele_ring k) pn
                                                   (standard_adelic_character
                                                      k)
                                                   (theta_level_lift (k,m)
                                                      chi s mu d
                                                      (theta_weil_act (k,m),
                                                       theta_weil_ev (k,m))
                                                      (theta_weil_vector
                                                         (k,m) chi) R)
                                                   (adele_map k alpha) g))
                                              <= B)) /\
               continuous_map
                 (general_linear_topology (adele_ring k) (adele_topology k),
                  euclidean)
                 (theta_level_lift (k,m) chi s mu d
                    (theta_weil_act (k,m),theta_weil_ev (k,m))
                    (theta_weil_vector (k,m) chi) R) /\
               (!c u d1 d2 reps.
                    FINITE reps /\
                    reps SUBSET
                    group_carrier(general_linear_group(adele_ring k)) /\
                    &0 < c /\ &0 < d1
                    ==> ?C. !g. g IN UNIONS
                                  {IMAGE (\g. ring_matrix_mul (adele_ring k)
                                                g x)
                                         (centre_cut_siegel_set k c u d1 d2) |
                                   x IN reps}
                                ==> norm(theta_level_lift (k,m) chi s mu d
                                           (theta_weil_act (k,m),
                                            theta_weil_ev (k,m))
                                           (theta_weil_vector (k,m) chi) R
                                           g) <= C))
          (subfield_generated L (fixed_field L (lt_quat_h L e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `real_embeddings
      (subfield_generated (L:B ring) (fixed_field L (lt_quat_h L e))) = {}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LT_K6_NO_REAL_EMBEDDING THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `N0:B->bool`;
                `a0:(B->bool)->int#int`; `b0:(B->bool)->int#int`]
    (LTDG_UNLET A1L_DIHEDRAL_HECKE_CHARACTER)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `k = subfield_generated (L:B ring) (fixed_field L (lt_quat_h L e))` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B ring` (X_CHOOSE_THEN
   `chi:a1l_adeleb->complex`
   (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (fst(chop_list 5 ths)) THEN
      X_CHOOSE_THEN `s1:(B->bool)->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "seed")) (el 5 ths) THEN
      MP_TAC(SPEC `{}:(B->bool)->bool` (el 6 ths))))) THEN
  REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:B->bool` (X_CHOOSE_THEN `q1:B->bool`
   (X_CHOOSE_THEN `q2:B->bool` STRIP_ASSUME_TAC))) THEN
  USE_THEN "seed" (LABEL_TAC "seed2" o BETA_RULE o MATCH_MP (MESON[]
   `(!w:D. P w ==> Q w /\ R w) ==> (!w. P w ==> R w)`)) THEN
  SUBGOAL_THEN
   `theta_kernel_datum (k:B ring,m:B ring) chi
      (theta_weil_space (k,m),theta_weil_act (k,m),theta_weil_ev (k,m),
       theta_weil_eps (k,m),theta_weil_vector (k,m) chi,
       theta_weil_level (k,m) chi,theta_weil_bad (k,m) chi)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THETA_KERNEL_DATUM_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `m:B ring`] NUMBER_FIELD_QUADRATIC_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC o
    CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPEC `m:B ring` EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `ms:a1l_adeleb measure_space`) THEN
  MP_TAC(ISPECL [`m:B ring`; `ms:a1l_adeleb measure_space`]
    EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:a1l_adeleb->bool`
   (ASSUME_TAC o CONJUNCT1 o CONJUNCT2)) THEN
  MP_TAC(ISPECL a1l_dat_b THETA_UNIT_TRANSVERSAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `R:a1l_adeleb->bool`) THEN
  SUBGOAL_THEN
   `?y. ring_unit (adele_ring(m:B ring)) y /\
        ~((chi:a1l_adeleb->complex)(adele_transport (m,m) (s:B->B) y) =
          chi y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `m:B ring`; `chi:a1l_adeleb->complex`; `s:B->B`;
      `w0:B->bool`; `q1:B->bool`; `q2:B->bool`]
     THRZ_SPLIT_PRIME_NOT_FIXED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `finite_order_hecke_character (m:B ring) (chi:a1l_adeleb->complex)` THEN
    SIMP_TAC[finite_order_hecke_character];
    ALL_TAC] THEN
  MP_TAC(ISPECL a1l_dat_b THRZ_EIGENVALUES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(B->bool)->complex`
   (X_CHOOSE_THEN `b:(B->bool)->complex` (LABEL_TAC "theta"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THRZ_DATUM_LEVEL) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `m:B ring`; `chi:a1l_adeleb->complex`;
    `a:(B->bool)->complex`; `b:(B->bool)->complex`;
    `\P:B->bool. lt_iota((a0:(B->bool)->int#int) P)`;
    `\P:B->bool. lt_iota((b0:(B->bool)->int#int) P)`;
    `theta_weil_bad (k:B ring,m:B ring) chi`; `s1:(B->bool)->bool`]
   LTDF_EIGENVALUES_AGREE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "theta" ACCEPT_TAC;
      USE_THEN "seed2" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "agree")] THEN
  MAP_EVERY EXISTS_TAC
   [`m:B ring`; `chi:a1l_adeleb->complex`; `s:B->B`;
    `ms:a1l_adeleb measure_space`; `d:a1l_adeleb->bool`;
    `R:a1l_adeleb->bool`;
    `theta_weil_bad (k:B ring,m:B ring) chi UNION
     (theta_weil_bad (k,m) chi UNION s1)`] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[FINITE_UNION; SUBSET_UNION] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    USE_THEN "seed" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV
        [lt_iota; FST; SND; int_of_num_th; COMPLEX_MUL_LZERO;
         COMPLEX_ADD_RID])) (AP_TERM `lt_iota` th)))
     (CONJUNCTS_THEN2 (LABEL_TAC "two") (LABEL_TAC "one"))) THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`P1:B->bool`; `P2:B->bool`] THEN STRIP_TAC THEN
      REMOVE_THEN "two" (MP_TAC o SPECL [`P1:B->bool`; `P2:B->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC COMPLEX_RING;
      X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
      REMOVE_THEN "one" (MP_TAC o SPEC `Q:B->bool`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
        MATCH_MP_TAC(ISPECL [`k:B ring`; `m:B ring`; `I:B->B`; `P:B->bool`]
          TLVL_RESIDUE_DEGREE_TWO_UNIQUE) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC COMPLEX_RING];
    MAP_EVERY X_GEN_TAC
     [`reps:a1l_adeleb^2^2->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`;
      `pm:(a1l_adeleb^2^2)measure_space`; `pd:a1l_adeleb^2^2->bool`;
      `pz:a1l_adeleb->bool`; `pu:(B->bool)->a1l_adeleb^2^2->bool`;
      `pgen:(B->bool)->a1l_adeleb^2^2`; `pn:a1l_adeleb measure_space`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL (a1l_std_b @
     [`R:a1l_adeleb->bool`; `a:(B->bool)->complex`; `b:(B->bool)->complex`;
      `reps:a1l_adeleb^2^2->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`;
      `pm:(a1l_adeleb^2^2)measure_space`; `pd:a1l_adeleb^2^2->bool`;
      `pz:a1l_adeleb->bool`; `pu:(B->bool)->a1l_adeleb^2^2->bool`;
      `pgen:(B->bool)->a1l_adeleb^2^2`; `pn:a1l_adeleb measure_space`])
     THETA_LEVEL_LIFT_REALIZATION) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      ASSUME_TAC(REWRITE_RULE[to_raw_central] (el 0 cs)) THEN
      CONJ_TAC THENL
       [ALL_TAC; ACCEPT_TAC(CONJ (el 3 cs) (el 4 cs))]) THEN
    REWRITE_TAC[eigensystem_map; to_raw_central] THEN
    MATCH_MP_TAC SMOOTH_CUSP_REALIZATION_AT_AGREE THEN
    MAP_EVERY EXISTS_TAC
     [`a:(B->bool)->complex`;
      `\P. inv(Cx(&(ideal_norm (ring_of_integers (k:B ring)) P))) *
           (b:(B->bool)->complex) P`] THEN
    ASM_SIMP_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM];
    MATCH_MP_TAC(ISPECL (a1l_std_b @ [`R:a1l_adeleb->bool`])
      THETA_LEVEL_LIFT_CONTINUOUS) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC
     [`c:real`; `u:real`; `d1:real`; `d2:real`;
      `reps:a1l_adeleb^2^2->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL (a1l_std_b @
     [`R:a1l_adeleb->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`;
      `reps:a1l_adeleb^2^2->bool`])
     THETA_LEVEL_LIFT_BOUNDED_SIEGEL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[siegel_union]]]);;

(* ------------------------------------------------------------------------- *)
(* The end of the file.                                                      *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "a1l_adeleb";;
the_interface := cbd_a1_dihedral_saved_interface;;
