(* ========================================================================= *)
(* The complex side for the modular curve X_1(M): the group J_1(M) over the  *)
(* complex numbers as a real torus with the Hecke algebra acting by integer  *)
(* matrices.                                                                 *)
(*                                                                           *)
(* The Hecke module structure of J_1(M) over a field is an evaluation        *)
(* (JONE_HECKE_MODULE_RULES). Over the complex numbers, for a basis b of n   *)
(* regular differentials, each generator of the Hecke algebra has a matrix   *)
(* on b and an integer matrix on the torus (X1_COMPLEX_HECKE_MATRICES,       *)
(* X1_COMPLEX_DIAMOND_MATRICES); by REAL_TORUS_POLY_REPRESENTATION every     *)
(* element t has matrices Sm t and N t, and Sm is a representation of the    *)
(* Hecke algebra on the differentials: JONE_COMPLEX_HECKE_REAL_TORUS.        *)
(* ========================================================================= *)

let mg_lat_module_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_diamond.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_lat_oper.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/jonehecke_diamondcomm.ml";;
type_invention_error := true;;

let mg_lat_module_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgmd_lc",`:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The Hecke module structure of J_1(M) over a field k with a homomorphism   *)
(* from the rationals, as an evaluation: integers act by powers, sums go to  *)
(* products of values, products to compositions, the generator at a prime l  *)
(* to the Hecke map and the generator at d to the diamond operator; every    *)
(* element acts by an endomorphism of the group.                             *)
(* ------------------------------------------------------------------------- *)

let JONE_HECKE_MODULE_RULES = prove
 (`!(k:B ring) (h:real->B) M.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0)
        ==> (!a z. z IN group_carrier(jone k h M)
                   ==> hecke_module_one_bar k h M (poly_const integer_ring a)
                        z =
                       group_zpow (jone k h M) z a) /\
            (!t t' z. t IN ring_carrier hecke_alg_one /\
                      t' IN ring_carrier hecke_alg_one /\
                      z IN group_carrier(jone k h M)
                      ==> hecke_module_one_bar k h M
                           (ring_add hecke_alg_one t t') z =
                          group_mul (jone k h M)
                           (hecke_module_one_bar k h M t z)
                           (hecke_module_one_bar k h M t' z)) /\
            (!t t' z. t IN ring_carrier hecke_alg_one /\
                      t' IN ring_carrier hecke_alg_one /\
                      z IN group_carrier(jone k h M)
                      ==> hecke_module_one_bar k h M
                           (ring_mul hecke_alg_one t t') z =
                          hecke_module_one_bar k h M t
                           (hecke_module_one_bar k h M t' z)) /\
            (!l z. prime l /\ z IN group_carrier(jone k h M)
                   ==> hecke_module_one_bar k h M (hecke_gen_one l) z =
                       hecke_pic0_one_bar k h M l z) /\
            (!d z. z IN group_carrier(jone k h M)
                   ==> hecke_module_one_bar k h M (diamond_gen d) z =
                       diamond_one_bar k h M d z) /\
            (!t. t IN ring_carrier hecke_alg_one
                 ==> group_homomorphism (jone k h M,jone k h M)
                      (hecke_module_one_bar k h M t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (k,x1_function_field_bar k h M)
                    (laurent_const (k:B ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `hecke_diamond_commute_bar (k:B ring) h M` ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_DIAMOND_COMMUTE_BAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
     (jone (k:B ring) (h:real->B) M,(\a c. group_zpow (jone k h M) c a)) /\
    (!g. g IN {INL l | prime l} UNION IMAGE INR (:num)
         ==> module_homomorphism integer_ring
              ((jone k h M,(\a c. group_zpow (jone k h M) c a)),
               (jone k h M,(\a c. group_zpow (jone k h M) c a)))
              (hecke_diamond_gen_bar k h M g)) /\
    (!g g' x. g IN {INL l | prime l} UNION IMAGE INR (:num) /\
              g' IN {INL l | prime l} UNION IMAGE INR (:num) /\
              x IN group_carrier(jone k h M)
              ==> hecke_diamond_gen_bar k h M g
                   (hecke_diamond_gen_bar k h M g' x) =
                  hecke_diamond_gen_bar k h M g'
                   (hecke_diamond_gen_bar k h M g x))`
  (fun ant ->
    MP_TAC(REWRITE_RULE[cohcarrier_heckedata_module]
     (MATCH_MP MODULE_COHCARRIER_HECKEDATA_MODULE ant)) THEN
    MP_TAC(MATCH_MP COHCARRIER_HECKEDATA_OP_ALG_HOM ant)) THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN REWRITE_TAC[jone] THEN
      MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      SIMP_TAC[];
      DISCH_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `g:num+num` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
      ASM_REWRITE_TAC[FST] THEN
      REWRITE_TAC[hecke_diamond_gen_bar; hecke_operator_one_bar;
                  hecke_operator_one_along] THEN
      REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[HECKE_PIC0_ONE_BAR_HOMOMORPHISM;
                   DIAMOND_ONE_BAR_GROUP_HOMOMORPHISM;
                   GROUP_HOMOMORPHISM_TRIVIAL];
      FIRST_X_ASSUM(MATCH_ACCEPT_TAC o
        GEN_REWRITE_RULE I [hecke_diamond_commute_bar])];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_module_one_bar; hecke_eval_one_bar;
              hecke_eval_one_bar_aux] THEN
  ASM_REWRITE_TAC[hecke_alg_one; hecke_gen_one; diamond_gen] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "var") (LABEL_TAC "con"))) THEN
  DISCH_THEN(fun md ->
    REWRITE_TAC[MATCH_MP MODULE_ADD_SMUL md; MATCH_MP MODULE_MUL_SMUL md;
                MATCH_MP
                 (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_MODULE_SMUL)
                 md]) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "con" (MP_TAC o SPEC `a:int`) THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION];
    REPEAT STRIP_TAC THEN
    REMOVE_THEN "var" (MP_TAC o SPEC `INL l:num+num`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ1_TAC THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; HECKE_DIAMOND_GEN_BAR_INL;
                    hecke_operator_one_bar] THEN
    AP_THM_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_ONE_ALONG_EQ_PIC0 THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    REPEAT STRIP_TAC THEN
    REMOVE_THEN "var" (MP_TAC o SPEC `INR d:num+num`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_UNION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; HECKE_DIAMOND_GEN_BAR_INR]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence at l: its matrix sm on the basis b and its       *)
(* integer matrix N on the torus, together.                                  *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_HECKE_MATRICES = prove
 (`!M l n b tp src cmap cinv p0 (lb:num->num->complex) ee.
        ~(M = 0) /\ ~(l = 0) /\
        (curve_complex_charts
          (x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring) (tp,src,cmap,cinv) /\
         complex_manifold (tp,src,cmap,cinv) /\
         compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
         curve_charts_meromorphic
          (x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring) (tp,src,cmap,cinv)) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module
                 (complex_ring,x1_function_field_bar complex_ring Cx M)
                 (laurent_const complex_ring)),
            \c y. SND(kahler_module
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring))
                    (laurent_const complex_ring c) y)
           (curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring)))
         (IMAGE b {i | i < n}) /\
        curve_place
         (complex_ring,x1_function_field_bar complex_ring Cx M)
         (laurent_const complex_ring) p0 /\
        (!u. u IN curve_period_lattice
                   (x1_function_field_bar complex_ring Cx M)
                   (laurent_const complex_ring) (tp,src,cmap,cinv) n b <=>
             ?m:num->int.
                 u = RESTRICTION {i | i < n}
                      (\i. vsum {k | k < 2 * n}
                            (\k. Cx(real_of_int(m k)) * lb k i))) /\
        (!r. ee r IN
             group_carrier
              (curve_pic0
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))) /\
        (!r d. d IN group_carrier
                     (free_abelian_group
                       {w | curve_place
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring) w}) /\
               curve_divisor_degree
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring) d = &0
               ==> (right_coset
                     (free_abelian_group
                       {w | curve_place
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring) w})
                     (curve_principal_divisors
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring) INTER
                      {d | curve_divisor_degree
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring) d = &0})
                     d = ee r <=>
                    RESTRICTION {i | i < n}
                     (\i. curve_abel_jacobi_div
                           (x1_function_field_bar complex_ring Cx M)
                           (laurent_const complex_ring)
                           (tp,src,cmap,cinv) n b p0 d i -
                          vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i)) IN
                    curve_period_lattice
                     (x1_function_field_bar complex_ring Cx M)
                     (laurent_const complex_ring) (tp,src,cmap,cinv) n b))
        ==> ?(sm:num->num->complex) (N:num->num->int).
              (!j. j < n
                   ==> curve_differential_correspondence
                        (complex_ring,
                         x1_function_field_bar complex_ring Cx M,
                         laurent_base_change (rational_field,complex_ring) Cx
                          (x1x0_function_field_c rational_field M (M * l)))
                        (laurent_const complex_ring)
                        (laurent_const complex_ring)
                        (hecke_beta_one_bar complex_ring M l)
                        (hecke_alpha_one_bar complex_ring M l) (b j) =
                       group_sum
                        (FST(kahler_module
                              (complex_ring,
                               x1_function_field_bar complex_ring Cx M)
                              (laurent_const complex_ring)))
                        {k | k < n}
                        (\k. SND(kahler_module
                                  (complex_ring,
                                   x1_function_field_bar complex_ring Cx M)
                                  (laurent_const complex_ring))
                               (laurent_const complex_ring (sm k j))
                               (b k))) /\
              (!x j. x < 2 * n /\ j < n
                     ==> vsum {a | a < n} (\a. lb x a * sm a j) =
                         vsum {y | y < 2 * n}
                          (\y. Cx(real_of_int(N x y)) * lb y j)) /\
              (!r. hecke_pic0_one_bar complex_ring Cx M l (ee r) =
                   ee (\y. sum {x | x < 2 * n}
                            (\x. r x * real_of_int (N x y))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let mnz,t0 = CONJ_PAIR th in
  let lnz,t1 = CONJ_PAIR t0 in
  let cth,t2 = CONJ_PAIR t1 in
  let mb0,t3 = CONJ_PAIR t2 in
  let pth,t4 = CONJ_PAIR t3 in
  X_CHOOSE_THEN `sm:num->num->complex` (fun tie ->
    X_CHOOSE_THEN `N:num->num->int` (fun nth ->
      MAP_EVERY EXISTS_TAC [`sm:num->num->complex`; `N:num->num->int`] THEN
      ACCEPT_TAC(CONJ tie nth))
     (MATCH_MP X1_COMPLEX_HECKE_INTEGER_MATRIX
       (end_itlist CONJ [mnz; lnz; cth; mb0; pth; tie; t4])))
   (MATCH_MP X1_COMPLEX_HECKE_DIFFERENTIAL_MATRIX
     (end_itlist CONJ [mnz; lnz; mb0]))));;

(* ------------------------------------------------------------------------- *)
(* The diamond at q: its matrix sm on the basis b and its integer matrix N   *)
(* on the torus, together.                                                   *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_DIAMOND_MATRICES = prove
 (`!M q n b tp src cmap cinv p0 (lb:num->num->complex) ee.
        ~(M = 0) /\
        (curve_complex_charts
          (x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring) (tp,src,cmap,cinv) /\
         complex_manifold (tp,src,cmap,cinv) /\
         compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
         curve_charts_meromorphic
          (x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring) (tp,src,cmap,cinv)) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module
                 (complex_ring,x1_function_field_bar complex_ring Cx M)
                 (laurent_const complex_ring)),
            \c y. SND(kahler_module
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring))
                    (laurent_const complex_ring c) y)
           (curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring)))
         (IMAGE b {i | i < n}) /\
        curve_place
         (complex_ring,x1_function_field_bar complex_ring Cx M)
         (laurent_const complex_ring) p0 /\
        (!u. u IN curve_period_lattice
                   (x1_function_field_bar complex_ring Cx M)
                   (laurent_const complex_ring) (tp,src,cmap,cinv) n b <=>
             ?m:num->int.
                 u = RESTRICTION {i | i < n}
                      (\i. vsum {k | k < 2 * n}
                            (\k. Cx(real_of_int(m k)) * lb k i))) /\
        (!r. ee r IN
             group_carrier
              (curve_pic0
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))) /\
        (!r d. d IN group_carrier
                     (free_abelian_group
                       {w | curve_place
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring) w}) /\
               curve_divisor_degree
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring) d = &0
               ==> (right_coset
                     (free_abelian_group
                       {w | curve_place
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring) w})
                     (curve_principal_divisors
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring) INTER
                      {d | curve_divisor_degree
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring) d = &0})
                     d = ee r <=>
                    RESTRICTION {i | i < n}
                     (\i. curve_abel_jacobi_div
                           (x1_function_field_bar complex_ring Cx M)
                           (laurent_const complex_ring)
                           (tp,src,cmap,cinv) n b p0 d i -
                          vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i)) IN
                    curve_period_lattice
                     (x1_function_field_bar complex_ring Cx M)
                     (laurent_const complex_ring) (tp,src,cmap,cinv) n b))
        ==> ?(sm:num->num->complex) (N:num->num->int).
              (!j. j < n
                   ==> curve_differential_correspondence
                        (complex_ring,
                         x1_function_field_bar complex_ring Cx M,
                         x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring)
                        (laurent_const complex_ring)
                        (diamond_aut_bar complex_ring Cx M q) I (b j) =
                       group_sum
                        (FST(kahler_module
                              (complex_ring,
                               x1_function_field_bar complex_ring Cx M)
                              (laurent_const complex_ring)))
                        {k | k < n}
                        (\k. SND(kahler_module
                                  (complex_ring,
                                   x1_function_field_bar complex_ring Cx M)
                                  (laurent_const complex_ring))
                               (laurent_const complex_ring (sm k j))
                               (b k))) /\
              (!x j. x < 2 * n /\ j < n
                     ==> vsum {a | a < n} (\a. lb x a * sm a j) =
                         vsum {y | y < 2 * n}
                          (\y. Cx(real_of_int(N x y)) * lb y j)) /\
              (!r. diamond_one_bar complex_ring Cx M q (ee r) =
                   ee (\y. sum {x | x < 2 * n}
                            (\x. r x * real_of_int (N x y))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let mnz,t1 = CONJ_PAIR th in
  let cth,t2 = CONJ_PAIR t1 in
  let mb0,t3 = CONJ_PAIR t2 in
  let pth,t4 = CONJ_PAIR t3 in
  X_CHOOSE_THEN `sm:num->num->complex` (fun tie ->
    X_CHOOSE_THEN `N:num->num->int` (fun nth ->
      MAP_EVERY EXISTS_TAC [`sm:num->num->complex`; `N:num->num->int`] THEN
      ACCEPT_TAC(CONJ tie nth))
     (MATCH_MP X1_COMPLEX_DIAMOND_INTEGER_MATRIX
       (end_itlist CONJ [mnz; cth; mb0; pth; tie; t4])))
   (SPEC `q:num` (MATCH_MP X1_COMPLEX_DIAMOND_DIFFERENTIAL_MATRIX
     (CONJ mnz mb0)))));;

(* ------------------------------------------------------------------------- *)
(* The complex side for X_1(M): for a basis b of n regular differentials     *)
(* the group J_1(M) over the complex numbers is the image of the real        *)
(* 2 n-vectors under a map ee with kernel the integer vectors, lb is a real  *)
(* basis of C^n, every element t of the Hecke algebra acts by an integer     *)
(* matrix N t, and the matrices Sm t with lb x * Sm t = sum_y N t x y * lb y *)
(* are a representation of the Hecke algebra whose values at the generators  *)
(* are the matrices of the Hecke correspondences and of the diamonds on b.   *)
(* ------------------------------------------------------------------------- *)

let JONE_COMPLEX_HECKE_REAL_TORUS = prove
 (`!M n (b:num->((((1->num)->complex)#((1->num)->complex)->bool)->
                 (((1->num)->complex)#((1->num)->complex)->bool))->bool).
        ~(M = 0) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring)),
            \c y. SND(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))
                    (laurent_const complex_ring c) y)
           (curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring)))
         (IMAGE b {i | i < n})
        ==> ?(lb:num->num->complex)
             (ee:(num->real)->(mgmd_lc->bool)frag->bool)
             (Sm:(((num+num)->num)->int)->num->num->complex)
             (N:(((num+num)->num)->int)->num->num->int).
        (!u:num->complex.
            ?r:num->real.
                !i. i < n
                    ==> u i = vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i)) /\
        (!r:num->real.
            (!i. i < n
                 ==> vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i) = Cx(&0))
            ==> !k. k < 2 * n ==> r k = &0) /\
        (!r. ee r IN group_carrier (jone complex_ring Cx M)) /\
        (!r r'. ee (\k. r k + r' k) =
                group_mul (jone complex_ring Cx M) (ee r) (ee r')) /\
        (!r. ee r = group_id (jone complex_ring Cx M) <=>
             !k. k IN {k | k < 2 * n} ==> integer (r k)) /\
        (!z. z IN group_carrier (jone complex_ring Cx M) ==> ?r. z = ee r) /\
        (!t r. t IN ring_carrier hecke_alg_one
               ==> hecke_module_one_bar complex_ring Cx M t (ee r) =
                   ee (\y. sum {x | x < 2 * n}
                            (\x. r x * real_of_int (N t x y)))) /\
        (!t x j. t IN ring_carrier hecke_alg_one /\ x < 2 * n /\ j < n
                 ==> vsum {a | a < n} (\a. lb x a * Sm t a j) =
                     vsum {y | y < 2 * n}
                      (\y. Cx(real_of_int(N t x y)) * lb y j)) /\
        (!a i j. i < n /\ j < n
                 ==> Sm (poly_const integer_ring a) i j =
                     if i = j then Cx(real_of_int a) else Cx(&0)) /\
        (!t t' i j.
            t IN ring_carrier hecke_alg_one /\
            t' IN ring_carrier hecke_alg_one /\ i < n /\ j < n
            ==> Sm (ring_add hecke_alg_one t t') i j = Sm t i j + Sm t' i j) /\
        (!t t' i j.
            t IN ring_carrier hecke_alg_one /\
            t' IN ring_carrier hecke_alg_one /\ i < n /\ j < n
            ==> Sm (ring_mul hecke_alg_one t t') i j =
                vsum {k | k < n} (\k. Sm t i k * Sm t' k j)) /\
        (!l j. prime l /\ j < n
               ==> curve_differential_correspondence
                    (complex_ring,x1_function_field_bar complex_ring Cx M,
                     laurent_base_change (rational_field,complex_ring) Cx
                 (x1x0_function_field_c rational_field M (M * l)))
                    (laurent_const complex_ring) (laurent_const complex_ring)
                    (hecke_beta_one_bar complex_ring M l)
                    (hecke_alpha_one_bar complex_ring M l) (b j) =
                   group_sum (FST(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))) {k | k < n}
                  (\k. SND(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))
                         (laurent_const complex_ring
                           (Sm (hecke_gen_one l) k j))
                         (b k))) /\
        (!d j. j < n
               ==> curve_differential_correspondence
                    (complex_ring,x1_function_field_bar complex_ring Cx M,
                     x1_function_field_bar complex_ring Cx M)
                    (laurent_const complex_ring) (laurent_const complex_ring)
                    (diamond_aut_bar complex_ring Cx M d) I (b j) =
                   group_sum (FST(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))) {k | k < n}
                  (\k. SND(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))
                         (laurent_const complex_ring
                           (Sm (diamond_gen d) k j))
                         (b k)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let mnz,bas = CONJ_PAIR th in
  let mb0 = CONJUNCT2 bas in
  let rh = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL]) in
  let rules = MATCH_MP JONE_HECKE_MODULE_RULES
   (end_itlist CONJ [FIELD_COMPLEX_RING; rh; mnz]) in
  let r0,ru1 = CONJ_PAIR rules in
  let radd,ru2 = CONJ_PAIR ru1 in
  let rmul,ru3 = CONJ_PAIR ru2 in
  let rgl,ru4 = CONJ_PAIR ru3 in
  let rgd = CONJUNCT1 ru4 in
  let radd' = REWRITE_RULE[hecke_alg_one] radd
  and rmul' = REWRITE_RULE[hecke_alg_one] rmul
  and rgl' = REWRITE_RULE[hecke_gen_one] rgl
  and rgd' = REWRITE_RULE[diamond_gen] rgd in
  let fe = CONJUNCT1(MATCH_MP X1_COMPLEX_FUNCTION_FIELD_CURVE mnz) in
  let fl = CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [field_extension] fe)) in
  let abj = REWRITE_RULE[GSYM jone]
   (ISPECL [`complex_ring`; `laurent_const complex_ring`]
     (MATCH_MP ABELIAN_CURVE_PIC0 fl)) in
  MP_TAC(MATCH_MP X1_COMPLEX_PIC0_REAL_TORUS th) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`tp:(mgmd_lc->bool)topology`;
    `src:(mgmd_lc->bool)->(mgmd_lc->bool)->bool`;
    `cmap:(mgmd_lc->bool)->(mgmd_lc->bool)->complex`;
    `cinv:(mgmd_lc->bool)->complex->(mgmd_lc->bool)`;
    `p0:mgmd_lc->bool`; `lb:num->num->complex`;
    `ee:(num->real)->(mgmd_lc->bool)frag->bool`] THEN
  DISCH_THEN(fun tor ->
  let cs = CONJUNCTS tor in
  let cth = end_itlist CONJ (map (fun i -> el i cs) [0;1;2;3;4;5]) in
  let pth = el 6 cs and c1 = el 7 cs and c2 = el 8 cs and l3 = el 9 cs
  and e1 = el 10 cs and e2 = el 11 cs and e3 = el 12 cs and e5 = el 13 cs
  and onto = el 14 cs in
  let e1j = REWRITE_RULE[GSYM jone] e1 and e2j = REWRITE_RULE[GSYM jone] e2
  and e3j = REWRITE_RULE[GSYM jone] e3
  and ontoj = REWRITE_RULE[GSYM jone] onto in
  let hk = REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
   (GEN `l:num` (DISCH `~(l = 0)`
     (MATCH_MP X1_COMPLEX_HECKE_MATRICES
       (end_itlist CONJ
         [mnz; ASSUME `~(l = 0)`; cth; mb0; pth; l3; e1; e5])))) in
  let dm = REWRITE_RULE[SKOLEM_THM]
   (MATCH_MP X1_COMPLEX_DIAMOND_MATRICES
     (end_itlist CONJ [mnz; cth; mb0; pth; l3; e1; e5])) in
  X_CHOOSE_THEN `sH:num->num->num->complex`
   (X_CHOOSE_THEN `nH:num->num->num->int` (fun hth ->
  X_CHOOSE_THEN `sD:num->num->num->complex`
   (X_CHOOSE_THEN `nD:num->num->num->int` (fun dth ->
  X_CHOOSE_THEN `smg:num+num->num->num->complex` (fun sth ->
  X_CHOOSE_THEN `ng:num+num->num->num->int` (fun gth ->
  let s_l,s_r = CONJ_PAIR sth and n_l,n_r = CONJ_PAIR gth in
  MP_TAC(ISPECL
   [`jone complex_ring Cx M`; `{k:num | k < 2 * n}`;
    `ee:(num->real)->(mgmd_lc->bool)frag->bool`; `{j:num | j < n}`;
    `lb:num->num->complex`;
    `{INL l | prime l} UNION IMAGE INR (:num)`;
    `hecke_module_one_bar complex_ring Cx M`;
    `smg:num+num->num->num->complex`; `ng:num+num->num->num->int`]
   REAL_TORUS_POLY_REPRESENTATION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT];
      REWRITE_TAC[FINITE_NUMSEG_LT];
      SIMP_TAC[r0; e1j];
      SIMP_TAC[radd'; e1j];
      SIMP_TAC[rmul'; e1j];
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
      REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
       [DISCH_THEN(X_CHOOSE_THEN `l:num`
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        ASM_SIMP_TAC[rgl'; e1j; n_l] THEN
        FIRST_ASSUM(fun pl -> REWRITE_TAC
         [CONJUNCT2(CONJUNCT2(MATCH_MP hth (MATCH_MP PRIME_IMP_NZ pl)))]);
        DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
        SIMP_TAC[rgd'; e1j; n_r] THEN
        REWRITE_TAC[CONJUNCT2(CONJUNCT2(SPEC `q:num` dth))]];
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN MP_TAC) ASSUME_TAC) THENL
       [DISCH_THEN(X_CHOOSE_THEN `l:num`
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        REWRITE_TAC[s_l; n_l] THEN
        FIRST_ASSUM(fun pl -> MATCH_MP_TAC
         (CONJUNCT1(CONJUNCT2(MATCH_MP hth (MATCH_MP PRIME_IMP_NZ pl))))) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
        REWRITE_TAC[s_r; n_r] THEN
        MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `q:num` dth))) THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_ELIM_THM] THEN ACCEPT_TAC c1;
      ACCEPT_TAC abj;
      ACCEPT_TAC e1j;
      ACCEPT_TAC e2j;
      ACCEPT_TAC e3j];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `Sm:(((num+num)->num)->int)->num->num->complex`
   (X_CHOOSE_THEN `N:(((num+num)->num)->int)->num->num->int` (fun rth ->
  let rs = CONJUNCTS rth in
  let opT = el 0 rs and hT = REWRITE_RULE[IN_ELIM_THM] (el 1 rs)
  and c0 = REWRITE_RULE[IN_ELIM_THM] (el 2 rs)
  and cvar = REWRITE_RULE[IN_ELIM_THM] (el 3 rs)
  and cadd = REWRITE_RULE[IN_ELIM_THM] (el 4 rs)
  and cmul = REWRITE_RULE[IN_ELIM_THM] (el 5 rs) in
  MAP_EVERY EXISTS_TAC
   [`lb:num->num->complex`; `ee:(num->real)->(mgmd_lc->bool)frag->bool`;
    `Sm:(((num+num)->num)->int)->num->num->complex`;
    `N:(((num+num)->num)->int)->num->num->int`] THEN
  REWRITE_TAC[hecke_alg_one] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC c1; ACCEPT_TAC c2; ACCEPT_TAC e1j; ACCEPT_TAC e2j;
    ACCEPT_TAC e3j; ACCEPT_TAC ontoj; ACCEPT_TAC opT; ACCEPT_TAC hT;
    ACCEPT_TAC c0;
    MESON_TAC[cadd];
    SMT_TAC[cmul];
    MAP_EVERY X_GEN_TAC [`l:num`; `j:num`] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun pl -> MP_TAC(SPEC `j:num`
     (CONJUNCT1(MATCH_MP hth (MATCH_MP PRIME_IMP_NZ pl))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[hecke_gen_one] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(SPEC `INL l:num+num` cvar) THEN REWRITE_TAC[s_l] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ1_TAC THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`q:num`; `j:num`] THEN DISCH_TAC THEN
    MP_TAC(SPEC `j:num` (CONJUNCT1(SPEC `q:num` dth))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[diamond_gen] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(SPEC `INR q:num+num` cvar) THEN REWRITE_TAC[s_r] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_UNION; IN_IMAGE; IN_UNIV] THEN DISJ2_TAC THEN
      EXISTS_TAC `q:num` THEN REFL_TAC;
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]))))
  (ISPECL [`nH:num->num->num->int`; `nD:num->num->num->int`]
    sum_RECURSION))
  (ISPECL [`sH:num->num->num->complex`; `sD:num->num->num->complex`]
    sum_RECURSION))) dm)) hk)));;

remove_type_abbrev "mgmd_lc";;
the_interface := mg_lat_module_saved_interface;;
type_invention_error := mg_lat_module_saved_tie;;
