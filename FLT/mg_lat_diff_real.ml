(* ========================================================================= *)
(* The Hecke operators on the regular differentials of X_1(M) over the       *)
(* complex numbers have real matrices in a basis with real q-coefficients.   *)
(*                                                                           *)
(* Let b_0, .., b_(n-1) be a basis of the regular differentials whose        *)
(* q-expansions have real coefficients, and let the matrices Sm t, t in      *)
(* hecke_alg_one, represent the algebra on them (integers, sums, products;   *)
(* the columns of the matrices of the generators hold the coordinates of the *)
(* Hecke correspondences and of the diamond correspondences applied to the   *)
(* basis). Then all entries of all Sm t are real                             *)
(* (REGULAR_DIFFERENTIALS_X1_HECKE_MATRICES_REAL).                           *)
(*                                                                           *)
(* Proof. By induction over the polynomial ring it suffices to treat the     *)
(* generators. The diamond correspondence of om = x dj is (s^-1 x) dj for    *)
(* the diamond automorphism s, which fixes j and commutes with the           *)
(* conjugation of the q-coefficients (it is the base change of an            *)
(* automorphism over the rationals); so it preserves real q-coefficients     *)
(* (X1_DIAMOND_DIFF_QEXP_COEFFMAP_FIXED, for every field with a homomorphism *)
(* from the rationals and every automorphism of it). The Hecke               *)
(* correspondence preserves them by the formulas for its q-coefficients. If  *)
(* dg (b_j) = sum_k s k j . b_k and the q-coefficients of the dg (b_j) are   *)
(* real, then conjugating gives sum_k (s k j - cnj(s k j)) a_m(b_k) = 0 for  *)
(* all m, and the q-expansion principle                                      *)
(* (REGULAR_DIFFERENTIALS_X1_COMPLEX_COEFF_ZERO) gives s k j = cnj(s k j).   *)
(*                                                                           *)
(*   LAURENT_COEFFMAP_CNJ_FIXED              series with real coefficients   *)
(*   DIAMOND_AUT_BAR_COEFFMAP_COMM           diamonds and coefficient maps   *)
(*   X1_DIAMOND_DIFF_QEXP_COEFFMAP_FIXED     the diamond correspondence      *)
(*   X1_COMPLEX_DIAMOND_DIFF_QEXP_COEFF_REAL,                                *)
(*   X1_COMPLEX_HECKE_DIFF_QEXP_COEFF_REAL   real q-coefficients             *)
(*   REGULAR_DIFFERENTIALS_X1_COMPLEX_MATRIX_REAL  a real matrix             *)
(*   REGULAR_DIFFERENTIALS_X1_HECKE_MATRICES_REAL                            *)
(* ========================================================================= *)

let mg_lat_diff_real_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_diff_cyclic.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/cohcarrier.ml";;
type_invention_error := false;;
needs "FLT/cohlevelmaps.ml";;
type_invention_error := false;;
needs "FLT/cohlower.ml";;
type_invention_error := false;;
needs "FLT/heckeinst.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ops_galois.ml";;
type_invention_error := true;;

let mg_lat_diff_real_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgld_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("mgld_lc",
 `:((1->num)->complex)#((1->num)->complex)->bool`);;
new_type_abbrev("mgld_dc",`:(mgld_lc->mgld_lc)->bool`);;
new_type_abbrev("mgld_km",
 `:(mgld_dc group)#(mgld_lc->mgld_dc->mgld_dc)`);;

(* ------------------------------------------------------------------------- *)
(* A complex Laurent series is fixed by the conjugation of its coefficients  *)
(* exactly if its coefficients are real.                                     *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_CNJ_FIXED = prove
 (`!z. z IN ring_carrier(laurent_field complex_ring)
       ==> (laurent_coeffmap (complex_ring,complex_ring) cnj z = z <=>
            !m. real(laurent_coeff complex_ring m z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CNJ] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
   (el 2 (CONJUNCTS LAURENT_COEFFMAP_CNJ_CLAUSES))) THEN
  EQ_TAC THENL
   [DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_MESON_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
    EXISTS_TAC `complex_ring` THEN ASM_REWRITE_TAC[FIELD_COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The diamond automorphisms of the function field of X_1(M) over a field k  *)
(* with a homomorphism from the rationals commute with the coefficient maps  *)
(* of the automorphisms of k: they are base changes of automorphisms over    *)
(* the rationals (BASE_CHANGE_AUT_OF_COEFFMAP_COMM).                         *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_BAR_COEFFMAP_COMM = prove
 (`!(k:B ring) (h:real->B) M d (sg:B->B) x.
        field k /\ ring_homomorphism (rational_field,k) h /\
        ring_automorphism k sg /\
        x IN ring_carrier(x1_function_field_bar k h M)
        ==> diamond_aut_bar k h M d (laurent_coeffmap (k,k) sg x) =
            laurent_coeffmap (k,k) sg (diamond_aut_bar k h M d x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BASE_CHANGE_AUT_OF_COEFFMAP_COMM THEN
  MAP_EVERY EXISTS_TAC
   [`h:real->B`; `x1_function_field M`; `diamond_aut M d`] THEN
  ASM_REWRITE_TAC[GSYM x1_function_field_bar;
                  DIAMOND_AUT_BAR_IN_GALOIS_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x1_function_field; x1_function_field_c;
                QEXP_FUNCTION_FIELD_C_RAT_SUBFIELD];
    MP_TAC(SPECL [`M:num`; `d:num`] DIAMOND_AUT_IN_GALOIS_GROUP) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[PERMUTES_IN_IMAGE];
    MP_TAC(ISPECL
           [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M`; `diamond_aut M
            d`]
      BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C) THEN
    ASM_REWRITE_TAC[GSYM x1_function_field_c; GSYM x1_function_field;
                    DIAMOND_AUT_IN_GALOIS_GROUP; GSYM diamond_aut_bar] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The diamond correspondence on differentials of X_1(M) and the Galois      *)
(* action on q-expansions. Let k be a field with a homomorphism from the     *)
(* rationals and sg an automorphism of k. If the q-expansion of a            *)
(* differential om is fixed by the coefficient map of sg, so is the          *)
(* q-expansion of the diamond correspondence at d applied to om. (For        *)
(* om = x dj the correspondence is (s^-1 x) dj, s the diamond automorphism:  *)
(* CURVE_DIFFERENTIAL_CORRESPONDENCE_AUTOMORPHISM; s fixes j and commutes    *)
(* with the coefficient map, which fixes theta(j).)                          *)
(* ------------------------------------------------------------------------- *)

let X1_DIAMOND_DIFF_QEXP_COEFFMAP_FIXED = prove
 (`!(k:B ring) (h:real->B) M d (sg:B->B) om.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
        ring_automorphism k sg /\
        om IN group_carrier
               (FST(kahler_module (k,x1_function_field_bar k h M)
                                  (laurent_const k))) /\
        laurent_coeffmap (k,k) sg
         (modular_diff_qexp k (x1_function_field_bar k h M) om) =
        modular_diff_qexp k (x1_function_field_bar k h M) om
        ==> modular_diff_qexp k (x1_function_field_bar k h M)
             (curve_differential_correspondence
               (k,x1_function_field_bar k h M,x1_function_field_bar k h M)
               (laurent_const k) (laurent_const k)
               (diamond_aut_bar k h M d) I om) IN
            ring_carrier(laurent_field k) /\
            laurent_coeffmap (k,k) sg
             (modular_diff_qexp k (x1_function_field_bar k h M)
               (curve_differential_correspondence
                 (k,x1_function_field_bar k h M,x1_function_field_bar k h M)
                 (laurent_const k) (laurent_const k)
                 (diamond_aut_bar k h M d) I om)) =
            modular_diff_qexp k (x1_function_field_bar k h M)
             (curve_differential_correspondence
               (k,x1_function_field_bar k h M,x1_function_field_bar k h M)
               (laurent_const k) (laurent_const k)
               (diamond_aut_bar k h M d) I om)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [modular_diff_qexp] THEN
  DISCH_THEN(LABEL_TAC "fixed") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_JQ_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FINITE_OVER_JQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_IN_GALOIS_GROUP) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`; `sg:B->B`]
    DIAMOND_AUT_BAR_COEFFMAP_COMM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fl = x1_function_field_bar (k:B ring) h M` THEN
  ABBREV_TAC `s = diamond_aut_bar (k:B ring) h M d` THEN
  DISCH_THEN(LABEL_TAC "comm") THEN DISCH_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `fl:mgld_lb ring`; `laurent_const (k:B ring)`;
    `modular_jq (k:B ring)`; `s:mgld_lb->mgld_lb`;
    `om:(mgld_lb->mgld_lb)->bool`]
   CURVE_DIFFERENTIAL_CORRESPONDENCE_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `fl:mgld_lb ring`; `laurent_const (k:B ring)`;
    `modular_jq (k:B ring)`] CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `om:(mgld_lb->mgld_lb)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x = curve_kahler_coeff (k:B ring,fl:mgld_lb ring) (laurent_const k)
          (modular_jq k) om` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  SUBGOAL_THEN
   `inverse (s:mgld_lb->mgld_lb) x IN ring_carrier (fl:mgld_lb ring)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `inverse (s:mgld_lb->mgld_lb) x` o
      MATCH_MP PERMUTES_IN_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (laurent_field k,laurent_field k)
      (laurent_coeffmap (k:B ring,k) sg) /\
    laurent_coeffmap (k,k) sg (laurent_theta k (modular_jq k)) =
    laurent_theta k (modular_jq k) /\
    laurent_theta k (modular_jq k) IN ring_carrier(laurent_field k) /\
    ~(laurent_theta k (modular_jq k) = ring_0(laurent_field k)) /\
    integral_domain(laurent_field k) /\
    x IN ring_carrier(laurent_field k) /\
    inverse (s:mgld_lb->mgld_lb) x IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_homomorphism (k:B ring,k) sg` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP;
                 LAURENT_COEFFMAP_THETA_MODULAR_JQ; LAURENT_THETA; MODULAR_JQ;
                 LAURENT_THETA_MODULAR_JQ; FIELD_IMP_INTEGRAL_DOMAIN;
                 LAURENT_FIELD] THEN
    CONJ_TAC THEN MATCH_MP_TAC LAURENT_SUBFIELD_INCLUSION_CARRIER THEN
    EXISTS_TAC `fl:mgld_lb ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_coeffmap (k:B ring,k) sg x = x` ASSUME_TAC THENL
   [REMOVE_THEN "fixed" MP_TAC THEN
    MP_TAC(ISPECL
     [`laurent_field (k:B ring)`; `laurent_field (k:B ring)`;
      `laurent_coeffmap (k:B ring,k) sg`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL
     [`laurent_field (k:B ring)`; `laurent_theta k (modular_jq (k:B ring))`;
      `laurent_coeffmap (k:B ring,k) sg x`; `x:mgld_lb`]
     INTEGRAL_DOMAIN_MUL_RCANCEL_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `laurent_field (k:B ring)` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k:B ring,k) sg (inverse (s:mgld_lb->mgld_lb) x) =
    inverse s x`
  ASSUME_TAC THENL
   [USE_THEN "comm" (MP_TAC o SPEC `inverse (s:mgld_lb->mgld_lb) x`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `inverse (s:mgld_lb->mgld_lb)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `fl:mgld_lb ring`; `inverse (s:mgld_lb->mgld_lb) x`;
    `modular_jq (k:B ring)`] MODULAR_DIFF_QEXP_SMUL_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field (k:B ring)`; `laurent_field (k:B ring)`;
    `laurent_coeffmap (k:B ring,k) sg`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_MUL]));;

(* ------------------------------------------------------------------------- *)
(* Real q-coefficients over the complex numbers. A differential of X_1(M)    *)
(* whose q-expansion is fixed by the conjugation of the coefficients has     *)
(* real q-coefficients, and so have its images under the diamond             *)
(* correspondences and under the Hecke correspondences at the primes.        *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_DIFF_QEXP_COEFF_REAL = prove
 (`!M om m.
        ~(M = 0) /\
        om IN group_carrier
               (FST(kahler_module
                     (complex_ring,x1_function_field_bar complex_ring Cx M)
                     (laurent_const complex_ring))) /\
        laurent_coeffmap (complex_ring,complex_ring) cnj
         (modular_diff_qexp complex_ring
           (x1_function_field_bar complex_ring Cx M) om) =
        modular_diff_qexp complex_ring
         (x1_function_field_bar complex_ring Cx M) om
        ==> real(laurent_coeff complex_ring m
                  (modular_diff_qexp complex_ring
                    (x1_function_field_bar complex_ring Cx M) om))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`m:int`,`m:int`) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    X1_FUNCTION_FIELD_BAR_DIFF_QEXP_RULES) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING;
                  RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  DISCH_THEN(MP_TAC o SPEC `om:mgld_dc` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASM_REWRITE_TAC[GSYM(MATCH_MP LAURENT_COEFFMAP_CNJ_FIXED th)]));;

let X1_COMPLEX_DIAMOND_DIFF_QEXP_COEFF_REAL = prove
 (`!M d om m.
        ~(M = 0) /\
        om IN group_carrier
               (FST(kahler_module
                     (complex_ring,x1_function_field_bar complex_ring Cx M)
                     (laurent_const complex_ring))) /\
        laurent_coeffmap (complex_ring,complex_ring) cnj
         (modular_diff_qexp complex_ring
           (x1_function_field_bar complex_ring Cx M) om) =
        modular_diff_qexp complex_ring
         (x1_function_field_bar complex_ring Cx M) om
        ==> real(laurent_coeff complex_ring m
                  (modular_diff_qexp complex_ring
                    (x1_function_field_bar complex_ring Cx M)
                    (curve_differential_correspondence
                      (complex_ring,x1_function_field_bar complex_ring Cx M,
                       x1_function_field_bar complex_ring Cx M)
                      (laurent_const complex_ring)
                      (laurent_const complex_ring)
                      (diamond_aut_bar complex_ring Cx M d) I om)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`m:int`,`m:int`) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `Cx`; `M:num`; `d:num`; `cnj`; `om:mgld_dc`]
   X1_DIAMOND_DIFF_QEXP_COEFFMAP_FIXED) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX;
                  RING_AUTOMORPHISM_CNJ] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_REWRITE_TAC[GSYM(MATCH_MP LAURENT_COEFFMAP_CNJ_FIXED th)]));;

let X1_COMPLEX_HECKE_DIFF_QEXP_COEFF_REAL = prove
 (`!M l om m.
        ~(M = 0) /\ prime l /\
        om IN group_carrier
               (FST(kahler_module
                     (complex_ring,x1_function_field_bar complex_ring Cx M)
                     (laurent_const complex_ring))) /\
        laurent_coeffmap (complex_ring,complex_ring) cnj
         (modular_diff_qexp complex_ring
           (x1_function_field_bar complex_ring Cx M) om) =
        modular_diff_qexp complex_ring
         (x1_function_field_bar complex_ring Cx M) om
        ==> real(laurent_coeff complex_ring m
                  (modular_diff_qexp complex_ring
                    (x1_function_field_bar complex_ring Cx M)
                    (curve_differential_correspondence
                      (complex_ring,x1_function_field_bar complex_ring Cx M,
                       laurent_base_change (rational_field,complex_ring) Cx
                        (x1x0_function_field_c rational_field M (M * l)))
                      (laurent_const complex_ring)
                      (laurent_const complex_ring)
                      (hecke_beta_one_bar complex_ring M l)
                      (hecke_alpha_one_bar complex_ring M l) om)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(l:num) divides M` THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `Cx`; `M:num`; `l:num`; `om:mgld_dc`; `m:int`]
     COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_DVD_ALGCLOSED) THEN
    ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                    RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC X1_COMPLEX_DIFF_QEXP_COEFF_REAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `Cx`; `M:num`; `l:num`; `om:mgld_dc`; `m:int`]
   COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_NOT_DVD_ALGCLOSED) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                  RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX; COMPLEX_RING_CLAUSES;
                  COMPLEX_RING_OF_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC X1_COMPLEX_DIFF_QEXP_COEFF_REAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_MUL THEN REWRITE_TAC[REAL_CX] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_CX] THEN
  MATCH_MP_TAC X1_COMPLEX_DIAMOND_DIFF_QEXP_COEFF_REAL THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums of complex numbers: if the u_k are real and sum_k w_k u_k is  *)
(* real then sum_k u_k (w_k - cnj(w_k)) = 0.                                 *)
(* ------------------------------------------------------------------------- *)

let VSUM_REAL_COMBINATION_CNJ = prove
 (`!n (u:num->complex) (w:num->complex).
        (!k. k < n ==> real(u k)) /\
        real(vsum {k | k < n} (\k. w k * u k))
        ==> vsum {k | k < n} (\k. u k * (w k - cnj(w k))) = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_CNJ] THEN STRIP_TAC THEN
  SIMP_TAC[COMPLEX_SUB_LDISTRIB; VSUM_SUB; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN
  TRANS_TAC EQ_TRANS
   `cnj(vsum {k | k < n} (\k. (w:num->complex) k * u k))` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_MUL_SYM];
    SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT] THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM; CNJ_MUL] THEN ASM_SIMP_TAC[COMPLEX_MUL_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* A real matrix. Let b be a basis of the regular differentials of X_1(M)    *)
(* over the complex numbers with real q-coefficients and s a matrix such     *)
(* that the differentials sum_k s k j . b_k (j < n) have real                *)
(* q-coefficients. Then the entries of s are real: conjugating gives         *)
(* sum_k (s k j - cnj(s k j)) a_m(b_k) = 0 for all m, and the q-expansion    *)
(* principle applies.                                                        *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_COMPLEX_MATRIX_REAL = prove
 (`!M n (b:num->mgld_dc) (s:num->num->complex).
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
         (IMAGE b {i | i < n}) /\
        (!i. i < n
             ==> laurent_coeffmap (complex_ring,complex_ring) cnj
                  (modular_diff_qexp complex_ring
                    (x1_function_field_bar complex_ring Cx M) (b i)) =
                 modular_diff_qexp complex_ring
                  (x1_function_field_bar complex_ring Cx M) (b i)) /\
        (!j m. j < n
               ==> real(laurent_coeff complex_ring m
                         (modular_diff_qexp complex_ring
                           (x1_function_field_bar complex_ring Cx M)
                           (group_sum
                             (FST(kahler_module
                                   (complex_ring,
                                    x1_function_field_bar complex_ring Cx M)
                                   (laurent_const complex_ring)))
                             {k | k < n}
                             (\k. SND(kahler_module
                                       (complex_ring,
                                        x1_function_field_bar complex_ring
                                          Cx M)
                                       (laurent_const complex_ring))
                                     (laurent_const complex_ring (s k j))
                                     (b k))))))
        ==> !i j. i < n /\ j < n ==> real(s i j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    let hM = el 0 cl and hinj = el 1 cl and hbas = el 2 cl
    and hfix = el 3 cl and hre = el 4 cl in
    MP_TAC(SPECL [`M:num`; `n:num`; `b:num->mgld_dc`]
      REGULAR_DIFFERENTIALS_X1_COMPLEX_BASIS_INDEPENDENT) THEN
    REWRITE_TAC[hM; hinj; hbas] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`M:num`; `n:num`; `b:num->mgld_dc`;
      `\k:num. (s:num->num->complex) k j - cnj(s k j)`]
     REGULAR_DIFFERENTIALS_X1_COMPLEX_COEFF_ZERO) THEN
    REWRITE_TAC[hM; hinj; hbas] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC VSUM_REAL_COMBINATION_CNJ THEN CONJ_TAC THENL
       [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC X1_COMPLEX_DIFF_QEXP_COEFF_REAL THEN
        ASM_SIMP_TAC[hM; hfix];
        ALL_TAC] THEN
      MP_TAC(SPECL [`j:num`; `&m:int`] hre) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`complex_ring`; `x1_function_field_bar complex_ring Cx M`; `n:num`;
        `\k:num. (s:num->num->complex) k j`; `b:num->mgld_dc`; `&m:int`]
       LAURENT_COEFF_MODULAR_DIFF_QEXP_GROUP_SUM_SMUL) THEN
      ANTS_TAC THENL
       [MP_TAC(SPEC `M:num` X1_FUNCTION_FIELD_BAR_COMPLEX_SETTING) THEN
        REWRITE_TAC[hM] THEN SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
      SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES];
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_0; REAL_CNJ] THEN MESON_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* In a basis of the regular differentials of X_1(M) over the complex        *)
(* numbers with real q-coefficients, the matrices of a representation of     *)
(* hecke_alg_one are real: induction over the polynomial ring; the matrices  *)
(* of the generators are real by REGULAR_DIFFERENTIALS_X1_COMPLEX_MATRIX_    *)
(* REAL, because the correspondences preserve real q-coefficients.           *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_HECKE_MATRICES_REAL = prove
 (`!M n (b:num->((((1->num)->complex)#((1->num)->complex)->bool)->
                 (((1->num)->complex)#((1->num)->complex)->bool))->bool)
     (Sm:(((num+num)->num)->int)->num->num->complex).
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
         (IMAGE b {i | i < n}) /\
        (!i. i < n
             ==> laurent_coeffmap (complex_ring,complex_ring) cnj
                  (modular_diff_qexp complex_ring
                (x1_function_field_bar complex_ring Cx M) (b i)) =
                 modular_diff_qexp complex_ring
                (x1_function_field_bar complex_ring Cx M) (b i)) /\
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
                         (b k)))
        ==> !t i j. t IN ring_carrier hecke_alg_one /\ i < n /\ j < n
                    ==> real(Sm t i j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    let hM = el 0 cl and hinj = el 1 cl and hbas = el 2 cl
    and hfix = el 3 cl and r0 = el 4 cl and radd = el 5 cl
    and rmul = el 6 cl and r1 = el 7 cl and r2 = el 8 cl in
    MP_TAC(SPECL [`M:num`; `n:num`; `b:num->mgld_dc`]
      REGULAR_DIFFERENTIALS_X1_COMPLEX_BASIS_INDEPENDENT) THEN
    REWRITE_TAC[hM; hinj; hbas] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `!t. t IN ring_carrier hecke_alg_one
          ==> !i j. i < n /\ j < n
                    ==> real((Sm:(((num+num)->num)->int)->num->num->complex)
                              t i j)`
     (fun th -> MESON_TAC[th]) THEN
    REWRITE_TAC[hecke_alg_one] THEN MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
    REWRITE_TAC[GSYM hecke_alg_one] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[r0] THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_CX];
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
      X_GEN_TAC `v:num+num` THEN
      DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `l:num` MP_TAC)) THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
        REWRITE_TAC[GSYM hecke_gen_one];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM diamond_gen]] THEN
      MATCH_MP_TAC REGULAR_DIFFERENTIALS_X1_COMPLEX_MATRIX_REAL THEN
      MAP_EVERY EXISTS_TAC [`M:num`; `b:num->mgld_dc`] THEN
      REWRITE_TAC[hM; hinj; hbas; hfix] THEN
      MAP_EVERY X_GEN_TAC [`j:num`; `m:int`] THEN DISCH_TAC THENL
       [MP_TAC(SPECL [`l:num`; `j:num`] r1) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC X1_COMPLEX_HECKE_DIFF_QEXP_COEFF_REAL THEN
        ASM_SIMP_TAC[hM; hfix];
        MP_TAC(SPECL [`l:num`; `j:num`] r2) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC X1_COMPLEX_DIAMOND_DIFF_QEXP_COEFF_REAL THEN
        ASM_SIMP_TAC[hM; hfix]];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[radd; REAL_ADD];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rmul] THEN
      MATCH_MP_TAC REAL_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_MUL THEN ASM_SIMP_TAC[]]));;

remove_type_abbrev "mgld_lb";;
remove_type_abbrev "mgld_lc";;
remove_type_abbrev "mgld_dc";;
remove_type_abbrev "mgld_km";;
the_interface := mg_lat_diff_real_saved_interface;;
type_invention_error := mg_lat_diff_real_saved_tie;;
