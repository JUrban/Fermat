(* ========================================================================= *)
(* The Deligne-Serre tame conductor for the family of lifts of a residual    *)
(* GL2(F3) representation (DS_TAME_FAM): a normalized weight-one cusp form   *)
(* on Gamma_1(N) whose Hecke relations at the primes not dividing N match    *)
(* the Frobenius traces and determinants of the lift r = iota o psi o rho    *)
(* (and with U_l-multiplicative coefficients at the primes dividing N) gives *)
(* a newform of level N' with the same relations and with the tame level     *)
(* clause of r at every prime l whose inertia image has order prime to l.    *)
(*                                                                           *)
(* Proof: the coefficient relations give a nebentypus                        *)
(* (CUSP_FORM_EXISTS_HAS_NEBENTYPUS_OF_QCOEFF_HECKE_EIGEN), then a newform   *)
(* (WEIGHT_ONE_NEWFORM_OF_EIGEN), whose clauses (conjugate form, Fricke      *)
(* involution, |a_l| <= 1 at l dividing the level, by the cases l || M and   *)
(* l^2 | M) are those of WEIGHT_ONE_NEWFORM_OF_QCOEFF_HECKE_EIGEN_FULL; then *)
(* DS_EULER_FACTOR_TAME_LEVEL_LIFT48 (FLT/dstamelevel.ml) at N0 = N.         *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 6 theorems of this file are kept.    *)
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Library/products.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/binomial.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Library/agm.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "100/sqrt.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/primitive.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/dickson.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/complex_conjugation.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/product_formula.ml";;
needs "Algebra/integral.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/regulator.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/hermite.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/power_basis_extension.ml";;
needs "ANT/integral_primes.ml";;
needs "Library/rational_field.ml";;
needs "Library/sl2z.ml";;
needs "ANT/different_exponent.ml";;
needs "FLT/mf_nebeneigen.ml";;
needs "FLT/mf_linormsq.ml";;
needs "FLT/mf_newform_li.ml";;
needs "FLT/ltcond.ml";;
needs "FLT/dstamelevel.ml";;

let dstamefam_saved_interface = !the_interface;;
prioritize_real();;
prioritize_num();;

let NORMNEW_CHAR_BASIC_FACTS = prove
 (`!N k (chi:num->complex) (f:complex->complex).
     ~(N = 0) /\ dirichlet_character N chi /\ normnew_char N k chi f
     ==> cusp_form_char k N chi f /\ gamma1_has_nebentypus N k chi f /\
         cusp_form k (congruence_subgroup_1 N) f /\
         ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
             qcoefficient (&1) f 1 = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[normnew_char; newform_char; IN_NEWSPACE_CHAR] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `gamma1_has_nebentypus N k (chi:num->complex) f`
   (fun th -> REWRITE_TAC[th] THEN
              MP_TAC(REWRITE_RULE[gamma1_has_nebentypus] th) THEN
              SIMP_TAC[]) THEN
  ASM_MESON_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR]);;

let WEIGHT_ONE_NEWFORM_QCOEFF_NORM_LE = prove
 (`!M (eps:num->complex) (g:complex->complex) l.
     ~(M = 0) /\ dirichlet_character M eps /\ normnew_char M 1 eps g /\
     prime l /\ l divides M
     ==> norm(qcoefficient (&1) g l) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `1`; `eps:num->complex`; `g:complex->complex`]
    NORMNEW_CHAR_BASIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[REAL_POS] THEN
  REWRITE_TAC[REAL_POW_ONE] THEN
  UNDISCH_TAC `(l:num) divides M` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(l * d) DIV l = d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIV_MULT]; ALL_TAC] THEN
  ASM_CASES_TAC `(l:num) divides d` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`l:num`; `d:num`; `eps:num->complex`; `1`;
      `g:complex->complex`] NEWFORM_QCOEFF_NORM_LI) THEN
    ASM_SIMP_TAC[LE_REFL; PRIME_COPRIME_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUB_REFL; real_pow; REAL_MUL_RID] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_SIMP_TAC[PRIME_GE_2;
      ARITH_RULE `2 <= l ==> 1 <= l`]] THEN
  ASM_CASES_TAC `charlev ((l * d) DIV l) (l * d) (eps:num->complex)` THENL
   [MP_TAC(ISPECL [`l * d:num`; `1`; `eps:num->complex`;
      `g:complex->complex`; `l:num`] NEWFORM_UOP_SQUARE_CHAR) THEN
    ASM_SIMP_TAC[LE_REFL; DIVIDES_LMUL2_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(?chi0. dirichlet_character ((l * d) DIV l) chi0 /\
                  !n. coprime(n,l * d) ==> (eps:num->complex) n = chi0 n)`
   ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `chi0:num->complex` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~charlev ((l * d) DIV l) (l * d) (eps:num->complex)` THEN
    REWRITE_TAC[charlev] THEN MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN
    EXISTS_TAC `(l * d) DIV l` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. qcoefficient (&1) (g:complex->complex) (l * n) =
                    qcoefficient (&1) g l * qcoefficient (&1) g n`
   ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NORMNEW_CHAR_QCOEFF_UOP THEN
    MAP_EVERY EXISTS_TAC [`l * d:num`; `1`; `eps:num->complex`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN REWRITE_TAC[divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(l:num) divides l * d` ASSUME_TAC THENL
   [REWRITE_TAC[divides] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l * d:num`; `1`; `eps:num->complex`; `l:num`;
    `g:complex->complex`; `qcoefficient (&1) (g:complex->complex) l`]
    CUSP_FORM_NORM_SQ_EQ_POW_OF_QCOEFF_MUL_EQ_OF_NOT_FACTORS_THROUGH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUB_REFL; real_pow] THEN SIMP_TAC[REAL_LE_REFL]);;

let NORMNEW_CHAR_WEIGHT_ONE_CLAUSES = prove
 (`!M (eps:num->complex) (h:complex->complex).
     ~(M = 0) /\ dirichlet_character M eps /\ normnew_char M 1 eps h
     ==> cusp_form 1 (congruence_subgroup_1 M) h /\
         cusp_form 1 (congruence_subgroup_1 M) (conjform h) /\
         qcoefficient (&1) h 1 = Cx(&1) /\
         (!p n. prime p /\ ~(p divides M)
                ==> qcoefficient (&1) h (p * n) +
                    eps p * (if p divides n then qcoefficient (&1) h (n DIV p)
                             else Cx(&0)) =
                    qcoefficient (&1) h p * qcoefficient (&1) h n) /\
         (!l n. prime l /\ l divides M
                ==> qcoefficient (&1) h (l * n) =
                    qcoefficient (&1) h l * qcoefficient (&1) h n) /\
         (!A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
                ==> h(fractional_linear A z) =
                    eps (num_of_int ((A$2$2) rem &M)) *
                        (automorphy_factor A z * h z)) /\
         (!n. qcoefficient (&1) (conjform h) n = cnj(qcoefficient (&1) h n)) /\
         (?c. ~(c = Cx(&0)) /\
              !z z'. z IN upper_halfplane /\ z' IN upper_halfplane /\
                  z' * (Cx(&M) * z) = --Cx(&1)
                     ==> h z' = c * z * conjform h z) /\
         (!l. prime l /\ l divides M ==> norm(qcoefficient (&1) h l) <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `1`; `eps:num->complex`; `h:complex->complex`]
    NORMNEW_CHAR_BASIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `1`; `eps:num->complex`; `h:complex->complex`]
    NEWFORM_CONJFORM) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `1`; `\n. cnj((eps:num->complex) n)`;
    `conjform(h:complex->complex)`] NORMNEW_CHAR_BASIC_FACTS) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* T_p *)
    MAP_EVERY X_GEN_TAC [`p:num`; `n:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_0; DIV_0] THEN
      MP_TAC(ISPECL [`1`; `M:num`; `h:complex->complex`]
        CUSP_FORM_GAMMA1_QCOEFF_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `1`; `eps:num->complex`; `h:complex->complex`;
      `p:num`; `n:num`] NORMNEW_CHAR_HECKE_PRIME) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUB_REFL; complex_pow; COMPLEX_MUL_RID] THEN
    COND_CASES_TAC THEN CONV_TAC COMPLEX_RING;
    (* U_l *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NORMNEW_CHAR_QCOEFF_UOP THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `1`; `eps:num->complex`] THEN
    ASM_REWRITE_TAC[LE_REFL];
    (* nebentypus *)
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    UNDISCH_TAC `cusp_form_char 1 M (eps:num->complex) h` THEN
    REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN
    DISCH_THEN(MP_TAC o SPECL [`A:mat2`; `z:complex`] o CONJUNCT1 o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[SLASH_APPLY; COMPLEX_POW_1] THEN
    SUBGOAL_THEN `~(automorphy_factor A z = Cx(&0))` MP_TAC THENL
     [MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM_SMT_TAC[GAMMA0_DET_POS];
      CONV_TAC COMPLEX_FIELD];
    (* Fricke *)
    MP_TAC(ISPECL [`M:num`; `1`; `eps:num->complex`; `h:complex->complex`]
      NEWFORM_WFRICKE_CHAR) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `wroot:complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `wroot * Cx(sqrt(&M))` THEN
    SUBGOAL_THEN `~(Cx(sqrt(&M)) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; SQRT_EQ_0; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `norm(Cx(&0)) = &1` THEN
      REWRITE_TAC[COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`z:complex`; `w:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(Cx(&M) * z = Cx(&0))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_OF_NUM_EQ;
                   UPPER_HALFPLANE_NONZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `w = --inv(Cx(&M) * z)` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `w * (Cx(&M) * z) = --Cx(&1)` THEN
      UNDISCH_TAC `~(Cx(&M) * z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[FRICKE_INVOLUTION_NUM; SLASH_FRICKE; COMPLEX_POW_1] THEN
    MP_TAC(SPEC `M:num` SQRT_NUM_SQUARE) THEN
    UNDISCH_TAC `~(Cx(sqrt(&M)) = Cx(&0))` THEN
    UNDISCH_TAC `~(Cx(&M) * z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    (* norm bound *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WEIGHT_ONE_NEWFORM_QCOEFF_NORM_LE THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `eps:num->complex`] THEN
    ASM_REWRITE_TAC[]]);;

let HECKEREL_OF_PRIME_RECURSION = prove
 (`!(eps:num->complex) (a:num->complex).
     a 1 = Cx(&1) /\
     (!p n. prime p
            ==> a(p * n) +
                eps p * (if p divides n then a(n DIV p) else Cx(&0)) =
                a p * a n)
     ==> heckerel eps 1 a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[heckerel] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_EIGEN_MULTIPLICATIVE THEN EXISTS_TAC `eps:num->complex`
     THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `r:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `p EXP r`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p EXP r = p * p EXP (r - 1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p divides p EXP r /\ p EXP r DIV p = p EXP (r - 1)`
   (fun th -> REWRITE_TAC[th]) THENL
   [ONCE_ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT; PRIME_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD1; EXP; SUB_REFL; complex_pow; COMPLEX_MUL_LID] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The main statement.                                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := dstamefam_saved_interface;;
