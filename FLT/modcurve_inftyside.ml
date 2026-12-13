(* ========================================================================= *)
(* The cusp at infinity of the modular curve over a field k0 with a          *)
(* homomorphism hq from the rationals: its order function is the Laurent     *)
(* order, t_infty has order 0 there and t_infty - 1 is zero or of positive   *)
(* order, jbar - a has order -1, so the cusp is cuspidal and on the          *)
(* infinity side; the arithmetic Galois action fixes it.                     *)
(* ========================================================================= *)

needs "100/fourier.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/hensel.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/ring_groups.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/numfield.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/integrality.ml";;
needs "ANT/different.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "ANT/cyclotomic_subfield_split.ml";;
needs "Library/jacobi.ml";;
needs "ANT/gauss_sum.ml";;
needs "ANT/cyclotomic_quadratic_split.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/complex_conjugation.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "ANT/sunits.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/inertia_generators.ml";;
needs "ANT/discriminant_compositum.ml";;
needs "ANT/hermite.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "ANT/roots_of_unity.ml";;
needs "ANT/quadratic_units.ml";;
needs "ANT/stickelberger.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/sunit_rank.ml";;
needs "ANT/valuation_rank_one.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/power_basis_extension.ml";;
needs "ANT/hilbert_formula.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/frobenius_density.ml";;
needs "ANT/make.ml";;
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
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "Library/rational_field.ml";;
needs "Elliptic/elliptic_base.ml";;
needs "Elliptic/algebra.ml";;
needs "Elliptic/ecgroup.ml";;
needs "Elliptic/polytop.ml";;
needs "Elliptic/ratheight.ml";;
needs "Elliptic/echeight.ml";;
needs "Elliptic/ecmorph.ml";;
needs "Elliptic/hasse.ml";;
needs "Elliptic/eccomp.ml";;
needs "Elliptic/ecend.ml";;
needs "Elliptic/qheight.ml";;
needs "Elliptic/ecqheight.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "100/green.ml";;
needs "FLT/modcurve_chartfst.ml";;
needs "FLT/modcurve_cuspinftybar.ml";;

let modcurve_inftyside_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of jq of level n minus its n-th power has order greater   *)
(* than -n (its coefficients at and below -n cancel).                        *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ORD_QEXPAND_JQ_SUB_POW = prove
 (`!(k:A ring) n.
        field k /\ ~(n = 0) /\
        ~(ring_sub (laurent_field k) (laurent_qexpand k n (modular_jq k))
            (ring_pow (laurent_field k) (modular_jq k) n) =
          ring_0(laurent_field k))
        ==> --(&n) < laurent_ord k
             (ring_sub (laurent_field k) (laurent_qexpand k n (modular_jq k))
                (ring_pow (laurent_field k) (modular_jq k) n))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `d = ring_sub (laurent_field k) (laurent_qexpand k n (modular_jq k))
          (ring_pow (laurent_field k) (modular_jq (k:A ring)) n)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jc")) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `modular_jq (k:A ring)`]
    LAURENT_QEXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qc")) THEN
  SUBGOAL_THEN
   `!i. laurent_coeff k i (d:((1->num)->A)#((1->num)->A)->bool) =
        ring_sub k
         (laurent_coeff k i (laurent_qexpand k n (modular_jq k)))
         (laurent_coeff k i (ring_pow (laurent_field k) (modular_jq k) n))`
  (LABEL_TAC "dc") THENL
   [GEN_TAC THEN EXPAND_TAC "d" THEN REWRITE_TAC[ring_sub] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:((1->num)->A)#((1->num)->A)->bool) IN
                ring_carrier(laurent_field k)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`laurent_ord k (d:((1->num)->A)#((1->num)->A)->bool)`,`i:int`) THEN
  GEN_TAC THEN REWRITE_TAC[GSYM INT_NOT_LE] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "dc" (fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "qc" (fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `i = --(&n:int)` THENL
   [SUBGOAL_THEN `&n divides --(&n:int) /\ --(&n:int) div &n = --(&1)`
    (fun th -> REWRITE_TAC[th; ASSUME `i = --(&n:int)`]) THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[int_divides] THEN EXISTS_TAC `--(&1):int` THEN
        INT_ARITH_TAC;
        MP_TAC(ISPECL [`--(&1):int`; `&n:int`] (CONJUNCT1 INT_DIV_MUL)) THEN
        ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_MUL_LNEG; INT_MUL_LID]];
      REWRITE_TAC[INT_ARITH `--(&1) + &1:int = &0`; INT_LE_REFL;
                  NUM_OF_INT_OF_NUM; MODULAR_JNUM_0; RING_OF_INT_1] THEN
      SIMP_TAC[ASSUME `field(k:A ring)`; MODULAR_JQ_COEFF_NEG1;
               MODULAR_JQ_POW_COEFF_SELF] THEN
      MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `i < --(&n:int)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[ASSUME `field(k:A ring)`; ASSUME `i < --(&n:int)`;
           MODULAR_JQ_POW_COEFF_LT] THEN
  COND_CASES_TAC THENL
   [ALL_TAC; MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_0]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides]) THEN
  SUBGOAL_THEN `(&n * m) div &n = m` SUBST1_TAC THENL
   [MATCH_MP_TAC(CONJUNCT2 INT_DIV_MUL) THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `m < --(&1):int` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= &n * (m + &1):int` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ADD_LDISTRIB; INT_MUL_RID] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "jc" (fun th -> REWRITE_TAC[th]) THEN
  COND_CASES_TAC THENL
   [ASM_ARITH_TAC; MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* The function t_infty = jnbar / jbar^q lies in the place of the cusp at    *)
(* infinity with order 0, and t_infty - 1 is zero or has positive order      *)
(* there.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CUSP_INFTY_BAR_ORD_T_INFTY = prove
 (`!(k0:B ring) (hq:real->B) q.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(q = 0)
     ==> place_spec_t_infty k0 hq q IN cusp_infty_bar k0 hq q /\
         ~(place_spec_t_infty k0 hq q = ring_0(laurent_field k0)) /\
         laurent_ord k0 (place_spec_t_infty k0 hq q) = &0 /\
         (place_spec_t_infty k0 hq q = laurent_const k0 (ring_1 k0) \/
          &0 < laurent_ord k0
                (ring_sub (laurent_field k0) (place_spec_t_infty k0 hq q)
                   (laurent_const k0 (ring_1 k0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k0:B ring)) /\
                field(laurent_field rational_field)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_SUB th) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_POW th)) THEN
  MP_TAC(ISPECL [`rational_field`; `q:num`]
    RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `rational_field` LAURENT_ORD_MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field q (modular_jq rational_field) IN
    ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_QEXPAND; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_qexpand rational_field q (modular_jq rational_field) =
      ring_0(laurent_field rational_field))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field rational_field`;
      `laurent_field rational_field`; `laurent_qexpand rational_field q`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1(laurent_field rational_field)`) THEN
      ASM_REWRITE_TAC[RING_1] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
       [`modular_jq rational_field`; `ring_0(laurent_field rational_field)`])
         THEN
      ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_coeffmap (rational_field,k0) (hq:real->B)
        (modular_jq rational_field) = ring_0(laurent_field k0)) /\
    ~(laurent_coeffmap (rational_field,k0) (hq:real->B)
        (laurent_qexpand rational_field q (modular_jq rational_field)) =
      ring_0(laurent_field k0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL
       [`modular_jq rational_field`; `ring_0(laurent_field rational_field)`]);
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`laurent_qexpand rational_field q (modular_jq rational_field)`;
        `ring_0(laurent_field rational_field)`])] THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k0) (hq:real->B)
      (modular_jq rational_field) IN ring_carrier(laurent_field k0) /\
    laurent_coeffmap (rational_field,k0) (hq:real->B)
      (laurent_qexpand rational_field q (modular_jq rational_field)) IN
    ring_carrier(laurent_field k0) /\
    laurent_ord k0 (laurent_coeffmap (rational_field,k0) (hq:real->B)
      (modular_jq rational_field)) = -- &1 /\
    laurent_ord k0 (laurent_coeffmap (rational_field,k0) (hq:real->B)
      (laurent_qexpand rational_field q (modular_jq rational_field))) =
    &q * -- &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_ORD_COEFFMAP; LAURENT_ORD_QEXPAND;
     FIELD_RATIONAL_FIELD;
                 LAURENT_COEFFMAP];
    ALL_TAC] THEN
  ABBREV_TAC `s = IMAGE (laurent_const (k0:B ring)) (ring_carrier k0) UNION
        IMAGE (laurent_coeffmap (rational_field,k0) (hq:real->B))
              (ring_carrier(x0_function_field_full rational_field q))` THEN
  SUBGOAL_THEN `modular_function_field_bar (k0:B ring) hq q =
                subfield_generated (laurent_field k0) s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change]; ALL_TAC] THEN
  SUBGOAL_THEN `field(subfield_generated (laurent_field (k0:B ring)) s)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`]
    MODULAR_JBAR_IN_BASE_CHANGE) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`]
    MODULAR_JNBAR_IN_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
  REWRITE_TAC[MODULAR_JBAR; MODULAR_JNBAR] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `J = laurent_coeffmap (rational_field,k0) (hq:real->B)
                    (modular_jq rational_field)` THEN
  ABBREV_TAC `N = laurent_coeffmap (rational_field,k0) (hq:real->B)
                    (laurent_qexpand rational_field q
                      (modular_jq rational_field))` THEN
  ABBREV_TAC `P = ring_pow (laurent_field(k0:B ring)) J q` THEN
  SUBGOAL_THEN
   `P IN ring_carrier(subfield_generated (laurent_field(k0:B ring)) s)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (laurent_field(k0:B ring)) s`;
                   `J:((1->num)->B)#((1->num)->B)->bool`; `q:num`] RING_POW)
                     THEN
    ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `P IN ring_carrier(laurent_field(k0:B ring)) /\
    ~(P = ring_0(laurent_field k0)) /\ laurent_ord k0 P = &q * -- &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[RING_POW; LAURENT_ORD_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `place_spec_t_infty (k0:B ring) hq q IN
    ring_carrier(subfield_generated (laurent_field k0) s)`
  ASSUME_TAC THENL
   [REWRITE_TAC[PLACE_SPEC_T_INFTY; MODULAR_JBAR; MODULAR_JNBAR] THEN
    ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN ASM_SIMP_TAC[RING_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `place_spec_t_infty (k0:B ring) hq q IN ring_carrier(laurent_field k0) /\
    ring_mul (laurent_field k0) (place_spec_t_infty k0 hq q) P = N`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PLACE_SPEC_T_INFTY; MODULAR_JBAR; MODULAR_JNBAR] THEN
    ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED; ring_div;
                    CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[RING_INV_SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; GSYM RING_MUL_ASSOC; FIELD_MUL_LINV] THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC `t = place_spec_t_infty (k0:B ring) hq q` THEN
  SUBGOAL_THEN `~(t = ring_0(laurent_field(k0:B ring)))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_mul (laurent_field(k0:B ring)) t P = N`
     THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_ord (k0:B ring) t = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `t:((1->num)->B)#((1->num)->B)->bool`;
                   `P:((1->num)->B)#((1->num)->B)->bool`] LAURENT_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cusp_infty_bar; IN_ELIM_THM; INT_LE_REFL] THEN
  ASM_SIMP_TAC[LAURENT_CONST_1] THEN
  ASM_CASES_TAC `t = ring_1(laurent_field(k0:B ring))` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `D = ring_sub (laurent_field rational_field)
          (laurent_qexpand rational_field q (modular_jq rational_field))
          (ring_pow (laurent_field rational_field)
            (modular_jq rational_field) q)` THEN
  SUBGOAL_THEN `D IN ring_carrier(laurent_field rational_field)` ASSUME_TAC
    THENL
   [EXPAND_TAC "D" THEN ASM_SIMP_TAC[RING_SUB; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub (laurent_field(k0:B ring)) t (ring_1(laurent_field k0)) =
      ring_0(laurent_field k0))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field(k0:B ring))
      (ring_sub (laurent_field k0) t (ring_1(laurent_field k0))) P =
    laurent_coeffmap (rational_field,k0) hq D`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB_RDISTRIB; RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_coeffmap (rational_field,k0) (hq:real->B) D =
      ring_0(laurent_field k0))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
                 RING_1; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(D = ring_0(laurent_field rational_field))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(laurent_coeffmap (rational_field,k0) (hq:real->B) D =
        ring_0(laurent_field k0))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `q:num`] LAURENT_ORD_QEXPAND_JQ_SUB_POW) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`;
                 `D:((1->num)->real)#((1->num)->real)->bool`]
    LAURENT_ORD_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  MP_TAC(ISPECL [`k0:B ring`;
      `ring_sub (laurent_field(k0:B ring)) t (ring_1(laurent_field k0))`;
      `P:((1->num)->B)#((1->num)->B)->bool`] LAURENT_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The cusp at infinity is cuspidal: jbar - a has order -1 there for every   *)
(* constant a.                                                               *)
(* ------------------------------------------------------------------------- *)

let PLACE_SPEC_IS_CUSPIDAL_CUSP_INFTY_BAR = prove
 (`!(k0:B ring) (hq:real->B) q v.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\
     v SUBSET ring_carrier k0
     ==> place_spec_is_cuspidal k0 hq q v (cusp_infty_bar k0 hq q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PLACE_SPEC_IS_CUSPIDAL] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier k0` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field(k0:B ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0)
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ord" o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`]
    MODULAR_JBAR_IN_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN DISCH_TAC THEN
  SUBGOAL_THEN `modular_jq rational_field IN
                ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [MESON_TAC[MODULAR_JQ; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `modular_jbar (k0:B ring) hq IN ring_carrier(laurent_field k0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_JBAR] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k0 (a:B) IN ring_carrier(modular_function_field_bar k0 hq q)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (modular_function_field_bar k0 hq q) (modular_jbar k0 hq)
      (laurent_const k0 a) =
    ring_sub (laurent_field k0) (modular_jbar (k0:B ring) hq)
      (laurent_const k0 a)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                RING_SUB_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sub (laurent_field k0) (modular_jbar (k0:B ring) hq)
      (laurent_const k0 a) IN ring_carrier(modular_function_field_bar k0 hq q)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_1
    (ASSUME `ring_homomorphism(rational_field,k0) (hq:real->B)`)) THEN
  DISCH_TAC THEN
  ABBREV_TAC `f = ring_sub (laurent_field k0) (modular_jbar (k0:B ring) hq)
                    (laurent_const k0 a)` THEN
  SUBGOAL_THEN `f IN ring_carrier(laurent_field(k0:B ring))` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `laurent_coeff k0 (--(&1):int) f = ring_1(k0:B ring)` ASSUME_TAC
    THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[ring_sub] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG] THEN
    REWRITE_TAC[MODULAR_JBAR] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD; MODULAR_JQ_COEFF_NEG1;
                 INT_ARITH `~(--(&1):int = &0)`; RING_NEG_0; RING_ADD_RZERO;
                 RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(f = ring_0(laurent_field(k0:B ring)))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `laurent_coeff k0 (--(&1):int) f = ring_1(k0:B ring)` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SYM(ASSUME `laurent_const k0 (ring_0 k0) =
                            ring_0(laurent_field(k0:B ring))`)] THEN
    ASM_SIMP_TAC[RING_0; COND_ID] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  REMOVE_THEN "ord" (MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `f:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `--(&1):int` o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The cusp at infinity is on the infinity side of a place specialization    *)
(* (with tau = 1).                                                           *)
(* ------------------------------------------------------------------------- *)

(* The cusp at infinity of level 1 * q is on the infinity side, for k0 a     *)
(* field with a homomorphism hq from the rationals, v a subring of k0, red a *)
(* homomorphism from subring_generated k0 v to k; no characteristic or       *)
(* valuation hypothesis is needed (tau = ring_1 k0).                         *)
let IS_INFTY_SIDE_CUSP_INFTY_BAR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q v red.
     prime q /\ field k0 /\ ring_homomorphism(rational_field,k0) hq /\
     v subring_of k0 /\ ring_homomorphism(subring_generated k0 v,k) red
     ==> place_spec_is_infty_side k k0 hq q v red (cusp_infty_bar k0 hq q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PLACE_SPEC_IS_INFTY_SIDE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PLACE_SPEC_IS_CUSPIDAL_CUSP_INFTY_BAR THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  EXISTS_TAC `ring_1(k0:B ring)` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field(k0:B ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`]
    CUSP_INFTY_BAR_ORD_T_INFTY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `place_spec_t_infty (k0:B ring) hq q = laurent_const k0 (ring_1 k0)` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = place_spec_t_infty (k0:B ring) hq q` THEN
  SUBGOAL_THEN
   `ring_sub (modular_function_field_bar k0 hq q) =
    ring_sub (laurent_field (k0:B ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                RING_SUB_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(modular_function_field_bar (k0:B ring) hq q) SUBSET
    ring_carrier(laurent_field k0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k0 (ring_1 k0) IN
    ring_carrier(modular_function_field_bar (k0:B ring) hq q)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; IN_IMAGE; LAURENT_CONST; RING_1] THEN
    MESON_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(modular_function_field_bar k0 hq q)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(t:((1->num)->B)#((1->num)->B)->bool) IN
                 cusp_infty_bar k0 hq q` THEN
    SIMP_TAC[cusp_infty_bar; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
    `ring_sub (laurent_field k0) t (laurent_const k0 (ring_1(k0:B ring)))` o
    CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ring_sub (modular_function_field_bar k0 hq q) =
                   ring_sub (laurent_field (k0:B ring))` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(t:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field k0) /\
      laurent_const k0 (ring_1 k0) IN ring_carrier(laurent_field k0)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[RING_SUB_EQ_0]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The arithmetic Galois action of a ring automorphism of k0 (the            *)
(* coefficient map, acting on places by IMAGE) fixes the cusp at infinity.   *)
(* ------------------------------------------------------------------------- *)

(* The arithmetic Galois action fixes the cusp at infinity: k a field with a *)
(* homomorphism h from the rationals, sg a ring automorphism of k (it fixes  *)
(* the image of h), acting on a place w by IMAGE (laurent_coeffmap (k,k) sg) *)
(* w.                                                                        *)
let ARITHMETIC_GALOIS_SMUL_CUSP_INFTY_BAR = prove
 (`!(k:B ring) (h:real->B) n sg.
     field k /\ ring_homomorphism(rational_field,k) h /\ ring_automorphism k sg
     ==> IMAGE (laurent_coeffmap (k,k) sg) (cusp_infty_bar k h n) =
         cusp_infty_bar k h n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k:B ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (sg:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `sg:B->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `n:num`; `sg:B->B`]
    LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
  REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `g:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->bool)`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(modular_function_field_bar (k:B ring) h n)
        ==> laurent_coeffmap (k,k) (sg:B->B) x IN
            ring_carrier(modular_function_field_bar k h n) /\
            g x IN ring_carrier(modular_function_field_bar k h n)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(modular_function_field_bar (k:B ring) h n)
        ==> (laurent_coeffmap (k,k) (sg:B->B) x = ring_0(laurent_field k) <=>
             x = ring_0(laurent_field k)) /\
            (~(x = ring_0(laurent_field k))
             ==> laurent_ord k (laurent_coeffmap (k,k) sg x) = laurent_ord k x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:((1->num)->B)#((1->num)->B)->bool) IN
                  ring_carrier(laurent_field k)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`laurent_field(k:B ring)`;
        `IMAGE (laurent_const (k:B ring)) (ring_carrier k) UNION
         IMAGE (laurent_coeffmap (rational_field,k) (h:real->B))
               (ring_carrier(x0_function_field_full rational_field n))`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      UNDISCH_TAC `(x:((1->num)->B)#((1->num)->B)->bool) IN
                   ring_carrier(modular_function_field_bar k h n)` THEN
      REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
      SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_ORD_COEFFMAP] THEN EQ_TAC THEN SIMP_TAC[] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `sg:B->B`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  REWRITE_TAC[cusp_infty_bar] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
      (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN
    EXISTS_TAC
     `(g:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) y` THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]]);;

the_interface := modcurve_inftyside_saved_interface;;
