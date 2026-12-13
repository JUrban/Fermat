(* ========================================================================== *)
(* Diamond-Hecke commutation on the Jacobians J_1(M) and J_H(M): the Hecke    *)
(* operators along l commute with the diamond operators, through one          *)
(* automorphism of the base-changed function field of X_H(M) INTER X_0(Mm)   *)
(* that intertwines both Hecke embeddings (twin of the J_1 theorem of        *)
(* FLT/jonediamondaut.ml), over the J_H definitions of FLT/xhhecke.ml and    *)
(* FLT/xhoperators.ml.                                                       *)
(*                                                                            *)
(* Theorems proved here:                                                     *)
(*   HECKE_OPERATOR_ONE_BAR_COMM_DIAMOND_ONE_BAR                              *)
(*   EXISTS_ALG_EQUIV_INTERTWINES_ALONG_DIAMOND_AUT_H_BAR                     *)
(*   HECKE_OPERATOR_H_ALONG_DIAMOND_H_BAR_COMM                                *)
(* ========================================================================== *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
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
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/isum.ml";;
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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/ecjinv.ml";;
needs "100/green.ml";;
needs "FLT/curvepushpull.ml";;
needs "FLT/mf_g0ptrace.ml";;
needs "FLT/jonediamondaut.ml";;
needs "FLT/xhoperators.ml";;

let xhdiamondcomm_saved_interface = !the_interface;;
prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION: The base change of the function     *)
(* field of X_1(M) is a field extension of k (top-level copy of the local let *)
(* x1_function_field_bar_field_extension of                                   *)
(* JONE_GALOIS_SMUL_HECKE_ALG_ONE_SMUL, FLT/jonetatecomm.ml).                 *)
(* -------------------------------------------------------------------------- *)

let X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION = prove
 (`!(k:B ring) (h:real->B) M.
      field k
      ==> field_extension (k,x1_function_field_bar k h M)
                          (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  REWRITE_TAC[field_extension; x1_function_field_bar;
              laurent_base_change] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (k,laurent_field k) (laurent_const (k:B ring))` THEN
    REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c:B. c IN ring_carrier k
            ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
     (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_SIMP_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* DIAMOND_ONE_BAR_GROUP_HOMOMORPHISM: The diamond operator on J_1(M) is a    *)
(* group homomorphism (top-level copy of the local let                        *)
(* diamond_one_bar_group_homomorphism of JONE_GALOIS_SMUL_HECKE_ALG_ONE_SMUL, *)
(* FLT/jonetatecomm.ml).                                                      *)
(* -------------------------------------------------------------------------- *)

let DIAMOND_ONE_BAR_GROUP_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M d.
        field_extension (k,x1_function_field_bar k h M) (laurent_const k)
        ==> group_homomorphism (jone k h M,jone k h M)
                               (diamond_one_bar k h M d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jone; diamond_one_bar] THEN
  MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN EXISTS_TAC `I:B->B` THEN
  ASM_REWRITE_TAC[I_THM] THEN
  SUBGOAL_THEN
   `ring_automorphism (k:B ring) I /\
    ring_automorphism (x1_function_field_bar (k:B ring) (h:real->B) M) I`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM_I]; ALL_TAC] THEN
  ASM_REWRITE_TAC[diamond_aut_bar; base_change_aut;
                  GSYM x1_function_field_bar] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[I_THM] THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
  SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM]);;

(* -------------------------------------------------------------------------- *)
(* DIAMOND_AUT_BAR_IN_GALOIS_GROUP: The base-changed diamond automorphism     *)
(* lies in the Galois group of the base-changed function field of X_1(M) over *)
(* k.                                                                         *)
(* -------------------------------------------------------------------------- *)

let DIAMOND_AUT_BAR_IN_GALOIS_GROUP = prove
 (`!(k:B ring) (h:real->B) M d.
        diamond_aut_bar k h M d IN
        group_carrier(galois_group(k,x1_function_field_bar k h M)
                                  (laurent_const k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[diamond_aut_bar; base_change_aut; GSYM x1_function_field_bar] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM; PERMUTES_I;
                ring_automorphism; RING_ISOMORPHISM_I]]);;

(* -------------------------------------------------------------------------- *)
(* HECKE_PIC0_ONE_BAR_DIAMOND_ONE_BAR: The Hecke correspondence on J_1(M)     *)
(* commutes with the diamond operator when its inputs hold.                   *)
(* -------------------------------------------------------------------------- *)

let HECKE_PIC0_ONE_BAR_DIAMOND_ONE_BAR = prove
 (`!(k:B ring) (h:real->B) M l d cl.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     hecke_inputs_one_along k h M l /\ cl IN group_carrier(jone k h M)
     ==> hecke_pic0_one_bar k h M l (diamond_one_bar k h M d cl) =
         diamond_one_bar k h M d (hecke_pic0_one_bar k h M l cl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `hecke_inputs_one_along (k:B ring) (h:real->B) M l` THEN
    REWRITE_TAC[hecke_inputs_one_along] THEN SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`; `d:num`]
    EXISTS_ALG_EQUIV_INTERTWINES_ALONG_DIAMOND_AUT_BAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tb:(((1->num)->B)#((1->num)->B)->bool)->
                  (((1->num)->B)#((1->num)->B)->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_IN_GALOIS_GROUP) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]) THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  UNDISCH_TAC `hecke_inputs_one_along (k:B ring) (h:real->B) M l` THEN
  UNDISCH_TAC `(cl:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
                IN group_carrier(jone k h M)` THEN
  REWRITE_TAC[hecke_inputs_one_along; jone] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) (h:real->B) M`;
    `laurent_base_change (rational_field,k) (h:real->B)
      (x1x0_function_field_c rational_field M (M * l))`;
    `laurent_const (k:B ring)`;
    `hecke_beta_one_bar (k:B ring) M l`; `hecke_alpha_one_bar (k:B ring) M l`;
    `hecke_beta_one_bar (k:B ring) M l`; `hecke_alpha_one_bar (k:B ring) M l`;
    `diamond_aut_bar (k:B ring) (h:real->B) M d`; `I:B->B`;
    `tb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `cl:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   CURVE_PIC0_CORRESPONDENCE_IMAGE) THEN
  REWRITE_TAC[hecke_pic0_one_bar; hecke_div_one_bar; diamond_one_bar;
              GSYM x1_function_field_bar] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[I_THM; RING_AUTOMORPHISM_I] THEN REPEAT CONJ_TAC THEN FIRST
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[hecke_alpha_one_bar; hecke_beta_one_bar;
                hecke_beta_one_bar_of; hecke_beta_one_bar_ring_hom_of] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN NO_TAC;
    ASM_SIMP_TAC[] THEN NO_TAC]);;

(* -------------------------------------------------------------------------- *)
(* HECKE_OPERATOR_ONE_BAR_COMM_DIAMOND_ONE_BAR: the Hecke operator along l   *)
(* on J_1(M) commutes with the diamond operator.                             *)
(* -------------------------------------------------------------------------- *)

let HECKE_OPERATOR_ONE_BAR_COMM_DIAMOND_ONE_BAR = prove
 (`!(k:B ring) (h:real->B) M l d.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\ prime l
     ==> !x. x IN group_carrier(jone k h M)
             ==> hecke_operator_one_bar k h M l (diamond_one_bar k h M d x) =
                 diamond_one_bar k h M d (hecke_operator_one_bar k h M l x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[hecke_operator_one_bar] THEN
  ASM_CASES_TAC `hecke_inputs_one_along (k:B ring) (h:real->B) M l` THENL
   [ASM_SIMP_TAC[HECKE_OPERATOR_ONE_ALONG_EQ] THEN
    MATCH_MP_TAC HECKE_PIC0_ONE_BAR_DIAMOND_ONE_BAR THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[HECKE_OPERATOR_ONE_ALONG_OF_NOT] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
    MATCH_MP_TAC DIAMOND_ONE_BAR_GROUP_HOMOMORPHISM THEN
    ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION]]);;

(* -------------------------------------------------------------------------- *)
(* GAMMAH_CONJ_GAMMA0_ADJ: Conjugation by an element of Gamma0(N) preserves   *)
(* Gamma_H(N) (explicit-witness form, both directions).                       *)
(* -------------------------------------------------------------------------- *)

let GAMMAH_CONJ_GAMMA0_ADJ = prove
 (`!N (H:num->bool) gm A.
     gm IN congruence_subgroup_0 N /\ A IN gammaH N H
     ==> ring_matrix_mul integer_ring (ring_matrix_mul integer_ring gm A)
         (mat2_adj gm) IN gammaH N H /\
         ring_matrix_mul integer_ring gm A =
             ring_matrix_mul integer_ring
                 (ring_matrix_mul integer_ring
                  (ring_matrix_mul integer_ring gm A) (mat2_adj gm)) gm`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_GAMMAH] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`;
                       `p:int`; `q:int`; `r:int`; `t:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_adj; IN_GAMMAH; injectivity "mat2"]
  THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(a:int) * d - b * c = &1` THEN
    UNDISCH_TAC `(p:int) * t - q * r = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `&N divides (c:int)` THEN
    UNDISCH_TAC `&N divides (r:int)` THEN
    CONV_TAC INTEGER_RULE;
    EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `((t:int) == &h) (mod &N)` THEN
    UNDISCH_TAC `(a:int) * d - b * c = &1` THEN
    UNDISCH_TAC `&N divides (c:int)` THEN
    UNDISCH_TAC `&N divides (r:int)` THEN
    CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `(a:int) * d - b * c = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `(a:int) * d - b * c = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `(a:int) * d - b * c = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `(a:int) * d - b * c = &1` THEN CONV_TAC INT_RING]);;

(* -------------------------------------------------------------------------- *)
(* GAMMAH_INTER_GAMMA0_SLASH_GAMMA0: Slashing by an element of Gamma0(t)      *)
(* preserves forms for Gamma_H(M) INTER Gamma0(t).                            *)
(* -------------------------------------------------------------------------- *)

let GAMMAH_INTER_GAMMA0_SLASH_GAMMA0 = prove
 (`!w M (H:num->bool) t (g:complex->complex) gm.
     M divides t /\
         modular_form w (gammaH M H INTER congruence_subgroup_0 t) g /\
     gm IN congruence_subgroup_0 t
     ==> modular_form w (gammaH M H INTER congruence_subgroup_0 t)
         (modular_slash (&w) gm g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `gammaH M H INTER congruence_subgroup_0 t`;
                 `gammaH M H INTER congruence_subgroup_0 t`; `gm:mat2`;
                 `g:complex->complex`] MODULAR_FORM_SLASH_CONJ) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN `(gm:mat2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_MONO; SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GAMMA0_DET_POS];
    MESON_TAC[INTER_SUBSET; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS];
    MESON_TAC[INTER_SUBSET; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS];
    X_GEN_TAC `A:mat2` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `H:num->bool`; `gm:mat2`; `A:mat2`]
      GAMMAH_CONJ_GAMMA0_ADJ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring gm A) (mat2_adj gm)` THEN
    REWRITE_TAC[IN_INTER] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GAMMA0_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC GAMMA0_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC GAMMA0_ADJ THEN FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC]]);;

(* -------------------------------------------------------------------------- *)
(* GAMMA1_SUBSET_GAMMAH_INTER_GAMMA0: Gamma1(t) lies in Gamma_H(M) INTER      *)
(* Gamma0(t) when M divides t and 1 IN H.                                     *)
(* -------------------------------------------------------------------------- *)

let GAMMA1_SUBSET_GAMMAH_INTER_GAMMA0 = prove
 (`!M (H:num->bool) t.
     M divides t /\ 1 IN H
         ==> congruence_subgroup_1 t SUBSET
             gammaH M H INTER congruence_subgroup_0 t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `t:num`] GAMMA1_SUBSET_GAMMA1_INTER_GAMMA0) THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMA1_SUBSET_GAMMAH) THEN
  ASM_REWRITE_TAC[] THEN SET_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* GAMMAH_INTER_GAMMA0_SLASH_RATIO_RATIONAL: The ratio of the slashes of two  *)
(* forms for Gamma_H(M) INTER Gamma0(t) with integral q-expansions is the     *)
(* complex image of a q-expansion ratio over Q.                               *)
(* -------------------------------------------------------------------------- *)

let GAMMAH_INTER_GAMMA0_SLASH_RATIO_RATIONAL = prove
 (`!M (H:num->bool) t A w (f:complex->complex) (g:complex->complex) pf pg.
     1 IN H /\ ~(t = 0) /\ M divides t /\ A IN congruence_subgroup_0 t /\
     modular_form w (gammaH M H INTER congruence_subgroup_0 t) f /\
     modular_form w (gammaH M H INTER congruence_subgroup_0 t) g /\
     is_integral_qexp f pf /\ is_integral_qexp g pg /\
     ~(int_series_c rational_field pg = ring_0 (laurent_field rational_field))
     ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field
                                (gammaH M H INTER congruence_subgroup_0 t)) /\
             laurent_coeffmap (rational_field,complex_ring) Cx y =
             ring_div (laurent_field complex_ring)
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) A f)
                 (m one)))
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) A g)
                 (m one)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FORM_RATIO_SLASH_RATIONAL_OF_CMUL THEN
  MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
  ASM_SIMP_TAC[IN_INTER; MAT2_TPOW_IN_GAMMAH;
               CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GAMMA0_IN_SL2Z];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMAH_INTER_GAMMA0_SLASH_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`h:complex->complex`; `p:(1->num)->int`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`t:num`; `w:num`; `h:complex->complex`;
                   `p:(1->num)->int`; `A:mat2`]
      GAMMA0_SLASH_INTEGRAL_QEXP_CMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `modular_form w (gammaH M H INTER congruence_subgroup_0 t) h`
      THEN
      REWRITE_TAC[MODULAR_FORM_ALT] THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
      EXISTS_TAC `gammaH M H INTER congruence_subgroup_0 t` THEN
      ASM_SIMP_TAC[GAMMA1_SUBSET_GAMMAH_INTER_GAMMA0];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:int` (X_CHOOSE_THEN `h1:complex->complex`
      (X_CHOOSE_THEN `p1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`D:int`; `p1:(1->num)->int`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `is_integral_qexp (h1:complex->complex) p1` THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (h1:complex->complex) =
      qcoefficient (&1) (\z. Cx(real_of_int D) * modular_slash (&w) A h z)`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_SIMP_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* SLASH_AUT_QEXPAND_DIAMOND_AUT_XH: A slash automorphism of the q-expansion  *)
(* field of Gamma_H(M) INTER Gamma0(Mm) commutes with q-expansion along m on  *)
(* the field of Gamma_H(M).                                                   *)
(* -------------------------------------------------------------------------- *)

let SLASH_AUT_QEXPAND_DIAMOND_AUT_XH =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!M (H:num->bool) m d gm (sg:(((1->num)->real)#((1->num)->real)->bool)->
                 (((1->num)->real)#((1->num)->real)->bool)).
     ~(M = 0) /\ ~(m = 0) /\ 1 IN H /\ coprime(d,M) /\
         gm IN congruence_subgroup_0 (M * m) /\
     (gm$1$1 == &d) (mod &M) /\
     sg IN group_carrier(galois_group(rational_field,
              qexp_function_field_c rational_field
               (gammaH M H INTER congruence_subgroup_0 (M * m)))
              (laurent_const rational_field)) /\
     (!w f g pf pg.
        modular_form w (gammaH M H INTER congruence_subgroup_0 (M * m)) f /\
        modular_form w (gammaH M H INTER congruence_subgroup_0 (M * m)) g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> laurent_coeffmap (rational_field,complex_ring) Cx
             (sg (ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg))) =
            ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                (m one)))
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                (m one))))
     ==> !y. y IN ring_carrier(qexp_function_field_c rational_field
                                (gammaH M H))
             ==> sg (laurent_qexpand rational_field m y) =
                 laurent_qexpand rational_field m (sg y)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "sgf") THEN
  SUBGOAL_THEN `!n. (ring_mat2 (&1) n (&0) (&1):mat2) IN
      gammaH M H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAT2_TPOW_IN_GAMMAH]; ALL_TAC] THEN
  SUBGOAL_THEN `(gm:mat2) IN congruence_subgroup_0 M /\
      gm IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_MONO; SUBSET; DIVIDES_RMUL; DIVIDES_REFL;
                  GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `m:num`; `gm:mat2`] GAMMA0_MUL_STRETCH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(B:mat2) IN group_carrier modular_group /\
      (B$1$1 == &d) (mod &M)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GAMMA0_IN_SL2Z]; ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field complex_ring) /\
                field(laurent_field rational_field)` STRIP_ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism])
      THEN
  SUBGOAL_THEN
   `ring_homomorphism(qexp_function_field_c rational_field
       (gammaH M H INTER congruence_subgroup_0 (M * m)),laurent_field
           rational_field)
           (sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
               real)#((1->num)->real)->bool)) /\
    ring_homomorphism(qexp_function_field_c rational_field (gammaH M H),
       laurent_field rational_field) sg`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT THEN
    EXISTS_TAC `IMAGE (laurent_const rational_field)
                  (ring_carrier rational_field) UNION
                int_form_ratios_c rational_field
                  (gammaH M H INTER congruence_subgroup_0 (M * m))` THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; SUBSET_REFL] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!A. A IN gammaH M H INTER congruence_subgroup_0 (M * m)
        ==> ?B. B IN gammaH M H /\ B$1$1 = A$1$1 /\
                B$1$2 = &m * A$1$2 /\
                &m * B$2$1 = A$2$1 /\ B$2$2 = A$2$2`
  ASSUME_TAC THENL
   [X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    MATCH_MP_TAC GAMMAH_INTER_GAMMA0_STRETCH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `gammaH M H SUBSET group_carrier modular_group /\
                gammaH M H INTER congruence_subgroup_0 (M * m) SUBSET
                    group_carrier modular_group` STRIP_ASSUME_TAC
  THENL [MESON_TAC[GAMMAH_SUBSET_SL2Z; INTER_SUBSET; SUBSET_TRANS];
         ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_qexpand rational_field m)
      (ring_carrier(qexp_function_field_c rational_field (gammaH M H))) SUBSET
    ring_carrier(qexp_function_field_c rational_field
      (gammaH M H INTER congruence_subgroup_0 (M * m)))` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; CONGRUENCE_SUBGROUP_0_TRANSLATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(qexp_function_field_c rational_field (gammaH M H),
      laurent_field rational_field) (laurent_qexpand rational_field m)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_qexpand rational_field m`;
      `laurent_field rational_field`; `laurent_field rational_field`;
      `ring_carrier(qexp_function_field_c rational_field (gammaH M H))`]
      RING_HOMOMORPHISM_FROM_SUBRING_GENERATED) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(qexp_function_field_c rational_field (gammaH M H),
      qexp_function_field_c rational_field
          (gammaH M H INTER congruence_subgroup_0 (M * m)))
      (laurent_qexpand rational_field m)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`qexp_function_field_c rational_field (gammaH M H)`;
      `laurent_field rational_field`;
      `ring_carrier(qexp_function_field_c rational_field
         (gammaH M H INTER congruence_subgroup_0 (M * m)))`;
      `laurent_qexpand rational_field m`] RING_HOMOMORPHISM_INTO_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(qexp_function_field_c rational_field (gammaH M H),
      laurent_field rational_field)
          ((sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
              real)#((1->num)->real)->bool)) o laurent_qexpand rational_field
          m) /\
    ring_homomorphism(qexp_function_field_c rational_field (gammaH M H),
      laurent_field rational_field)
      (laurent_qexpand rational_field m o sg)`
  (STRIP_ASSUME_TAC o REWRITE_RULE[o_DEF]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `qexp_function_field_c rational_field
                   (gammaH M H INTER congruence_subgroup_0 (M * m))`;
      EXISTS_TAC `laurent_field rational_field`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_ON_SUBFIELD_GENERATED THEN
  EXISTS_TAC `laurent_field rational_field` THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; INT_FORM_RATIOS_C; IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `m:num`; `pf:(1->num)->int`;
                 `pg:(1->num)->int`] LAURENT_QEXPAND_DIV_INT_SERIES_C) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field rational_field) (int_series_c rational_field pf)
      (int_series_c rational_field pg) IN
    ring_carrier(qexp_function_field_c rational_field (gammaH M H))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `gammaH M H`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C;
                IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
      `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form w (gammaH M H INTER congruence_subgroup_0 (M * m))
      (\z. (f:complex->complex)(Cx(&m) * z)) /\
    modular_form w (gammaH M H INTER congruence_subgroup_0 (M * m))
      (\z. (g:complex->complex)(Cx(&m) * z)) /\
    is_integral_qexp (\z. (f:complex->complex)(Cx(&m) * z))
     (\n. if m divides n one then (pf:(1->num)->int) (\v:1. n one DIV m)
          else &0) /\
    is_integral_qexp (\z. (g:complex->complex)(Cx(&m) * z))
     (\n. if m divides n one then (pg:(1->num)->int) (\v:1. n one DIV m)
          else &0)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
             [`w:num`; `gammaH M H`; `gammaH M H INTER
              congruence_subgroup_0 (M * m)`;
                     `m:num`; `f:complex->complex`]
        MODULAR_FORM_DILATE_STRETCH) THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
             [`w:num`; `gammaH M H`; `gammaH M H INTER
              congruence_subgroup_0 (M * m)`;
                     `m:num`; `g:complex->complex`]
        MODULAR_FORM_DILATE_STRETCH) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IS_INTEGRAL_QEXP_DILATE THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `gammaH M H`] THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_TRANSLATION];
      MATCH_MP_TAC IS_INTEGRAL_QEXP_DILATE THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `gammaH M H`] THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_TRANSLATION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field rational_field)
     (int_series_c rational_field
       (\n. if m divides n one then (pf:(1->num)->int) (\v:1. n one DIV m)
            else &0))
     (int_series_c rational_field
       (\n. if m divides n one then (pg:(1->num)->int) (\v:1. n one DIV m)
            else &0)) IN
    ring_carrier(qexp_function_field_c rational_field
                  (gammaH M H INTER congruence_subgroup_0 (M * m)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
           [`rational_field`; `gammaH M H INTER congruence_subgroup_0 (M * m)`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C;
                IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `\z. (f:complex->complex)(Cx(&m) * z)`;
      `\z. (g:complex->complex)(Cx(&m) * z)`;
      `\n. if m divides n one then (pf:(1->num)->int) (\v:1. n one DIV m)
           else &0`;
      `\n. if m divides n one then (pg:(1->num)->int) (\v:1. n one DIV m)
           else &0`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
           num)->real)->bool)) (ring_div (laurent_field rational_field)
      (int_series_c rational_field pf) (int_series_c rational_field pg)) IN
      ring_carrier(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `qexp_function_field_c rational_field (gammaH M H)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field complex_ring)
      (laurent_coeffmap (rational_field,complex_ring) Cx)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `qexp_function_field_c rational_field
                  (gammaH M H INTER congruence_subgroup_0 (M * m))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field rational_field` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  USE_THEN "sgf" (MP_TAC o SPECL [`w:num`;
    `\z. (f:complex->complex)(Cx(&m) * z)`;
    `\z. (g:complex->complex)(Cx(&m) * z)`;
    `\n. if m divides n one then (pf:(1->num)->int) (\v:1. n one DIV m)
         else &0`;
    `\n. if m divides n one then (pg:(1->num)->int) (\v:1. n one DIV m)
         else &0`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `m:num`;
    `(sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
            num)->real)->bool)) (ring_div (laurent_field rational_field)
       (int_series_c rational_field pf) (int_series_c rational_field pg))`]
    LAURENT_COEFFMAP_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `qexp1 (modular_slash (&w) B (f:complex->complex)) /\
                qexp1 (modular_slash (&w) B (g:complex->complex))`
                STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `gammaH M H`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`w:num`; `m:num`; `gm:mat2`; `B:mat2`; `f:complex->complex`]
    LAURENT_EMBED_SLASH_DILATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`w:num`; `m:num`; `gm:mat2`; `B:mat2`; `g:complex->complex`]
    LAURENT_EMBED_SLASH_DILATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `modular_form w (congruence_subgroup_1 M) (f:complex->complex) /\
    modular_form w (congruence_subgroup_1 M) (g:complex->complex) /\
    modular_form w (gammaH M H INTER congruence_subgroup_0 (M * m)) f /\
    modular_form w (gammaH M H INTER congruence_subgroup_0 (M * m)) g`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `gammaH M H` THEN
    ASM_SIMP_TAC[GSYM MODULAR_FORM_ALT; GAMMA1_SUBSET_GAMMAH; INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
      (laurent_coeffmap (rational_field,complex_ring) Cx
        ((sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                real)#((1->num)->real)->bool)) (ring_div (laurent_field
            rational_field)
          (int_series_c rational_field pf) (int_series_c rational_field pg))))
      (laurent_embed complex_ring
        (\n:1->num. qcoefficient (&1)
         (modular_slash (&w) B (g:complex->complex))
         (n one))) =
    laurent_embed complex_ring
      (\n:1->num. qcoefficient (&1) (modular_slash (&w) B (f:complex->complex))
       (n one))`
  MP_TAC THENL
   [USE_THEN "sgf" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
      `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (modular_slash (&w) gm (f:complex->complex)) =
      qcoefficient (&1) (modular_slash (&w) B f) /\
      qcoefficient (&1) (modular_slash (&w) gm (g:complex->complex)) =
      qcoefficient (&1) (modular_slash (&w) B g)` (fun th -> REWRITE_TAC[th])
      THENL
     [CONJ_TAC THEN MATCH_MP_TAC GAMMA1_FORM_SLASH_GAMMA0_A_CONG THEN
      EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `((B:mat2)$1$1 == &d) (mod &M)` THEN
      UNDISCH_TAC `((gm:mat2)$1$1 == &d) (mod &M)` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`w:num`; `M:num`; `g:complex->complex`;
                   `pg:(1->num)->int`; `B:mat2`] SLASH_QEXP_C_NZ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[slash_qexp_c]] THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 RING_MUL_RID; LAURENT_EMBED_QCOEFF_IN];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`w:num`; `M:num`; `g:complex->complex`; `pg:(1->num)->int`;
                 `B:mat2`] SLASH_QEXP_C_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[slash_qexp_c] THEN DISCH_TAC THEN
  ABBREV_TAC `c = laurent_coeffmap (rational_field,complex_ring) Cx
     ((sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
             num)->real)->bool)) (ring_div (laurent_field rational_field)
        (int_series_c rational_field pf) (int_series_c rational_field pg)))`
            THEN
  ABBREV_TAC `e = laurent_embed complex_ring
     (\n:1->num. qcoefficient (&1) (modular_slash (&w) B (g:complex->complex))
      (n one))` THEN
  SUBGOAL_THEN `c IN ring_carrier(laurent_field complex_ring) /\
                e IN ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c"; "e"] THEN
    REWRITE_TAC[LAURENT_EMBED_QCOEFF_IN] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field rational_field` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field complex_ring,laurent_field complex_ring)
      (laurent_qexpand complex_ring m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_qexpand complex_ring m e = ring_0 (laurent_field complex_ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_EQ_0; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
   `ring_homomorphism(laurent_field complex_ring,laurent_field complex_ring)
      (laurent_qexpand complex_ring m)`)] THEN
  SUBGOAL_THEN
   `laurent_qexpand complex_ring m c IN ring_carrier(laurent_field
       complex_ring) /\
    laurent_qexpand complex_ring m e IN ring_carrier(laurent_field
        complex_ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field complex_ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID]);;

(* -------------------------------------------------------------------------- *)
(* DIAMOND_AUT_H_BAR_EQ_BASE_CHANGE: Any automorphism of the base-changed     *)
(* function field of X_H(M) with the diamond property is the base change of   *)
(* the slash automorphism on that field.                                      *)
(* -------------------------------------------------------------------------- *)

let DIAMOND_AUT_H_BAR_EQ_BASE_CHANGE =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) m d gm
    (sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool))
    (s:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)).
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     ~(m = 0) /\ 1 IN {n | &n IN H} /\ gm IN congruence_subgroup_0 (M * m) /\
     (gm$1$1 == &d) (mod &M) /\
     sg IN group_carrier(galois_group(rational_field,
              qexp_function_field_c rational_field
               (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * m)))
              (laurent_const rational_field)) /\
     (!w f g pf pg.
        modular_form w
            (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * m)) f /\
        modular_form w
            (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * m)) g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> laurent_coeffmap (rational_field,complex_ring) Cx
             (sg (ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg))) =
            ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\n:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                (n one)))
             (laurent_embed complex_ring
               (\n:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                (n one)))) /\
     s IN group_carrier(galois_group (k,laurent_base_change
            (rational_field,k) h (xh_function_field M H)) (laurent_const k)) /\
     is_diamond_aut_h_bar k h M H d s
     ==> is_base_change_aut_of k h (xh_function_field M H) sg s`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgf") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sd")) THEN
  SUBGOAL_THEN `(gm:mat2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_MONO; SUBSET; DIVIDES_RMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism;
                              xh_function_field; xh_function_field_c]) THEN
  REWRITE_TAC[is_base_change_aut_of; xh_function_field; xh_function_field_c]
      THEN
  SUBGOAL_THEN
   `ring_homomorphism(qexp_function_field_c rational_field
       (gammaH M {n | &n IN (H:int->bool)}),laurent_field rational_field) sg`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT THEN
    EXISTS_TAC `IMAGE (laurent_const rational_field)
                  (ring_carrier rational_field) UNION
                int_form_ratios_c rational_field
                  (gammaH M {n | &n IN (H:int->bool)} INTER
                   congruence_subgroup_0 (M * m))`
                      THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field k)
      (laurent_coeffmap (rational_field,k) (h:real->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(qexp_function_field_c rational_field (gammaH M {n
      | &n IN (H:int->bool)})) SUBSET ring_carrier(laurent_field
      rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(qexp_function_field_c rational_field (gammaH
      M {n | &n IN (H:int->bool)}),laurent_base_change (rational_field,k)
      (h:real->B) (qexp_function_field_c rational_field (gammaH M {n | &n IN
      (H:int->bool)}))) (laurent_coeffmap (rational_field,k) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`qexp_function_field_c rational_field (gammaH M {n | &n IN
       (H:int->bool)})`; `laurent_field (k:B ring)`;
       `ring_carrier(laurent_base_change (rational_field,k) (h:real->B)
       (qexp_function_field_c rational_field (gammaH M {n | &n IN
       (H:int->bool)})))`;
      `laurent_coeffmap (rational_field,k) (h:real->B)`]
      RING_HOMOMORPHISM_INTO_SUBRING) THEN
    REWRITE_TAC[laurent_base_change; SUBRING_GENERATED_BY_SUBFIELD_GENERATED]
        THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN REWRITE_TAC[IN_UNION] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `laurent_field rational_field` THEN ASM SET_TAC[];
        DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(laurent_base_change (rational_field,k)
      (h:real->B) (qexp_function_field_c rational_field (gammaH M {n | &n IN
      (H:int->bool)})),laurent_field k)
      (s:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
          bool))` ASSUME_TAC THENL
   [REWRITE_TAC[laurent_base_change] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT THEN
    EXISTS_TAC `IMAGE (laurent_const (k:B ring)) (ring_carrier k) UNION
                IMAGE (laurent_coeffmap (rational_field,k) (h:real->B))
                  (ring_carrier(qexp_function_field_c rational_field (gammaH M
                      {n | &n IN (H:int->bool)})))` THEN
    REWRITE_TAC[GSYM laurent_base_change; SUBSET_REFL] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`;
    `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
     int_form_ratios_c rational_field (gammaH M {n | &n IN (H:int->bool)})`;
         `laurent_field (k:B ring)`;
    `(s:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
            bool)) o laurent_coeffmap (rational_field,k) (h:real->B)`;
    `laurent_coeffmap (rational_field,k) (h:real->B) o
        (sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
            num)->real)->bool))`]
    RING_HOMOMORPHISMS_EQ_ON_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; o_THM] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
       `laurent_base_change (rational_field,k) (h:real->B)
       (qexp_function_field_c rational_field (gammaH M {n | &n IN
       (H:int->bool)}))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `laurent_field rational_field` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(h:real->B) c IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`w:num`; `f:complex->complex`; `g:complex->complex`;
                       `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN
   `modular_form w (congruence_subgroup_1 M) (f:complex->complex) /\
    modular_form w (congruence_subgroup_1 M) (g:complex->complex) /\
    modular_form w
        (gammaH M {n | &n IN (H:int->bool)} INTER
         congruence_subgroup_0 (M * m)) f
        /\
    modular_form w
        (gammaH M {n | &n IN (H:int->bool)} INTER
         congruence_subgroup_0 (M * m)) g`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `gammaH M {n | &n IN (H:int->bool)}` THEN
    ASM_SIMP_TAC[GSYM MODULAR_FORM_ALT; GAMMA1_SUBSET_GAMMAH; INTER_SUBSET;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "sd" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
    `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`;
    `gm:mat2`] o CONJUNCT2 o
    REWRITE_RULE[is_diamond_aut_h_bar; xh_function_field;
        xh_function_field_c]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->real)#((1->num)->real)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `ring_div (laurent_field rational_field) (int_series_c
      rational_field pf) (int_series_c rational_field pg) IN
      ring_carrier(qexp_function_field_c rational_field (gammaH M {n | &n IN
      (H:int->bool)}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `gammaH M {n | &n IN (H:int->bool)}`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C;
                IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
      `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `qexp_function_field_c rational_field (gammaH M {n | &n IN
        (H:int->bool)})` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "sgf" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
    `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`w:num`; `M:num`; `g:complex->complex`;
                 `pg:(1->num)->int`; `gm:mat2`] SLASH_QEXP_C_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_comb o lhs o concl) o
    REWRITE_RULE[slash_qexp_c] o
    check (fun th -> can (find_term ((=) `slash_qexp_c`)) (concl th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[slash_qexp_c]) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,complex_ring) Cx y IN
    ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field rational_field` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD;
                 FIELD_COMPLEX_RING; cxhom] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID; LAURENT_EMBED_QCOEFF_IN]);;

(* -------------------------------------------------------------------------- *)
(* SLASH_AUT_IN_XH_FUNCTION_FIELD: Under the same hypotheses the slash        *)
(* automorphism maps the function field of X_H(M) into itself.                *)
(* -------------------------------------------------------------------------- *)

let SLASH_AUT_IN_XH_FUNCTION_FIELD =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) m d gm
    (sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool))
    (s:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)).
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     ~(m = 0) /\ 1 IN {n | &n IN H} /\ gm IN congruence_subgroup_0 (M * m) /\
     (gm$1$1 == &d) (mod &M) /\
     sg IN group_carrier(galois_group(rational_field,
              qexp_function_field_c rational_field
               (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * m)))
              (laurent_const rational_field)) /\
     (!w f g pf pg.
        modular_form w
            (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * m)) f /\
        modular_form w
            (gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * m)) g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> laurent_coeffmap (rational_field,complex_ring) Cx
             (sg (ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg))) =
            ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\n:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                (n one)))
             (laurent_embed complex_ring
               (\n:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                (n one)))) /\
     s IN group_carrier(galois_group (k,laurent_base_change
            (rational_field,k) h (xh_function_field M H)) (laurent_const k)) /\
     is_diamond_aut_h_bar k h M H d s
     ==> !y. y IN ring_carrier(xh_function_field M H)
             ==> sg y IN ring_carrier(xh_function_field M H)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgf") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sd")) THEN
  SUBGOAL_THEN `(gm:mat2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_MONO; SUBSET; DIVIDES_RMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism;
                              xh_function_field; xh_function_field_c]) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(qexp_function_field_c rational_field
       (gammaH M {n | &n IN (H:int->bool)}),laurent_field rational_field) sg`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT THEN
    EXISTS_TAC `IMAGE (laurent_const rational_field)
                  (ring_carrier rational_field) UNION
                int_form_ratios_c rational_field
                  (gammaH M {n | &n IN (H:int->bool)} INTER
                   congruence_subgroup_0 (M * m))`
                      THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(qexp_function_field_c rational_field (gammaH M {n
      | &n IN (H:int->bool)})) SUBSET ring_carrier(laurent_field
      rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(qexp_function_field_c rational_field (gammaH M {n
      | &n IN (H:int->bool)})) SUBSET
                ring_carrier(qexp_function_field_c rational_field (gammaH M {n
                    | &n IN (H:int->bool)} INTER
                        congruence_subgroup_0 (M * m)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (laurent_const rational_field) (ring_carrier
      rational_field) UNION
      int_form_ratios_c rational_field (gammaH M {n | &n IN (H:int->bool)}))
          SUBSET
                ring_carrier(qexp_function_field_c rational_field (gammaH M {n
                    | &n IN (H:int->bool)}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `gammaH M {n | &n IN (H:int->bool)}`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; UNION_SUBSET] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:real` THEN
    DISCH_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_CONST; FIELD_RATIONAL_FIELD; IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)) (IMAGE (laurent_const
            rational_field) (ring_carrier rational_field) UNION
      int_form_ratios_c rational_field (gammaH M {n | &n IN (H:int->bool)}))
          SUBSET
                ring_carrier(qexp_function_field_c rational_field (gammaH M {n
                    | &n IN (H:int->bool)}))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNION] THEN
    X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `laurent_const rational_field c IN
        ring_carrier(qexp_function_field_c rational_field (gammaH M {n | &n IN
            (H:int->bool)}))` ASSUME_TAC
      THENL
       [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        ASM_SIMP_TAC[LAURENT_CONST; FIELD_RATIONAL_FIELD; IN_UNION;
            FUN_IN_IMAGE];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`w:num`; `f:complex->complex`; `g:complex->complex`;
                       `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN
   `modular_form w (congruence_subgroup_1 M) (f:complex->complex) /\
    modular_form w (congruence_subgroup_1 M) (g:complex->complex) /\
    modular_form w
        (gammaH M {n | &n IN (H:int->bool)} INTER
         congruence_subgroup_0 (M * m)) f
        /\
    modular_form w
        (gammaH M {n | &n IN (H:int->bool)} INTER
         congruence_subgroup_0 (M * m)) g`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `gammaH M {n | &n IN (H:int->bool)}` THEN
    ASM_SIMP_TAC[GSYM MODULAR_FORM_ALT; GAMMA1_SUBSET_GAMMAH; INTER_SUBSET;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "sd" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
    `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`;
    `gm:mat2`] o CONJUNCT2 o
    REWRITE_RULE[is_diamond_aut_h_bar; xh_function_field;
        xh_function_field_c]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->real)#((1->num)->real)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
  SUBGOAL_THEN `y:((1->num)->real)#((1->num)->real)->bool =
      (sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool))
      (ring_div (laurent_field rational_field) (int_series_c rational_field pf)
        (int_series_c rational_field pg))` (fun th -> ASM_REWRITE_TAC[GSYM
            th]) THEN
  SUBGOAL_THEN `ring_div (laurent_field rational_field) (int_series_c
      rational_field pf) (int_series_c rational_field pg) IN
      ring_carrier(qexp_function_field_c rational_field (gammaH M {n | &n IN
      (H:int->bool)}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `gammaH M {n | &n IN (H:int->bool)}`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C;
                IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
      `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `qexp_function_field_c rational_field (gammaH M {n | &n IN
        (H:int->bool)})` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "sgf" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
    `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`w:num`; `M:num`; `g:complex->complex`;
                 `pg:(1->num)->int`; `gm:mat2`] SLASH_QEXP_C_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_comb o lhs o concl) o
    REWRITE_RULE[slash_qexp_c] o
    check (fun th -> can (find_term ((=) `slash_qexp_c`)) (concl th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[slash_qexp_c]) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,complex_ring) Cx y IN
    ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field rational_field` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD;
                 FIELD_COMPLEX_RING; cxhom] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID; LAURENT_EMBED_QCOEFF_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(qexp_function_field_c rational_field (gammaH
      M {n | &n IN (H:int->bool)} INTER congruence_subgroup_0 (M * m)),
                  laurent_field rational_field)
                      (sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool))` ASSUME_TAC THENL
   [REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
     [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT THEN
      EXISTS_TAC `IMAGE (laurent_const rational_field)
                    (ring_carrier rational_field) UNION
                  int_form_ratios_c rational_field (gammaH M {n | &n IN
                      (H:int->bool)} INTER congruence_subgroup_0 (M * m))` THEN
      REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; SUBSET_REFL] THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      SUBGOAL_THEN `ring_monomorphism(qexp_function_field_c rational_field
         (gammaH M {n | &n IN (H:int->bool)} INTER congruence_subgroup_0 (M *
             m)),qexp_function_field_c rational_field (gammaH M {n | &n IN
             (H:int->bool)} INTER congruence_subgroup_0 (M * m)))
             (sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool))` MP_TAC
      THENL [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
             DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o
                 REWRITE_RULE[ring_monomorphism])]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qexp_function_field_c rational_field (gammaH M {n | &n IN
      (H:int->bool)} INTER congruence_subgroup_0 (M * m))`;
    `laurent_field rational_field`;
        `(sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool))`; `(IMAGE (laurent_const
            rational_field) (ring_carrier rational_field) UNION
      int_form_ratios_c rational_field (gammaH M {n | &n IN (H:int->bool)}))`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `ring_carrier(qexp_function_field_c rational_field (gammaH M
          {n | &n IN (H:int->bool)}))` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN `subfield_generated (qexp_function_field_c rational_field
      (gammaH M {n | &n IN (H:int->bool)} INTER congruence_subgroup_0 (M * m)))
          (IMAGE
          (laurent_const rational_field) (ring_carrier rational_field) UNION
      int_form_ratios_c rational_field (gammaH M {n | &n IN (H:int->bool)})) =
          qexp_function_field_c rational_field (gammaH M {n | &n IN
          (H:int->bool)})`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [QEXP_FUNCTION_FIELD_C] THEN
    GEN_REWRITE_TAC RAND_CONV [QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(qexp_function_field_c rational_field (gammaH M {n
        | &n IN (H:int->bool)}))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`laurent_field rational_field`;
    `ring_carrier(qexp_function_field_c rational_field (gammaH M {n | &n IN
        (H:int->bool)}))`;
    `IMAGE (sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)) (IMAGE (laurent_const
            rational_field) (ring_carrier rational_field) UNION
      int_form_ratios_c rational_field (gammaH M {n | &n IN (H:int->bool)}))`]
          SUBFIELD_GENERATED_MINIMAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* EXISTS_ALG_EQUIV_INTERTWINES_ALONG_DIAMOND_AUT_H_BAR: one automorphism    *)
(* of the base-changed function field of X_H(M) INTER X_0(Mm) intertwines    *)
(* both Hecke embeddings with the diamond automorphism of the base-changed   *)
(* function field of X_H(M).                                                 *)
(* -------------------------------------------------------------------------- *)

let EXISTS_ALG_EQUIV_INTERTWINES_ALONG_DIAMOND_AUT_H_BAR = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) m d.
     field k /\ ring_homomorphism(rational_field,k) h /\
     ~(M = 0) /\ ~(m = 0) /\ zmod_unit_subgroup M {n | &n IN H}
     ==> ?tb. tb IN group_carrier(galois_group(k,laurent_base_change
                  (rational_field,k) h
                  (xh_top_function_field_c rational_field M H (M * m)))
                  (laurent_const k)) /\
              (!x. x IN ring_carrier(laurent_base_change (rational_field,k) h
                                      (xh_function_field M H))
                   ==> hecke_alpha_h_bar k M H m
                         (diamond_aut_h_bar k h M H d x) =
                       tb(hecke_alpha_h_bar k M H m x)) /\
              (!x. x IN ring_carrier(laurent_base_change (rational_field,k) h
                                      (xh_function_field M H))
                   ==> hecke_beta_h_bar k M H m
                         (diamond_aut_h_bar k h M H d x) =
                       tb(hecke_beta_h_bar k M H m x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 IN {n | &n IN (H:int->bool)}` ASSUME_TAC THENL
   [ASM_SMT_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  REWRITE_TAC[hecke_alpha_h_bar; hecke_beta_h_bar; hecke_beta_h_bar_of;
    hecke_beta_h_bar_ring_hom_of; xh_top_function_field_c] THEN
  ASM_CASES_TAC
   `?s. s IN group_carrier(galois_group (k,laurent_base_change
            (rational_field,k) (h:real->B) (xh_function_field M H))
            (laurent_const k)) /\
        is_diamond_aut_h_bar k h M H d s` THENL
   [ALL_TAC;
    EXISTS_TAC `I:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)` THEN
    ASM_SIMP_TAC[DIAMOND_AUT_H_BAR_OF_NOT; I_THM] THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; PERMUTES_I; RING_AUTOMORPHISM_I;
                I_THM]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
  ABBREV_TAC `sb = diamond_aut_h_bar k (h:real->B) M H d` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `coprime(d:num,M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[is_diamond_aut_h_bar]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `m:num`; `d:num`] GAMMA0_MUL_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(M:num) divides M * m /\ ~((M:num) * m = 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
                    ASM_REWRITE_TAC[MULT_EQ_0]]; ALL_TAC] THEN
  MP_TAC(ISPECL
         [`gammaH M {n | &n IN (H:int->bool)} INTER
          congruence_subgroup_0 (M * m)`;
      `gm:mat2`]
    QEXP_FUNCTION_FIELD_C_SLASH_AUTOMORPHISM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_INTER; MAT2_TPOW_IN_GAMMAH;
                   CONGRUENCE_SUBGROUP_0_TRANSLATION];
      ASM_MESON_TAC[GAMMA0_IN_SL2Z];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMAH_INTER_GAMMA0_SLASH_GAMMA0 THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMAH_INTER_GAMMA0_SLASH_GAMMA0 THEN
      ASM_SIMP_TAC[GAMMA0_ADJ];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GAMMAH_INTER_GAMMA0_SLASH_RATIO_RATIONAL THEN
      MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GAMMAH_INTER_GAMMA0_SLASH_RATIO_RATIONAL THEN
      MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
      ASM_SIMP_TAC[GAMMA0_ADJ]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `m:num`;
    `d:num`; `gm:mat2`; `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
            `sb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`]
            DIAMOND_AUT_H_BAR_EQ_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `m:num`;
    `d:num`; `gm:mat2`; `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
            `sb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`] SLASH_AUT_IN_XH_FUNCTION_FIELD)
            THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `{n | &n IN (H:int->bool)}`; `m:num`; `d:num`;
    `gm:mat2`; `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`]
            SLASH_AUT_QEXPAND_DIAMOND_AUT_XH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `gammaH M {n | &n IN (H:int->bool)}
      INTER
          congruence_subgroup_0 (M * m)`;
          `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`]
    QEXP_FUNCTION_FIELD_C_BASE_CHANGE_AUT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `tb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)` THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[xh_function_field; xh_function_field_c]) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(laurent_base_change (rational_field,k) (h:real->B)
                 (qexp_function_field_c rational_field (gammaH M {n | &n IN
                     (H:int->bool)})))
        ==> (sb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) x =
            (tb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `gammaH M {n | &n IN
       (H:int->bool)}`; `gammaH M {n | &n IN (H:int->bool)} INTER
           congruence_subgroup_0 (M *
       m)`; `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
            `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
      `sb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
            `tb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`] BASE_CHANGE_AUT_EQ_ON_SUBFIELD)
            THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[INTER_SUBSET]; SIMP_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  COND_CASES_TAC THENL [REWRITE_TAC[]; ASM_SIMP_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hecke_beta_h_defined; xh_function_field;
    xh_function_field_c; xh_top_function_field_c]) THEN
  SUBGOAL_THEN
   `!G. ring_carrier(qexp_function_field_c rational_field G) SUBSET
        ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
    `qexp_function_field_c rational_field (gammaH M {n | &n IN (H:int->bool)})`;
    `qexp_function_field_c rational_field (gammaH M {n | &n IN (H:int->bool)}
        INTER congruence_subgroup_0 (M * m))`;
    `m:num`; `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
            `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
            `sb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
            `tb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`]
    BASE_CHANGE_AUT_QEXPAND_INTERTWINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* DIAMOND_AUT_H_BAR_IN_GALOIS_GROUP: The diamond automorphism for X_H(M)     *)
(* lies in the Galois group of the base-changed function field over k.        *)
(* -------------------------------------------------------------------------- *)

let DIAMOND_AUT_H_BAR_IN_GALOIS_GROUP = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d.
        diamond_aut_h_bar k h M H d IN
        group_carrier(galois_group(k,laurent_base_change (rational_field,k) h
                                       (xh_function_field M H))
                                  (laurent_const k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[diamond_aut_h_bar] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM; PERMUTES_I;
                ring_automorphism; RING_ISOMORPHISM_I]]);;

(* -------------------------------------------------------------------------- *)
(* XH_FUNCTION_FIELD_BAR_FIELD_EXTENSION: The base change of the function     *)
(* field of X_H(M) is a field extension of k.                                 *)
(* -------------------------------------------------------------------------- *)

let XH_FUNCTION_FIELD_BAR_FIELD_EXTENSION = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool).
      field k
      ==> field_extension (k,laurent_base_change (rational_field,k) h
                               (xh_function_field M H))
                          (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  REWRITE_TAC[field_extension;
              laurent_base_change] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (k,laurent_field k) (laurent_const (k:B ring))` THEN
    REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c:B. c IN ring_carrier k
            ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
     (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_SIMP_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* DIAMOND_H_BAR_GROUP_HOMOMORPHISM: The diamond operator on J_H(M) is a      *)
(* group homomorphism.                                                        *)
(* -------------------------------------------------------------------------- *)

let DIAMOND_H_BAR_GROUP_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d.
        field_extension (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H)) (laurent_const k)
        ==> group_homomorphism
             (curve_pic0 (k,laurent_base_change (rational_field,k) h
                              (xh_function_field M H)) (laurent_const k),
              curve_pic0 (k,laurent_base_change (rational_field,k) h
                              (xh_function_field M H)) (laurent_const k))
             (diamond_h_bar k h M H d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond_h_bar] THEN
  MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN EXISTS_TAC `I:B->B` THEN
  ASM_REWRITE_TAC[I_THM; ring_automorphism; RING_ISOMORPHISM_I] THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `d:num`]
    DIAMOND_AUT_H_BAR_IN_GALOIS_GROUP) THEN
  SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM; GSYM ring_automorphism]);;

(* -------------------------------------------------------------------------- *)
(* HECKE_PIC0_H_BAR_DIAMOND_H_BAR: The Hecke correspondence on J_H(M)         *)
(* commutes with the diamond operator when its inputs hold.                   *)
(* -------------------------------------------------------------------------- *)

let HECKE_PIC0_H_BAR_DIAMOND_H_BAR = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l d cl.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     zmod_unit_subgroup M {n | &n IN H} /\ hecke_inputs_h_along k h M H l /\
     cl IN group_carrier(curve_pic0 (k,laurent_base_change
         (rational_field,k) h (xh_function_field M H)) (laurent_const k))
     ==> hecke_pic0_h_bar k h M H l (diamond_h_bar k h M H d cl) =
         diamond_h_bar k h M H d (hecke_pic0_h_bar k h M H l cl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `hecke_inputs_h_along (k:B ring) (h:real->B) M H l` THEN
    REWRITE_TAC[hecke_inputs_h_along] THEN SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
    `d:num`] EXISTS_ALG_EQUIV_INTERTWINES_ALONG_DIAMOND_AUT_H_BAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tb:(((1->num)->B)#((1->num)->B)->bool)->
                  (((1->num)->B)#((1->num)->B)->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `d:num`]
    DIAMOND_AUT_H_BAR_IN_GALOIS_GROUP) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]) THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  UNDISCH_TAC `hecke_inputs_h_along (k:B ring) (h:real->B) M H l` THEN
  UNDISCH_TAC `(cl:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
                IN group_carrier(curve_pic0 (k,laurent_base_change
         (rational_field,k) (h:real->B) (xh_function_field M H))
         (laurent_const k))` THEN
  REWRITE_TAC[hecke_inputs_h_along] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `laurent_base_change (rational_field,k) (h:real->B)
      (xh_function_field M H)`;
    `laurent_base_change (rational_field,k) (h:real->B)
      (xh_top_function_field_c rational_field M H (M * l))`;
    `laurent_const (k:B ring)`;
    `hecke_beta_h_bar (k:B ring) M H l`; `hecke_alpha_h_bar (k:B ring) M H l`;
    `hecke_beta_h_bar (k:B ring) M H l`; `hecke_alpha_h_bar (k:B ring) M H l`;
    `diamond_aut_h_bar (k:B ring) (h:real->B) M H d`; `I:B->B`;
    `tb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `cl:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   CURVE_PIC0_CORRESPONDENCE_IMAGE) THEN
  REWRITE_TAC[hecke_pic0_h_bar; hecke_div_h_bar; diamond_h_bar] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[I_THM; RING_AUTOMORPHISM_I] THEN REPEAT CONJ_TAC THEN FIRST
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[hecke_alpha_h_bar; hecke_beta_h_bar;
                hecke_beta_h_bar_of; hecke_beta_h_bar_ring_hom_of] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN NO_TAC;
    ASM_SIMP_TAC[XH_FUNCTION_FIELD_BAR_FIELD_EXTENSION] THEN NO_TAC]);;

(* -------------------------------------------------------------------------- *)
(* HECKE_OPERATOR_H_ALONG_DIAMOND_H_BAR_COMM: the Hecke operator along l     *)
(* on J_H(M) commutes with the diamond operator.                             *)
(* -------------------------------------------------------------------------- *)

let HECKE_OPERATOR_H_ALONG_DIAMOND_H_BAR_COMM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l d.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     zmod_unit_subgroup M {n | &n IN H} /\ prime l
     ==> !x. x IN group_carrier(curve_pic0 (k,laurent_base_change
         (rational_field,k) h (xh_function_field M H)) (laurent_const k))
             ==> hecke_operator_h_along k h M H l
                   (diamond_h_bar k h M H d x) =
                 diamond_h_bar k h M H d
                   (hecke_operator_h_along k h M H l x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `hecke_inputs_h_along (k:B ring) (h:real->B) M H l` THENL
   [ASM_SIMP_TAC[HECKE_OPERATOR_H_ALONG_EQ] THEN
    MATCH_MP_TAC HECKE_PIC0_H_BAR_DIAMOND_H_BAR THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[HECKE_OPERATOR_H_ALONG_OF_NOT] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
    MATCH_MP_TAC DIAMOND_H_BAR_GROUP_HOMOMORPHISM THEN
    ASM_SIMP_TAC[XH_FUNCTION_FIELD_BAR_FIELD_EXTENSION]]);;

the_interface := xhdiamondcomm_saved_interface;;
