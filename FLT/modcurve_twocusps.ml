(* ========================================================================= *)
(* Two cusps over j = infinity on the modular curve X_0(n) for a prime n.    *)
(* For a field l with a ring homomorphism h from Q and a prime n, every      *)
(* place w of modular_function_field_bar l h n over l at which the image     *)
(* of j is not integral is cusp_infty_bar l h n or cusp_zero_bar l h n.      *)
(* General lemma: for x transcendental over k, two places of the             *)
(* subfield k(x) at which x is not integral are equal.                       *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; prioritize_real at the end and the interface is          *)
(* restored as the last line.                                                *)
(* ========================================================================= *)

let modcurve_twocusps_saved_interface = !the_interface;;

type_invention_error := false;;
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
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Multivariate/complex_ring.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/integral_primes.ml";;
needs "Multivariate/complex_field.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/green.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "100/perfect.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/unramified_outside.ml";;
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
needs "Library/group_cohomology.ml";;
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/sqrt.ml";;
needs "100/fourier.ml";;
needs "FLT/curvecomplex.ml";;
needs "FLT/curvebcreduction.ml";;
prioritize_real();;
needs "FLT/curveabelthm.ml";;
prioritize_complex();;
needs "FLT/curvefinitefield.ml";;
prioritize_num();;
needs "FLT/curvepic0finite.ml";;
needs "FLT/curvetaterank.ml";;
prioritize_complex();;
needs "FLT/modcurve_cusps.ml";;
needs "FLT/modcurve_cuspinftybar.ml";;
needs "FLT/modcurve_frickefullprime.ml";;
needs "FLT/curvefundid.ml";;
needs "FLT/curverestrict.ml";;
needs "FLT/ratfuncplaces.ml";;
needs "FLT/curvetransport.ml";;
needs "FLT/ratfuncadjoin.ml";;
needs "FLT/modcurve_x0degree.ml";;
needs "FLT/modcurve_fieldgen.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/curvehurwitz.ml";;
needs "FLT/modcurve_jq.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemma: let (k,l) h be a field extension and x IN l be             *)
(* transcendental over k. Any two places v, v' of the subfield k(x) =        *)
(* subfield_generated l (x INSERT IMAGE h (ring_carrier k)) (curve places    *)
(* over k) with x not in v and not in v' are equal: the isomorphism of       *)
(* k(x) with k(X) sending x to X maps both to the place at infinity of       *)
(* k(X) (RATFUNC_PLACE_NOT_X).                                               *)
(* ------------------------------------------------------------------------- *)

let TRANSCENDENTAL_POLE_PLACE_UNIQUE = prove
 (`!k l (h:A->B) x v v'.
     field_extension (k,l) h /\ transcendental_over (k,l) h x /\
     curve_place (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
                 h v /\
     curve_place (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
                 h v' /\
     ~(x IN v) /\ ~(x IN v')
     ==> v = v'`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `K = subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    INTERMEDIATE_FIELD_ADJOIN_SIMPLE_RATFUNC_OF_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `e:B->((1->num)->A)#((1->num)->A)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_TAC
   `e':(((1->num)->A)#((1->num)->A)->bool)->B` o
   REWRITE_RULE[ring_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_isomorphisms]) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SMT_TAC[transcendental_over; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. curve_place (k,K) (h:A->B) u /\ ~(x IN u)
        ==> IMAGE (e:B->((1->num)->A)#((1->num)->A)->bool) u =
            ratfunc_place_infty (k:A ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC RATFUNC_PLACE_NOT_X THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_ISOMORPHIC_IMAGE THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `K:B ring`; `h:A->B`; `I:A->A`;
        `e':(((1->num)->A)#((1->num)->A)->bool)->B`] THEN
      ASM_SIMP_TAC[RATFUNC_BASICS; IMAGE_I; o_THM; I_THM];
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) &&
           lhand(concl th) = `(e:B->((1->num)->A)#((1->num)->A)->bool) x`
        then SUBST1_TAC(SYM th) else failwith "no") THEN
      REWRITE_TAC[IN_IMAGE] THEN
      ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u SUBSET ring_carrier K
        ==> IMAGE e' (IMAGE (e:B->((1->num)->A)#((1->num)->A)->bool) u) = u`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `IMAGE (I:B->B) u` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(!x:B. x IN s ==> (f:B->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
      ASM_SIMP_TAC[o_THM; I_THM];
      REWRITE_TAC[IMAGE_I]];
    ALL_TAC] THEN
  SUBGOAL_THEN `v SUBSET ring_carrier K /\ v' SUBSET ring_carrier (K:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (e:B->((1->num)->A)#((1->num)->A)->bool) v = IMAGE e v'`
  MP_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `IMAGE (e':(((1->num)->A)#((1->num)->A)->bool)->B)`) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The constant field is any field l with a ring homomorphism h from         *)
(* rational_field; the image of j under laurent_coeffmap h is not integral   *)
(* at w when it is not in w (as IS_CUSP_CUSP_ZERO_BAR); a place of the       *)
(* function field over l is a curve_place over laurent_const l; the Fricke   *)
(* hypothesis is discharged by                                               *)
(* IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL_PRIME. Proof: the field is      *)
(* x0_function_field l n; K = l(j) has [F:K] <= dedekind_psi n = n + 1       *)
(* (X0_FUNCTION_FIELD_DEGREE_LE_PSI), F/K is separable (char 0); every       *)
(* place with j not integral restricts to the same place V of K              *)
(* (TRANSCENDENTAL_POLE_PLACE_UNIQUE); j has order -1 at cusp_infty_bar      *)
(* and -n at cusp_zero_bar, so their ramification indices over V are 1       *)
(* and n; a third such place would give sum e f >= n + 2 > [F:K],            *)
(* against CURVE_FUNDAMENTAL_INEQUALITY.                                     *)
(* ------------------------------------------------------------------------- *)

let EQ_CUSP_INFTY_BAR_OR_EQ_CUSP_ZERO_BAR = prove
 (`!(l:B ring) (h:real->B) n w.
     field l /\ ring_homomorphism(rational_field,l) h /\ prime n /\
     curve_place (l,modular_function_field_bar l h n) (laurent_const l) w /\
     ~(laurent_coeffmap (rational_field,l) h (modular_jq rational_field) IN w)
     ==> w = cusp_infty_bar l h n \/ w = cusp_zero_bar l h n`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!m e1 e0 ew f1 f0 fw (z:int) d.
      --(&1) = &e1 * z /\ --(&m) = &e0 * z /\
      0 < f1 /\ 0 < f0 /\ 0 < ew /\ 0 < fw /\
      e1 * f1 + e0 * f0 + ew * fw <= d /\ d <= m + 1
      ==> F`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `e1 = 1 /\ z = --(&1):int`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THENL
     [MP_TAC(ISPECL [`&e1:int`; `--z:int`] INT_MUL_EQ_1) THEN
      REWRITE_TAC[INT_MUL_RNEG] THEN
      UNDISCH_TAC `--(&1) = &e1 * (z:int)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[INT_NEG_NEG; GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `e0 = m:num` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      UNDISCH_TAC `--(&m) = &e0 * --(&1):int` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(m:num) <= m * (f0:num) /\ 1 <= (ew:num) * (fw:num)`
    MP_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; MULT_EQ_0] THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`m:num`; `1`; `f0:num`] LE_MULT_LCANCEL) THEN
        REWRITE_TAC[MULT_CLAUSES] THEN UNDISCH_TAC `0 < (f0:num)` THEN
        ARITH_TAC;
        MAP_EVERY UNDISCH_TAC [`0 < (ew:num)`; `0 < (fw:num)`] THEN ARITH_TAC];
      MAP_EVERY UNDISCH_TAC
       [`(e1:num) * f1 + m * f0 + ew * fw <= (d:num)`; `(d:num) <= m + 1`;
        `0 < (f1:num)`] THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0) /\ 1 < n` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `is_fricke_aut_full n (fricke_involution_full n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (l:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over (l,modular_function_field_bar l h n) (laurent_const l)
      (laurent_coeffmap (rational_field,l) (h:real->B)
        (modular_jq rational_field))`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar] THEN
    MATCH_MP_TAC TRANSCENDENTAL_COEFFMAP_MODULAR_JQ_X0_FULL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field 1 (modular_jq rational_field) =
    modular_jq rational_field`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_QEXPAND_1 THEN
    SIMP_TAC[FIELD_RATIONAL_FIELD; MODULAR_JQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`]
    CUSP_ZERO_BAR_CURVE_PLACE) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`]
    CUSP_ZERO_BAR_NE_CUSP_INFTY_BAR) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`]
    IS_CUSP_CUSP_ZERO_BAR) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`]
    ORD_CUSP_ZERO_BAR_COEFFEMB_JQ) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `1`]
    ORD_CUSP_INFTY_BAR_COEFFEMB_QEXPAND) THEN
  ASM_REWRITE_TAC[DIVIDES_1; ARITH_EQ] THEN
  SUBGOAL_THEN
   `modular_function_field_bar (l:B ring) h n = x0_function_field l n /\
    laurent_coeffmap (rational_field,l) h (modular_jq rational_field) =
    modular_jq l`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
             ASSUME_TAC th)
  THENL
   [ASM_SIMP_TAC[modular_function_field_bar; MODULAR_JQ_COEFFEMB;
                 X0_FUNCTION_FIELD_FULL_RATIONAL_BASE_CHANGE;
                 X0_FUNCTION_FIELD_FULL_EQ_PRIME];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `K = subfield_generated (x0_function_field (l:B ring) n)
          (modular_jq l INSERT IMAGE (laurent_const l) (ring_carrier l))` THEN
  SUBGOAL_THEN
   `field_extension (l:B ring,x0_function_field l n) (laurent_const l)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension (K,x0_function_field (l:B ring) n) I /\
    extension_degree (K,x0_function_field (l:B ring) n) I <= n + 1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `n:num`] X0_FUNCTION_FIELD_FINITE_OVER_JQ) THEN
    MP_TAC(ISPECL [`l:B ring`; `n:num`] X0_FUNCTION_FIELD_DEGREE_LE_PSI) THEN
    ASM_SIMP_TAC[DEDEKIND_PSI_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `separable_extension (K,x0_function_field (l:B ring) n) I`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC CURVE_TOWER_SEPARABLE_CHAR_0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (l:B ring,K) (laurent_const l) /\
    field_extension (K,x0_function_field (l:B ring) n) I /\
    algebraic_extension (K,x0_function_field (l:B ring) n) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN CONJ_TAC THENL
     [EXPAND_TAC "K" THEN
      MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ASM_SMT_TAC[finite_extension]];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq (l:B ring) IN ring_carrier K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SMT_TAC[transcendental_over; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(modular_jq (l:B ring) IN cusp_infty_bar l (h:real->B) n)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `x0_function_field (l:B ring) n`; `laurent_const (l:B ring)`;
      `cusp_infty_bar (l:B ring) (h:real->B) n`; `modular_jq (l:B ring)`]
     CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. curve_place (l,x0_function_field (l:B ring) n) (laurent_const l) u
        ==> curve_place (l,K) (laurent_const l)
              {y | y IN ring_carrier K /\ y IN u}`
  (fun th -> ASSUME_TAC th THEN
             MP_TAC(SPEC `cusp_infty_bar (l:B ring) (h:real->B) n` th))
  THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `K:(((1->num)->B)#((1->num)->B)->bool) ring`;
      `x0_function_field (l:B ring) n`; `laurent_const (l:B ring)`;
      `I:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`;
      `u:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     CURVE_PLACE_RESTRICT) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM];
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]] THEN
  ASM_CASES_TAC `w = cusp_infty_bar (l:B ring) (h:real->B) n` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `w = cusp_zero_bar (l:B ring) (h:real->B) n` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(cusp_infty_bar (l:B ring) (h:real->B) n = cusp_zero_bar l h n) /\
    ~(cusp_infty_bar l h n = w) /\ ~(cusp_zero_bar l h n = w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. curve_place (l,x0_function_field (l:B ring) n) (laurent_const l) u /\
        ~(modular_jq l IN u)
        ==> !y. y IN ring_carrier K
                ==> (I y IN u <=> y IN {y | y IN ring_carrier K /\
       y IN cusp_infty_bar (l:B ring) (h:real->B) n})`
  (fun th -> MP_TAC(SPEC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` th) THEN
             MP_TAC(SPEC `cusp_zero_bar (l:B ring) (h:real->B) n` th) THEN
             MP_TAC(SPEC `cusp_infty_bar (l:B ring) (h:real->B) n` th))
  THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `{y | y IN ring_carrier K /\ y IN u} =
                  {y | y IN ring_carrier K /\
       y IN cusp_infty_bar (l:B ring) (h:real->B) n}` MP_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`l:B ring`; `x0_function_field (l:B ring) n`;
        `laurent_const (l:B ring)`; `modular_jq (l:B ring)`]
       TRANSCENDENTAL_POLE_PLACE_UNIQUE) THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; I_THM] THEN MESON_TAC[]];
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC] THEN
  SUBGOAL_THEN
   `!u. curve_place (l,x0_function_field (l:B ring) n) (laurent_const l) u /\
        (!y. y IN ring_carrier K
             ==> (I y IN u <=> y IN {y | y IN ring_carrier K /\
       y IN cusp_infty_bar (l:B ring) (h:real->B) n}))
        ==> 0 < ramification_index (subring_generated K
             {y | y IN ring_carrier K /\
       y IN cusp_infty_bar (l:B ring) (h:real->B) n},
            subring_generated (x0_function_field l n) u) I
           {y | y IN u /\ (y = ring_0(x0_function_field l n) \/
                         ~(ring_inv(x0_function_field l n) y IN u))} /\
            0 < residue_degree (subring_generated K
             {y | y IN ring_carrier K /\
       y IN cusp_infty_bar (l:B ring) (h:real->B) n},
            subring_generated (x0_function_field l n) u) I
           {y | y IN u /\ (y = ring_0(x0_function_field l n) \/
                         ~(ring_inv(x0_function_field l n) y IN u))} /\
            curve_ord (x0_function_field l n) u (modular_jq l) =
            &(ramification_index (subring_generated K
             {y | y IN ring_carrier K /\
       y IN cusp_infty_bar (l:B ring) (h:real->B) n},
            subring_generated (x0_function_field l n) u) I
           {y | y IN u /\ (y = ring_0(x0_function_field l n) \/
                         ~(ring_inv(x0_function_field l n) y IN u))}) *
            curve_ord K {y | y IN ring_carrier K /\
       y IN cusp_infty_bar (l:B ring) (h:real->B) n} (modular_jq l)`
  (fun th -> MP_TAC(SPEC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` th) THEN
             MP_TAC(SPEC `cusp_zero_bar (l:B ring) (h:real->B) n` th) THEN
             MP_TAC(SPEC `cusp_infty_bar (l:B ring) (h:real->B) n` th))
  THENL
   [GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`l:B ring`; `K:(((1->num)->B)#((1->num)->B)->bool) ring`;
        `x0_function_field (l:B ring) n`; `laurent_const (l:B ring)`;
        `I:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`; `{y | y IN ring_carrier K /\
       y IN cusp_infty_bar (l:B ring) (h:real->B) n}`;
        `u:(((1->num)->B)#((1->num)->B)->bool)->bool`]
       CURVE_RAMIFICATION_INDEX_POS) THEN
      ASM_REWRITE_TAC[I_O_ID];
      MP_TAC(ISPECL
       [`l:B ring`; `K:(((1->num)->B)#((1->num)->B)->bool) ring`;
        `x0_function_field (l:B ring) n`; `laurent_const (l:B ring)`;
        `I:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`; `{y | y IN ring_carrier K /\
       y IN cusp_infty_bar (l:B ring) (h:real->B) n}`;
        `u:(((1->num)->B)#((1->num)->B)->bool)->bool`]
       CURVE_INERTIA_DEGREE_POS) THEN
      ASM_REWRITE_TAC[I_O_ID];
      MP_TAC(ISPECL
       [`l:B ring`; `K:(((1->num)->B)#((1->num)->B)->bool) ring`;
        `x0_function_field (l:B ring) n`; `laurent_const (l:B ring)`;
        `I:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`; `{y | y IN ring_carrier K /\
       y IN cusp_infty_bar (l:B ring) (h:real->B) n}`;
        `u:(((1->num)->B)#((1->num)->B)->bool)->bool`; `modular_jq (l:B ring)`]
       CURVE_ORD_RESTRICT) THEN
      ASM_REWRITE_TAC[I_O_ID] THEN REWRITE_TAC[I_THM]];
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `K:(((1->num)->B)#((1->num)->B)->bool) ring`;
    `x0_function_field (l:B ring) n`; `laurent_const (l:B ring)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`; `{y | y IN ring_carrier K /\
       y IN cusp_infty_bar (l:B ring) (h:real->B) n}`;
    `{cusp_infty_bar (l:B ring) (h:real->B) n, cusp_zero_bar l h n, w}`]
   CURVE_FUNDAMENTAL_INEQUALITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_O_ID; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ADD_CLAUSES;
   ASSUME `~(cusp_infty_bar (l:B ring) (h:real->B) n = cusp_zero_bar l h n)`;
   ASSUME `~(cusp_infty_bar (l:B ring) (h:real->B) n = w)`;
   ASSUME `~(cusp_zero_bar (l:B ring) (h:real->B) n = w)`] THEN
  DISCH_TAC THEN ASM_SMT_TAC[]);;

prioritize_real();;

the_interface := modcurve_twocusps_saved_interface;;
