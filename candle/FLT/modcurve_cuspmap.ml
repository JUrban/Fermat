(* ======================================================================= *)
(* Lemmas for cusp data under coefficient maps and q-twists.               *)
(*                                                                         *)
(* General lemmas proved here: LAURENT_COEFFMAP_EMBED (a coefficient map   *)
(* of an embedded power series is the embedding of the mapped series),     *)
(* LAURENT_QTWIST_EMBED (the q-twist of an embedded power series           *)
(* multiplies its m-th coefficient by u^m), RING_POW_SUB_MUL_ROOT_OF_UNITY *)
(* (z^((p - j) * b) = (inv z)^(j * b) when z^p = 1 and j <= p) and         *)
(* MODULAR_SLOTSUBST_COEFF_QTWIST (z^n times the n-th coefficient of the   *)
(* slot substitution at c is the n-th coefficient of the slot substitution *)
(* at c * z^j). Helpers: MODULAR_TORICPOINT_COEFFMAP,                      *)
(* MODULAR_TORICPOINT_QTWIST and MODULAR_NONTORICPOINT_QTWIST (the two     *)
(* kinds of cusp points under the two maps), and                           *)
(* MODULAR_TATEUNIVX_IN_POWSER_CARRIER and                                 *)
(* MODULAR_TATEUNIVY_IN_POWSER_CARRIER (top-level copies of local lets of  *)
(* FLT/ectatemodeval.ml).                                                  *)
(* ======================================================================= *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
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
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_field.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/permutations.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/iter.ml";;
needs "Library/matroids.ml";;
needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "Library/isum.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/ring_groups.ml";;
needs "Library/finite_fields.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "Library/modules.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "FLT/padics_state.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/different.ml";;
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
needs "Library/matrix_groups.ml";;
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
needs "Elliptic/ecisog.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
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
needs "Elliptic/descent2.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Algebra/powseries.ml";;
needs "Elliptic/formalgroup.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
(* Candle: loads, as needs would in HOL Light after Elliptic/ecdensity.ml *)
loads "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Elliptic/ecfrob.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Elliptic/supersing.ml";;
needs "FLT/modcurve_cuspcoeff.ml";;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/modcurve_tatecusps.ml";;

let modcurve_cuspmap_saved_interface = !the_interface;;
prioritize_real();;

let LAURENT_COEFFMAP_EMBED = prove
 (`!(k:A ring) (k':B ring) (h:A->B) s.
     field k /\ field k' /\ ring_homomorphism(k,k') h /\
     s IN ring_carrier(powser_ring k (:1))
     ==> laurent_coeffmap (k,k') h (laurent_embed k s) =
         laurent_embed k' (\m. h(s m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\m. (h:A->B)(s m)) IN ring_carrier(powser_ring k' (:1))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(s:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
    REWRITE_TAC[ring_powerseries] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LRF_EMBED; LAURENT_COEFFMAP; LAURENT_COEFF_EMBED] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[coeff] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let MODULAR_TORICPOINT_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B) p c.
     field k /\ field k' /\ ring_homomorphism(k,k') h /\
     c IN ring_carrier k
     ==> laurent_coeffmap (k,k') h (FST(modular_toricpoint k p c)) =
         FST(modular_toricpoint k' p (h c)) /\
         laurent_coeffmap (k,k') h (SND(modular_toricpoint k p c)) =
         SND(modular_toricpoint k' p (h c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. FINITE {d | d divides n /\ ~(n = 0)}` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; EMPTY_GSPEC; FINITE_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b x y. (h:A->B)(if b then x else y) = if b then h x else h y`
  ASSUME_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k c IN ring_carrier k /\
    ring_sub k (ring_1 k) c IN ring_carrier k /\
    (!n. ring_pow k (c:A) n IN ring_carrier k) /\
    (!n. ring_pow k (ring_inv k c) n IN ring_carrier k) /\
    (!n. ring_pow k (ring_sub k (ring_1 k) c) n IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY GEN_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[MODULAR_TORICPOINT_FST; MODULAR_TORICPOINT_SND] THEN
  CONJ_TAC THEN
  (W(fun (asl,w) -> MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`;
     rand(rand(lhand w))] LAURENT_COEFFMAP_EMBED)) THEN
   ASM_REWRITE_TAC[IN_POWSER_RING_1_CARRIER] THEN
   ANTS_TAC THENL
    [X_GEN_TAC `m:1->num` THEN REPEAT COND_CASES_TAC THEN
     REWRITE_TAC[RING_0] THEN
     ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_SUM; RING_MUL;
       RING_ADD; RING_POW; RING_INV; RING_OF_NUM; RING_0; RING_1];
     DISCH_THEN SUBST1_TAC] THEN
   AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
   X_GEN_TAC `m:1->num` THEN ASM_REWRITE_TAC[] THEN
   ASM_CASES_TAC `(m:1->num) one = 0` THEN ASM_REWRITE_TAC[] THEN
   ASM_CASES_TAC `p divides (m:1->num) one` THEN ASM_REWRITE_TAC[] THEN
   REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
   ASM_SIMP_TAC(map (fun th -> MATCH_MP th
       (ASSUME `ring_homomorphism(k:A ring,k':B ring) (h:A->B)`))
      [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
       RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_NUM;
       RING_HOMOMORPHISM_SUM; RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1] @
     map (fun th -> MATCH_MP th (CONJ (ASSUME `field(k:A ring)`)
       (ASSUME `ring_homomorphism(k:A ring,k':B ring) (h:A->B)`)))
      [FIELD_HOMOMORPHISM_DIV; FIELD_HOMOMORPHISM_INV] @
     [FINITE_DIVISORS; FINITE_RESTRICT; o_DEF;
      RING_DIV; RING_SUB; RING_SUM; RING_MUL; RING_ADD; RING_POW; RING_INV;
      RING_OF_NUM; RING_0; RING_1]) THEN
   (AP_THM_TAC THEN AP_TERM_TAC THEN
   W(fun (asl,w) -> MP_TAC(ISPECL [rand(rand(lhand w)); lhand(rand(lhand w))]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism(k:A ring,k':B ring) (h:A->B)`)))) THEN
   ANTS_TAC THENL
    [CONJ_TAC THENL
      [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_SIMP_TAC[FINITE_DIVISORS];
       REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
       ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_ADD; RING_POW; RING_INV;
         RING_OF_NUM]];
     DISCH_THEN SUBST1_TAC] THEN
   MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
   REPEAT STRIP_TAC THEN
   ASM_SIMP_TAC(map (fun th -> MATCH_MP th
       (ASSUME `ring_homomorphism(k:A ring,k':B ring) (h:A->B)`))
      [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
       RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_NUM] @
     map (fun th -> MATCH_MP th (CONJ (ASSUME `field(k:A ring)`)
       (ASSUME `ring_homomorphism(k:A ring,k':B ring) (h:A->B)`)))
      [FIELD_HOMOMORPHISM_INV] @
     [RING_SUB; RING_MUL; RING_ADD; RING_POW; RING_INV; RING_OF_NUM]))));;

let LAURENT_QTWIST_EMBED = prove
 (`!(k:A ring) u s.
     field k /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\
     s IN ring_carrier(powser_ring k (:1))
     ==> laurent_qtwist k u (laurent_embed k s) =
         laurent_embed k (\m. ring_mul k (ring_pow k u (m one)) (s m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\m. ring_mul k (ring_pow k u (m one)) ((s:(1->num)->A) m)) IN
    ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_POWSER_RING_1_CARRIER] THEN GEN_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN
    ASM_MESON_TAC[IN_POWSER_RING_1_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. group_zpow (unit_group k) u i IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `u:A`; `i:int`] GROUP_ZPOW) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`; `laurent_embed k (s:(1->num)->A)`]
    LAURENT_COEFF_QTWIST) THEN
  ASM_SIMP_TAC[LRF_EMBED] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LRF_EMBED; LAURENT_COEFF_EMBED] THEN
  X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  REWRITE_TAC[coeff] THEN
  FIRST_ASSUM(fun th ->
    ONCE_REWRITE_TAC[GSYM(MATCH_MP INT_OF_NUM_OF_INT th)]) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; GROUP_NPOW; UNIT_GROUP_POW]);;

let MODULAR_TORICPOINT_QTWIST = prove
 (`!(k:A ring) p z c.
     field k /\ z IN ring_carrier k /\ ~(z = ring_0 k) /\
     ring_pow k z p = ring_1 k /\ c IN ring_carrier k
     ==> laurent_qtwist k z (FST(modular_toricpoint k p c)) =
         FST(modular_toricpoint k p c) /\
         laurent_qtwist k z (SND(modular_toricpoint k p c)) =
         SND(modular_toricpoint k p c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `p:num`; `c:A`] MODULAR_TORICPOINT_LOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. group_zpow (unit_group k) z i IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `z:A`; `i:int`] GROUP_ZPOW) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. p divides n ==> ring_pow k (z:A) n = ring_1 k`
  ASSUME_TAC THENL
   [REWRITE_TAC[divides] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_QTWIST] THEN X_GEN_TAC `i:int` THEN
  (ASM_CASES_TAC `&0 <= (i:int)` THENL
    [FIRST_ASSUM(fun th ->
       ONCE_REWRITE_TAC[GSYM(MATCH_MP INT_OF_NUM_OF_INT th)]) THEN
     REWRITE_TAC[GROUP_NPOW; UNIT_GROUP_POW] THEN
     ASM_CASES_TAC `p divides num_of_int i` THEN
     ASM_SIMP_TAC[RING_MUL_LID; LAURENT_COEFF_IN_CARRIER; RING_MUL_RZERO;
       RING_POW; MODULAR_TORICPOINT_FST_COEFF_OF_NOT_DVD;
       MODULAR_TORICPOINT_SND_COEFF_OF_NOT_DVD];
     FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
     REWRITE_TAC[INT_NOT_LE] THEN DISCH_TAC THEN
     ASM_SIMP_TAC[RING_MUL_RZERO]]));;

let RING_POW_SUB_MUL_ROOT_OF_UNITY = prove
 (`!(k:A ring) z p j b.
     z IN ring_carrier k /\ ring_pow k z p = ring_1 k /\ j <= p
     ==> ring_pow k z ((p - j) * b) = ring_pow k (ring_inv k z) (j * b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RING_INV_POW] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_LINV_UNIQUE THEN
  ASM_SIMP_TAC[RING_POW; GSYM RING_POW_ADD] THEN
  SUBGOAL_THEN `((p:num) - j) * b + j * b = p * b` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RIGHT_ADD_DISTRIB] THEN ASM_SIMP_TAC[SUB_ADD];
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE]]);;

let MODULAR_SLOTSUBST_COEFF_QTWIST = prove
 (`!(k:A ring) p z c j (f:(num->num)->int) n.
     field k /\ z IN ring_carrier k /\ ~(z = ring_0 k) /\
     ring_pow k z p = ring_1 k /\ ring_unit k c /\ 0 < j /\ j < p /\
     (!m. ~(!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0) ==> f m = &0)
     ==> ring_mul k (ring_pow k z n) (coeff n (modular_slotsubst k p c j f)) =
         coeff n (modular_slotsubst k p (ring_mul k c (ring_pow k z j)) j f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit k (ring_mul k c (ring_pow k (z:A) j))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_UNIT_MUL THEN ASM_SIMP_TAC[RING_UNIT_POW; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier k /\ ring_inv k c IN ring_carrier k /\
    ring_inv k z IN ring_carrier k /\
    (!a. ring_pow k c a IN ring_carrier k) /\
    (!b. ring_pow k (ring_inv k c) b IN ring_carrier k) /\
    (!n. ring_pow k z n IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_COEFF_SLOTSUBST] THEN
  REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG; FINITE_RESTRICT; RING_SUM;
    RING_MUL; RING_OF_INT] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_POW; RING_INV_MUL; RING_INV_POW;
    GSYM RING_POW_MUL; RING_POW; RING_INV] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `j:num`; `b:num`]
    RING_POW_SUB_MUL_ROOT_OF_UNITY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LT_IMP_LE]; DISCH_THEN SUBST1_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let MODULAR_NONTORICPOINT_QTWIST = prove
 (`!(k:A ring) p z c j.
     field k /\ z IN ring_carrier k /\ ~(z = ring_0 k) /\
     ring_pow k z p = ring_1 k /\ ring_unit k c /\ 0 < j /\ j < p
     ==> laurent_qtwist k z (FST(modular_nontoricpoint k p c j)) =
         FST(modular_nontoricpoint k p (ring_mul k c (ring_pow k z j)) j) /\
         laurent_qtwist k z (SND(modular_nontoricpoint k p c j)) =
         SND(modular_nontoricpoint k p (ring_mul k c (ring_pow k z j)) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[MODULAR_NONTORICPOINT_FST; MODULAR_NONTORICPOINT_SND] THEN
  ASM_SIMP_TAC[LAURENT_QTWIST_EMBED; MODULAR_SLOTSUBST_IN_POWSER_CARRIER] THEN
  SUBGOAL_THEN `!m:1->num. m = (\v. m one)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN BETA_TAC THEN
    AP_TERM_TAC THEN MATCH_ACCEPT_TAC one;
    ALL_TAC] THEN
  CONJ_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `m:1->num` THEN
  FIRST_ASSUM(fun th -> SUBST1_TAC(SPEC `m:1->num` th)) THEN
  BETA_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[coeff] MODULAR_SLOTSUBST_COEFF_QTWIST) THEN
  ASM_SIMP_TAC[modular_tateunivx; modular_tateunivy]);;

the_interface := modcurve_cuspmap_saved_interface;;
