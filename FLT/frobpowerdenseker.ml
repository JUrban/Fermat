(* ========================================================================= *)
(* Frobenius powers are dense modulo every subgroup H of the Galois group of *)
(* k over its prime field (ring_char k = 0) that contains the pointwise      *)
(* stabilizer of a finite Galois subfield e:                                 *)
(* FROBENIUS_DENSITY_GALOIS_GROUP_UNCOND of FLT/galrepfrob.ml gives, for     *)
(* each sg, a Frobenius element f at a place over a prime outside s and c, j *)
(* with sg = c f^j c^-1 on e; since the Galois group maps e onto e           *)
(* (QBAR_RESTRICTION), (c f^j c^-1) sg^-1 fixes e pointwise and so lies in   *)
(* H.                                                                        *)
(* ========================================================================= *)

let frobpowerdenseker_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/matroids.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/products.ml";;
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
needs "Library/ring_groups.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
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
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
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
needs "Multivariate/realanalysis.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "FLT/galrepfrob.ml";;
needs "FLT/frobpowerdense.ml";;
type_invention_error := true;;

prioritize_num();;

(* If the pointwise stabilizer of e in the Galois group of k over its prime  *)
(* field is contained in H, then frobenius_power_dense k s H holds for every *)
(* finite s. The field e is a finite Galois subfield of k                    *)
(* (finite_galois_subfields); the density theorem for all number fields is   *)
(* used through FROBENIUS_DENSITY_GALOIS_GROUP_UNCOND; the subgroup          *)
(* structure of H is not needed.                                             *)
let FROBENIUS_POWER_DENSE_OF_LE_KER = prove
 (`!(k:A ring) e s H.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        FINITE s /\
        {g | g IN group_carrier
                    (galois_group(subfield_generated k {},k) I) /\
             !x. x IN e ==> g x = x} SUBSET H
        ==> frobenius_power_dense k s H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[frobenius_power_dense] THEN
  X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `sg:A->A`; `s:num->bool`]
    FROBENIUS_DENSITY_GALOIS_GROUP_UNCOND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `v:A->bool`
    (X_CHOOSE_THEN `m:A->bool` (X_CHOOSE_THEN `f:A->A`
    (X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC)))))) THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                        `c:A->A`; `j:num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                     (f:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
    REPEAT(MATCH_MP_TAC GROUP_INV ORELSE MATCH_MP_TAC GROUP_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN IMAGE (sg:A->A) e` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(sg:A->A) permutes ring_carrier(k:A ring)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(sg:A->A) IN
      group_carrier(galois_group(subfield_generated k {},k) I)` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT2(MATCH_MP PERMUTES_INVERSES th)]) THEN
  ASM_SIMP_TAC[group_conjugation; GALOIS_GROUP; o_THM]);;

the_interface := frobpowerdenseker_saved_interface;;
