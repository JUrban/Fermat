(* ========================================================================= *)
(* The coefficient subring at a place of residue characteristic q is a       *)
(* discrete valuation ring.                                                  *)
(* For a valuation subring v of a field k and a number subfield K of k,      *)
(* COEFF_SUBRING_EQ_OR_DVR of FLT/nodecoeffdvr.ml says that coeff_subring v  *)
(* K = v INTER K is K or a DVR; if v has a residue map red to a field f of   *)
(* prime characteristic q (red c = 0 exactly for the nonunits c of v), then  *)
(* q is a nonunit of v but a unit of K, so v INTER K is not K.               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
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
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "FLT/nodecoeffdvr.ml";;
type_invention_error := true;;

let nodecoeffdvrchar_saved_interface = !the_interface;;

prioritize_num();;

(* For a valuation subring v of a field k, a subfield K of k that is a       *)
(* number field and a ring homomorphism red from v to a field f with         *)
(* ring_char f = q prime whose zeros are the nonunits of v, the coefficient  *)
(* subring coeff_subring v K is a DVR. That K is a number field is           *)
(* number_field(subfield_generated k K).                                     *)
let DVR_COEFF_SUBRING = prove
 (`!(k:A ring) (f:B ring) v K (red:A->B) q.
     valuation_subring k v /\ K subfield_of k /\
     number_field(subfield_generated k K) /\
     field f /\ prime q /\ ring_char f = q /\
     ring_homomorphism(subring_generated k v,f) red /\
     (!c. c IN v
          ==> (red c = ring_0 f <=> ~ring_unit (subring_generated k v) c))
     ==> DVR(subring_generated k (coeff_subring v K))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `K:A->bool`]
         COEFF_SUBRING_EQ_OR_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
  REWRITE_TAC[coeff_subring] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_char (k:A ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field; RING_CHAR_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (k:A ring) q IN K` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_NUM; SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (k:A ring) q IN v /\
                ring_inv k (ring_of_num k q) IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBFIELD_INV; IN_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (subring_generated k v) (ring_of_num (k:A ring) q)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT; RING_OF_NUM;
                 RING_OF_NUM_EQ_0; DIVIDES_ZERO];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!c:A. c IN v
          ==> ((red:A->B) c = ring_0 (f:B ring) <=>
               ~ring_unit (subring_generated (k:A ring) v) c)`
   (MP_TAC o SPEC `ring_of_num (k:A ring) q`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `f:B ring`; `red:A->B`]
         RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]);;

the_interface := nodecoeffdvrchar_saved_interface;;
