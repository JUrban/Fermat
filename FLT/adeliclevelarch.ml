(* ========================================================================= *)
(* Conjugating the archimedean unipotent matrices by diag(a,1), and the      *)
(* standard additive character at one half at a real place.                  *)
(*                                                                           *)
(* General lemmas used: real places fixed by conjugation, the archimedean    *)
(* inclusion of a real unipotent matrix, adeles supported at one real place, *)
(* a diagonal-unipotent commutation in any ring.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 6 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Multivariate/metric.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Probability/measure.ml";;
needs "Library/card.ml";;
needs "Library/floor.ml";;
needs "Library/rstc.ml";;
needs "Library/isum.ml";;
needs "Library/iter.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/dickson.ml";;
needs "Library/finite_fields.ml";;
needs "Library/galois.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/rational_field.ml";;
needs "Library/symmetric_group.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Algebra/completion.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/adelicfourier.ml";;
type_invention_error := true;;

let adeliclevelarch_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General: the embedding of a real infinite place w is a complex            *)
(* embedding fixed by complex conjugation (top-level copy of the local       *)
(* lemma lc_hr of ARCH_GL_INCL_AT_REAL_MAT2_MUL, FLT/casimirtranslate.ml).   *)
(* ------------------------------------------------------------------------- *)

let REAL_INFINITE_PLACE_EMBEDDING_CNJ = prove
 (`!(k:A ring) (w:A->real).
        w IN real_infinite_places k
        ==> infinite_place_embedding k w IN complex_embeddings k /\
            RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w) =
            infinite_place_embedding k w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
  REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
  X_GEN_TAC `x:A` THEN COND_CASES_TAC THENL [ASM_MESON_TAC[REAL_CNJ];
      ALL_TAC] THEN
  UNDISCH_TAC `infinite_place_embedding (k:A ring) (w:A->real) IN
                complex_embeddings k` THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a real place w, an adele a and a real x, diag(a,1) times the          *)
(* archimedean inclusion at w of [1 x; 0 1] is [1 s; 0 1] diag(a,1) with s   *)
(* the adele with value a_w x at w and 0 elsewhere, and the standard         *)
(* additive character is -1 at the adele with value 1/2 at w. Here a is any  *)
(* adele.                                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := adeliclevelarch_saved_interface;;
