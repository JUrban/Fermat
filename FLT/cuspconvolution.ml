(* ========================================================================= *)
(* Right convolution on GL2 over the adeles of a number field k (spectral    *)
(* core): continuity of the right convolution of a continuous function       *)
(* with a continuous function of compact support for a Haar measure of       *)
(* GL2(A_k), and the average over a compact subgroup U = O INTER GL2(A_f)    *)
(* (O open) of the right translates of a right convolution as one right      *)
(* convolution with a U-bi-invariant                                         *)
(* factorizable test function.                                               *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   CONTINUOUS_RIGHT_CONV_OF_CONTINUOUS_OF_HAS_COMPACT_SUPPORT              *)
(*   EXISTS_INTEGRAL_RIGHT_CONV_EQ_RIGHT_CONV                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/ideles.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/adele_gltopology.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/cuspconstituent.ml";;

(* ------------------------------------------------------------------------- *)
(* Continuity of the right convolution on GL2 over the adeles: for any Haar  *)
(* measure m, a continuous psi and a continuous f of compact support (the    *)
(* closure of the set where f is nonzero is compact) have a continuous right *)
(* convolution; the general step is the installed                            *)
(* CONTINUOUS_MAP_RIGHT_CONVOLUTION (FLT/automorphic.ml).                    *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_RIGHT_CONV_OF_CONTINUOUS_OF_HAS_COMPACT_SUPPORT =
  let CLOSURE_MEMBER = prove
   (`!top (s:B->bool) x.
        s SUBSET topspace top /\ x IN s ==> x IN top closure_of s`,
    MESON_TAC[CLOSURE_OF_SUBSET; SUBSET]) in
  prove
   (`!(k:A ring) m psi
    (f:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex).
        number_field k /\
        haar_measure (general_linear_group(adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k)) m /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
         psi /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
         f /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
         (general_linear_topology (adele_ring k) (adele_topology k) closure_of
          {x | x IN topspace (general_linear_topology (adele_ring k)
                                (adele_topology k)) /\
               ~(f x = Cx(&0))})
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean)
             (right_convolution (general_linear_group(adele_ring k)) m psi f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_RIGHT_CONVOLUTION THEN
  EXISTS_TAC
   `general_linear_topology (adele_ring k) (adele_topology k) closure_of
    {x | x IN topspace (general_linear_topology (adele_ring (k:A ring))
                          (adele_topology k)) /\
         ~((f:((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               ->complex) x = Cx(&0))}` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC
   `x:((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
  STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~((x:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) IN
      general_linear_topology (adele_ring k) (adele_topology k) closure_of
      {x | x IN topspace (general_linear_topology (adele_ring (k:A ring))
                            (adele_topology k)) /\
           ~((f:((((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                 ->complex) x = Cx(&0))})` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC CLOSURE_MEMBER THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_RESTRICT]);;
