(* ========================================================================= *)
(* Haar measure on GL_2 of the adele ring of a number field:                 *)
(*                                                                           *)
(*   - EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD: for a number field        *)
(*     k, GL_2 of the adele ring of k has a Haar measure (GL_2 of the        *)
(*     infinite adeles has one, EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_      *)
(*     NUMBER_FIELD, and then EXISTS_HAAR_MEASURE_GL_ADELE_OF_INFINITE_      *)
(*     ADELE).                                                               *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "FLT/adele_haarinf.ml";;
needs "FLT/adele_haarprod.ml";;

let EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD = prove
 (`!k:A ring.
     number_field k
     ==> ?m:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
             measure_space.
           haar_measure (general_linear_group (adele_ring k))
             (general_linear_topology (adele_ring k) (adele_topology k)) m`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL_ADELE_OF_INFINITE_ADELE THEN
  ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD]);;
