(* ========================================================================= *)
(* Isotypic cusp forms for GL2 over the adeles of a number field:            *)
(* cusp forms that are eigenvectors of the                                   *)
(* Hecke operators away from a finite set of primes with given eigenvalues,  *)
(* the spaces they span, the cuspidal classes of eigensystems, and the right *)
(* convolution operators on GL2 of the adeles.  Definitions only.            *)
(*                                                                           *)
(* Definitions:                                                              *)
(*   isotypic_cusp_form_at                                                   *)
(*   isotypic_cusp_submodule (the span is the set of finite linear           *)
(*     combinations, complex_function_span)                                  *)
(*   cusp_classes                                                            *)
(*   conv_op (right convolution against a Haar measure of GL2 of the adeles, *)
(*     chosen by the choice operator; zero off GL2)                          *)
(*                                                                           *)
(* Further vocabulary of the statements: complex_function_span (finite       *)
(* complex linear combinations of a set of functions), siegel_union (a       *)
(* finite union of translates of a Siegel set), places_above (the infinite   *)
(* places of an extension above a place) and galois_generator (a generator   *)
(* of a cyclic Galois group, by choice).                                     *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/complex_field.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/galois.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/infinite_places.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/gltopology.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/siegelsets.ml";;
needs "FLT/eigensystem.ml";;

let isotypic_cusp_form_at = new_definition
 `isotypic_cusp_form_at (k:A ring) (m,d,z,u,gen,n) xi (N:A->bool)
        (s:(A->bool)->bool)
        (N':A->bool,a:(A->bool)->complex,b:(A->bool)->complex) f <=>
        (!x y. x IN z /\ y IN z
               ==> xi(ring_mul (adele_ring k) x y) = xi x * xi y) /\
        (!x. x IN z ==> ~(xi x = Cx(&0))) /\
        FINITE s /\
        (!g. ~(g IN group_carrier(general_linear_group(adele_ring k)))
             ==> f g = Cx(&0)) /\
        adelic_cusp_form k m d z xi n f /\
        (?v. open_in
               (subtopology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 {g | g IN group_carrier(general_linear_group(adele_ring k)) /\
                      ((lambda i j. FST(g$i$j)):((A->complex)->complex)^2^2) =
                      ring_mat2 (ring_1(infinite_adele_ring k))
                                (ring_0(infinite_adele_ring k))
                                (ring_0(infinite_adele_ring k))
                                (ring_1(infinite_adele_ring k))}) v /\
             group_id(general_linear_group(adele_ring k)) IN v /\
             !g x. g IN group_carrier(general_linear_group(adele_ring k)) /\
                   x IN v
                   ==> f(ring_matrix_mul (adele_ring k) g x) = f g) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           (euclidean:(complex)topology)) f /\
        (!g x. g IN group_carrier(general_linear_group(adele_ring k)) /\
               x IN u N
               ==> f(ring_matrix_mul (adele_ring k) g x) = f g) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s)
             ==> ?reps.
                   (!i. i IN 0..ideal_norm (ring_of_integers k) P
                        ==> reps i IN
                            group_setmul (general_linear_group(adele_ring k))
                             (right_coset (general_linear_group(adele_ring k))
                                (u N) (gen P))
                             (u N)) /\
                   (!x. x IN
                        group_setmul (general_linear_group(adele_ring k))
                         (right_coset (general_linear_group(adele_ring k))
                            (u N) (gen P))
                         (u N)
                        ==> ?i. i IN 0..ideal_norm (ring_of_integers k) P /\
                                left_coset (general_linear_group(adele_ring k))
                                  x (u N) =
                                left_coset (general_linear_group(adele_ring k))
                                  (reps i) (u N)) /\
                   (!i j. i IN 0..ideal_norm (ring_of_integers k) P /\
                          j IN 0..ideal_norm (ring_of_integers k) P /\
                          left_coset (general_linear_group(adele_ring k))
                            (reps i) (u N) =
                          left_coset (general_linear_group(adele_ring k))
                            (reps j) (u N)
                          ==> i = j) /\
                   !g. g IN group_carrier(general_linear_group(adele_ring k))
                       ==> vsum (0..ideal_norm (ring_of_integers k) P)
                             (\i. f(ring_matrix_mul (adele_ring k) g
                                      (reps i))) =
                           a P * f g) /\
        (!P g. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN s) /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k)
                         (ring_matrix_det (adele_ring k) (gen P))) g) =
                   inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P * f g)`;;

let complex_function_span = new_definition
 `complex_function_span (s:(B->complex)->bool) =
        {f | ?p c g. (!i. i IN 1..p ==> g i IN s) /\
                     f = (\x. vsum (1..p) (\i. c i * g i x))}`;;

let conv_op = new_definition
 `conv_op (k:A ring)
     (f:(((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) u =
        \g. if g IN group_carrier(general_linear_group(adele_ring k))
            then right_convolution (general_linear_group(adele_ring k))
                   (@m. haar_measure (general_linear_group(adele_ring k))
                          (general_linear_topology (adele_ring k)
                                                   (adele_topology k)) m)
                   u f g
            else Cx(&0)`;;

let siegel_union = new_definition
 `siegel_union (k:A ring)
     (reps:(((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     c u d1 d2 =
        UNIONS {IMAGE (\g. ring_matrix_mul (adele_ring k) g x)
                      (centre_cut_siegel_set k c u d1 d2) | x IN reps}`;;

let places_above = new_definition
 `places_above (k:A ring,l:B ring) (h:A->B) (v:A->real) =
        {w | w IN infinite_places l /\
             !x. x IN ring_carrier k ==> w(h x) = v x}`;;
