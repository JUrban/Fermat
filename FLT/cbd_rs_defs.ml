(* ========================================================================= *)
(* Definitions of the Rankin-Selberg family of Langlands-Tunnell (files      *)
(* FLT/cbd_rs_<topic>.ml and FLT/cbd_fib_<topic>.ml): the                    *)
(* Whittaker function of a function on GL2 of the adeles of a number field   *)
(* k, and the Eisenstein series of a function on pairs of adeles for real    *)
(* exponents. Definitions only, no theorem.                                  *)
(*                                                                           *)
(*   cbd_box_measure k        the Haar measure of the adeles restricted to   *)
(*                            the adelic box of an integral basis and scaled *)
(*                            to total mass 1: the invariant probability     *)
(*                            measure of the adeles modulo k read on a       *)
(*                            fundamental domain. It is the measure of the   *)
(*                            constant terms in the class spaces of          *)
(*                            FLT/cbd_defs.ml (the last component of         *)
(*                            production_pins_of, with the Haar measure and  *)
(*                            the basis chosen there).                       *)
(*   cbd_whittaker k f gx     the Whittaker function of f at gx: the         *)
(*                            integral over the box of f([1 x; 0 1] gx)      *)
(*                            against the conjugate of the standard          *)
(*                            character (whittaker_coefficient of            *)
(*                            FLT/automorphic.ml at the element 1).          *)
(*   cbd_rs_tensor k c d v1 v2   the function on pairs (x,y) of adeles that  *)
(*                            is the product of two Gaussian tensors: at x   *)
(*                            the Gaussian exp(-c |x|^2) of the infinite     *)
(*                            part (the sum of the squares over the complex  *)
(*                            embeddings) times the indicator of the coset   *)
(*                            v1 + d * (integral finite adeles) of the       *)
(*                            finite part, and the same at y with v2. For    *)
(*                            v1 = 0, v2 = 1 and an integral finite idele d  *)
(*                            it is fixed by the matrices of the maximal     *)
(*                            compact subgroup that are 1 modulo d.          *)
(*   cbd_rs_theta k ph t gx   the sum of ph((a1,a2) gx) scaled by the idele  *)
(*                            t, over the pairs (a1,a2) of elements of k     *)
(*                            that are not both 0 (an unordered sum,         *)
(*                            Multivariate/family_sums.ml); the row vector   *)
(*                            (a1,a2) is multiplied by the matrix gx from    *)
(*                            the right.                                     *)
(*   cbd_rs_eis k mi dom ph et x   the Eisenstein series of ph with the      *)
(*                            character et at the real exponent x: the       *)
(*                            function gx |-> |det gx|^x times the integral  *)
(*                            over the fundamental domain dom of the         *)
(*                            principal ideles, for the Haar measure mi of   *)
(*                            the ideles, of cbd_rs_theta k ph t gx * et t * *)
(*                            |t|^(2x); 0 outside GL2 of the adeles. For a   *)
(*                            pair of Gaussian tensors and a unitary Hecke   *)
(*                            character the integral converges for x > 1.    *)
(*                                                                           *)
(* Explicit constants only: no overloads, no infix or priority changes. The  *)
(* file pins the numeral priorities after its needs lines and restores the   *)
(* interface at its end.                                                     *)
(* ========================================================================= *)

let cbd_rs_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/automorphic.ml";;
type_invention_error := false;;
needs "FLT/adelicfourier.ml";;
type_invention_error := false;;
needs "FLT/adelic_box.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := cbd_rs_defs_saved_tie;;

let cbd_rs_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The measure on the adeles modulo k and the Whittaker function.            *)
(* ------------------------------------------------------------------------- *)

let cbd_box_measure = new_definition
 `cbd_box_measure (k:A ring) =
    measure_scale
      (inv(measure_value
            (@m. haar_measure (ring_additive_group(adele_ring k))
                   (adele_topology k) m)
            (adelic_box k
              (@w. free_basis (integer_ring,ring_of_integers k)
                     (ring_of_int k)
                     (extension_degree (subfield_generated k {},k) I) w))))
      (restrict_measure
        (@m. haar_measure (ring_additive_group(adele_ring k))
               (adele_topology k) m)
        (adelic_box k
          (@w. free_basis (integer_ring,ring_of_integers k)
                 (ring_of_int k)
                 (extension_degree (subfield_generated k {},k) I) w)))`;;

let cbd_whittaker = new_definition
 `cbd_whittaker (k:A ring)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (gx:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    whittaker_coefficient (adele_ring k) (cbd_box_measure k)
      (standard_adelic_character k) f (ring_1(adele_ring k)) gx`;;

(* ------------------------------------------------------------------------- *)
(* Pairs of Gaussian tensors, their theta series and Eisenstein series.      *)
(* ------------------------------------------------------------------------- *)

let cbd_rs_tensor = new_definition
 `cbd_rs_tensor (k:A ring) (c:real)
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) =
    \p:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))#
       (((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
       (Cx(exp(--c * sum (complex_embeddings k)
                         (\e. norm(FST(FST p) e) pow 2))) *
        (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                SND(FST p) =
                ring_add (finite_adele_ring(ring_of_integers k)) v1
                  (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
         then Cx(&1) else Cx(&0))) *
       (Cx(exp(--c * sum (complex_embeddings k)
                         (\e. norm(FST(SND p) e) pow 2))) *
        (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                SND(SND p) =
                ring_add (finite_adele_ring(ring_of_integers k)) v2
                  (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
         then Cx(&1) else Cx(&0)))`;;

let cbd_rs_theta = new_definition
 `cbd_rs_theta (k:A ring)
     (ph:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))#
         (((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)
     (t:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (gx:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    family_sum
      ((ring_carrier k CROSS ring_carrier k) DELETE (ring_0 k,ring_0 k))
      (\(a1,a2).
          ph(ring_mul (adele_ring k) t
               (ring_add (adele_ring k)
                  (ring_mul (adele_ring k) (adele_map k a1) (gx$1$1))
                  (ring_mul (adele_ring k) (adele_map k a2) (gx$2$1))),
             ring_mul (adele_ring k) t
               (ring_add (adele_ring k)
                  (ring_mul (adele_ring k) (adele_map k a1) (gx$1$2))
                  (ring_mul (adele_ring k) (adele_map k a2) (gx$2$2)))))`;;

let cbd_rs_eis = new_definition
 `cbd_rs_eis (k:A ring)
     (mi:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
     (dom:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)
     (ph:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))#
         (((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)
     (et:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     (x:real) =
    \gx:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
       if gx IN group_carrier(general_linear_group(adele_ring k))
       then Cx(idele_norm k (ring_matrix_det (adele_ring k) gx) rpow x) *
            measure_integral (restrict_measure mi dom)
              (\t. cbd_rs_theta k ph t gx * et t *
                   Cx(idele_norm k t rpow (&2 * x)))
       else Cx(&0)`;;

the_interface := cbd_rs_defs_saved_interface;;
