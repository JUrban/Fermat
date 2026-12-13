(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the          *)
(* concrete theta kernel datum: the families of local Schwartz functions     *)
(* and Gaussian parameters on which the Weil representations of              *)
(* FLT/weildatum.ml act place by place, as the tuple (S,act,ev,eps,v0,       *)
(* N,s0) for theta_kernel_datum of FLT/thetadatum.ml (twenty-two             *)
(* definitions, no theorem).                                                 *)
(*                                                                           *)
(* Setting: k and m number fields on one type A, m of degree 2 over k (the   *)
(* inclusion is I), k without real embedding, chi a Hecke character of m.    *)
(* An adele has the infinite part FST (a function on the complex embeddings) *)
(* and the finite part SND (a function on the primes). P is a nonzero prime  *)
(* of the integers of k, v an infinite place of k (an element of             *)
(* infinite_places k: all complex here).                                     *)
(*                                                                           *)
(* The type of the vectors is X = Par # Fam:                                 *)
(*   Par = (A->real)->complex#real#real: v |-> the parameter (b,al,be) of    *)
(*     the Gaussian weil_arch_gauss (&1) (b,al,be) at the place v;           *)
(*   Fam = (A->bool)->(F->complex), F the type of the elements of a          *)
(*     completion fibre: P |-> a function on completion_fibre (k,m) I P.     *)
(* Only the values at the places and at the nonzero primes have a meaning;   *)
(* the action leaves all other values as they are, so that equalities in X   *)
(* hold without conditions on them.                                          *)
(*                                                                           *)
(* The finite places.                                                        *)
(* theta_weil_unif k P                                                       *)
(*     The element w of the completion of k at P with diag(w,1), embedded at *)
(*     P, equal to hecke_generator k P (a uniformizer; the component at P of *)
(*     uniformizer_idele k P).                                               *)
(* theta_weil_measure (k,m) P                                                *)
(*     A Haar measure of the completion fibre at P, for the product          *)
(*     topology, that is self-dual (weil_selfdual); by choice.               *)
(* theta_weil_local (k,m) P                                                  *)
(*     The tuple D of weildatum.ml at P: the completion of k, the completion *)
(*     fibre of m, completion_fibre_hom, adic_completion_abs,                *)
(*     theta_weil_unif, standard_local_character, theta_weil_measure.        *)
(* theta_weil_ind (k,m) P, theta_weil_units (k,m) P, theta_weil_char (k,m)   *)
(* chi P                                                                     *)
(*     The indicator of the integers weil_ball D 0 of the fibre; the units   *)
(*     of these integers; the function inv(semilocal_character (k,m) I chi   *)
(*     P) on the units and 0 elsewhere.                                      *)
(* theta_weil_act_at (k,m) P (g,h) f                                         *)
(*     weil_pair D applied to the components at P of a pair: the matrix      *)
(*     ring_matrix_map (\a. SND a P) g and semilocal_idele (k,m) I P h.      *)
(* theta_weil_fam_act (k,m) p fam, theta_weil_fam_ev (k,m) fam x             *)
(*     The action on a family (theta_weil_act_at at every nonzero prime P;   *)
(*     fam P unchanged for every other P) and its value at an adele x of m:  *)
(*     the product over the nonzero primes P of fam P at the component       *)
(*     semilocal_idele (k,m) I P x.                                          *)
(* theta_weil_eps (k,m) z                                                    *)
(*     The product over the nonzero primes P of weil_eta D at SND z P.       *)
(*                                                                           *)
(* The infinite places.                                                      *)
(* theta_weil_emb1 (k,m) v, theta_weil_emb2 (k,m) v                          *)
(*     The two embeddings of m that extend infinite_place_embedding k v (the *)
(*     embedding of k chosen for the place v), in an order fixed by choice.  *)
(* theta_weil_par_act (k,m) (g,h) par, theta_weil_par_ev (k,m) par z         *)
(*     The action on the parameters (weil_arch_act at every place v, for the *)
(*     complex matrix of g at the embedding of v and the components of h at  *)
(*     the two embeddings; par v unchanged for every other v) and the value  *)
(*     at an infinite adele z of m: the product over the places v of the     *)
(*     Gaussian of par v at (z(emb1 v),z(emb2 v)).                           *)
(*                                                                           *)
(* The datum.                                                                *)
(* theta_weil_act (k,m) p (par,fam), theta_weil_ev (k,m) (par,fam) x         *)
(*     act and ev: componentwise, and the product of the two values.         *)
(* theta_weil_good (k,m), theta_weil_bad (k,m) chi                           *)
(*     The nonzero primes P over which m is unramified and at which          *)
(*     standard_local_character k P has level 0; s0: the nonzero primes that *)
(*     are not good or have a prime of m above them at which chi is          *)
(*     ramified.                                                             *)
(* theta_weil_space (k,m)                                                    *)
(*     S: the (par,fam) with al, be > 0 at every place, fam P in the         *)
(*     Schwartz-Bruhat space of the fibre (weil_schwartz D) for every        *)
(*     nonzero prime P, and fam P = theta_weil_ind (k,m) P for all but       *)
(*     finitely many nonzero primes P.                                       *)
(* theta_weil_exp (k,m) chi P, theta_weil_level (k,m) chi                    *)
(*     An exponent n, by choice, such that the vector theta_weil_char at P   *)
(*     is invariant, up to the factor chi, under the pairs (g,t) with g      *)
(*     integral, lower row congruent to (0,1) modulo the n-th power of the   *)
(*     prime, t a unit (it exists by WEIL_UNIT_VECTOR); N: the elements of   *)
(*     the integers of k that lie in the power P^n for every P in s0 (the    *)
(*     intersection, which is the product, of these powers).                 *)
(* theta_weil_vector (k,m) chi                                               *)
(*     v0: the parameter (0,1,1) at every place, theta_weil_char at the      *)
(*     primes of s0, theta_weil_ind at all other primes.                     *)
(*                                                                           *)
(* The theorem that (theta_weil_space (k,m),theta_weil_act (k,m),            *)
(* theta_weil_ev (k,m),theta_weil_eps (k,m),theta_weil_vector (k,m) chi,     *)
(* theta_weil_level (k,m) chi,theta_weil_bad (k,m) chi) is a                 *)
(* theta_kernel_datum (k,m) chi is in the files that need this one.          *)
(* Loading: the six needs lines below in this order, each with               *)
(* type_invention_error off; the file sets its numeral priorities and        *)
(* restores the interface and the flag at its end.                           *)
(* ========================================================================= *)

let thetakernel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetadatum.ml";;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := false;;
needs "FLT/infinite_adele_mixed.ml";;
type_invention_error := false;;
needs "FLT/semilocal_ideles.ml";;
type_invention_error := false;;
needs "FLT/adelic_height.ml";;
type_invention_error := false;;
needs "FLT/tatelocal_conductor.ml";;
type_invention_error := thetakernel_saved_tie;;

let thetakernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The datum of the Weil representation at a prime.                          *)
(* ------------------------------------------------------------------------- *)

let theta_weil_unif = new_definition
 `theta_weil_unif (k:A ring) P =
        @w. w IN ring_carrier
                  (fraction_ring
                     (adic_completion_ring (ring_of_integers k) P)) /\
            finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) P
                 (ring_mat2 w
                    (ring_0(fraction_ring
                              (adic_completion_ring (ring_of_integers k) P)))
                    (ring_0(fraction_ring
                              (adic_completion_ring (ring_of_integers k) P)))
                    (ring_1(fraction_ring
                              (adic_completion_ring
                                 (ring_of_integers k) P))))) =
            hecke_generator k P`;;

let theta_weil_measure = new_definition
 `theta_weil_measure (k:A ring,m:A ring) P =
        @mu. haar_measure
               (ring_additive_group(completion_fibre (k,m) I P))
               (product_topology (prime_fibre (k,m) I P)
                  (\Q. adic_completion_field_topology
                         (ring_of_integers m) Q))
               mu /\
             weil_selfdual
               (fraction_ring(adic_completion_ring (ring_of_integers k) P),
                completion_fibre (k,m) I P,
                completion_fibre_hom (k,m) I P,
                adic_completion_abs (ring_of_integers k) P,
                theta_weil_unif k P,
                standard_local_character k P,
                mu)`;;

let theta_weil_local = new_definition
 `theta_weil_local (k:A ring,m:A ring) P =
        (fraction_ring(adic_completion_ring (ring_of_integers k) P),
         completion_fibre (k,m) I P,
         completion_fibre_hom (k,m) I P,
         adic_completion_abs (ring_of_integers k) P,
         theta_weil_unif k P,
         standard_local_character k P,
         theta_weil_measure (k,m) P)`;;

(* ------------------------------------------------------------------------- *)
(* The special vectors at a prime.                                           *)
(* ------------------------------------------------------------------------- *)

let theta_weil_ind = new_definition
 `theta_weil_ind (k:A ring,m:A ring) P =
        (\x. if x IN weil_ball (theta_weil_local (k,m) P) (&0)
             then Cx(&1) else Cx(&0))`;;

let theta_weil_units = new_definition
 `theta_weil_units (k:A ring,m:A ring) P =
        {x | x IN weil_ball (theta_weil_local (k,m) P) (&0) /\
             adic_completion_abs (ring_of_integers k) P
               (algebra_norm
                  (fraction_ring
                     (adic_completion_ring (ring_of_integers k) P),
                   completion_fibre (k,m) I P)
                  (completion_fibre_hom (k,m) I P) x) = &1}`;;

let theta_weil_char = new_definition
 `theta_weil_char (k:A ring,m:A ring) chi P =
        (\x. if x IN theta_weil_units (k,m) P
             then inv(semilocal_character (k,m) I chi P x) else Cx(&0))`;;

(* ------------------------------------------------------------------------- *)
(* The action on the families, their values, the quadratic character.        *)
(* ------------------------------------------------------------------------- *)

let theta_weil_act_at = new_definition
 `theta_weil_act_at (k:A ring,m:A ring) P
     (g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2,
      h:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) =
        weil_pair (theta_weil_local (k,m) P)
          (ring_matrix_map (\a. SND a P) g,semilocal_idele (k,m) I P h) f`;;

let theta_weil_fam_act = new_definition
 `theta_weil_fam_act (k:A ring,m:A ring) p
     (fam:(A->bool)->
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) =
        \P. if prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
            then theta_weil_act_at (k,m) P p (fam P)
            else fam P`;;

let theta_weil_fam_ev = new_definition
 `theta_weil_fam_ev (k:A ring,m:A ring)
     (fam:(A->bool)->
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     (x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
        cproduct {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})}
                 (\P. fam P (semilocal_idele (k,m) I P x))`;;

let theta_weil_eps = new_definition
 `theta_weil_eps (k:A ring,m:A ring)
     (z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
        cproduct {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})}
                 (\P. weil_eta (theta_weil_local (k,m) P) (SND z P))`;;

(* ------------------------------------------------------------------------- *)
(* The infinite places: the parameters of the Gaussians.                     *)
(* ------------------------------------------------------------------------- *)

let theta_weil_emb1 = new_definition
 `theta_weil_emb1 (k:A ring,m:A ring) (v:A->real) =
        @g. g IN ring_homomorphism_extensions (k,m,complex_ring)
                   (I,infinite_place_embedding k v)`;;

let theta_weil_emb2 = new_definition
 `theta_weil_emb2 (k:A ring,m:A ring) (v:A->real) =
        @g. g IN ring_homomorphism_extensions (k,m,complex_ring)
                   (I,infinite_place_embedding k v) /\
            ~(g = theta_weil_emb1 (k,m) v)`;;

let theta_weil_par_act = new_definition
 `theta_weil_par_act (k:A ring,m:A ring)
     (g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2,
      h:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (par:(A->real)->complex#real#real) =
        \v. if v IN infinite_places k
            then weil_arch_act
                   (ring_matrix_map
                      (\a. FST a (infinite_place_embedding k v)) g,
                    (FST h (theta_weil_emb1 (k,m) v),
                     FST h (theta_weil_emb2 (k,m) v)))
                   (par v)
            else par v`;;

let theta_weil_par_ev = new_definition
 `theta_weil_par_ev (k:A ring,m:A ring)
     (par:(A->real)->complex#real#real) (z:(A->complex)->complex) =
        cproduct (infinite_places k)
                 (\v. weil_arch_gauss (&1) (par v)
                        (z(theta_weil_emb1 (k,m) v),
                         z(theta_weil_emb2 (k,m) v)))`;;

(* ------------------------------------------------------------------------- *)
(* The datum: act, ev, the bad primes, S, the level, v0.                     *)
(* ------------------------------------------------------------------------- *)

let theta_weil_act = new_definition
 `theta_weil_act (k:A ring,m:A ring) p
     (par:(A->real)->complex#real#real,
      fam:(A->bool)->
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) =
        (theta_weil_par_act (k,m) p par,theta_weil_fam_act (k,m) p fam)`;;

let theta_weil_ev = new_definition
 `theta_weil_ev (k:A ring,m:A ring)
     (par:(A->real)->complex#real#real,
      fam:(A->bool)->
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     (x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
        theta_weil_par_ev (k,m) par (FST x) * theta_weil_fam_ev (k,m) fam x`;;

let theta_weil_good = new_definition
 `theta_weil_good (k:A ring,m:A ring) =
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             (!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
                  ==> ramification_index
                        (ring_of_integers k,ring_of_integers m) I Q = 1) /\
             additive_character_level
               (fraction_ring(adic_completion_ring (ring_of_integers k) P),
                adic_completion_abs (ring_of_integers k) P,
                theta_weil_unif k P)
               (standard_local_character k P) = &0}`;;

let theta_weil_bad = new_definition
 `theta_weil_bad (k:A ring,m:A ring) chi =
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN theta_weil_good (k,m) /\
               !Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
                   ==> hecke_unramified_at m chi Q)}`;;

let theta_weil_space = new_definition
 `theta_weil_space (k:A ring,m:A ring) =
        {(par:(A->real)->complex#real#real,
          fam:(A->bool)->
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) |
         (!v. v IN infinite_places k
              ==> &0 < FST(SND(par v)) /\ &0 < SND(SND(par v))) /\
         (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
              ==> weil_schwartz (theta_weil_local (k,m) P) (fam P)) /\
         FINITE {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ~(fam P = theta_weil_ind (k,m) P)}}`;;

let theta_weil_exp = new_definition
 `theta_weil_exp (k:A ring,m:A ring) chi P =
        @n. !(g:((num->A->bool)#(num->A->bool)->bool)^2^2) t.
              g IN group_carrier
                     (general_linear_group
                        (fraction_ring
                           (adic_completion_ring (ring_of_integers k) P))) /\
              (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                     ==> adic_completion_abs (ring_of_integers k) P (g$i$j)
                         <= &1) /\
              adic_completion_abs (ring_of_integers k) P (g$2$1) <=
              adic_completion_abs (ring_of_integers k) P
                (theta_weil_unif k P) pow n /\
              adic_completion_abs (ring_of_integers k) P
                (ring_sub
                   (fraction_ring
                      (adic_completion_ring (ring_of_integers k) P))
                   (g$2$2)
                   (ring_1(fraction_ring
                             (adic_completion_ring
                                (ring_of_integers k) P)))) <=
              adic_completion_abs (ring_of_integers k) P
                (theta_weil_unif k P) pow n /\
              t IN theta_weil_units (k,m) P /\
              ring_matrix_det
                (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                g =
              algebra_norm
                (fraction_ring(adic_completion_ring (ring_of_integers k) P),
                 completion_fibre (k,m) I P)
                (completion_fibre_hom (k,m) I P) t
              ==> (\x. semilocal_character (k,m) I chi P t *
                       weil_pair (theta_weil_local (k,m) P) (g,t)
                         (theta_weil_char (k,m) chi P) x) =
                  theta_weil_char (k,m) chi P`;;

let theta_weil_level = new_definition
 `theta_weil_level (k:A ring,m:A ring) chi =
        {x | x IN ring_carrier(ring_of_integers k) /\
             !P. P IN theta_weil_bad (k,m) chi
                 ==> x IN ideal_pow (ring_of_integers k) P
                            (theta_weil_exp (k,m) chi P)}`;;

let theta_weil_vector = new_definition
 `theta_weil_vector (k:A ring,m:A ring) chi =
        ((\v:A->real. (Cx(&0),(&1:real),(&1:real))),
         (\P. if P IN theta_weil_bad (k,m) chi
              then theta_weil_char (k,m) chi P
              else theta_weil_ind (k,m) P))`;;

the_interface := thetakernel_saved_interface;;
