(* ========================================================================= *)
(* Cuspidal realizations of Hecke eigensystems and their pins: the image of  *)
(* an eigensystem under a map of rings, the raw central normalization,       *)
(* smooth cuspidal realizations at pins, the production pins (general        *)
(* domain d) and the general pins, the general Siegel domain, and            *)
(* arithmetic genuine and bounded genuine cuspidal realizability.            *)
(* Definitions only. HOL has no Haar constant (haar_measure is a             *)
(* predicate): the pins sets range over ANY Haar measure of GL2(A_k) and     *)
(* ANY additive Haar measure of A_k, and realizability holds at EVERY pins   *)
(* of the set, as these uses are scale invariant. adelic_box k w needs a     *)
(* Z-basis w of the integers: the pins sets range over every such w, so the  *)
(* statements hold for every w.                                              *)
(* ========================================================================= *)

needs "FLT/automorphic.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/adelic_box.ml";;
needs "FLT/siegelsets.ml";;
needs "FLT/adelicfourier.ml";;
needs "FLT/idele_content.ml";;
needs "ANT/ideal_norm.ml";;

(* ------------------------------------------------------------------------- *)
(* The image of an eigensystem under a map i of the value rings.             *)
(* ------------------------------------------------------------------------- *)

let eigensystem_map = new_definition
 `eigensystem_map (i:R->S) (N:A->bool,a:(A->bool)->R,b:(A->bool)->R) =
        N,(\P. i(a P)),(\P. i(b P))`;;

(* ------------------------------------------------------------------------- *)
(* The raw central normalization of a complex eigensystem: b P is divided by *)
(* the absolute norm of P, level and a unchanged.                            *)
(* ------------------------------------------------------------------------- *)

let to_raw_central = new_definition
 `to_raw_central (k:A ring)
        (N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex) =
        N,a,(\P. inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P)`;;

(* ------------------------------------------------------------------------- *)
(* A smooth cuspidal realization of a complex eigensystem at the pins        *)
(* (m,d,z,u,gen,n) (the measure on GL2(A_k), the domain, the central         *)
(* ideles, the level subgroups, the Hecke generators and the measure on      *)
(* A_k): f is a nonzero cusp form for m, d, z, the central character xi and  *)
(* n, smooth under the finite-adelic part of GL2(A_k), invariant under the   *)
(* level u N, and outside the finite set s of primes a Hecke coset           *)
(* eigenfunction with eigenvalue a P (N(P) + 1 cosets of u N (gen P) u N)    *)
(* on which the scalar det(gen P) acts by b P.                               *)
(* ------------------------------------------------------------------------- *)

let smooth_cusp_realization_at = new_definition
 `smooth_cusp_realization_at (k:A ring) (m,d,z,u,gen,n)
        (N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex)
        (f,xi,s:(A->bool)->bool) <=>
        (?g. g IN group_carrier(general_linear_group(adele_ring k)) /\
             ~(f g = Cx(&0))) /\
        (!x y. x IN z /\ y IN z
               ==> xi(ring_mul (adele_ring k) x y) = xi x * xi y) /\
        (!x. x IN z ==> ~(xi x = Cx(&0))) /\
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
        (!g x. g IN group_carrier(general_linear_group(adele_ring k)) /\
               x IN u N
               ==> f(ring_matrix_mul (adele_ring k) g x) = f g) /\
        FINITE s /\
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
                   b P * f g)`;;

(* ------------------------------------------------------------------------- *)
(* The production pins with domain d: the set of all pins (m,d,z,u,gen,n)    *)
(* with m ANY Haar measure on GL2(A_k), z all ideles, u N the level-one      *)
(* subgroup of level N meet the finite-adelic part, gen the Hecke            *)
(* generators, and n ANY additive Haar measure h of A_k conditioned on the   *)
(* box of ANY Z-basis w of the integers of k.                                *)
(* ------------------------------------------------------------------------- *)

let production_pins = new_definition
 `production_pins (k:A ring)
        (d:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
        (m:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           measure_space,d',z,u,gen,n) <=>
        haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m /\
        d' = d /\
        z = {x | ring_unit (adele_ring k) x} /\
        u = (\N. adelic_level_one k N INTER
                 {g | g IN group_carrier(general_linear_group(adele_ring k)) /\
                      ((lambda i j. FST(g$i$j)):((A->complex)->complex)^2^2) =
                      ring_mat2 (ring_1(infinite_adele_ring k))
                                (ring_0(infinite_adele_ring k))
                                (ring_0(infinite_adele_ring k))
                                (ring_1(infinite_adele_ring k))}) /\
        gen = hecke_generator k /\
        ?h w. haar_measure (ring_additive_group(adele_ring k))
                (adele_topology k) h /\
              free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                (extension_degree (subfield_generated k {},k) I) w /\
              n = measure_scale (inv(measure_value h (adelic_box k w)))
                    (restrict_measure h (adelic_box k w))`;;

(* ------------------------------------------------------------------------- *)
(* The general Siegel domain: the right translates of the centre-cut Siegel  *)
(* set with c = 1/2, u = 1, d1 = 1/2, d2 = 2 by diag(delta,1), delta over a  *)
(* system of finite ideles (containing 1) representing the ideal classes     *)
(* modulo squares, picked by choice.                                         *)
(* ------------------------------------------------------------------------- *)

let general_siegel_domain = new_definition
 `general_siegel_domain (k:A ring) =
        UNIONS
         (IMAGE
          (\x. IMAGE (\g. ring_matrix_mul (adele_ring k) g x)
                 (centre_cut_siegel_set k (&1 / &2) (&1) (&1 / &2) (&2)))
          (IMAGE (\e. ring_mat2 (ring_1(infinite_adele_ring k),e)
                                    (ring_0(adele_ring k))
                                    (ring_0(adele_ring k))
                                    (ring_1(adele_ring k)))
                (@t. FINITE t /\
                     ring_1(finite_adele_ring(ring_of_integers k)) IN t /\
                     (!e. e IN t
                          ==> ring_unit (finite_adele_ring(ring_of_integers k))
                                e) /\
                     (!e. ring_unit (finite_adele_ring(ring_of_integers k)) e
                          ==> ?e'. e' IN t /\
                                   ?x c. x IN ring_carrier k /\
                                         ~(x = ring_0 k) /\
                                         c IN group_carrier
                                               (divisor_group
                                                 (ring_of_integers k)) /\
                                         finite_idele_content
                                           (ring_of_integers k) e =
                                         group_mul
                                          (divisor_group(ring_of_integers k))
                                          (finite_idele_content
                                            (ring_of_integers k) e')
                                          (group_mul
                                           (divisor_group(ring_of_integers k))
                                           (principal_divisor
                                             (ring_of_integers k,k) I x)
                                           (group_pow
                                             (divisor_group
                                               (ring_of_integers k)) c 2))) /\
                     (!e e'. e IN t /\ e' IN t /\
                             (?x c. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                                    c IN group_carrier
                                          (divisor_group
                                            (ring_of_integers k)) /\
                                    finite_idele_content
                                      (ring_of_integers k) e =
                                    group_mul
                                     (divisor_group(ring_of_integers k))
                                     (finite_idele_content
                                       (ring_of_integers k) e')
                                     (group_mul
                                      (divisor_group(ring_of_integers k))
                                      (principal_divisor
                                        (ring_of_integers k,k) I x)
                                      (group_pow
                                        (divisor_group(ring_of_integers k))
                                        c 2)))
                             ==> e = e'))))`;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic bounded genuine cuspidal realizability (at the standard        *)
(* additive character of A_k, the character of every use): moreover the      *)
(* realization is bounded on the finite unions of translates of centre-cut   *)
(* Siegel sets, its Whittaker integrands are integrable and its Whittaker    *)
(* coefficients over k are absolutely summable.                              *)
(* ------------------------------------------------------------------------- *)

let arith_bounded_genuine_cusp_realizable = new_definition
 `arith_bounded_genuine_cusp_realizable (k:A ring) ps
        (N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex) <=>
        !m d z u gen n.
          (m,d,z,u,gen,n) IN ps
          ==> ?f xi s.
                smooth_cusp_realization_at k (m,d,z,u,gen,n)
                  (to_raw_central k (N,a,b)) (f,xi,s) /\
                continuous_map
                  (general_linear_topology (adele_ring k) (adele_topology k),
                   euclidean) f /\
                (!c u' d1 d2 t.
                   FINITE t /\
                   t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
                   &0 < c /\ &0 < d1
                   ==> ?C. !g. g IN
                               UNIONS
                                {IMAGE (\g. ring_matrix_mul (adele_ring k) g x)
                                   (centre_cut_siegel_set k c u' d1 d2) |
                                 x IN t}
                               ==> norm(f g) <= C) /\
                (!alpha g.
                   alpha IN ring_carrier k /\
                   g IN group_carrier(general_linear_group(adele_ring k))
                   ==> measure_integrable n
                         (\x. f(ring_matrix_mul (adele_ring k)
                                 (ring_mat2 (ring_1(adele_ring k)) x
                                    (ring_0(adele_ring k))
                                    (ring_1(adele_ring k))) g) *
                              standard_adelic_character k
                                (ring_neg (adele_ring k)
                                  (ring_mul (adele_ring k)
                                     (adele_map k alpha) x)))) /\
                (!g. g IN group_carrier(general_linear_group(adele_ring k))
                     ==> ?B. !t. FINITE t /\ t SUBSET ring_carrier k
                                 ==> sum t
                                       (\alpha.
                                          norm(whittaker_coefficient
                                                (adele_ring k) n
                                                (standard_adelic_character k)
                                                f (adele_map k alpha) g))
                                     <= B)`;;
