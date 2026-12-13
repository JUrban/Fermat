(* ========================================================================= *)
(* Modular-form notions: the four MF predicates beside the six               *)
(* elliptic-curve notions of FLT/ecnotions.ml, stated over the MF constants  *)
(* gamma0_normalized_eigenform (FLT/mf_heckealgeigen.ml) and qcoefficient    *)
(* (Multivariate/periodic_holomorphic.ml) and ANT's ring_of_integers         *)
(* (ANT/numfield.ml). Definitions only.                                      *)
(*                                                                           *)
(* ec_modular_model_of_level w N: some normalized eigenform f of weight 2    *)
(* and level N has qcoefficient (&1) f p = ec_ap w p (the trace a_p of w) at *)
(* every good prime p of the model w (ec_good_prime_for) not dividing N.     *)
(* ec_modular_exact_conductor w: w is modular of a level N > 0 that is       *)
(* squarefree and divisible by exactly the primes dividing the               *)
(* discriminant of w.                                                        *)
(* ec_residually_modular_of_level w p M: for some normalized eigenform f of  *)
(* weight 2 and level M and some maximal ideal m of the algebraic integers   *)
(* ring_of_integers complex_ring containing p, the coefficient of f at       *)
(* every good prime l of w not dividing M and different from p is an         *)
(* algebraic integer congruent to ec_ap w l modulo m.                        *)
(* frey_modular_rep_of_level (a,b,c,p) N: the same congruence at level N     *)
(* for the integral Frey model frey_curve_int (a,b,c,p)                      *)
(* (Elliptic/freypkg.ml).                                                    *)
(* ========================================================================= *)

needs "Elliptic/freypkg.ml";;
needs "ANT/numfield.ml";;
needs "FLT/ecnotions.ml";;
needs "FLT/mf_heckealgeigen.ml";;

let ec_modular_model_of_level = new_definition
 `ec_modular_model_of_level (w:int#int#int#int#int) N <=>
        ?f. gamma0_normalized_eigenform N 2 f /\
            !p. prime p /\ ec_good_prime_for w p /\ ~(p divides N)
                ==> qcoefficient (&1) f p = Cx(real_of_int(ec_ap w p))`;;

let ec_modular_exact_conductor = new_definition
 `ec_modular_exact_conductor (w:int#int#int#int#int) <=>
        ?N. 0 < N /\ squarefree N /\
            (!q. prime q
                 ==> (q divides N <=>
                      (&q:int) divides ec_disc(integer_ring,w))) /\
            ec_modular_model_of_level w N`;;

let ec_residually_modular_of_level = new_definition
 `ec_residually_modular_of_level (w:int#int#int#int#int) p M <=>
        ?f m. gamma0_normalized_eigenform M 2 f /\
              maximal_ideal (ring_of_integers complex_ring) m /\ Cx(&p) IN m /\
              !l. prime l /\ ec_good_prime_for w l /\ ~(l divides M) /\
                  ~(l = p)
                  ==> qcoefficient (&1) f l IN
                      ring_carrier(ring_of_integers complex_ring) /\
                      ring_sub (ring_of_integers complex_ring)
                          (qcoefficient (&1) f l)
                               (Cx(real_of_int(ec_ap w l))) IN m`;;

let frey_modular_rep_of_level = new_definition
 `frey_modular_rep_of_level (a:int,b:int,c:int,p:num) N <=>
        ?f m. gamma0_normalized_eigenform N 2 f /\
              maximal_ideal (ring_of_integers complex_ring) m /\ Cx(&p) IN m /\
              !l. prime l /\ ec_good_prime_for (frey_curve_int(a,b,c,p)) l /\
                  ~(l divides N) /\ ~(l = p)
                  ==> qcoefficient (&1) f l IN
                      ring_carrier(ring_of_integers complex_ring) /\
                      ring_sub (ring_of_integers complex_ring)
                          (qcoefficient (&1) f l)
                        (Cx(real_of_int(ec_ap (frey_curve_int(a,b,c,p)) l)))
                      IN m`;;
