(* ========================================================================= *)
(* Modularity lifting, the automorphic side: the definition that needs       *)
(* modular forms.                                                            *)
(*                                                                           *)
(*   ml_res_modular p M sp c: there is a normalized eigenform of weight 2    *)
(*   on Gamma_0(M) whose coefficients at the primes l outside sp not         *)
(*   dividing M are congruent to the integers c l modulo a maximal ideal     *)
(*   over p of the ring of algebraic integers.                               *)
(*   ec_residually_modular_of_level w p M is the case c = ec_ap w, sp = the  *)
(*   bad primes of w and p.                                                  *)
(* ========================================================================= *)

needs "FLT/ml_aut_defs.ml";;
needs "FLT/mf_heckealgeigen.ml";;
needs "Multivariate/complex_ring.ml";;
needs "ANT/numfield.ml";;

let ml_aut_modular_defs_saved_interface = !the_interface;;
prioritize_num();;

let ml_res_modular = new_definition
 `ml_res_modular p M (sp:num->bool) (c:num->int) <=>
        ?f m. gamma0_normalized_eigenform M 2 f /\
              maximal_ideal (ring_of_integers complex_ring) m /\
              Cx(&p) IN m /\
              !l. prime l /\ ~(l IN sp) /\ ~(l divides M)
                  ==> qcoefficient (&1) f l IN
                      ring_carrier(ring_of_integers complex_ring) /\
                      ring_sub (ring_of_integers complex_ring)
                               (qcoefficient (&1) f l)
                               (Cx(real_of_int(c l))) IN m`;;


the_interface := ml_aut_modular_defs_saved_interface;;
