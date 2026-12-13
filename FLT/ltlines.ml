(* ========================================================================= *)
(* Langlands-Tunnell at 3: the output expected of the two cyclic descents    *)
(* with the type at infinity (one definition, no theorem).                   *)
(*                                                                           *)
(* Notation of this header: QQ = rational_field, OQ = ring_of_integers QQ,   *)
(* (p) = ideal_generated OQ {&p}, G = group_carrier(general_linear_group     *)
(* (adele_ring QQ)), CC = centre_cut_siegel_set QQ (&1 / &2) (&1) (&1 / &2)  *)
(* (&2), chi3 = \n. Cx(real_of_int(chi_neg_three n)).                        *)
(*                                                                           *)
(* lt_descent_star L e                                                       *)
(*     The output expected of the two cyclic descents with the type at       *)
(*     infinity, for a number field L and e from its Galois group to         *)
(*     GL2(F3): lt_descent_pair L e (FLT/lthltreduction.ml) without its      *)
(*     clause on the central character, and with the holomorphic weight one  *)
(*     realizations of the two members (c = 1 and c = chi3) replaced by      *)
(*       arch_occurs_in_class_of Qr (general_siegel_domain Qr) (Nr,ar,br) P  *)
(*     (FLT/archoccurs.ml: some complex eigensystem that agrees with         *)
(*     (Nr,ar,br) away from a finite set has a continuous smooth cuspidal    *)
(*     realization phi of its raw central normalization, at the production   *)
(*     pins of the general Siegel domain, with P phi), where P phi says: at  *)
(*     every real place w of Qr = subfield_generated real_ring {}, phi has   *)
(*     weight wt, is smooth (arch_smooth_at) and has Casimir eigenvalue 1/4; *)
(*     wt is 0, 1 or -1 and may depend on the member. (In the definition the *)
(*     function phi is called f: phi is a constant of Library/pocklington.)  *)
(*                                                                           *)
(* lt_descent_star has the type variable of L. FLT/ltlinesproof.ml proves    *)
(* that lt_descent_star L e implies lt_weight_one_form_pair L e for L, e as  *)
(* in the pinning theorem.                                                   *)
(*                                                                           *)
(* The file needs FLT/mf_forms.ml, FLT/ltgalois.ml (lt_quat_h,               *)
(* lt_lift_trace_seed, lt_iota, lt_rat_prime, chi_neg_three),                *)
(* FLT/dirichletidele.ml and FLT/archoccurs.ml (arch_occurs_in_class_of;     *)
(* it loads FLT/cusprealization.ml, FLT/archadelic.ml and                    *)
(* FLT/eigensystem.ml). It sets its own numeral priorities after the needs   *)
(* lines and restores the interface at the end.                              *)
(* ========================================================================= *)

needs "FLT/mf_forms.ml";;
needs "FLT/ltgalois.ml";;
needs "FLT/dirichletidele.ml";;
needs "FLT/archoccurs.ml";;

let ltlines_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The output expected of the two cyclic descents with the type at infinity. *)
(* The first two conjuncts and the clause that joins (ar,br) to (c p * a,b)  *)
(* through lt_rat_prime are those of lt_descent_pair                         *)
(* (FLT/lthltreduction.ml), letter for letter.                               *)
(* ------------------------------------------------------------------------- *)

let lt_descent_star = new_definition
 `lt_descent_star (L:A ring) (e:(A->A)->int^2^2) <=>
        let Q0 = subfield_generated L {} in
        let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
        let Qr = subfield_generated real_ring {} in
        ?N a b.
          hecke_eigensystem Q0 complex_ring (N,a,b) /\
          agrees_away_from_finite K6
            (formal_base_change (Q0,K6) I complex_ring (N,a,b))
            (eigensystem_map lt_iota
               (lt_lift_trace_seed L e (lt_quat_h L e))) /\
          (!c. c = (\p:num. Cx(&1)) \/
               c = (\p. Cx(real_of_int(chi_neg_three p)))
               ==> ?Nr ar br s0 (wt:int).
                     hecke_eigensystem Qr complex_ring (Nr,ar,br) /\
                     FINITE s0 /\
                     (!p. prime p /\ ~(p IN s0)
                          ==> ar(lt_rat_prime real_ring p) =
                              c p * a(lt_rat_prime L p) /\
                              br(lt_rat_prime real_ring p) =
                              b(lt_rat_prime L p)) /\
                     (wt = &0 \/ wt = &1 \/ wt = -- &1) /\
                     arch_occurs_in_class_of Qr (general_siegel_domain Qr)
                       (Nr,ar,br)
                       (\f. !w. w IN real_infinite_places Qr
                                ==> has_arch_character_at0 Qr w
                                      (arch_weight_char_real wt) f /\
                                    arch_smooth_at Qr w f /\
                                    !g. g IN group_carrier
                                              (general_linear_group
                                                (adele_ring Qr))
                                        ==> arch_casimir_real Qr w f g =
                                            Cx(&1 / &4) * f g))`;;

the_interface := ltlines_saved_interface;;
