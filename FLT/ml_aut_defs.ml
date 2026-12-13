(* ========================================================================= *)
(* Modularity lifting, the automorphic side: definitions. Systems of Hecke   *)
(* eigenvalues in H^1 of the congruence subgroups Gamma_H(M) with constant   *)
(* coefficients (cohcarrier_h1) and with coefficients in a module of         *)
(* GL2(Z/m) (hcoh_h1_space), in eigenvector form. The files                  *)
(* FLT/ml_aut_*.ml state and prove the automorphic statements of the         *)
(* modularity lifting theorems in these notions.                             *)
(*                                                                           *)
(*   ml_h1_eigen, ml_h1_eigen_dia: a system th : num+int -> K (INL l the     *)
(*   value of T_l, INR d the value of the diamond of d, as in iaavoid.ml)    *)
(*   occurs in H^1(Gamma_H(M), k) outside the set sp.                        *)
(*                                                                           *)
(*   ml_non_eisenstein, ml_aux_prime: the two conditions on a system that    *)
(*   the statements take (a prime l = 1 mod m0 with th(T_l) <> l + 1, for    *)
(*   every m0; a prime r >= 5, not 1 mod p, with th(T_r) <> 0 or r not -1    *)
(*   mod p: the second is only a condition at p = 3).                        *)
(*                                                                           *)
(*   ml_red_act, ml_coeff_module, ml_h1_coeff, ml_hecke_coeff,               *)
(*   ml_coeff_eigen: coefficients in a module of GL2(Z/m), the Hecke         *)
(*   operator T_l twisted by diag(l,1) (the convention of                    *)
(*   HCOH_H1_C_TOP_COMMUTE and HCOH_SHAPIRO_IND_KER_UNITS_LINEAR), and the   *)
(*   occurrence of a system in it.                                           *)
(*                                                                           *)
(*   ml_theta_int: a system given by integers (for a curve: ec_ap w). The    *)
(*   notion "the system is that of an eigenform of level M modulo a prime    *)
(*   over p" (ml_res_modular) is in ml_aut_modular_defs.ml: it needs the     *)
(*   modular forms files, which the cohomological files do not load.         *)
(* ========================================================================= *)

needs "FLT/heckeinst.ml";;
needs "FLT/cohshapiroind.ml";;
needs "FLT/cohdclasscomm.ml";;

let ml_aut_defs_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Systems of eigenvalues in H^1 with constant coefficients.                 *)
(* ------------------------------------------------------------------------- *)

let ml_h1_eigen = new_definition
 `ml_h1_eigen M (H:int->bool) (k:K ring) (sp:num->bool)
              (th:num+int->K) <=>
        ?x. x IN group_carrier(FST(cohcarrier_h1 M H (ring_module k))) /\
            ~(x = group_id(FST(cohcarrier_h1 M H (ring_module k)))) /\
            !l. prime l /\ ~(l IN sp) /\ ~(l divides M)
                ==> cohcarrier_hecke_t M H l (ring_module k) x =
                    SND(cohcarrier_h1 M H (ring_module k)) (th(INL l)) x`;;

let ml_non_eisenstein = new_definition
 `ml_non_eisenstein (k:K ring) (sp:num->bool) (th:num+int->K) <=>
        !m0. ~(m0 = 0)
             ==> ?l. prime l /\ ~(l IN sp) /\ (l == 1) (mod m0) /\
                     ~(th(INL l) = ring_of_num k (l + 1))`;;

let ml_aux_prime = new_definition
 `ml_aux_prime p (k:K ring) (sp:num->bool) (th:num+int->K) <=>
        ?r. prime r /\ 5 <= r /\ ~(r IN sp) /\ ~((r == 1) (mod p)) /\
            (~(th(INL r) = ring_0 k) \/ ~(p divides (r + 1)))`;;

(* ------------------------------------------------------------------------- *)
(* Coefficients in a module of GL2(Z/m): a module vm over r with an action   *)
(* rho of the matrices over integer_mod_ring m; a level group acts through   *)
(* the reduction of its matrices; T_l is hcoh_h1 for the correspondence of   *)
(* cohcarrier_conj_upper l twisted by the action of diag(l,1).               *)
(* ------------------------------------------------------------------------- *)

let ml_red_act = new_definition
 `ml_red_act m (rho:int^2^2->B->B) =
        \s:int^2^2.
          rho (ring_matrix_map (ring_of_int (integer_mod_ring m)) s)`;;

let ml_coeff_module = new_definition
 `ml_coeff_module (r:A ring) m (vm:B group#(A->B->B)) (rho:int^2^2->B->B) <=>
        group_module r (general_linear_group (integer_mod_ring m)) vm rho`;;

let ml_h1_coeff = new_definition
 `ml_h1_coeff N (H:int->bool) m (vm:B group#(A->B->B)) (rho:int^2^2->B->B) =
        hcoh_h1_space
         (subgroup_generated (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N H))
         vm (ml_red_act m rho)`;;

let ml_hecke_coeff = new_definition
 `ml_hecke_coeff N (H:int->bool) m (vm:B group#(A->B->B))
                 (rho:int^2^2->B->B) l =
        hcoh_h1
         (subgroup_generated (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N H))
         (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
         (hcoh_c_top l) vm (ml_red_act m rho)
         (rho (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)))`;;

let ml_coeff_eigen = new_definition
 `ml_coeff_eigen N (H:int->bool) m (vm:B group#(A->B->B))
                 (rho:int^2^2->B->B) (sp:num->bool) (th:num+int->A) <=>
        ?x. x IN group_carrier(FST(ml_h1_coeff N H m vm rho)) /\
            ~(x = group_id(FST(ml_h1_coeff N H m vm rho))) /\
            !l. prime l /\ ~(l IN sp) /\ ~(l divides N * m)
                ==> ml_hecke_coeff N H m vm rho l x =
                    SND(ml_h1_coeff N H m vm rho) (th(INL l)) x`;;

(* ------------------------------------------------------------------------- *)
(* Systems given by integers: th(T_l) = c l, trivial diamonds. The system   *)
(* of an elliptic curve w is ml_theta_int k (ec_ap w).                       *)
(* ------------------------------------------------------------------------- *)

let ml_theta_int = new_definition
 `ml_theta_int (k:K ring) (c:num->int) =
        \t:num+int. if ?l. t = INL l then ring_of_int k (c (OUTL t))
                    else ring_1 k`;;

the_interface := ml_aut_defs_saved_interface;;
