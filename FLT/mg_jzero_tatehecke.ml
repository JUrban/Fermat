(* ========================================================================= *)
(* The Hecke algebra on the rational Tate module of an abelian group with a  *)
(* hecke_alg action, and the rank two predicate with cyclotomic              *)
(* determinants.                                                             *)
(*                                                                           *)
(* They are the twins for J_0 (hecke_alg, the polynomial ring on the primes) *)
(* of the definitions for J_1 in FLT/jonetatecomm.ml (hecke_alg_one,         *)
(* with diamond generators): tate_hecke_rep_one, rational_hecke_rep_one,     *)
(* rational_hecke_algebra_one, rational_rank_two_nebentypus_of and           *)
(* rational_rank_two_nebentypus, with the same shapes, so that the texts on  *)
(* J_0 read as those on J_1. The rational Tate module is                     *)
(* rational_tate_module of FLT/curvetatepair.ml (sequences), its             *)
(* Galois action rational_galois_rep; the actions are componentwise.         *)
(*                                                                           *)
(* No theorems.                                                              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/heckedata.ml";;
type_invention_error := false;;
needs "FLT/curvetatepair.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/galrep.ml";;

let mg_jzero_tatehecke_saved_interface = !the_interface;;
let mg_jzero_tatehecke_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* tate_hecke_rep: the action of t in hecke_alg on the Tate module,          *)
(* componentwise.                                                            *)
(* ------------------------------------------------------------------------- *)

let tate_hecke_rep = new_definition
 `tate_hecke_rep (e:((num->num)->int)->A->A) (t:(num->num)->int) =
        \(x:num->A) (n:num). e t (x n)`;;

(* ------------------------------------------------------------------------- *)
(* rational_hecke_rep: its base change to the rational Tate module, again    *)
(* componentwise.                                                            *)
(* ------------------------------------------------------------------------- *)

let rational_hecke_rep = new_definition
 `rational_hecke_rep (e:((num->num)->int)->A->A) (t:(num->num)->int) =
        \(y:num->A) (n:num). e t (y n)`;;

(* ------------------------------------------------------------------------- *)
(* rational_hecke_algebra: the subalgebra of endomorphisms of the rational   *)
(* Tate module adjoined by the range.                                        *)
(* ------------------------------------------------------------------------- *)

let rational_hecke_algebra = new_definition
 `rational_hecke_algebra (gp:A group) (p:num)
                         (e:((num->num)->int)->A->A) =
        cohcarrier_heckedata_op_subalgebra (padic_number_field p)
         (rational_tate_module gp p) (ring_carrier hecke_alg)
         (rational_hecke_rep e)`;;

(* ------------------------------------------------------------------------- *)
(* rational_rank_two_cyclotomic_of: a basis {b0,b1} of the rational Tate     *)
(* module over the rational Hecke algebra in which every Frobenius at a      *)
(* prime q not dividing N * p has determinant q.                             *)
(* ------------------------------------------------------------------------- *)

let rational_rank_two_cyclotomic_of = new_definition
 `rational_rank_two_cyclotomic_of (k:K ring,l:L ring) (hk:K->L) (N:num)
    (p:num) (gp:A group) (e:((num->num)->int)->A->A)
    (act:(L->L)->A->A) <=>
        ?b0 b1.
          ~(b0 = b1) /\
          module_basis (rational_hecke_algebra gp p e)
           (FST(rational_tate_module gp p),(\t (y:num->A). t y)) {b0,b1} /\
          !q. prime q /\ ~(q divides N * p)
              ==> !v m. valuation_lies_over l (v,m) q
                  ==> !s. s IN group_carrier(galois_group(k,l) hk) /\
                          is_frobenius_at (k,l) hk (v,m) q s
                          ==> !a b c d.
                               a IN ring_carrier
                                     (rational_hecke_algebra gp p e) /\
                               b IN ring_carrier
                                     (rational_hecke_algebra gp p e) /\
                               c IN ring_carrier
                                     (rational_hecke_algebra gp p e) /\
                               d IN ring_carrier
                                     (rational_hecke_algebra gp p e) /\
                               rational_galois_rep act s b0 =
                               group_mul (FST(rational_tate_module gp p))
                                (a b0) (c b1) /\
                               rational_galois_rep act s b1 =
                               group_mul (FST(rational_tate_module gp p))
                                (b b0) (d b1)
                               ==> ring_sub (rational_hecke_algebra gp p e)
                                    (ring_mul (rational_hecke_algebra gp p e)
                                       a d)
                                    (ring_mul (rational_hecke_algebra gp p e)
                                       b c) =
                                   ring_of_num
                                    (rational_hecke_algebra gp p e) q`;;

(* ------------------------------------------------------------------------- *)
(* rational_rank_two_cyclotomic: the same for jzero with its Galois          *)
(* action.                                                                   *)
(* ------------------------------------------------------------------------- *)

let rational_rank_two_cyclotomic = new_definition
 `rational_rank_two_cyclotomic (k:B ring) (h:real->B) (M:num) (p:num) e =
        rational_rank_two_cyclotomic_of (rational_field,k) h M p
         (jzero k h M) e
         (\sg. IMAGE (frag_extend (frag_of o
                       IMAGE (laurent_coeffmap (k,k) sg))))`;;

the_interface := mg_jzero_tatehecke_saved_interface;;
type_invention_error := mg_jzero_tatehecke_saved_tie;;
