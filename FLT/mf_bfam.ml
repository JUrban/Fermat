(* ========================================================================= *)
(* The level pairing family cusp_form_bfam (pairings on the parabolic        *)
(* classes at the levels Gamma_H(M), their corner restriction) from the      *)
(* theorem Q1b of FLT/ml_aut_pairing.ml.                                     *)
(*                                                                           *)
(* Parabolic classes, i_deg, j_deg, T_q and the diamonds are those of        *)
(* FLT/cohpairing.ml and its needs.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

needs "FLT/cohpairing.ml";;
needs "FLT/ml_aut_pairing.ml";;

(* ------------------------------------------------------------------------- *)
(* cusp_form_bfam0_block: perfect, T_q and diamond self-adjoint pairings on  *)
(* the parabolic classes at Gamma_0(M), with i_deg d and j_deg d' adjoint    *)
(* between levels (the property of Q1a, ML_TPAIR_Q1A of                      *)
(* FLT/ml_aut_pairing.ml).                                                   *)
(* ------------------------------------------------------------------------- *)

let cusp_form_bfam0_block = new_definition
 `cusp_form_bfam0_block (l:R ring)
    (bp:num->(int^2^2->R)->(int^2^2->R)->R) <=>
  (!(M:num) (Hm:int->bool) (G:(int^2^2->R)group)
    (so:R->(int^2^2->R)->(int^2^2->R)) (W0:(int^2^2->R)->bool).
     ~(M = 0) /\
     Hm = group_carrier(unit_group(integer_mod_ring M)) /\
     (G,so) = cohcarrier_h1 M Hm (ring_module l) /\
     W0 = period_parabolic_homs (cohcarrier_gamma_h M Hm)
            (ring_module l)
     ==> (!x. x IN W0
              ==> module_homomorphism l
                    ((subgroup_generated G W0,so),ring_module l)
                    (bp M x)) /\
         (!y. y IN W0
              ==> module_homomorphism l
                    ((subgroup_generated G W0,so),ring_module l)
                    (\x. bp M x y)) /\
         (!x x'. x IN W0 /\ x' IN W0 /\
                 (!y. y IN W0 ==> bp M x y = bp M x' y)
                 ==> x = x') /\
         (!f. module_homomorphism l
                ((subgroup_generated G W0,so),ring_module l) f
              ==> ?x. x IN W0 /\ !y. y IN W0 ==> f y = bp M x y) /\
         (!(q:num) (x:int^2^2->R) (y:int^2^2->R).
             ~(q = 0) /\ x IN W0 /\ y IN W0 /\
             cohcarrier_hecke_t M Hm q (ring_module l) x IN W0 /\
             cohcarrier_hecke_t M Hm q (ring_module l) y IN W0
             ==> bp M (cohcarrier_hecke_t M Hm q (ring_module l) x) y =
                 bp M x (cohcarrier_hecke_t M Hm q (ring_module l) y))
                   /\
         (!(du:int) (x:int^2^2->R) (y:int^2^2->R).
             du IN Hm /\ x IN W0 /\ y IN W0 /\
             cohcarrier_diamond M Hm du x IN W0 /\
             cohcarrier_diamond M Hm du y IN W0
             ==> bp M (cohcarrier_diamond M Hm du x) y =
                 bp M x (cohcarrier_diamond M Hm du y))) /\
  (!(M:num) (M':num) (Hm:int->bool) (Hm':int->bool) (d:num) (d':num)
    (W0:(int^2^2->R)->bool) (W1:(int^2^2->R)->bool).
     ~(M' = 0) /\ ~(d = 0) /\ ~(d' = 0) /\
     Hm = group_carrier(unit_group(integer_mod_ring M)) /\
     Hm' = group_carrier(unit_group(integer_mod_ring M')) /\
     cohcarrier_level_le M M' Hm Hm' d /\
     cohcarrier_level_le M M' Hm Hm' d' /\
     d * d' = M' DIV M /\
     W0 = period_parabolic_homs (cohcarrier_gamma_h M Hm)
            (ring_module l) /\
     W1 = period_parabolic_homs (cohcarrier_gamma_h M' Hm')
            (ring_module l)
     ==> !(x:int^2^2->R) (y:int^2^2->R).
           x IN W0 /\ y IN W1 /\
           cohcarrier_i_deg M' Hm' d x IN W1 /\
           cohcarrier_j_deg M Hm M' Hm' d' (ring_module l) y IN W0
           ==> bp M (cohcarrier_j_deg M Hm M' Hm' d' (ring_module l) y)
                  x =
               bp M' y (cohcarrier_i_deg M' Hm' d x))`;;

(* ------------------------------------------------------------------------- *)
(* cusp_form_bfam0: the Hilbert choice of cusp_form_bfam0_block.             *)
(* ------------------------------------------------------------------------- *)

let cusp_form_bfam0 = new_definition
 `cusp_form_bfam0 (l:R ring) =
    @bp:num->(int^2^2->R)->(int^2^2->R)->R. cusp_form_bfam0_block l bp`;;

(* ------------------------------------------------------------------------- *)
(* Q1a: every local domain of characteristic 0 in which an odd prime is not  *)
(* a unit has a family of pairings with the block property (the pairing      *)
(* theorem ML_TPAIR_Q1A of FLT/ml_aut_pairing.ml, whose statement is         *)
(* the block property written out).                                          *)
(* ------------------------------------------------------------------------- *)

let MLJD_Q1A = prove
 (`!(r':L ring) (p':num).
     integral_domain r' /\ ring_char r' = 0 /\ local_ring r' /\
     prime p' /\ ~(p' = 2) /\ ~ring_unit r' (ring_of_num r' p')
     ==> ?bp. cusp_form_bfam0_block r' bp`,
  REWRITE_TAC[cusp_form_bfam0_block] THEN MATCH_ACCEPT_TAC ML_TPAIR_Q1A);;
