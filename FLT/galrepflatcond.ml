(* ========================================================================= *)
(* The flat condition for adic Galois representations, split from            *)
(* FLT/galrepcond.ml                                                         *)
(* so that the other conditions load without flatrep.ml.                     *)
(* galois_rep_flat_condition: the determinant is cyclotomic at p, r is flat  *)
(* at p (flatrep.ml's galois_rep_flat_at), and r is unramified at every      *)
(* prime outside S. It passes along a local base change under the hypotheses *)
(* of flatrep.ml's GALOIS_REP_FLAT_AT_BASE_CHANGE, among them a finite       *)
(* residue field b/j' (GALOIS_REP_FLAT_CONDITION_BASE_CHANGE).               *)
(* ========================================================================= *)

needs "FLT/galrepcond.ml";;
needs "FLT/flatrep.ml";;

(* ------------------------------------------------------------------------- *)
(* The flat condition and its local base change.                             *)
(* ------------------------------------------------------------------------- *)

let galois_rep_flat_condition = new_definition
 `galois_rep_flat_condition (k:A ring,l:B ring) (h:A->B) (a:R ring) j
                            (r:(B->B)->R^N^N) p S <=>
        galois_rep_det_cyclotomic (k,l) h a j r p /\
        galois_rep_flat_at (k,l) h a j r p /\
        !q. prime q /\ ~(q IN S)
            ==> galois_rep_unramified_at (k,l) h (general_linear_group a) r q`;;

let GALOIS_REP_FLAT_CONDITION_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) h (a:R ring) j (b:S ring) j' (f:R->S)
    (r:(B->B)->R^N^N) p S.
        ring_char l = 0 /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        ring_homomorphism(a,b) f /\ IMAGE f j SUBSET j' /\
        FINITE(ring_carrier(quotient_ring b j')) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        (!g. g IN group_carrier
                   (galois_group
                     (subring_generated l (rat_localized_at l p),l) (\x. x))
             ==> ring_matrix a (r g)) /\
        galois_rep_flat_condition (k,l) h a j r p S
        ==> galois_rep_flat_condition (k,l) h b j'
              (\g. ring_matrix_map f (r g)) p S`,
  REWRITE_TAC[galois_rep_flat_condition] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`a:R ring`; `j:R->bool`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_FLAT_AT_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`a:R ring`; `j:R->bool`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE THEN
    EXISTS_TAC `a:R ring` THEN ASM_SIMP_TAC[]]);;
