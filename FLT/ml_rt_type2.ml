(* ========================================================================= *)
(* Modularity lifting, the R = T instances: THE TYPE BRIDGE FOR A LINE AT AN *)
(* INSERTED PRIME, and the type clause for an arbitrary family of local      *)
(* conditions.                                                               *)
(*                                                                           *)
(*   ml_galois_rep_line_at (k,l) h a r t z                                   *)
(*       a representation r of the Galois group of l over k in GL2 of the    *)
(*       ring a has, at every place of l over the prime t, a matrix P of     *)
(*       unit determinant whose first column spans a line stable under the   *)
(*       decomposition group, modulo which the inertia group acts trivially  *)
(*       and every Frobenius element acts by the scalar z of a (the manner   *)
(*       of galois_rep_ordinary_at of FLT/galrepcond.ml, with the scalar of  *)
(*       the Frobenius elements on the quotient).                            *)
(*                                                                           *)
(*   ML_GALOIS_REP_LINE_AT_BASE_CHANGE   along a ring homomorphism f the     *)
(*       matrix f(P) and the scalar f(z) serve.                              *)
(*   ML_TYPE_LINE    in the frame of FLT/ml_rt_type.ml (rho over all of GQ,  *)
(*       adic over a ring a with residue map pa; rhoS a function with rhoS   *)
(*       (res f) = rho f on GQ): if rho has the line at t with a scalar z    *)
(*       over z0, then at every level n the lift of r that the reduction of  *)
(*       rhoS modulo the (n+1)-st power of the maximal ideal defines,        *)
(*       restricted along res, has ml_line_frob_condition of                 *)
(*       FLT/ml_rt_linecond.ml at the decomposition group, the inertia       *)
(*       group and any Frobenius element f of the place (Vq t,Mq t), and the *)
(*       kernel condition there. The twin of ML_TYPE_ORDINARY.               *)
(*   ML_TYPE_CLAUSE_FAMILY   the type clause of the R = T theorems for ANY   *)
(*       family Q on ANY set U of places: at every level the class of the    *)
(*       reduction of rhoS lies in deformations_cond of "determinant delta', *)
(*       the family U with Q restricted along res, open kernel", as soon as  *)
(*       the lifts satisfy Q v at every v of U. (ML_TYPE_CLAUSE_FLAT and its *)
(*       two companions are the cases of the three families of the minimal   *)
(*       theorems; here the family is a parameter, as it is in the ladder    *)
(*       theorems.)                                                          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface at its end.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

let ml_rt_type2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_type.ml";;
type_invention_error := false;;
needs "FLT/ml_rt_linecond.ml";;
type_invention_error := true;;

let ml_rt_type2_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE DEFINITION.                                                           *)
(* ========================================================================= *)

let ml_galois_rep_line_at = new_definition
 `ml_galois_rep_line_at (k:A ring,l:B ring) (h:A->B) (a:R ring)
                        (r:(B->B)->R^2^2) t (z:R) <=>
        !v m. valuation_lies_over l (v,m) t
              ==> ?P:R^2^2.
                   ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
                   (!s. s IN group_carrier
                              (decomposition_group(k,l) h
                                (m INTER ring_carrier(ring_of_integers l)))
                        ==> ring_matrix_vector_mul a (r s) (lambda i. P$i$1) IN
                            ring_vector_line a (lambda i. P$i$1)) /\
                   (!s x. s IN group_carrier
                                (inertia_group(k,l) h (subring_generated l v)
                                   m) /\
                          ring_vector a x
                          ==> ((lambda i. ring_sub a
                                  (ring_matrix_vector_mul a (r s) x$i)
                                  (x$i)):R^2) IN
                              ring_vector_line a (lambda i. P$i$1)) /\
                   (!s x. is_frobenius_at (k,l) h (v,m) t s /\
                          ring_vector a x
                          ==> ((lambda i. ring_sub a
                                  (ring_matrix_vector_mul a (r s) x$i)
                                  (ring_mul a z (x$i))):R^2) IN
                              ring_vector_line a (lambda i. P$i$1))`;;

(* ========================================================================= *)
(* BASE CHANGE (the proof follows that of                                    *)
(* GALOIS_REP_ORDINARY_AT_BASE_CHANGE: the matrix f(P); the clause on the    *)
(* Frobenius elements by RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_MAP).          *)
(* ========================================================================= *)

let ML_GALOIS_REP_LINE_AT_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (r:(B->B)->R^2^2) t z.
        ring_homomorphism(a,b) f /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        z IN ring_carrier a /\
        ml_galois_rep_line_at (k,l) h a r t z
        ==> ml_galois_rep_line_at (k,l) h b (\s. ring_matrix_map f (r s)) t
              (f z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_galois_rep_line_at] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_matrix_map (f:R->S) (P:R^2^2)` THEN BETA_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:R ring`; `b:S ring`;
                 `f:R->S`; `r:(B->B)->R^2^2`; `v:B->bool`; `m:B->bool`;
                 `P:R^2^2`] GALOIS_REP_ORDINARY_LINE_BASE_CHANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(el 0 cs); ACCEPT_TAC(el 1 cs); ACCEPT_TAC(el 2 cs);
      ACCEPT_TAC(el 3 cs); ALL_TAC]) THEN
  X_GEN_TAC `s:B->B` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_MAP THEN
  EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) (h:A->B)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [is_frobenius_at]) THEN
    MATCH_ACCEPT_TAC ML_TYPE_DECOMPOSITION_IN_GALOIS;
    X_GEN_TAC `x:R^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun c -> is_const c &&
             fst(dest_const c) = "is_frobenius_at")) (concl th) &&
      is_forall(concl th))) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE TYPE CLAUSE FOR AN ARBITRARY FAMILY. In the frame of ML_TYPE_CLAUSE_  *)
(* FLAT: at every level n the class of the reduction of rhoS lies in         *)
(* deformations_cond of the problem "determinant delta', the family Q on U   *)
(* restricted along res, open kernel" when the lift of the level satisfies   *)
(* Q v, restricted along res, at every v of U. Proof: ML_TYPE_FACTOR (the    *)
(* lift and its open kernel), ML_TYPE_DET (the determinant) and the assembly *)
(* ML_TYPE_CLASS_GEN.                                                        *)
(* ========================================================================= *)

the_interface := ml_rt_type2_saved_interface;;
type_invention_error := ml_rt_type2_saved_tie;;
