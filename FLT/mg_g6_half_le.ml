(* ========================================================================= *)
(* The fixed vectors of the inertia group in the norm-free part of the       *)
(* rational Tate module of J_1(M), at a prime q that divides M exactly.      *)
(*                                                                           *)
(* For an algebraically closed field k that is algebraic over the rational   *)
(* numbers, primes p and q with p not q, q dividing M and q^2 not, and a     *)
(* place (v,m) of k over q: a finite independent family cs of elements of    *)
(* the norm-free part that are fixed by the inertia group at (v,m) gives an  *)
(* independent family bs of the norm-free part with 2 * CARD cs <= CARD bs.  *)
(* This is JONE_FIXED_HALF_LE of FLT/mg_jone_fixed_half.ml, which            *)
(* holds for every such M. The count of the fixed part at the levels with    *)
(* 5 <= M DIV q reads it with that bound among its antecedents: G6_HALF_LE   *)
(* below is that form, an instance of the theorem with one antecedent more.  *)
(* ========================================================================= *)

let mg_g6_half_le_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_jone_fixed_half.ml";;

let mg_g6_half_le_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* A variant of prove that keeps the hypotheses of the theorems used: the    *)
(* result has those of JONE_FIXED_HALF_LE and no others.                     *)

let mg_g6_half_le_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ ->
    failwith "mg_g6_half_le_prove: justification generated wrong theorem";;

(* ------------------------------------------------------------------------- *)
(* The upper half of the count at the levels with 5 <= M DIV q.              *)
(* ------------------------------------------------------------------------- *)

let G6_HALF_LE = mg_g6_half_le_prove
 (`!(k:B ring) (h:real->B) (M:num) (q:num) (p:num) v m cs.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ prime p /\ prime q /\ q divides M /\
     ~(q EXP 2 divides M) /\ 5 <= M DIV q /\ ~(p = q) /\
     valuation_lies_over k (v,m) q
     ==> let vm = rational_tate_module (jone k h M) p
         and qp = padic_number_field p in
         let nf = {y | y IN group_carrier(FST vm) /\
                       !n. y n IN norm_free_part_at k h M q} in
         let fx = {y | y IN nf /\
                       !sg. sg IN group_carrier
                                   (inertia_group (rational_field,k) h
                                      (subring_generated k v) m)
                            ==> (\n. IMAGE (frag_extend (frag_of o
                                       IMAGE (laurent_coeffmap (k,k) sg)))
                                      (y n)) = y} in
         FINITE cs /\ cs SUBSET fx /\ module_independent qp vm cs
         ==> ?bs. FINITE bs /\ bs SUBSET nf /\
                  module_independent qp vm bs /\
                  2 * CARD cs <= CARD bs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL JONE_FIXED_HALF_LE) THEN ASM_REWRITE_TAC[]);;

the_interface := mg_g6_half_le_saved_interface;;
type_invention_error := mg_g6_half_le_saved_tie;;
