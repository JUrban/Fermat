(* ========================================================================= *)
(* The order at infinity of the reduction of a rational function, with no    *)
(* new constant. For k' algebraically closed over k (by i), av a valuation   *)
(* subring of k' containing i(k) with residue field k, oo a valuation        *)
(* subring of k'(x) meeting k' in av, and rho : oo -> l a ring map with      *)
(* kernel the maximal ideal of oo that is u on the classes of i o p, p in    *)
(* k[X], rho gg = u nn with nn nonzero gives ord_inf(nn) = ord_inf(gg) + the *)
(* sum of ord_b(gg) over a finite ss outside av holding every b outside av   *)
(* with ord_b(gg) nonzero.                                                   *)
(*                                                                           *)
(* Route: the residue map red : av -> k, unique since a nonzero i c is a     *)
(* unit of av (VALUATION_SUBRING_RESIDUE_CONST_UNIQUE,                       *)
(* VALUATION_SUBRING_RESIDUE_MAP_EXISTS); rho on the classes of polynomials  *)
(* p over av is u of the class of red o p, by the uniqueness of ring maps    *)
(* out of a polynomial ring (RATFUNC_RETRACTION_POLY_REDUCTION); gg = f0/g0  *)
(* by FIELD_FRACTION_NONZERO, with f0 and g0 nonzero constants times         *)
(* polynomials f1 and g1 over av with a unit coefficient                     *)
(* (VALUATION_SUBRING_POLY_NORMALIZE); the classes of f1 and g1 are units of *)
(* oo, so the constant c with gg g1 = c f1 lies in oo, hence in av, and is a *)
(* unit there since rho of it is nonzero; then gg = (c f1)/g1 and nn = (red  *)
(* o c f1)/(red o g1), and RATFUNC_REDUCTION_DIVISOR_PRIMITIVE with the      *)
(* specialization of RATFUNC_SPECIALIZATION_EXISTS, read at infinity by      *)
(* RATFUNC_SPECIALIZATION_AT_INFINITY, gives the statement.                  *)
(*                                                                           *)
(* As in ratfuncreduction.ml: k(x) is fraction_ring(poly_ring k (:1)); the   *)
(* place at b is ratfunc_place k' (X - b) and the place at infinity is       *)
(* ratfunc_place_infty; rho : oo -> l is a ring homomorphism from            *)
(* subring_generated .. oo with its kernel written pointwise; the finite set *)
(* ss is a FINITE subset of the carrier with isum. Every hypothesis is used  *)
(* (FINITE ss is redundant for the identity, and i(k) in av follows from the *)
(* polynomial and constant hypotheses).                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 8 theorems of this file is kept.     *)

needs "FLT/ratfuncreduction.ml";;
needs "FLT/curvepushpull.ml";;

(* ------------------------------------------------------------------------- *)
(* The residue map of av                                                     *)
(* ------------------------------------------------------------------------- *)

(* A class of av modulo its maximal ideal m meets i(k) at most once,         *)
(* since a nonzero i c is a unit of av.                                      *)
let VALUATION_SUBRING_RESIDUE_CONST_UNIQUE = prove
 (`!(k:A ring) (k':B ring) i av m a c c'.
        field_extension (k,k') i /\ valuation_subring k' av /\
        maximal_ideal (subring_generated k' av) m /\
        (!c. c IN ring_carrier k ==> i c IN av) /\
        a IN av /\ c IN ring_carrier k /\ c' IN ring_carrier k /\
        ring_sub k' a (i c) IN m /\ ring_sub k' a (i c') IN m
        ==> c = c'`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k':B ring`; `av:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN av ==> x IN ring_carrier k'` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN ring_carrier k ==> (i:A->B) c IN ring_carrier k'`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  ABBREV_TAC `e = ring_sub k (c:A) c'` THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier k /\ ~(e = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(i:A->B) e IN m` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(i:A->B) e = ring_sub k' (ring_sub k' a (i c')) (ring_sub k' a (i c))`
    SUBST1_TAC THENL
     [EXPAND_TAC "e" THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
        (ASSUME `ring_homomorphism (k,k') (i:A->B)`)] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub (k':B ring) ((i:A->B) c) (i c') =
        ring_sub k' (ring_sub k' a (i c')) (ring_sub k' a (i c))`) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((i:A->B) e = ring_0 k')` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `i:A->B`; `e:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k' ((i:A->B) e) IN av` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `i:A->B`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; RING_INV]);
    ALL_TAC] THEN
  UNDISCH_TAC `~(ring_1 k' IN (m:B->bool))` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_1 k' = ring_mul k' (ring_inv k' ((i:A->B) e)) (i e)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;
