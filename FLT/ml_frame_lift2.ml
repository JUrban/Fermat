(* ========================================================================= *)
(* Modularity lifting, the frame: the two lifts of a semistable elliptic     *)
(* curve to an eigenform of a SQUAREFREE level, through the ladder with two  *)
(* kinds of rungs.                                                           *)
(*                                                                           *)
(*   ML_LIFT_GOOD2      the curve is good at p (the flat ladder, the top     *)
(*                      theorem ML_RT2_FLAT);                                *)
(*   ML_LIFT_MULT_OLD2  the curve is multiplicative at p and its residual    *)
(*                      system is carried by the minimal level N0, prime to  *)
(*                      p (the flat ladder, then the rung at p: the top      *)
(*                      theorem ML_RT2_ORD).                                 *)
(* Both: k an algebraic closure of the rationals, (A1,..,A6) a semistable    *)
(* integral model with nonzero discriminant, p an odd prime with irreducible *)
(* p-torsion, N0 squarefree and prime to p with the primes other than p at   *)
(* which the p-torsion is ramified, the curve residually modular of level    *)
(* N0. Then there is a normalized eigenform of weight two of a squarefree    *)
(* level, all of whose primes are bad for the model, with the coefficients   *)
(* ec_ap of the curve at the good primes other than p: the antecedent of     *)
(* ML_EXACT_SQF (FLT/ml_frame_exact.ml).                                     *)
(*                                                                           *)
(* THE LADDER. The inserted primes are the bad primes q other than p at      *)
(* which the p-torsion is unramified. Those that are 1 modulo p form the     *)
(* chain qi (insert rungs, level N q^2); the others form the chain tl (rungs *)
(* with a line, level N t). At a prime t of the second chain the residual    *)
(* representation r and the lift have a line in the sense of                 *)
(* ml_galois_rep_line_at (FLT/ml_rt_type2.ml): a line stable under a         *)
(* decomposition group, with trivial inertia on the quotient, on which the   *)
(* Frobenius elements act by the scalar zl t, the sign of the multiplicative *)
(* reduction; the determinant of r at a Frobenius element is t, which is not *)
(* 1 = zl t * zl t, so the two eigenvalues differ. The lift is the Tate      *)
(* module of the curve: it has the type of the top level of the ladder       *)
(* (ml_lift_type of FLT/ml_rt_defs.ml), and the top theorem gives a          *)
(* point x of the top Hecke ring whose traces are those of the Tate module   *)
(* ON THE WHOLE GALOIS GROUP; the Tate module is unipotent on the inertia    *)
(* groups at the primes qi, so the traces of x there are 2, and the Hecke    *)
(* side then gives an eigenform of a squarefree level for x (the tie of      *)
(* ML_LIFT3_GOOD_HECKE, ML_LIFT3_HECKE_OLD).                                 *)
(*                                                                           *)
(* What the file contains, in its order.                                     *)
(*  The line of a representation at a prime:                                 *)
(*   (ML_GALOIS_REP_LINE_AT_EQ, "it depends on the values on the Galois      *)
(*   group only", is a lemma of FLT/ml_frame_resdata_h.ml)                   *)
(*   (ML_GALOIS_REP_LINE_AT_EQUIV, it passes to a conjugate representation,  *)
(*   is a lemma of FLT/tracelifts_line.ml)                                   *)
(*   ML_GALOIS_REP_LINE_AT_ONE_PLACE  the three clauses at ONE place over t  *)
(*                                    give it (the Galois group permutes the *)
(*                                    places over t transitively).           *)
(*  THE TATE MODULE AT A MULTIPLICATIVE PRIME t:                             *)
(*   ML_LIFT2_TATE_LINE, _LINE_MAP    T_p(E), and its base change to a ring  *)
(*                                    l, have the line at t with the image   *)
(*                                    of an integer e = 1 or -1;             *)
(*   ML_LIFT2_LINES                   the values zl, the residual line and   *)
(*                                    the determinant clause, the lines of   *)
(*                                    the lift, in the letters of the R = T  *)
(*                                    theorems;                              *)
(*   ML_LIFT2_TATE_MULT, _TATE_GOOD   the Tate module as a lift of r in a    *)
(*                                    given basis of the p-torsion, with all *)
(*                                    lift conditions and the lines.         *)
(*  THE FRAME:                                                               *)
(*   ML_LIFT2_CHAINS                  the two chains of inserted primes;     *)
(*   ML_LIFT2_HINGE                   from the eigenform of the point to the *)
(*                                    conclusion;                            *)
(*   ML_LIFT2_TRACE2                  unipotent on inertia gives trace 2;    *)
(*   ML_LIFT_GOOD2, ML_LIFT_MULT_OLD2 the two lifts.                         *)
(* No new definitions.                                                       *)
(*                                                                           *)
(* THE INPUTS. The Hecke data of the two ladders (ML_LIFT3_GOOD_HECKE,       *)
(* ML_LIFT3_HECKE_OLD) are statements without inputs: the frame alone gives  *)
(* the Hecke objects. They are opened by code (mll2_open), at the types of   *)
(* the coefficient ring of ML_LIFT_COEFF_DATA and of its residue field,      *)
(* never typed here. The rules of the opening are general: a Hecke statement *)
(* under inputs (closed ones in front of its binders, others after them at   *)
(* the field and the prime) would hand them to the two theorems in the same  *)
(* places, and the theorems carry the hypotheses of the Hecke statements, if *)
(* they have any (mll2_prove). The proofs of this file use no input.         *)
(*                                                                           *)
(* How the proofs go (the same skeleton for both). (1) The newform f0 of the *)
(* level N0 and the coefficient ring l with                                  *)
(* residue field kf (ML_RESREP_NEWFORM_RM, ML_LIFT_COEFF_DATA). (2) The sets *)
(* Smin, Sp, the places and the two chains (ML_LIFT_FRAME, ML_LIFT2_CHAINS). *)
(* (3) The residual representation r, with the clause that the square of p   *)
(* does not divide the order of its image (ML_RB_DATA_H). (4) The Tate       *)
(* module rw as a lift of r with its lines (ML_LIFT2_TATE_GOOD, ML_LIFT2_    *)
(* TATE_MULT), the determinant character delta' (ML_LIFT_DELTA), the values  *)
(* zl with the residual line clauses (ML_LIFT2_LINES). (5) The residual      *)
(* conditions at p (ML_LIFT_RES_FLAT, ML_LIFT_RES_TANGENT, ML_LIFT_RES_      *)
(* ORDINARY). (6) The Hecke data, with the values zlp of the line primes as  *)
(* a function of the prime. (7) The Tate module has the type of the top      *)
(* level (ML_LIFT_TYPE_OF_CHAIN_CLAUSES); the top theorem: the top module    *)
(* has a finite basis over the top Hecke ring, and a point x has the traces  *)
(* of rw. (8) Trace 2 on inertia at the qi, the eigenform of the point,      *)
(* ML_LIFT2_HINGE.                                                           *)
(*                                                                           *)
(* Loading. The files whose theorems the text below reads: FLT/              *)
(* ml_rt_chain3_flat.ml (ML_LIFT3_GOOD_HECKE), FLT/ml_rt_chain3_ord.ml       *)
(* (ML_LIFT3_HECKE_OLD), FLT/ml_rt_top.ml (ML_RT2_FLAT, ML_RT2_ORD; in       *)
(* its chain ml_rt_type2.ml: ml_galois_rep_line_at, ML_GALOIS_REP_LINE_AT_   *)
(* BASE_CHANGE), FLT/ml_frame_resdata_h.ml (ML_RB_DATA_H,                    *)
(* ML_LIFT_TYPE_OF_CHAIN_CLAUSES, ML_GALOIS_REP_LINE_AT_EQ); then            *)
(* FLT/ml_frame_lift_old.ml                                                  *)
(* (ML_LIFT_FRAME, ML_LIFT_COEFF_DATA, ML_LIFT_TATE_MULT, ML_LIFT_DELTA,     *)
(* ML_LIFT_RES_ORDINARY, _FLAT, _TANGENT, ML_LIFT_TATE_RESIDUAL,             *)
(* ML_LIFT_PADIC_IDEAL, ML_LIFT_UNR_GOOD, GALOIS_REP_ADIC_IMP_HOMOMORPHISM;  *)
(* its chain holds FLT/ml_frame_resrep.ml, ml_frame_tate.ml,                 *)
(* ml_frame_exact_traces.ml, galrep.ml, galrepcond.ml),                      *)
(* FLT/ml_frame_lift_good.ml (ML_LIFT_GOOD_TATE, ML_LIFT_GOOD_CHAIN,         *)
(* EC_TATE_BASES_EXTEND), FLT/ml_frame_resdata.ml (ML_RB_DATA),              *)
(* FLT/ml_p_ectate.ml (EC_TATE_REP_LINE_MULTIPLICATIVE), then, after         *)
(* the calls prioritize_complex, _int, _real, _num of a fresh load of it,    *)
(* FLT/datumfrob.ml (GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS), and the           *)
(* calls prioritize_int, _real, _complex, _num. The four files named first   *)
(* are read last. A needs line of a file that is not named here holds a      *)
(* file that the text below does not read.                                   *)
(* type_invention_error is off before every needs line. For its own text the *)
(* file calls prioritize_int, _complex, _num, _real (real on top) with       *)
(* type_invention_error on, and restores the interface and the flag at the   *)
(* end.                                                                      *)
(* ========================================================================= *)

let ml_frame_lift2_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ML_LIFT2_GOOD_HECKE (the Hecke side for a curve good at p).               *)
needs "FLT/ml_rt_chain2_tie.ml";;
type_invention_error := false;;
(* ML_LIFT2_HECKE_OLD (the Hecke side for a curve multiplicative at p).      *)
needs "FLT/ml_rt_chain2_ord_top.ml";;
type_invention_error := false;;
(* ML_GALOIS_REP_LINE_AT_EQ.                                                 *)
needs "FLT/ml_rt_chain2_strict_end.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_lift_old.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_lift_good.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_resdata.ml";;
type_invention_error := false;;
needs "FLT/ml_p_ectate.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/datumfrob.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
(* ML_LIFT3_GOOD_HECKE (the Hecke side for a curve good at p).               *)
needs "FLT/ml_rt_chain3_flat.ml";;
type_invention_error := false;;
(* ML_LIFT3_HECKE_OLD (the Hecke side for a curve multiplicative at p).      *)
needs "FLT/ml_rt_chain3_ord.ml";;
type_invention_error := false;;
(* ML_RT2_FLAT, ML_RT2_ORD.                                                  *)
needs "FLT/ml_rt_top.ml";;
type_invention_error := false;;
(* ML_RB_DATA_H, ML_LIFT_TYPE_OF_CHAIN_CLAUSES, ML_GALOIS_REP_LINE_AT_EQ.    *)
needs "FLT/ml_frame_resdata_h.ml";;
type_invention_error := ml_frame_lift2_saved_tie;;

let ml_frame_lift2_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* The line of a representation at a prime (the notion                       *)
(* ml_galois_rep_line_at of FLT/ml_rt_type2.ml).                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The image of a conjugate under a homomorphism into GL_2.                  *)
(* ------------------------------------------------------------------------- *)

let MLL2_REP_CONJUGATE = prove
 (`!(G:C group) (a:R ring) (r:C->R^2^2) f x.
        group_homomorphism (G,general_linear_group a) r /\
        f IN group_carrier G /\ x IN group_carrier G
        ==> r (group_mul G f (group_mul G x (group_inv G f))) =
            ring_matrix_mul a (r f)
              (ring_matrix_mul a (r x) (ring_matrix_inv a (r f)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 GENERAL_LINEAR_GROUP]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* ONE PLACE SUFFICES. Let r be a homomorphism of the Galois group of an     *)
(* algebraic closure k of the rationals into GL_2(a) and (v,m) ONE place of  *)
(* k over the prime t, with a matrix P of unit determinant whose first       *)
(* column spans a line stable under the decomposition group of the place, on *)
(* whose quotient the inertia group acts trivially and every Frobenius       *)
(* element by z. Then r has the line at t with the scalar z: at another      *)
(* place (v',m') over t take f in the Galois group with f(m) = m'            *)
(* (QBAR_VALUATION_SUBRING_TRANSITIVE); the decomposition group, the inertia *)
(* group and the Frobenius elements of (v',m') are the conjugates by f of    *)
(* those of (v,m) (DECOMPOSITION_GROUP_CONJUGATE, INERTIA_GROUP_VALUATION_   *)
(* CONJUGATE, IS_FROBENIUS_AT_CONJUGATE), and the matrix r(f) P serves       *)
(* (RING_VECTOR_LINE_CONJUGATE).                                             *)
(* ------------------------------------------------------------------------- *)

let ML_GALOIS_REP_LINE_AT_ONE_PLACE = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^2^2) t z v m (P:R^2^2).
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime t /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r /\
        z IN ring_carrier a /\
        valuation_lies_over k (v,m) t /\
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        (!s. s IN group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                     (m INTER ring_carrier(ring_of_integers k)))
             ==> ring_matrix_vector_mul a (r s) (lambda i. P$i$1) IN
                 ring_vector_line a (lambda i. P$i$1)) /\
        (!s x. s IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m) /\
               ring_vector a x
               ==> ((lambda i. ring_sub a
                       (ring_matrix_vector_mul a (r s) x$i) (x$i)):R^2) IN
                   ring_vector_line a (lambda i. P$i$1)) /\
        (!s x. is_frobenius_at (subfield_generated k {},k) I (v,m) t s /\
               ring_vector a x
               ==> ((lambda i. ring_sub a
                       (ring_matrix_vector_mul a (r s) x$i)
                       (ring_mul a z (x$i))):R^2) IN
                   ring_vector_line a (lambda i. P$i$1))
        ==> ml_galois_rep_line_at (subfield_generated k {},k) I a r t z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
    (zip ["ch"; "gal"; "pt"; "hom"; "zc"; "vl"; "pm"; "pu"; "stab"; "iner";
          "frob"] (CONJUNCTS th))) THEN
  REWRITE_TAC[ml_galois_rep_line_at] THEN
  MAP_EVERY X_GEN_TAC [`v':A->bool`; `m':A->bool`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`; `t:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `t:num`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`]
    QBAR_VALUATION_SUBRING_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "im") ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_INVERSE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
    can (find_term (fun u -> u = `inverse (f:A->A)`)) (concl th))) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  ABBREV_TAC `c:R^2^2 = (r:(A->A)->R^2^2) f` THEN
  SUBGOAL_THEN `(c:R^2^2) IN group_carrier(general_linear_group a)`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    USE_THEN "hom" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix a (c:R^2^2) /\ ring_unit a (ring_matrix_det a c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:R^2^2) IN group_carrier(general_linear_group a)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gx. gx IN group_carrier(galois_group(subfield_generated k {},k) (I:A->A))
        ==> (c:R^2^2) IN group_carrier(general_linear_group a) /\
            ring_matrix a ((r:(A->A)->R^2^2) gx) /\
            r (f o gx o inverse f) =
            ring_matrix_mul a c
              (ring_matrix_mul a (r gx) (ring_matrix_inv a c)) /\
            ring_vector a ((lambda i. (P:R^2^2)$i$1):R^2)`
  (LABEL_TAC "cj") THENL
   [X_GEN_TAC `gx:A->A` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`galois_group(subfield_generated k {},k) (I:A->A)`; `a:R ring`;
        `r:(A->A)->R^2^2`; `f:A->A`; `gx:A->A`] MLL2_REP_CONJUGATE) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      MATCH_MP_TAC RING_VECTOR_MATRIX_COLUMN THEN
      ASM_REWRITE_TAC[DIMINDEX_2; ARITH]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_matrix_mul a (c:R^2^2) (P:R^2^2)` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_DET_MUL; RING_UNIT_MUL] THEN
  MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `P:R^2^2`; `1`]
    RING_MATRIX_MUL_COLUMN) THEN
  REWRITE_TAC[DIMINDEX_2; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:A->A` THEN
    MP_TAC(ISPECL
     [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`; `f:A->A`;
      `m INTER ring_carrier(ring_of_integers (k:A ring))`]
     DECOMPOSITION_GROUP_CONJUGATE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "im" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `gx:A->A`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(gx:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r:(A->A)->R^2^2) gx`;
                   `(r:(A->A)->R^2^2) ((f:A->A) o gx o inverse f)`;
                   `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ANTS_TAC THENL
     [USE_THEN "cj" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    USE_THEN "stab" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`s:A->A`; `x:R^2`] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `v':A->bool`;
                   `m':A->bool`; `f:A->A`]
      INERTIA_GROUP_VALUATION_CONJUGATE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `gx:A->A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
     ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(gx:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:num`;
                     `gx:A->A`] ORA_INERTIA_FACTS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r:(A->A)->R^2^2) gx`;
                   `(r:(A->A)->R^2^2) ((f:A->A) o gx o inverse f)`;
                   `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ANTS_TAC THENL
     [USE_THEN "cj" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `y:R^2` THEN DISCH_TAC THEN
      USE_THEN "iner" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`s:A->A`; `x:R^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `t:num`; `v':A->bool`; `m':A->bool`;
                   `v:A->bool`; `m:A->bool`; `inverse (f:A->A)`; `s:A->A`;
                   `t:num`] IS_FROBENIUS_AT_CONJUGATE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "im" (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `!y:A. inverse (f:A->A) (f y) = y` MP_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; SET_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC `gx:A->A = inverse f o (s:A->A) o inverse (inverse f)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(gx:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IS_FROBENIUS_AT_IN_GALOIS_GROUP THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `t:num`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->A) = f o (gx:A->A) o inverse f` SUBST1_TAC THENL
     [EXPAND_TAC "gx" THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r:(A->A)->R^2^2) gx`;
                   `(r:(A->A)->R^2^2) ((f:A->A) o gx o inverse f)`;
                   `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ANTS_TAC THENL
     [USE_THEN "cj" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:R` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `y:R^2` THEN DISCH_TAC THEN
      USE_THEN "frob" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ========================================================================= *)
(* The Tate module at a prime of multiplicative reduction: the line.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* T_p(E) has the line at a multiplicative prime t (any prime p, t = p       *)
(* included) with a scalar that is the image of an integer e = 1 or -1: the  *)
(* value of the sign character of a place over t at its Frobenius elements.  *)
(* At one place (v,m) over t EC_TATE_REP_LINE_MULTIPLICATIVE (FLT/           *)
(* ml_p_ectate.ml) gives the sign character psi of the decomposition group,  *)
(* trivial on inertia, and the matrix whose first column spans a stable line *)
(* with quotient character psi. Two Frobenius elements of the place differ   *)
(* by an element of the inertia group (QBAR_FROBENIUS_COSET), so psi is      *)
(* constant on them; ML_GALOIS_REP_LINE_AT_ONE_PLACE carries the three       *)
(* clauses to every place over t.                                            *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT2_TATE_LINE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 t p P Q.
        qbar_setting k /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime t /\ (&t:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&t:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\ prime p /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> ?e. (e = &1 \/ e = -- &1) /\
                ml_galois_rep_line_at (subfield_generated k {},k) I
                  (padic_integer_ring p)
                  (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p (P,Q)) t
                  (ring_of_int (padic_integer_ring p) e)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) t` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `decomposition_group (subfield_generated (k:A ring) {},k) I
      (m INTER ring_carrier(ring_of_integers k)) =
    decomposition_group (subfield_generated k {},k) I m /\
    inertia_group (subfield_generated k {},k) I
      (ring_of_integers k) (m INTER ring_carrier(ring_of_integers k)) =
    inertia_group (subfield_generated k {},k) I (subring_generated k v) m`
  (CONJUNCTS_THEN2 (LABEL_TAC "deq") (LABEL_TAC "ieq")) THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. is_frobenius_at (subfield_generated (k:A ring) {},k) I (v,m) t s
        ==> s IN group_carrier
                  (decomposition_group (subfield_generated k {},k) I
                     (m INTER ring_carrier(ring_of_integers k))) /\
            (!x. x IN ring_carrier(ring_of_integers k)
                 ==> ring_sub k (s x) (ring_pow k x t) IN m)`
  (LABEL_TAC "fri") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `t:num`; `v:A->bool`; `m:A->bool`; `t:num`;
                   `s:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `t:num`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`; `v:A->bool`; `m:A->bool`]
    EC_TATE_REP_LINE_MULTIPLICATIVE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:(A->A)->int` (X_CHOOSE_THEN
   `MM:(num->int->bool)^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "pm1") (CONJUNCTS_THEN2 (LABEL_TAC "mult")
    (CONJUNCTS_THEN2 (LABEL_TAC "iner") (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "stab") (CONJUNCTS_THEN2
        (LABEL_TAC "quot") (K ALL_TAC))))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `s0:A->A`) THEN
  SUBGOAL_THEN `!y:A. (s0:A->A) (inverse s0 y) = y` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `s0:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] GALOIS_GROUP_PERMUTES) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC IS_FROBENIUS_AT_IN_GALOIS_GROUP THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `t:num`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "fri" (MP_TAC o SPEC `s0:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(s0:A->A) IN group_carrier
      (decomposition_group (subfield_generated (k:A ring) {},k) I m)`
  ASSUME_TAC THENL
   [USE_THEN "deq" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `(psi:(A->A)->int) s0` THEN CONJ_TAC THENL
   [USE_THEN "pm1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ML_GALOIS_REP_LINE_AT_ONE_PLACE THEN
  MAP_EVERY EXISTS_TAC
   [`v:A->bool`; `m:A->bool`; `MM:(num->int->bool)^2^2`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC GALOIS_REP_ADIC_IMP_HOMOMORPHISM THEN
    EXISTS_TAC
     `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}` THEN
    MATCH_MP_TAC ML_EXACT_TATE_ADIC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[RING_OF_INT];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "deq" SUBST1_TAC THEN USE_THEN "stab" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`sg:A->A`; `x:(num->int->bool)^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:num`;
                   `sg:A->A`] ORA_INERTIA_FACTS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "quot" (MP_TAC o SPECL [`sg:A->A`; `x:(num->int->bool)^2`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "iner" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    ASM_SIMP_TAC[RING_OF_INT_1; RING_MUL_LID];
    MAP_EVERY X_GEN_TAC [`sg:A->A`; `x:(num->int->bool)^2`] THEN
    STRIP_TAC THEN
    USE_THEN "fri" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(sg:A->A) IN group_carrier
        (decomposition_group (subfield_generated (k:A ring) {},k) I m)`
    ASSUME_TAC THENL
     [USE_THEN "deq" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(psi:(A->A)->int) sg = psi s0` (SUBST1_TAC o SYM) THENL
     [MP_TAC(ISPECL [`k:A ring`; `t:num`; `v:A->bool`; `m:A->bool`;
                     `s0:A->A`; `sg:A->A`] QBAR_FROBENIUS_COSET) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "ieq" SUBST1_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:num`;
                     `inverse (s0:A->A) o (sg:A->A)`] ORA_INERTIA_FACTS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "mult" (MP_TAC o SPECL
       [`s0:A->A`; `inverse (s0:A->A) o (sg:A->A)`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "iner" (MP_TAC o SPEC `inverse (s0:A->A) o (sg:A->A)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `(s0:A->A) o inverse s0 o (sg:A->A) = sg` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[INT_MUL_RID];
      USE_THEN "quot" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The same after base change along a ring homomorphism fz of the p-adic     *)
(* integers into a ring l (ML_GALOIS_REP_LINE_AT_BASE_CHANGE; fz maps the    *)
(* integers to the integers).                                                *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT2_TATE_LINE_MAP = prove
 (`!(k:A ring) (l:L ring) (fz:(num->int->bool)->L) A1 A2 A3 A4 A6 t p P Q.
        qbar_setting k /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime t /\ (&t:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&t:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\ prime p /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        ring_homomorphism (padic_integer_ring p,l) fz
        ==> ?e. (e = &1 \/ e = -- &1) /\
                ml_galois_rep_line_at (subfield_generated k {},k) I l
                  (\sg. ring_matrix_map fz
                         (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) p (P,Q) sg)) t
                  (ring_of_int l e)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `t:num`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`] ML_LIFT2_TATE_LINE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `padic_integer_ring p`; `l:L ring`; `fz:(num->int->bool)->L`;
    `ec_tate_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                 p (P,Q)`;
    `t:num`; `ring_of_int (padic_integer_ring p) e`]
   ML_GALOIS_REP_LINE_AT_BASE_CHANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GALOIS_REP_ADIC_IMP_HOMOMORPHISM THEN
      EXISTS_TAC
       `ideal_generated (padic_integer_ring p)
          {padic_integer_map p (&p)}` THEN
      MATCH_MP_TAC ML_EXACT_TATE_ADIC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[RING_OF_INT];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]));;

(* ========================================================================= *)
(* The line primes: the residual values, the residual line, the lines of     *)
(* the lift.                                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let rw be a lift to l of the residual representation r (l local and       *)
(* Noetherian with residue map pl onto k of characteristic p), with          *)
(* cyclotomic determinant, and tl 0, .., tl (nl - 1) primes other than p     *)
(* that are not 1 modulo p, at each of which rw has the line with a scalar   *)
(* that is the image of an integer e = 1 or -1. Then with zl j = the image   *)
(* of that integer in k: r has the line at tl j with the scalar zl j (base   *)
(* change along pl); the determinant of r at a Frobenius element at tl j is  *)
(* the image of tl j (GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS), which is not     *)
(* 1 = zl j * zl j; and rw has the line at tl j with a scalar over zl j.     *)
(* These are the clauses on the line primes of the Hecke statements of the   *)
(* ladder in their letters (the Frobenius elements in the form of the ring   *)
(* of integers); the R = T theorems of FLT/ml_rt_top.ml have the same        *)
(* clauses with the values as a function of the prime.                       *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT2_LINES = prove
 (`!(qb:A ring) (l:L ring) (k:K ring) (pl:L->K) (r:(A->A)->K^2^2)
    (rw:(A->A)->L^2^2) p (Vq:num->A->bool) (M:num->A->bool) nl
    (tl:num->num).
        qbar_setting qb /\ prime p /\
        residue_map (l,k) pl /\ noetherian_ring l /\ ring_char k = p /\
        group_homomorphism
         (galois_group(subfield_generated qb {},qb) I,
          general_linear_group l) rw /\
        (!ga. ga IN group_carrier
                    (galois_group(subfield_generated qb {},qb) I)
              ==> ring_matrix_map pl (rw ga) = r ga) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I l
          (ring_kernel (l,k) pl) rw p /\
        (!q. prime q ==> valuation_lies_over qb (Vq q,M q) q) /\
        (!j. j < nl
             ==> prime(tl j) /\ ~(tl j = p) /\ ~((tl j == 1) (mod p)) /\
                 ?e. (e = &1 \/ e = -- &1) /\
                     ml_galois_rep_line_at (subfield_generated qb {},qb) I
                       l rw (tl j) (ring_of_int l e))
        ==> ?zl:num->K.
              (!j. j < nl
                   ==> zl j IN ring_carrier k /\
                       ml_galois_rep_line_at (subfield_generated qb {},qb)
                         I k r (tl j) (zl j)) /\
              (!j. j < nl
                   ==> !f. f IN group_carrier
                                 (decomposition_group
                                   (subfield_generated qb {},qb) I
                                   (M (tl j) INTER
                                    ring_carrier (ring_of_integers qb))) /\
                           (!x. x IN ring_carrier (ring_of_integers qb)
                                ==> ring_sub qb (f x)
                                      (ring_pow qb x (tl j)) IN M (tl j))
                           ==> ~(ring_matrix_det k (r f) =
                                 ring_mul k (zl j) (zl j))) /\
              (!j. j < nl
                   ==> ?z. z IN ring_carrier l /\ pl z = zl j /\
                           ml_galois_rep_line_at
                             (subfield_generated qb {},qb) I l rw (tl j) z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
    (zip ["qs"; "pp"; "rm"; "noe"; "chk"; "hom"; "red"; "cyc"; "pla"; "ch"]
         (CONJUNCTS th))) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "rm" (ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_RING_HOMOMORPHISM) THEN
  USE_THEN "rm" (ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING) THEN
  SUBGOAL_THEN `proper_ideal (l:L ring) (ring_kernel (l,k:K ring) pl)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_PROPER_IDEAL THEN
    MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN USE_THEN "rm" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?z:A. z IN ring_carrier qb /\ ring_order qb z = p EXP n`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `p EXP n`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e:num->int.
        !j. j < nl
            ==> (e j = &1 \/ e j = -- &1) /\
                ml_galois_rep_line_at (subfield_generated (qb:A ring) {},qb)
                  I (l:L ring) (rw:(A->A)->L^2^2) ((tl:num->num) j)
                  (ring_of_int l (e j))`
  (X_CHOOSE_THEN `e:num->int` (LABEL_TAC "sg")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "ch" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < nl
        ==> ml_galois_rep_line_at (subfield_generated (qb:A ring) {},qb) I
              (k:K ring) (r:(A->A)->K^2^2) ((tl:num->num) j)
              (ring_of_int k ((e:num->int) j))`
  (LABEL_TAC "rl") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "sg" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    MATCH_MP_TAC ML_GALOIS_REP_LINE_AT_EQ THEN
    EXISTS_TAC
     `\s:A->A. ring_matrix_map (pl:L->K) ((rw:(A->A)->L^2^2) s)` THEN
    CONJ_TAC THENL
     [BETA_TAC THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "red" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `l:L ring`; `k:K ring`; `pl:L->K`; `rw:(A->A)->L^2^2`;
      `(tl:num->num) j`; `ring_of_int (l:L ring) ((e:num->int) j)`]
     ML_GALOIS_REP_LINE_AT_BASE_CHANGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE MATCH_ACCEPT_TAC RING_OF_INT);
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]);
    ALL_TAC] THEN
  EXISTS_TAC `\j. ring_of_int (k:K ring) ((e:num->int) j)` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THENL
   [CONJ_TAC THENL
     [MATCH_ACCEPT_TAC RING_OF_INT;
      USE_THEN "rl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC;
    EXISTS_TAC `ring_of_int (l:L ring) ((e:num->int) j)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_ACCEPT_TAC RING_OF_INT;
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]);
      USE_THEN "sg" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]] THEN
  X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN
  USE_THEN "ch" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
   [CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th);
    CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
  USE_THEN "pla" (MP_TAC o SPEC `(tl:num->num) j`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `is_frobenius_at (subfield_generated (qb:A ring) {},qb) I
      ((Vq:num->A->bool) (tl j),(M:num->A->bool) (tl j))
      ((tl:num->num) j) f`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`qb:A ring`; `(tl:num->num) j`; `(Vq:num->A->bool) ((tl:num->num) j)`;
      `(M:num->A->bool) ((tl:num->num) j)`; `(tl:num->num) j`; `f:A->A`]
     IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) IN
    group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) I)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IS_FROBENIUS_AT_IN_GALOIS_GROUP THEN
    MAP_EVERY EXISTS_TAC
     [`(Vq:num->A->bool) ((tl:num->num) j)`;
      `(M:num->A->bool) ((tl:num->num) j)`; `(tl:num->num) j`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `l:L ring`; `ring_kernel (l:L ring,k:K ring) pl`;
    `rw:(A->A)->L^2^2`; `p:num`; `(tl:num->num) j`;
    `(Vq:num->A->bool) ((tl:num->num) j)`;
    `(M:num->A->bool) ((tl:num->num) j)`; `f:A->A`]
   GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "detf")] THEN
  USE_THEN "red" (MP_TAC o SPEC `f:A->A`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`;
                 `(rw:(A->A)->L^2^2) f`] RING_MATRIX_DET_MAP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated (qb:A ring) {},qb) I` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "detf" SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  SUBGOAL_THEN
   `ring_mul (k:K ring) (ring_of_int k ((e:num->int) j))
                        (ring_of_int k (e j)) = ring_1 k`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_MUL] THEN
    SUBGOAL_THEN `(e:num->int) j * e j = &1` SUBST1_TAC THENL
     [USE_THEN "sg" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
      CONV_TAC INT_REDUCE_CONV;
      REWRITE_TAC[RING_OF_INT_1]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN
  USE_THEN "chk" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* The lift at a curve that is multiplicative at p, with the lines.          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Tate module as a lift of the p-torsion in a GIVEN basis (P0,Q0), with *)
(* the line at every bad prime t other than p, for a scalar that is the      *)
(* image of an integer e = 1 or -1. This is ML_LIFT_TATE_MULT of FLT/        *)
(* ml_frame_lift_old.ml with that clause added, and its proof: the clause    *)
(* holds for the Tate module in Tate bases (ML_LIFT2_TATE_LINE_MAP) and      *)
(* passes to the conjugate representation rw (ML_GALOIS_REP_LINE_AT_EQUIV).  *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT2_TATE_MULT = prove
 (`!(qb:A ring) (l:L ring) (k:K ring) (pl:L->K) (fz:(num->int->bool)->L)
    A1 A2 A3 A4 A6 p (P0:(A#A)option) (Q0:(A#A)option).
        qbar_setting qb /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_semistable_model (A1,A2,A3,A4,A6) /\
        prime p /\ ~(p = 2) /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) p /\
        residue_map (l,k) pl /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        ring_homomorphism (padic_integer_ring p,l) fz /\
        ec_torsion_basis (qb,ring_of_int qb A1,ring_of_int qb A2,
                          ring_of_int qb A3,ring_of_int qb A4,
                          ring_of_int qb A6) p (P0,Q0)
        ==> ?rw:(A->A)->L^2^2.
              galois_rep_adic (subfield_generated qb {},qb) I l
                (ring_kernel (l,k) pl) rw /\
              (!q. prime q /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\
                   ~(q = p)
                   ==> galois_rep_unramified_at (subfield_generated qb {},qb)
                         I (general_linear_group l) rw q) /\
              (!ga. ga IN group_carrier
                         (galois_group(subfield_generated qb {},qb) I)
                   ==> ring_matrix_map pl (rw ga) =
                       ring_matrix_map (ring_of_int k)
                        (ec_galois_rep (qb,ring_of_int qb A1,ring_of_int qb A2,
                                        ring_of_int qb A3,ring_of_int qb A4,
                                        ring_of_int qb A6) p (P0,Q0) ga)) /\
              galois_rep_det_cyclotomic (subfield_generated qb {},qb) I l
                (ring_kernel (l,k) pl) rw p /\
              galois_rep_ordinary_at (subfield_generated qb {},qb) I l rw p /\
              galois_rep_strict_ordinary_at (subfield_generated qb {},qb) I l
                (ring_kernel (l,k) pl) rw p /\
              (!q. prime q /\ ~(q = p) /\
                   ~ec_good_prime_for (A1,A2,A3,A4,A6) q
                   ==> galois_rep_unipotent_on_inertia_at
                         (subfield_generated qb {},qb) I l rw q) /\
              (!q v m ga.
                   prime q /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\
                   ~(q = p) /\ valuation_lies_over qb (v,m) q /\
                   is_frobenius_at (subfield_generated qb {},qb) I (v,m) q ga
                   ==> ring_matrix_trace l (rw ga) =
                       ring_of_int l (ec_ap (A1,A2,A3,A4,A6) q)) /\
              (!t. prime t /\ ~(t = p) /\
                   ~ec_good_prime_for (A1,A2,A3,A4,A6) t
                   ==> ?e. (e = &1 \/ e = -- &1) /\
                           ml_galois_rep_line_at
                             (subfield_generated qb {},qb) I l rw t
                             (ring_of_int l e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN
   `(&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
    ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~ec_good_prime_for (A1,A2,A3,A4,A6) p` THEN
    REWRITE_TAC[ec_good_prime_for] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_semistable_model (A1,A2,A3,A4,A6)` THEN
    REWRITE_TAC[ec_semistable_model] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`] ML_EXACT_TATE_BASES_EXIST) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`P:num->(A#A)option`; `Q:num->(A#A)option`] THEN
  DISCH_TAC THEN
  ABBREV_TAC `j = ring_kernel (l:L ring,k:K ring) pl` THEN
  SUBGOAL_THEN `ring_ideal (l:L ring) j` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (l:L ring) p IN j` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism (l:L ring,k:K ring) pl`)] THEN
    ASM_SMT_TAC[RING_OF_NUM_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (fz:(num->int->bool)->L)
          (ideal_generated (padic_integer_ring p)
             {padic_integer_map p (&p)}) SUBSET j`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ML_LIFT_PADIC_IDEAL THEN EXISTS_TAC `l:L ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring (l:L ring) j))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`]
      FIRST_RING_EPIMORPHISM_THEOREM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `r0 = \ga:A->A. ring_matrix_map (fz:(num->int->bool)->L)
           (ec_tate_rep (qb,ring_of_int qb A1,ring_of_int qb A2,
                         ring_of_int qb A3,ring_of_int qb A4,
                         ring_of_int qb A6) p (P,Q) ga)` THEN
  MP_TAC(ISPECL [`qb:A ring`; `l:L ring`; `j:L->bool`;
                 `fz:(num->int->bool)->L`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`] ML_PTW_BASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`qb:A ring`; `l:L ring`; `j:L->bool`;
                 `fz:(num->int->bool)->L`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`;
                 `p INSERT {q | ~ec_good_prime_for (A1,A2,A3,A4,A6) q}`]
    EC_TATE_REP_CONDITION_CHARPOLY_FLAT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_INSERT; IN_ELIM_THM; ec_good_prime_for] THEN
    MESON_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[galois_rep_ordinary_condition] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "unr0"))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `l:L ring`; `j:L->bool`;
                 `fz:(num->int->bool)->L`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`;
                 `p INSERT {q | ~ec_good_prime_for (A1,A2,A3,A4,A6) q}`]
    EC_TATE_REP_STRICT_ORDINARY_CONDITION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_INSERT; IN_ELIM_THM; ec_good_prime_for] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[galois_rep_strict_ordinary_condition] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!q. prime q /\ ~(q = p) /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) q
        ==> galois_rep_unipotent_on_inertia_at
              (subfield_generated (qb:A ring) {},qb) I (l:L ring)
              (r0:(A->A)->L^2^2) q`
  (LABEL_TAC "unip0") THENL
   [X_GEN_TAC `q:num` THEN REWRITE_TAC[ec_good_prime_for] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `l:L ring`; `fz:(num->int->bool)->L`;
                   `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                   `p:num`; `P:num->(A#A)option`; `Q:num->(A#A)option`;
                   `q:num`] ML_PTW_UNIP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `ec_semistable_model (A1,A2,A3,A4,A6)` THEN
    REWRITE_TAC[ec_semistable_model] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q v m ga.
        prime q /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\ ~(q = p) /\
        valuation_lies_over (qb:A ring) (v,m) q /\
        is_frobenius_at (subfield_generated qb {},qb) I (v,m) q ga
        ==> ring_matrix_trace (l:L ring) ((r0:(A->A)->L^2^2) ga) =
            ring_of_int l (ec_ap (A1,A2,A3,A4,A6) q)`
  (LABEL_TAC "tr0") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "r0" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(ga:A->A) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) I)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IS_FROBENIUS_AT_IN_GALOIS_GROUP THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `q:num`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `l:L ring`; `fz:(num->int->bool)->L`;
      `ec_tate_rep (qb:A ring,ring_of_int qb A1,ring_of_int qb A2,
                    ring_of_int qb A3,ring_of_int qb A4,
                    ring_of_int qb A6) p (P,Q) ga`]
     RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ML_LIFT_TATE_MATRIX THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `q:num`; `P:num->(A#A)option`;
                   `Q:num->(A#A)option`; `v:A->bool`; `m:A->bool`; `ga:A->A`]
      ML_EXACT_TATE_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[PADIC_INTEGER_MAP_RING_OF_INT] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ASSUME `ring_homomorphism (padic_integer_ring p,l:L ring) fz`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ga. ga IN group_carrier
               (galois_group(subfield_generated (qb:A ring) {},qb) I)
        ==> ring_matrix_map (pl:L->K) ((r0:(A->A)->L^2^2) ga) =
            ring_matrix_map (ring_of_int k)
             (ec_galois_rep (qb,ring_of_int qb A1,ring_of_int qb A2,
                             ring_of_int qb A3,ring_of_int qb A4,
                             ring_of_int qb A6) p
                ((P:num->(A#A)option) 1,(Q:num->(A#A)option) 1) ga)`
  (LABEL_TAC "res0") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "r0" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC ML_LIFT_TATE_RESIDUAL THEN EXISTS_TAC `l:L ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_torsion_basis (qb:A ring,ring_of_int qb A1,ring_of_int qb A2,
                      ring_of_int qb A3,ring_of_int qb A4,
                      ring_of_int qb A6) p
      ((P:num->(A#A)option) 1,(Q:num->(A#A)option) 1)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_tate_bases (qb:A ring,ring_of_int qb A1,ring_of_int qb A2,
                     ring_of_int qb A3,ring_of_int qb A4,
                     ring_of_int qb A6) p
        ((P:num->(A#A)option),(Q:num->(A#A)option))` THEN
    REWRITE_TAC[ec_tate_bases] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT1) THEN REWRITE_TAC[EXP_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
    `ring_of_int qb A1:A`; `ring_of_int qb A2:A`; `ring_of_int qb A3:A`;
    `ring_of_int qb A4:A`; `ring_of_int qb A6:A`; `p:num`;
    `(P:num->(A#A)option) 1`; `(Q:num->(A#A)option) 1`;
    `P0:(A#A)option`; `Q0:(A#A)option`] EC_GALOIS_REP_EQUIV)) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `(P:num->(A#A)option) 1`;
                 `(Q:num->(A#A)option) 1`] ML_RESREP_EC_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[residual_galois_rep] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
    `integer_mod_ring p`; `k:K ring`; `ring_of_int (k:K ring)`;
    `ec_galois_rep (qb:A ring,ring_of_int qb A1,ring_of_int qb A2,
                    ring_of_int qb A3,ring_of_int qb A4,
                    ring_of_int qb A6) p
       ((P:num->(A#A)option) 1,(Q:num->(A#A)option) 1)`;
    `ec_galois_rep (qb:A ring,ring_of_int qb A1,ring_of_int qb A2,
                    ring_of_int qb A3,ring_of_int qb A4,
                    ring_of_int qb A6) p (P0:(A#A)option,Q0:(A#A)option)`]
   GALOIS_REP_EQUIV_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL] THEN
  REWRITE_TAC[galois_rep_equiv] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:K^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ceq"))) THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `c:K^2^2`]
    RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ring_epimorphism];
      ASM_MESON_TAC[RESIDUE_MAP_UNIT; FIELD_UNIT]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cm:L^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `rw = \ga:A->A. ring_matrix_mul (l:L ring) cm
                    (ring_matrix_mul l ((r0:(A->A)->L^2^2) ga)
                                       (ring_matrix_inv l cm))` THEN
  SUBGOAL_THEN
   `!ga:A->A. (rw:(A->A)->L^2^2) ga =
             ring_matrix_mul (l:L ring) cm
              (ring_matrix_mul l (r0 ga) (ring_matrix_inv l cm))`
  (LABEL_TAC "rwdef") THENL
   [EXPAND_TAC "rw" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated (qb:A ring) {},qb) I,
      general_linear_group (l:L ring)) (r0:(A->A)->L^2^2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[galois_rep_adic]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_equiv (subfield_generated (qb:A ring) {},qb) I (l:L ring)
      (r0:(A->A)->L^2^2) rw`
  ASSUME_TAC THENL
   [REWRITE_TAC[galois_rep_equiv] THEN EXISTS_TAC `cm:L^2^2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. prime t /\ ~(t = p) /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) t
        ==> ?e. (e = &1 \/ e = -- &1) /\
                ml_galois_rep_line_at (subfield_generated (qb:A ring) {},qb)
                  I (l:L ring) (r0:(A->A)->L^2^2) t (ring_of_int l e)`
  (LABEL_TAC "line0") THENL
   [X_GEN_TAC `t:num` THEN REWRITE_TAC[ec_good_prime_for] THEN STRIP_TAC THEN
    EXPAND_TAC "r0" THEN MATCH_MP_TAC ML_LIFT2_TATE_LINE_MAP THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_semistable_model (A1,A2,A3,A4,A6)` THEN
    REWRITE_TAC[ec_semistable_model] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `rw:(A->A)->L^2^2` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ADIC_EQUIV THEN
    EXISTS_TAC `r0:(A->A)->L^2^2` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_EQUIV THEN
    EXISTS_TAC `r0:(A->A)->L^2^2` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "unr0" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_INSERT; IN_ELIM_THM];
    X_GEN_TAC `ga:A->A` THEN DISCH_TAC THEN
    USE_THEN "rwdef" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `(r0:(A->A)->L^2^2) ga IN group_carrier(general_linear_group (l:L ring))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism
         (galois_group(subfield_generated (qb:A ring) {},qb) I,
          general_linear_group (l:L ring)) (r0:(A->A)->L^2^2)` THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`general_linear_group (l:L ring):(L^2^2)group`;
                   `cm:L^2^2`] GROUP_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`general_linear_group (l:L ring):(L^2^2)group`;
                   `(r0:(A->A)->L^2^2) ga`;
                   `ring_matrix_inv (l:L ring) (cm:L^2^2)`]
      GROUP_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (l:L ring) (cm:L^2^2) /\
      ring_matrix l (ring_matrix_inv l cm) /\
      ring_matrix l ((r0:(A->A)->L^2^2) ga) /\
      ring_matrix l (ring_matrix_mul l (r0 ga) (ring_matrix_inv l cm))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `cm:L^2^2`]
      RING_MATRIX_MAP_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`]
      (INST_TYPE [`:2`,`:N`; `:2`,`:M`; `:2`,`:P`] RING_MATRIX_MAP_MUL)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "res0" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "ceq" (fun th -> ASM_SIMP_TAC[th]);
    MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_EQUIV THEN
    EXISTS_TAC `r0:(A->A)->L^2^2` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_EQUIV THEN
    EXISTS_TAC `r0:(A->A)->L^2^2` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_STRICT_ORDINARY_AT_EQUIV THEN
    EXISTS_TAC `r0:(A->A)->L^2^2` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_EQUIV THEN
    EXISTS_TAC `r0:(A->A)->L^2^2` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "unip0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `ga:A->A`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `l:L ring`; `r0:(A->A)->L^2^2`; `rw:(A->A)->L^2^2`; `ga:A->A`]
     GALOIS_REP_EQUIV_CHARPOLY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IS_FROBENIUS_AT_IN_GALOIS_GROUP THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `q:num`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    USE_THEN "tr0" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    USE_THEN "line0" (MP_TAC o SPEC `t:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ML_GALOIS_REP_LINE_AT_EQUIV THEN
    EXISTS_TAC `r0:(A->A)->L^2^2` THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE MATCH_ACCEPT_TAC RING_OF_INT)]);;

(* ========================================================================= *)
(* From the point of the top Hecke ring to the eigenform.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let t be a function on the Galois group with t f = the image of ec_ap w q *)
(* at the Frobenius elements of the good primes q <> p, and let fm be an     *)
(* eigenform of a SQUAREFREE level N supported on Smin and on two chains of  *)
(* bad primes qi, tl, whose coefficients at the primes outside Smin and the  *)
(* chains are carried to the values of t at the Frobenius elements by an     *)
(* injective homomorphism e. Then every prime of N is bad (p too, if it      *)
(* divides N) and fm has the coefficients of the curve at the good primes    *)
(* other than p. (ML_LIFT_HINGE of FLT/ml_frame_lift_old.ml for two          *)
(* chains and a squarefree level; its proof.)                                *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT2_HINGE = prove
 (`!(qb:A ring) (l:L ring) p A1 A2 A3 A4 A6 (Smin:num->bool) ni
    (qi:num->num) nl (tl:num->num) N (fm:complex->complex) (e:complex->L)
    (t:(A->A)->L).
        qbar_setting qb /\ prime p /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (p divides N ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) p) /\
        (!q. prime q /\ ~(q = p)
             ==> (q IN Smin <=>
                  ~ec_galois_unramified_at (subfield_generated qb {},qb) I
                    (qb,ring_of_int qb A1,ring_of_int qb A2,
                     ring_of_int qb A3,ring_of_int qb A4,
                     ring_of_int qb A6) p q)) /\
        (!j. j < ni ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) (qi j)) /\
        (!j. j < nl ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) (tl j)) /\
        squarefree N /\
        (!q. prime q /\ q divides N
             ==> q IN Smin \/ (?j. j < ni /\ q = qi j) \/
                 (?j. j < nl /\ q = tl j)) /\
        gamma0_normalized_eigenform N 2 fm /\
        ring_monomorphism
         (subring_generated complex_ring
           {qcoefficient (&1) fm q | q |
            prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = qi j)) /\
            (!j. j < nl ==> ~(q = tl j))},l) e /\
        (!q v m f.
             prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = qi j)) /\
             (!j. j < nl ==> ~(q = tl j)) /\
             valuation_lies_over qb (v,m) q /\
             is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
             ==> t f = e(qcoefficient (&1) fm q)) /\
        (!q v m f.
             prime q /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\ ~(q = p) /\
             valuation_lies_over qb (v,m) q /\
             is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
             ==> t f = ring_of_int l (ec_ap (A1,A2,A3,A4,A6) q))
        ==> ?N (fm:complex->complex).
              squarefree N /\
              (!q. prime q /\ q divides N
                   ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) q) /\
              gamma0_normalized_eigenform N 2 fm /\
              (!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\
                   ~(l = p)
                   ==> qcoefficient (&1) fm l =
                       Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (i,c) ->
      if i = 4 then LABEL_TAC "sm" c else if i = 8 then LABEL_TAC "lev" c
      else if i = 5 then LABEL_TAC "qib" c else if i = 6 then LABEL_TAC "tlb" c
      else if i = 11 then LABEL_TAC "te" c
      else if i = 12 then LABEL_TAC "tap" c else ASSUME_TAC c)
     (zip (0--12) cs)) THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `fm:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  CONJ_TAC THEN X_GEN_TAC `q:num` THEN STRIP_TAC THENL
   [ASM_CASES_TAC `q:num = p` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`; `q:num`; `A1:int`; `A2:int`;
                   `A3:int`; `A4:int`; `A6:int`] ML_LIFT_UNR_GOOD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "lev" (MP_TAC o SPEC `q:num`) THEN
    REMOVE_THEN "sm" (MP_TAC o SPEC `q:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `j:num`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
     [REMOVE_THEN "qib" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "tlb" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `q:num`; `A1:int`; `A2:int`;
                 `A3:int`; `A4:int`; `A6:int`] ML_LIFT_UNR_GOOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((q:num) IN Smin)` ASSUME_TAC THENL
   [REMOVE_THEN "sm" (MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < ni ==> ~(q = (qi:num->num) j)` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    REMOVE_THEN "qib" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < nl ==> ~(q = (tl:num->num) j)` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    REMOVE_THEN "tlb" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`] SER_PLACE_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:A->A`) THEN
  MP_TAC(ISPECL
   [`{qcoefficient (&1) (fm:complex->complex) q | q |
      prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = (qi:num->num) j)) /\
      (!j. j < nl ==> ~(q = (tl:num->num) j))}`;
    `l:L ring`; `e:complex->L`]
   RING_HOMOMORPHISM_FROM_COMPLEX_SUBRING_OF_INT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPEC `ec_ap (A1,A2,A3,A4,A6) q`) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 2)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM] THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "te" (MP_TAC o SPECL
     [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
    REMOVE_THEN "tap" (MP_TAC o SPECL
     [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A matrix of size two with the characteristic polynomial of the identity   *)
(* has trace 2; so a representation that is unipotent on inertia at q has    *)
(* trace 2 on every inertia group at q.                                      *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT2_TRACE2 = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^2^2) q v m s.
        galois_rep_unipotent_on_inertia_at (subfield_generated k {},k) I a
          r q /\
        ring_matrix a (r s) /\
        valuation_lies_over k (v,m) q /\
        s IN group_carrier
               (inertia_group (subfield_generated k {},k) I
                  (subring_generated k v) m)
        ==> ring_matrix_trace a (r s) = ring_of_num a 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPECL
    [`v:A->bool`; `m:A->bool`; `s:A->A`]) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_EQ_2; RING_MATRIX_1] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[RING_MATRIX_TRACE_1_2; ARITH_RULE `2 = SUC 1`; ring_of_num;
              RING_OF_NUM_1]);;

(* ========================================================================= *)
(* The two chains of the inserted primes.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The bad primes q <> p at which the p-torsion is unramified are finitely   *)
(* many (they divide the discriminant). Those that are 1 modulo p are        *)
(* enumerated as qi 0, .., qi (ni - 1), the others as tl 0, .., tl (nl - 1), *)
(* each without repetition. The clauses are in the forms in which the R = T  *)
(* theorems and the Hecke statements of the ladder with two kinds of rungs   *)
(* take them (Smin: p and the primes at which the p-torsion is ramified).    *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT2_CHAINS =
  let inb =
   `\q. prime q /\ ~(q = p) /\
        ~ec_good_prime_for (A1,A2,A3,A4,A6) q /\
        ec_galois_unramified_at (subfield_generated (qb:A ring) {},qb) I
          (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
           ring_of_int qb A4,ring_of_int qb A6) p q`
  and qv = `q:num` in
  let chain c =
    BETA_RULE(ISPEC (mk_abs(qv,mk_conj(mk_comb(inb,qv),mk_comb(c,qv))))
                    ML_LIFT_GOOD_CHAIN) in
  let ch1 = chain `\q:num. (q == 1) (mod p)`
  and ch2 = chain `\q:num. ~((q == 1) (mod p))`
  and fin_tac =
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{d:num | (&d:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)}` THEN
    ASM_SIMP_TAC[FINITE_NUM_INT_DIVISORS] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; ec_good_prime_for] THEN MESON_TAC[]
  and proj_tac lab =
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN lab (MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] in
  prove
   (`!(qb:A ring) p A1 A2 A3 A4 A6 (Smin:num->bool).
          ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
          (!q. prime q /\ ~(q = p)
               ==> (q IN Smin <=>
                    ~ec_galois_unramified_at (subfield_generated qb {},qb) I
                      (qb,ring_of_int qb A1,ring_of_int qb A2,
                       ring_of_int qb A3,ring_of_int qb A4,
                       ring_of_int qb A6) p q))
          ==> ?ni (qi:num->num) nl (tl:num->num).
                (!j. j < ni
                     ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) (qi j) /\
                         ec_galois_unramified_at (subfield_generated qb {},qb)
                           I (qb,ring_of_int qb A1,ring_of_int qb A2,
                              ring_of_int qb A3,ring_of_int qb A4,
                              ring_of_int qb A6) p (qi j) /\
                         (qi j == 1) (mod p)) /\
                (!j. j < nl
                     ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) (tl j) /\
                         ec_galois_unramified_at (subfield_generated qb {},qb)
                           I (qb,ring_of_int qb A1,ring_of_int qb A2,
                              ring_of_int qb A3,ring_of_int qb A4,
                              ring_of_int qb A6) p (tl j) /\
                         ~((tl j == 1) (mod p))) /\
                (!q. prime q /\ ~(q = p) /\
                     ~ec_good_prime_for (A1,A2,A3,A4,A6) q /\
                     ec_galois_unramified_at (subfield_generated qb {},qb) I
                       (qb,ring_of_int qb A1,ring_of_int qb A2,
                        ring_of_int qb A3,ring_of_int qb A4,
                        ring_of_int qb A6) p q
                     ==> (?j. j < ni /\ q = qi j) \/
                         (?j. j < nl /\ q = tl j)) /\
                (!j. j < ni
                     ==> prime(qi j) /\ ~(qi j = p) /\ ~(qi j IN Smin)) /\
                (!i j. i < j /\ j < ni ==> ~(qi i = qi j)) /\
                (!j. j < nl
                     ==> prime(tl j) /\ ~(tl j = p) /\ ~(tl j IN Smin) /\
                         (!i. i < ni ==> ~(tl j = qi i))) /\
                (!i j. i < j /\ j < nl ==> ~(tl i = tl j)) /\
                (!j. j < ni
                     ==> prime(qi j) /\ ~(qi j = p) /\
                         ~ec_good_prime_for (A1,A2,A3,A4,A6) (qi j)) /\
                (!j. j < nl
                     ==> prime(tl j) /\ ~(tl j = p) /\
                         ~ec_good_prime_for (A1,A2,A3,A4,A6) (tl j) /\
                         ~((tl j == 1) (mod p)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sm")) THEN
    MP_TAC ch1 THEN ANTS_TAC THENL [fin_tac; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ni:num` (X_CHOOSE_THEN `qi:num->num`
     (CONJUNCTS_THEN2 (LABEL_TAC "q1")
       (CONJUNCTS_THEN2 (LABEL_TAC "q2") (LABEL_TAC "q3"))))) THEN
    MP_TAC ch2 THEN ANTS_TAC THENL [fin_tac; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `nl:num` (X_CHOOSE_THEN `tl:num->num`
     (CONJUNCTS_THEN2 (LABEL_TAC "t1")
       (CONJUNCTS_THEN2 (LABEL_TAC "t2") (LABEL_TAC "t3"))))) THEN
    MAP_EVERY EXISTS_TAC
     [`ni:num`; `qi:num->num`; `nl:num`; `tl:num->num`] THEN
    REPEAT CONJ_TAC THENL
     [proj_tac "q1";
      proj_tac "t1";
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `((q:num) == 1) (mod p)` THENL
       [DISJ1_TAC THEN USE_THEN "q3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISJ2_TAC THEN USE_THEN "t3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      proj_tac "q1" THEN
      REMOVE_THEN "sm" (MP_TAC o SPEC `(qi:num->num) j`) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "q2" ACCEPT_TAC;
      proj_tac "t1" THEN
      CONJ_TAC THENL
       [REMOVE_THEN "sm" (MP_TAC o SPEC `(tl:num->num) j`) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        DISCH_THEN(ASSUME_TAC o SYM) THEN
        REMOVE_THEN "q1" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]];
      USE_THEN "t2" ACCEPT_TAC;
      proj_tac "q1";
      proj_tac "t1"]);;

(* ========================================================================= *)
(* The lift at a curve that is good at p, with the lines.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Tate module over the coefficient ring l in Tate bases through a GIVEN *)
(* basis (P0,Q0) of the p-torsion (EC_TATE_BASES_EXTEND): it reduces to the  *)
(* p-torsion in that basis, is adic, unramified at the good primes other     *)
(* than p, has cyclotomic determinant, is flat at p, unipotent on inertia at *)
(* the bad primes, has the traces ec_ap at the Frobenius elements of the     *)
(* good primes (ML_LIFT_GOOD_TATE of FLT/ml_frame_lift_good.ml), and         *)
(* has the line at every bad prime with the image of an integer 1 or -1      *)
(* (ML_LIFT2_TATE_LINE_MAP). The statement has the form of                   *)
(* ML_LIFT2_TATE_MULT.                                                       *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT2_TATE_GOOD = prove
 (`!(qb:A ring) (l:L ring) (k:K ring) (pl:L->K) (fz:(num->int->bool)->L)
    A1 A2 A3 A4 A6 p (P0:(A#A)option) (Q0:(A#A)option).
        qbar_setting qb /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_semistable_model (A1,A2,A3,A4,A6) /\
        prime p /\ ~(p = 2) /\ ec_good_prime_for (A1,A2,A3,A4,A6) p /\
        residue_map (l,k) pl /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        ring_homomorphism (padic_integer_ring p,l) fz /\
        ec_torsion_basis (qb,ring_of_int qb A1,ring_of_int qb A2,
                          ring_of_int qb A3,ring_of_int qb A4,
                          ring_of_int qb A6) p (P0,Q0)
        ==> ?rw:(A->A)->L^2^2.
              galois_rep_adic (subfield_generated qb {},qb) I l
                (ring_kernel (l,k) pl) rw /\
              (!q. prime q /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\
                   ~(q = p)
                   ==> galois_rep_unramified_at (subfield_generated qb {},qb)
                         I (general_linear_group l) rw q) /\
              (!ga. ga IN group_carrier
                         (galois_group(subfield_generated qb {},qb) I)
                   ==> ring_matrix_map pl (rw ga) =
                       ring_matrix_map (ring_of_int k)
                        (ec_galois_rep (qb,ring_of_int qb A1,ring_of_int qb A2,
                                        ring_of_int qb A3,ring_of_int qb A4,
                                        ring_of_int qb A6) p (P0,Q0) ga)) /\
              galois_rep_det_cyclotomic (subfield_generated qb {},qb) I l
                (ring_kernel (l,k) pl) rw p /\
              galois_rep_flat_at (subfield_generated qb {},qb) I l
                (ring_kernel (l,k) pl) rw p /\
              (!q. prime q /\ ~(q = p) /\
                   ~ec_good_prime_for (A1,A2,A3,A4,A6) q
                   ==> galois_rep_unipotent_on_inertia_at
                         (subfield_generated qb {},qb) I l rw q) /\
              (!q v m ga.
                   prime q /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\
                   ~(q = p) /\ valuation_lies_over qb (v,m) q /\
                   is_frobenius_at (subfield_generated qb {},qb) I (v,m) q ga
                   ==> ring_matrix_trace l (rw ga) =
                       ring_of_int l (ec_ap (A1,A2,A3,A4,A6) q)) /\
              (!t. prime t /\ ~(t = p) /\
                   ~ec_good_prime_for (A1,A2,A3,A4,A6) t
                   ==> ?e. (e = &1 \/ e = -- &1) /\
                           ml_galois_rep_line_at
                             (subfield_generated qb {},qb) I l rw t
                             (ring_of_int l e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  ABBREV_TAC `j = ring_kernel (l:L ring,k:K ring) pl` THEN
  SUBGOAL_THEN `ring_ideal (l:L ring) j` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (l:L ring) p IN j` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism (l:L ring,k:K ring) pl`)] THEN
    ASM_SMT_TAC[RING_OF_NUM_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (fz:(num->int->bool)->L)
          (ideal_generated (padic_integer_ring p)
             {padic_integer_map p (&p)}) SUBSET j`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ML_LIFT_PADIC_IDEAL THEN EXISTS_TAC `l:L ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring (l:L ring) j))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`]
      FIRST_RING_EPIMORPHISM_THEOREM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `~(ring_char (qb:A ring) = p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `ring_of_int (qb:A ring) A1`; `ring_of_int (qb:A ring) A2`;
    `ring_of_int (qb:A ring) A3`; `ring_of_int (qb:A ring) A4`;
    `ring_of_int (qb:A ring) A6`; `p:num`; `P0:(A#A)option`;
    `Q0:(A#A)option`] EC_TATE_BASES_EXTEND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE MATCH_ACCEPT_TAC RING_OF_INT);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num->(A#A)option`
   (X_CHOOSE_THEN `Q:num->(A#A)option`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "q1"))))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `l:L ring`; `j:L->bool`; `fz:(num->int->bool)->L`;
    `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `P:num->(A#A)option`; `Q:num->(A#A)option`] ML_LIFT_GOOD_TATE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["t1"; "t2"; "t3"; "t4"; "t5"; "t6"; "t7"] (CONJUNCTS th))) THEN
  EXISTS_TAC
   `\sg:A->A. ring_matrix_map (fz:(num->int->bool)->L)
               (ec_tate_rep (qb:A ring,ring_of_int qb A1,ring_of_int qb A2,
                             ring_of_int qb A3,ring_of_int qb A4,
                             ring_of_int qb A6) p (P,Q) sg)` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "t1" ACCEPT_TAC;
    USE_THEN "t2" ACCEPT_TAC;
    X_GEN_TAC `ga:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `l:L ring`; `k:K ring`; `pl:L->K`;
      `fz:(num->int->bool)->L`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
      `A6:int`; `p:num`; `P:num->(A#A)option`; `Q:num->(A#A)option`;
      `ga:A->A`] ML_LIFT_TATE_RESIDUAL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "p1" SUBST1_TAC THEN USE_THEN "q1" SUBST1_TAC THEN REFL_TAC;
    USE_THEN "t4" ACCEPT_TAC;
    USE_THEN "t5" ACCEPT_TAC;
    USE_THEN "t6" ACCEPT_TAC;
    USE_THEN "t7" ACCEPT_TAC;
    X_GEN_TAC `t:num` THEN REWRITE_TAC[ec_good_prime_for] THEN STRIP_TAC THEN
    MATCH_MP_TAC ML_LIFT2_TATE_LINE_MAP THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_semistable_model (A1,A2,A3,A4,A6)` THEN
    REWRITE_TAC[ec_semistable_model] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The inputs of the Hecke statements.                                       *)
(* ------------------------------------------------------------------------- *)

(* the body of a statement: the implication whose antecedent begins with    *)
(* qbar_setting                                                             *)
let mll2_is_frame (t:term) : bool =
  is_imp t &&
  (match hd(conjuncts(lhand t)) with
     Comb(Const("qbar_setting",_),_) -> true
   | _ -> false);;

(* mll2_open hk, for hk = |- C1 ==> .. ==> !qb k r .. . O1 ==> .. ==> FRAME *)
(* ==> ?..: the inputs C in front; the inputs O after the binders, at the   *)
(* field k:A ring and the prime p; and the theorem with these inputs as     *)
(* hypotheses, generalized over the other binders: C, O |- !k r .. . FRAME  *)
(* ==> ?.. . The types: the ring l is that of ML_LIFT_COEFF_DATA, the       *)
(* residue field its quotient. An input in which another binder occurs is   *)
(* refused.                                                                 *)
let mll2_open (hk:thm) : term list * term list * thm =
  let rec front t = if is_imp t then front(rand t) else t in
  let vs0 = fst(strip_forall(front(concl hk))) in
  let ty nm = type_of(find (fun v -> fst(dest_var v) = nm) vs0) in
  let tyin = itlist2 type_match [ty "qb"; ty "k"; ty "l"]
    [`:A ring`; `:((num->complex->bool)->bool)ring`;
     `:(num->complex->bool)ring`] [] in
  let rec strip ins th =
    if is_imp(concl th) && not(mll2_is_frame(concl th)) then
      let a = lhand(concl th) in strip (ins @ [a]) (MP th (ASSUME a))
    else ins,th in
  let cl,th1 = strip [] (INST_TYPE tyin hk) in
  let vs = fst(strip_forall(concl th1)) in
  let fixed v = mem (fst(dest_var v)) ["qb"; "p"] in
  let ws = map (fun v -> match fst(dest_var v) with
                           "qb" -> `k:A ring` | "p" -> `p:num` | _ -> v) vs in
  let op,th2 = strip [] (SPECL ws th1) in
  let rest = filter (fun v -> not(fixed v)) vs in
  if not(mll2_is_frame(concl th2)) then failwith "mll2_open: no frame"
  else if exists (fun i -> exists (fun v -> vfree_in v i) rest) (cl @ op)
  then failwith "mll2_open: an input with another variable of the frame"
  else cl,op,GENL rest th2;;

(* the statement of a lift: the inputs cl in front of the binders of the    *)
(* body !k p A1 A2 A3 A4 A6 N0. (qbar_setting k /\ ..) ==> .., the inputs   *)
(* op after them                                                            *)
let mll2_final_tm (cl:term list) (op:term list) (body:term) : term =
  let vs,b = strip_forall body in
  itlist (curry mk_imp) cl (list_mk_forall(vs,itlist (curry mk_imp) op b));;

(* the first step of the two proofs: the inputs are dropped from the goal   *)
(* (they come back as hypotheses of the opened Hecke theorem, and the       *)
(* justification of this step discharges them)                              *)
let MLL2_INPUTS_TAC : tactic =
  REPEAT(DISCH_THEN(K ALL_TAC)) THEN REPEAT GEN_TAC THEN
  REPEAT(W(fun (asl,w) ->
    if is_imp w && not(mll2_is_frame w) then DISCH_THEN(K ALL_TAC)
    else NO_TAC));;

(* a theorem instantiated by the names of its outer variables: a name of    *)
(* the list sp gets its term, every other name the free variable of that    *)
(* name in the assumptions; the result is beta-normal                       *)
let MLL2_BETA_RULE = CONV_RULE(TOP_DEPTH_CONV BETA_CONV);;

let mll2_inst (sp:(string*term) list) (asl:(string*thm) list) (th:thm) =
  let fvs = freesl(map (concl o snd) asl) in
  let pick b =
    let nm = fst(dest_var b) in
    try assoc nm sp with Failure _ ->
    try find (fun x -> fst(dest_var x) = nm) fvs
    with Failure _ -> failwith ("mll2_inst: " ^ nm) in
  MLL2_BETA_RULE(ISPECL (map pick (fst(strip_forall(concl th)))) th);;

(* every conjunct of the goal is an assumption, a reflexivity, or an        *)
(* assumption with its two sides exchanged                                  *)
let MLL2_CONJ_TAC:tactic =
  FIRST_ASSUM ACCEPT_TAC ORELSE REFL_TAC ORELSE
  FIRST_ASSUM(ACCEPT_TAC o GSYM);;

let MLL2_ASM_TAC:tactic = REPEAT CONJ_TAC THEN MLL2_CONJ_TAC;;

(* an equation !x. s = t is assumed with its two sides exchanged: in that   *)
(* form "r g = r (res g)" and "delta' f = delta' (res f)" cannot make the   *)
(* rewriting tactics loop                                                   *)
let MLL2_ASSUME_TAC (th:thm) : tactic =
  let c = concl th in
  if is_forall c && is_eq(snd(dest_forall c)) then ASSUME_TAC(GSYM th)
  else ASSUME_TAC th;;

(* a lemma whose hypotheses are all among the assumptions                   *)
let MLL2_USE_TAC (th:thm) : tactic =
  MP_TAC(MLL2_BETA_RULE th) THEN ANTS_TAC THENL [MLL2_ASM_TAC; ALL_TAC];;

(* the group, the topology and the restriction of the set Sp (the Q-bar of  *)
(* the statements is the variable k)                                        *)
let mll2_gs =
 `galois_group
   (subfield_generated (k:A ring) {},
    subfield_generated k
     (maximal_unramified_outside (subfield_generated k {},k) I
       (Sp:(A->bool)->bool))) I`;;

let mll2_tops =
 `krull_topology
   (subfield_generated (k:A ring) {},
    subfield_generated k
     (maximal_unramified_outside (subfield_generated k {},k) I
       (Sp:(A->bool)->bool))) I`;;

let mll2_res =
 `\(f:A->A) (x:A).
     if x IN maximal_unramified_outside (subfield_generated (k:A ring) {},k) I
              (Sp:(A->bool)->bool)
     then f x else x`;;

let mll2_special =
  ["G'",mll2_gs; "top'",mll2_tops; "res",mll2_res; "qb",`k:A ring`;
   "k",`kf:((num->complex->bool)->bool)ring`; "S",`Sp:(A->bool)->bool`;
   "V",`Vq:num->A->bool`;
   "emb",`ring_of_int (kf:((num->complex->bool)->bool)ring)`];;

(* the basis of the p-torsion in the lemmas that name it P0, Q0 (in the top *)
(* theorem P0 is a matrix)                                                  *)
let mll2_pq = ["P0",`Pt:(A#A)option`; "Q0",`Qt:(A#A)option`];;

(* a lemma instantiated by the names of its variables, with all its         *)
(* hypotheses among the assumptions                                         *)
let MLL2_LEMMA_TAC (extra:(string*term) list) (th:thm) : tactic =
  W(fun (asl,w) -> MLL2_USE_TAC(mll2_inst (extra @ mll2_special) asl th));;

(* the free variable of a name in the assumptions, and an application       *)
let mll2_fv (asl:(string*thm) list) (nm:string) =
  find (fun x -> fst(dest_var x) = nm) (freesl(map (concl o snd) asl));;

let mll2_has_const (nm:string) (th:thm) =
  can (find_term (fun t -> is_const t && fst(dest_const t) = nm)) (concl th);;

let mll2_has_var (nm:string) (th:thm) =
  can (find_term (fun t -> is_var t && fst(dest_var t) = nm)) (concl th);;

(* ------------------------------------------------------------------------- *)
(* The common front of the two proofs, for the level lev of the given        *)
(* residual modularity (N0 or N0 * p): the steps (1) to (4) of the header.   *)
(* It leaves the goal with the data k (the given Q-bar), M0, f0, mi, l, kf,  *)
(* pl, fz, iota, Sp, Smin, Vq, M, the two chains ni, qi, nl, tl and their   *)
(* properties as assumptions (the labelled ones are named in the comments).  *)
(* ------------------------------------------------------------------------- *)

let MLL2_FRONT1_TAC (lev:term) : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN (mk_neg(mk_eq(lev,`0`))) ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[SQUAREFREE_0; PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\ ~(q = p) /\ ec_good_prime_for (A1,A2,A3,A4,A6) q
        ==> ec_galois_unramified_at (subfield_generated (k:A ring) {},k) I
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p q`
  (LABEL_TAC "ug") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ML_LIFT_UNR_GOOD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* (1) the newform and the coefficient ring *)
  MP_TAC(SPECL [`p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                lev] ML_RESREP_NEWFORM_RM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `f0:complex->complex`
   (X_CHOOSE_THEN `mi:complex->bool`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  SUBGOAL_THEN `~(M0 = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `M0:num`; `f0:complex->complex`; `mi:complex->bool`]
    ML_LIFT_COEFF_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(num->complex->bool)ring`
   (X_CHOOSE_THEN `kf:((num->complex->bool)->bool)ring`
    (X_CHOOSE_THEN `pl:(num->complex->bool)->(num->complex->bool)->bool`
     (X_CHOOSE_THEN `fz:(num->int->bool)->num->complex->bool`
      (X_CHOOSE_THEN `iota:complex->num->complex->bool`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_RING_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_monomorphism
     (integer_mod_ring p,kf:((num->complex->bool)->bool)ring)
     (ring_of_int kf)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_MONOMORPHISM_INTEGER_MOD_RING_OF_INT]; ALL_TAC] THEN
  (* "congl": the coefficients of f0 reduce to those of the curve *)
  SUBGOAL_THEN
   (vsubst [lev,`lev:num`]
     `!q. prime q /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\
          ~(q divides lev) /\ ~(q = p)
          ==> (pl:(num->complex->bool)->(num->complex->bool)->bool)
                ((iota:complex->num->complex->bool)
                   (qcoefficient (&1) (f0:complex->complex) q)) =
              ring_of_int (kf:((num->complex->bool)->bool)ring)
                (ec_ap (A1,A2,A3,A4,A6) q)`)
  (LABEL_TAC "congl") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
      is_forall(concl th) && mll2_has_var "mi" th &&
      not(mll2_has_var "iota" th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`qcoefficient (&1) (f0:complex->complex) q`; `ec_ap (A1,A2,A3,A4,A6) q`]
     o
     check (fun th ->
      mll2_has_var "iota" th && mll2_has_var "mi" th &&
      length(fst(strip_forall(concl th))) = 2)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM; IN_UNIV] THEN
      MESON_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  (* (2) the sets of primes, the places, the chain *)
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] ML_LIFT_FRAME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Sp:(A->bool)->bool` (X_CHOOSE_THEN `Smin:num->bool`
   (X_CHOOSE_THEN `Vq:num->A->bool` (X_CHOOSE_THEN `M:num->A->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pin")
      (CONJUNCTS_THEN2 (LABEL_TAC "smp") (CONJUNCTS_THEN2 (LABEL_TAC "pla")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sm")))))))))))) THEN
  SUBGOAL_THEN
   `valuation_lies_over (k:A ring) ((Vq:num->A->bool) p,(M:num->A->bool) p) p`
  ASSUME_TAC THENL
   [USE_THEN "pla" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `Smin:num->bool`] ML_LIFT2_CHAINS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sm" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ni:num` (X_CHOOSE_THEN `qi:num->num`
   (X_CHOOSE_THEN `nl:num` (X_CHOOSE_THEN `tl:num->num` (fun th ->
      let cj = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC cj THEN
      LABEL_TAC "chx" (el 2 cj) THEN LABEL_TAC "chq" (el 7 cj) THEN
      LABEL_TAC "cht" (el 8 cj))))));;

(* The second part of the front: the primes of the lift conditions ("g2" a   *)
(* prime outside Smin and the two chains is good and not p; "g6" a prime of  *)
(* Smin other than p is bad), then the residual representation r with d, Pt, *)
(* Qt ("link"), the Tate module rw by the theorem tate (ML_LIFT2_TATE_MULT   *)
(* or ML_LIFT2_TATE_GOOD: "rwres" it reduces to r; "L2", "L6" the lift       *)
(* conditions at the primes; "L6b" unipotent at every bad prime other than   *)
(* p; "ttr" its Frobenius traces; "lin" its lines), delta', and the values   *)
(* zl of the line primes with the residual line clauses and the lines of the *)
(* lift (ML_LIFT2_LINES).                                                    *)

let MLL2_FRONT2_TAC (tate:thm) : tactic =
  SUBGOAL_THEN
   `!q. prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = (qi:num->num) j)) /\
        (!j. 0 <= j /\ j < nl ==> ~(q = (tl:num->num) j))
        ==> prime q /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\ ~(q = p)`
  (LABEL_TAC "g2") THENL
   [X_GEN_TAC `q:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "nq") (LABEL_TAC "nt")))) THEN
    SUBGOAL_THEN `~(q:num = p)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((p:num) IN Smin)` THEN
      USE_THEN "pin" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN DISCH_TAC THEN
    USE_THEN "sm" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "chx" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `j:num`
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THENL
     [REMOVE_THEN "nq" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "nt" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[LE_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN Smin /\ ~(q = p)
        ==> prime q /\ ~(q = p) /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) q`
  (LABEL_TAC "g6") THENL
   [USE_THEN "sm" (fun sm -> USE_THEN "smp" (fun smp ->
      USE_THEN "ug" (fun ug -> MESON_TAC[sm; smp; ug])));
    ALL_TAC] THEN
  (* (3) the residual representation *)
  MLL2_LEMMA_TAC [] ML_RB_DATA_H THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(A->A)->((num->complex->bool)->bool)^2^2`
   (REPEAT_TCL CONJUNCTS_THEN MLL2_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d:num` o check (fun th ->
    is_exists(concl th) &&
    fst(dest_var(fst(dest_exists(concl th)))) = "d")) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Pt:(A#A)option`
   (X_CHOOSE_THEN `Qt:(A#A)option`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "link"))) o check (fun th ->
    is_exists(concl th) &&
    fst(dest_var(fst(dest_exists(concl th)))) = "P")) THEN
  (* (4) the Tate module *)
  MLL2_LEMMA_TAC mll2_pq tate THEN
  DISCH_THEN(X_CHOOSE_THEN `rw:(A->A)->(num->complex->bool)^2^2` (fun th ->
    let cj = CONJUNCTS th in
    let n = length cj in
    ASSUME_TAC (el 0 cj) THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list (n - 6) (snd(chop_list 3 cj)))) THEN
    LABEL_TAC "L2g" (el 1 cj) THEN LABEL_TAC "tres" (el 2 cj) THEN
    LABEL_TAC "L6b" (el (n - 3) cj) THEN LABEL_TAC "ttr" (el (n - 2) cj) THEN
    LABEL_TAC "lin" (el (n - 1) cj))) THEN
  SUBGOAL_THEN
   `!ga. ga IN group_carrier
               (galois_group(subfield_generated (k:A ring) {},k) I)
        ==> ring_matrix_map
              (pl:(num->complex->bool)->(num->complex->bool)->bool)
              ((rw:(A->A)->(num->complex->bool)^2^2) ga) =
            (r:(A->A)->((num->complex->bool)->bool)^2^2) ga`
  (LABEL_TAC "rwres") THENL
   [X_GEN_TAC `ga:A->A` THEN DISCH_TAC THEN
    USE_THEN "tres" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    USE_THEN "link" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated (k:A ring) {},k) I,
      general_linear_group (l:(num->complex->bool)ring))
     (rw:(A->A)->(num->complex->bool)^2^2)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ACCEPT_TAC(MATCH_MP GALOIS_REP_ADIC_IMP_HOMOMORPHISM th));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = (qi:num->num) j)) /\
        (!j. 0 <= j /\ j < nl ==> ~(q = (tl:num->num) j))
        ==> galois_rep_unramified_at (subfield_generated (k:A ring) {},k) I
              (general_linear_group (l:(num->complex->bool)ring))
              (rw:(A->A)->(num->complex->bool)^2^2) q`
  (LABEL_TAC "L2") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "L2g" MATCH_MP_TAC THEN USE_THEN "g2" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN Smin /\ ~(q = p)
        ==> galois_rep_unipotent_on_inertia_at
              (subfield_generated (k:A ring) {},k) I
              (l:(num->complex->bool)ring)
              (rw:(A->A)->(num->complex->bool)^2^2) q`
  (LABEL_TAC "L6") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "L6b" MATCH_MP_TAC THEN USE_THEN "g6" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the determinant character *)
  MLL2_LEMMA_TAC [] ML_LIFT_DELTA THEN
  DISCH_THEN(X_CHOOSE_THEN `delta':(A->A)->num->complex->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (ASSUME_TAC o GSYM) ASSUME_TAC))) THEN
  (* the values zl at the line primes, the residual line, the lines of rw *)
  W(fun (asl,w) -> MP_TAC(mll2_inst mll2_special asl ML_LIFT2_LINES)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MLL2_CONJ_TAC ORELSE
     (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "cht" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "lin" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zl:num->(num->complex->bool)->bool` (fun th ->
    let cj = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC cj THEN LABEL_TAC "zln" (el 2 cj))) THEN
  SUBGOAL_THEN
   `!j. 0 <= j /\ j < nl
        ==> ?z. z IN ring_carrier (l:(num->complex->bool)ring) /\
                (pl:(num->complex->bool)->(num->complex->bool)->bool) z =
                (zl:num->(num->complex->bool)->bool) j /\
                ml_galois_rep_line_at (subfield_generated (k:A ring) {},k) I
                  l (rw:(A->A)->(num->complex->bool)^2^2)
                  ((tl:num->num) j) z`
  ASSUME_TAC THENL
   [REWRITE_TAC[LE_0] THEN USE_THEN "zln" ACCEPT_TAC; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Step (6): the Hecke data of the ladder, from the opened statement hk (its *)
(* inputs are hypotheses) at the frame built so far. Every conjunct of its   *)
(* antecedent is an assumption, but for the two that begin with an           *)
(* existential quantifier (the basis of the p-torsion; the eigenform in the  *)
(* coefficient ring).                                                        *)
(* ------------------------------------------------------------------------- *)

let MLL2_HECKE_TAC (hk:thm) : tactic =
  W(fun (asl,w) -> MP_TAC(mll2_inst mll2_special asl hk)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MLL2_CONJ_TAC ORELSE
     (MAP_EVERY EXISTS_TAC [`Pt:(A#A)option`; `Qt:(A#A)option`] THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
     (MAP_EVERY EXISTS_TAC
       [`M0:num`; `f0:complex->complex`;
        `iota:complex->num->complex->bool`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));
    ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC));;

(* ------------------------------------------------------------------------- *)
(* A type variable of a top theorem that the terms of its outer variables do *)
(* not fix (it occurs in bound variables of its antecedents only) is taken   *)
(* from an assumption of which such an antecedent is a type instance.        *)
(* ------------------------------------------------------------------------- *)

let mll2_tyfix (asl:(string*thm) list) (th:thm) : thm =
  let asms = map (concl o snd) asl in
  let known = itlist (fun t acc -> union (type_vars_in_term t) acc) asms [] in
  let loose a = not(subset (type_vars_in_term a) known) in
  let rec fix n th =
    match filter loose (conjuncts(lhand(concl th))) with
      [] -> th
    | a::_ ->
        if n = 0 then th else
        let fa = frees a in
        (try let b = find (fun b -> can (term_match fa a) b) asms in
             fix (n - 1) (INSTANTIATE (term_match fa a b) th)
         with Failure _ -> th) in
  fix 4 th;;

(* ------------------------------------------------------------------------- *)
(* The last steps: the top theorem top (ML_RT2_FLAT, ML_RT2_ORD or ML_RT2_   *)
(* STRICT) at the frame and the Hecke data, with the set Sp, the set Smin    *)
(* and the values zlp of the Hecke data for its variables Sg, sp and zl,     *)
(* gives that the top module has a finite basis over the top Hecke ring,     *)
(* and for every lift of the type of the top level a point of the top Hecke  *)
(* ring with its traces. The Tate module rw has that type (ML_LIFT_TYPE_OF_  *)
(* CHAIN_CLAUSES: its clauses on the indices are assumptions, with           *)
(* zlp (tl j) = zl j; of the three clauses at p the one of the top holds     *)
(* and the other two are void), so there is a point x with the traces of rw  *)
(* on the whole Galois group ("xtr"). rw is unipotent on inertia at the      *)
(* primes qi j, so its trace is 2 on their inertia groups (ML_LIFT2_TRACE2), *)
(* and so is the trace of x on the representation over the Hecke ring: the   *)
(* tie of the Hecke data then gives an eigenform of a SQUAREFREE level whose *)
(* coefficients are the traces of x ("ttie"); ML_LIFT2_HINGE concludes with  *)
(* t = the trace of rw.                                                      *)
(* ------------------------------------------------------------------------- *)

let MLL2_TRACE2_TAC : tactic =
  MAP_EVERY X_GEN_TAC [`j:num`; `v:A->bool`; `m:A->bool`; `s:A->A`] THEN
  STRIP_TAC THEN
  USE_THEN "chq" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `(qi:num->num) j`;
                 `s:A->A`] ORA_INERTIA_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "xtr" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
  MATCH_MP_TAC ML_LIFT2_TRACE2 THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `(qi:num->num) j`; `v:A->bool`; `m:A->bool`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "L6b" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (k:A ring) {},k) I` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC];;

let MLL2_TOP_TAC (top:thm) : tactic =
  W(fun (asl,w) ->
    let v = mll2_fv asl in
    MP_TAC(mll2_tyfix asl (mll2_inst
      (["Sg",v "Sp"; "sp",v "Smin"; "zl",v "zlp"] @ mll2_special) asl top)))
  THEN
  ANTS_TAC THENL [MLL2_ASM_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let blk = CONJUNCT1 th in
    MP_TAC(SPEC `rw:(A->A)->(num->complex->bool)^2^2` (CONJUNCT2 th)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC ML_LIFT_TYPE_OF_CHAIN_CLAUSES THEN
      W(fun (asl,w) -> EXISTS_TAC(mll2_fv asl "zl")) THEN
      REPEAT CONJ_TAC THEN
      (MLL2_CONJ_TAC ORELSE (DISCH_TAC THEN MLL2_CONJ_TAC) ORELSE
       (REWRITE_TAC[ARITH_EQ] THEN NO_TAC));
      ALL_TAC] THEN
    DISCH_THEN(CHOOSE_THEN (fun pt ->
      let xv = rand(concl(CONJUNCT1 pt)) in
      MAP_EVERY ASSUME_TAC [CONJUNCT1 pt; CONJUNCT1(CONJUNCT2 pt)] THEN
      LABEL_TAC "xtr" (CONJUNCT2(CONJUNCT2 pt)) THEN
      FIRST_X_ASSUM(fun tie ->
        if is_imp(concl tie) &&
           mll2_has_const "gamma0_normalized_eigenform" tie
        then MP_TAC(SPEC xv (MP tie blk)) else NO_TAC)))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (MLL2_CONJ_TAC ORELSE MLL2_TRACE2_TAC); ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `fm:complex->complex`
   (X_CHOOSE_THEN `e:complex->num->complex->bool` (fun th ->
      let cj = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (butlast cj) THEN
      LABEL_TAC "ttie" (last cj))))) THEN
  SUBGOAL_THEN
   `!j. j < ni ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) ((qi:num->num) j)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "chq" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < nl ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) ((tl:num->num) j)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "cht" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(mll2_inst
    (["t",`\f:A->A. ring_matrix_trace (l:(num->complex->bool)ring)
                     ((rw:(A->A)->(num->complex->bool)^2^2) f)`] @
     mll2_special) asl ML_LIFT2_HINGE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(f:A->A) IN
        group_carrier(galois_group(subfield_generated (k:A ring) {},k) I)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC IS_FROBENIUS_AT_IN_GALOIS_GROUP THEN
        MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `q:num`] THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "xtr" (fun th ->
        FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
      USE_THEN "ttie" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
     (ASM_REWRITE_TAC[] THEN NO_TAC));
    DISCH_THEN ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* A theorem by a tactic that may use theorems with hypotheses: the result   *)
(* carries them (prove refuses such a result). The two theorems below have   *)
(* as hypotheses exactly those of the Hecke statements that they open.       *)
(* ------------------------------------------------------------------------- *)

let mll2_prove ((t:term),(tac:tactic)) : thm =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else EQ_MP (ALPHA t' t) th;;

(* ------------------------------------------------------------------------- *)
(* The curve is good at p. Step (5): r is a flat module at p (its lift rw is *)
(* flat at p and reduces to r) and has the tangent bound; both are clauses   *)
(* of the frame of the Hecke statement.                                      *)
(* ------------------------------------------------------------------------- *)

let mll2_good_cl,mll2_good_op,mll2_good_hecke =
  mll2_open ML_LIFT3_GOOD_HECKE;;

let ML_LIFT_GOOD2 = mll2_prove
 (mll2_final_tm mll2_good_cl mll2_good_op
  `!(k:A ring) (p:num) (A1:int) (A2:int) (A3:int) (A4:int) (A6:int) N0.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
     ec_semistable_model (A1,A2,A3,A4,A6) /\
     ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
     ec_good_prime_for (A1,A2,A3,A4,A6) p /\ squarefree N0 /\
     (!q. prime q /\ ~(q = p)
          ==> (q divides N0 <=>
               ~ec_galois_unramified_at (subfield_generated k {},k) I
                  (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) p q)) /\
     ~(p divides N0) /\
     ec_residually_modular_of_level (A1,A2,A3,A4,A6) p N0
     ==> ?N (fm:complex->complex).
            squarefree N /\
            (!q. prime q /\ q divides N
                 ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) q) /\
            gamma0_normalized_eigenform N 2 fm /\
            (!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\
                 ~(l = p)
                 ==> qcoefficient (&1) fm l =
                     Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l)))`,
  MLL2_INPUTS_TAC THEN
  MLL2_FRONT1_TAC `N0:num` THEN MLL2_FRONT2_TAC ML_LIFT2_TATE_GOOD THEN
  W(fun (asl,w) ->
    let v = mll2_fv asl in
    MLL2_LEMMA_TAC
     ["v",mk_comb(v "Vq",v "p"); "m",mk_comb(v "M",v "p");
      "Th",v "l"; "pT",v "pl"; "rho",v "rw"] ML_LIFT_RES_FLAT) THEN
  DISCH_TAC THEN
  W(fun (asl,w) ->
    let v = mll2_fv asl in
    MLL2_LEMMA_TAC
     ["v",mk_comb(v "Vq",v "p"); "m",mk_comb(v "M",v "p")]
     ML_LIFT_RES_TANGENT) THEN
  DISCH_TAC THEN
  MLL2_HECKE_TAC mll2_good_hecke THEN
  MLL2_TOP_TAC ML_RT2_FLAT);;

(* ------------------------------------------------------------------------- *)
(* The curve is multiplicative at p and the minimal level N0 is prime to p.  *)
(* Step (5): r is ordinary at p. The Tate module is ordinary at p, which is  *)
(* the condition at p of the type of the level above the rung at p.          *)
(* ------------------------------------------------------------------------- *)

let mll2_old_cl,mll2_old_op,mll2_old_hecke =
  mll2_open ML_LIFT3_HECKE_OLD;;

let ML_LIFT_MULT_OLD2 = mll2_prove
 (mll2_final_tm mll2_old_cl mll2_old_op
  `!(k:A ring) (p:num) (A1:int) (A2:int) (A3:int) (A4:int) (A6:int) N0.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
     ec_semistable_model (A1,A2,A3,A4,A6) /\
     ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
     ~ec_good_prime_for (A1,A2,A3,A4,A6) p /\ squarefree N0 /\
     (!q. prime q /\ ~(q = p)
          ==> (q divides N0 <=>
               ~ec_galois_unramified_at (subfield_generated k {},k) I
                  (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) p q)) /\
     ~(p divides N0) /\
     ec_residually_modular_of_level (A1,A2,A3,A4,A6) p N0
     ==> ?N (fm:complex->complex).
            squarefree N /\
            (!q. prime q /\ q divides N
                 ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) q) /\
            gamma0_normalized_eigenform N 2 fm /\
            (!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\
                 ~(l = p)
                 ==> qcoefficient (&1) fm l =
                     Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l)))`,
  MLL2_INPUTS_TAC THEN
  MLL2_FRONT1_TAC `N0:num` THEN MLL2_FRONT2_TAC ML_LIFT2_TATE_MULT THEN
  MLL2_LEMMA_TAC mll2_pq ML_LIFT_RES_ORDINARY THEN DISCH_TAC THEN
  MLL2_HECKE_TAC mll2_old_hecke THEN
  MLL2_TOP_TAC ML_RT2_ORD);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_frame_lift2_saved_interface;;
type_invention_error := ml_frame_lift2_saved_tie;;
