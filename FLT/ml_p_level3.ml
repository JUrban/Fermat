(* ========================================================================= *)
(* Modularity lifting, at p = 3: THE TWIST OF THE 3-TORSION OF A SEMISTABLE  *)
(* CURVE BY THE CYCLOTOMIC CHARACTER MOD 3 IS NOT THE RESIDUAL               *)
(* REPRESENTATION OF AN EIGENFORM OF LEVEL 3 M', 3 NOT DIVIDING M', WHEN NO  *)
(* INERTIA GROUP AT 3 FIXES A NONZERO 3-TORSION POINT (the case "9 divides   *)
(* the level" of the level lowering at 3).                                   *)
(*                                                                           *)
(* Throughout: k an algebraically closed field of characteristic 0, Galois   *)
(* over its prime field (a Q-bar), w = (A1,A2,A3,A4,A6) an integral          *)
(* Weierstrass model with nonzero discriminant, rb = ec_galois_rep .. 3      *)
(* (P,Q) the representation on a basis of its 3-torsion, with values in      *)
(* GL2(Z/3) (its columns are the coordinates of g P and g Q), kf a field     *)
(* with a ring homomorphism iota from Z/3. The twist is r = (det rb) rb      *)
(* read in kf: det rb is the cyclotomic character mod 3, which has the       *)
(* values 1 and -1. The main statements:                                     *)
(*                                                                           *)
(*   ML_ATP_TWIST3_GAL   w of multiplicative reduction at 3 if 3 divides     *)
(*     its discriminant, no nonzero 3-torsion point fixed by an inertia      *)
(*     group at 3, kf finite, r a residual representation over kf with       *)
(*     r sg = c iota(rb sg) whenever sg acts on the cube roots of unity by   *)
(*     the power c. Then r is not flat at 3, and no line of kf^2 has an      *)
(*     inertia group at 3 acting trivially on the quotient.                  *)
(*   ML_ATP_TWIST3   w semistable with irreducible 3-torsion and the same    *)
(*     inertia clause, 3 not dividing M', Sp a finite set that contains 3,   *)
(*     the primes of M' and the bad primes of w. Then no normalized          *)
(*     eigenform h of weight 2 for Gamma0(3 M') has a_l(h) = l a_l(w)        *)
(*     modulo a maximal ideal over 3 of the ring of algebraic integers for   *)
(*     all primes l outside Sp. This statement stands in                     *)
(*     FLT/ml_p_level3_join.ml with the last lemma of its proof              *)
(*     (MLL3_TWIST3_OLD): they rest on the flatness at 3 of the Galois       *)
(*     representations of eigenforms when 3 does not divide the level        *)
(*     (MG_PA_FLAT3 of FLT/mg_pa_flat.ml, a file that loads this one).       *)
(*                                                                           *)
(* How the proofs go.                                                        *)
(*  (0) A 2 x 2 matrix m with (m - 1) x in the line of the                   *)
(*      first column e of P for all x has m e = (det m) e                    *)
(*      (RING_VECTOR_LINE_COLUMN_2_SUB_1_EIGENVECTOR); the twist of a        *)
(*      homomorphism to GL_n by its own determinant when the determinants    *)
(*      have square 1 (GENERAL_LINEAR_GROUP_HOMOMORPHISM_DET_TWIST,          *)
(*      RESIDUAL_GALOIS_REP_DET_TWIST), and it keeps absolute                *)
(*      irreducibility (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_DET_TWIST);        *)
(*      flatness at p passes to an equivalent representation                 *)
(*      (GALOIS_REP_FLAT_AT_EQUIV: the two free modules with the matrix      *)
(*      actions are isomorphic, FLAT_GALOIS_MODULE_MATRIX_ACTION_CONJUGATE). *)
(*  (1) The form of the twist (MLL3_TWIST_FORM): for sg in the Galois        *)
(*      group, R = iota(rb sg) has (det R)(det R) = 1 and r sg = (det R) R;  *)
(*      so R = (det R)(r sg), and (r sg) x = (det R) x iff R x = x.          *)
(*  (2) The line (MLL3_GAL_LINE): if inertia acts trivially on kf^2 modulo   *)
(*      the line of e, then (r sg) e = det(r sg) e = (det R) e by (0), as    *)
(*      det(r sg) = det R; so R e = e for all sg in the inertia group: a     *)
(*      vector fixed by inertia, against the clause in its matrix form       *)
(*      (EC_NO_INERTIA_FIXED_TORSION_GALOIS_REP).                            *)
(*  (3) r flat, and a line of kf^2 on whose quotient the R sg act            *)
(*      trivially for sg in the inertia group (w ordinary at 3 or of         *)
(*      multiplicative reduction: MLL3_GAL_ORD, MLL3_GAL_CASE_ORD). By (2)   *)
(*      with the roles of r and R exchanged (R is the twist of r) the r sg   *)
(*      fix the first column of that line. Some inertia element has det r =  *)
(*      det rb different from 1; so the flat r has a second nonzero vector u *)
(*      with (r sg) u = det(r sg) u on inertia                               *)
(*      (GALOIS_REP_FLAT_INERTIA_FIXED_SPLIT), and R u = u: a vector fixed   *)
(*      by inertia again.                                                    *)
(*  (4) r flat, w of good supersingular reduction at 3 (MLL3_GAL_SS). Over   *)
(*      the residue field at the place the inertia group acts on a nonzero   *)
(*      vector by rb as th or as th^3, th the tame character of level 2,     *)
(*      whose values are 8th roots of unity (MLL3_SS_EXPONENT, from          *)
(*      EC_SUPERSINGULAR_TAME_EIGENVECTOR), and det rb g = th(g)^4           *)
(*      (MLL3_SS_DET); so the twist acts on that vector as th^5 or th^7      *)
(*      (MLL3_SS_EIGEN). But an inertia element g with th(g) of order 8      *)
(*      acts on an eigenvector of a flat representation of dimension 2 over  *)
(*      Z/3 by th(g)^a with a = a0 + 3 a1, a0 and a1 in {0,1}                *)
(*      (GALOIS_REP_FLAT_INERTIA_TAME_WEIGHTS at f = 2): a = 0, 1, 3 or 4,   *)
(*      none of them 5 or 7 mod 8 (MLL3_SS_WEIGHT). The flat r descends to   *)
(*      Z/3 because its matrices are the images under the injective iota of  *)
(*      the matrices (det rb) rb (MLL3_TWIST_FLAT_DESCENT).                  *)
(*  (5) ML_ATP_TWIST3 (in FLT/ml_p_level3_join.ml): the newform h0 of        *)
(*      level N0 dividing 3 M' with the eigenvalues of h outside Sp          *)
(*      (ML_PT_NEWFORM); its representation                                  *)
(*      over a complete discrete valuation ring O with finite residue field  *)
(*      kf (ML_RESREP_EIGENFORM_ADIC) is residually absolutely irreducible   *)
(*      and has the traces l a_l(w) at the Frobenius elements outside Sp;    *)
(*      the twist r over kf has the same traces and determinants             *)
(*      (MLL3_TWISTED_REP). If 3 divides N0 (exactly once), the residual     *)
(*      form of the line at a prime of multiplicative type                   *)
(*      (ML_NEWFORM_MULT_LINE_RESIDUAL) gives r a line with inertia trivial  *)
(*      on the quotient (MLL3_TWIST3_NEW). If 3 does not divide N0, the      *)
(*      representation of h0 is flat at 3 (MG_PA_FLAT3), its                 *)
(*      reduction is equivalent to r (equal characteristic polynomials at    *)
(*      the Frobenius elements, absolute irreducibility), and flatness       *)
(*      passes to r by (0) (MLL3_TWIST3_OLD). Both contradict                *)
(*      ML_ATP_TWIST3_GAL.                                                   *)
(*                                                                           *)
(* No new constant; nothing is assumed. The file pins the numeral priorities *)
(* after its needs lines and restores the interface at its end.              *)
(* ========================================================================= *)


let ml_p_level3_saved_tie = !type_invention_error;;
(* The needs lines, each with one cited theorem or constant of that file:    *)
(*   FLT/ml_p_split.ml         ML_NEWFORM_MULT_LINE_RESIDUAL                 *)
(*   FLT/ml_aut_point.ml       (nothing is cited from it)                    *)
(*   FLT/ml_inputs.ml          (nothing is cited from it)                    *)
(*   FLT/ml_frame_resrep.ml    ML_RESREP_EC_REP                              *)
(*   FLT/ml_p_points.ml        (nothing is cited from it)                    *)
(*   FLT/ml_p_ecfrob.ml        EC_NO_INERTIA_FIXED_TORSION_GALOIS_REP        *)
(*   FLT/ml_p_flatconn.ml      GALOIS_REP_FLAT_INERTIA_FIXED_SPLIT           *)
(*   FLT/ml_p_flatweights.ml   GALOIS_REP_FLAT_INERTIA_TAME_WEIGHTS          *)
(*   Elliptic/ecgalcond.ml          EC_GALOIS_REP_ORDINARY_AT                *)
(*   Elliptic/ecoddtame.ml          EC_SUPERSINGULAR_TAME_EIGENVECTOR        *)
(*   FLT/tamecharacter.ml      TAME_CHARACTER_PRIMITIVE_ROOT                 *)
(*   FLT/flatrep.ml            GALOIS_REP_FLAT_AT_JOINT                      *)
(*   FLT/datumstrict.ml        GALOIS_REP_FLAT_AT_CONG                       *)
(* ml_p_split.ml comes first and is read as in its own fresh load. The order *)
(* of the other lines and the calls of prioritize between them are as they   *)
(* were chosen for the load without that line.                               *)
type_invention_error := false;;
needs "FLT/ml_p_split.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_point.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_frame_resrep.ml";;
type_invention_error := false;;
needs "FLT/ml_p_points.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_p_ecfrob.ml";;
type_invention_error := false;;
needs "FLT/ml_p_flatconn.ml";;
type_invention_error := false;;
needs "FLT/ml_p_flatweights.ml";;
type_invention_error := false;;
needs "Elliptic/ecgalcond.ml";;
type_invention_error := false;;
needs "Elliptic/ecoddtame.ml";;
type_invention_error := false;;
needs "FLT/tamecharacter.ml";;
type_invention_error := false;;
needs "FLT/flatrep.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/datumstrict.ml";;
type_invention_error := true;;

let ml_p_level3_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;


(* ------------------------------------------------------------------------- *)
(* A tactic: use the labelled assumption lab at the terms tms and prove its  *)
(* antecedent from the assumptions by rewriting. (Rewriting the instance     *)
(* itself with the assumptions would turn it into T.)                        *)
(* ------------------------------------------------------------------------- *)

let mll3_use_tac lab tms =
  USE_THEN lab (fun th -> MP_TAC(SPECL tms th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

(* ========================================================================= *)
(* 2 x 2 matrices and lines.                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If m acts trivially on the quotient by the line of the first column of P  *)
(* then it acts on that column by its determinant (m = 1 + u s^T, so         *)
(* m u = (1 + s.u) u and det m = 1 + s.u). Over any commutative ring.        *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_LINE_COLUMN_2_SUB_1_EIGENVECTOR = prove
 (`!(r:A ring) (P:A^2^2) (m:A^2^2).
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r m /\
        (!x:A^2. ring_vector r x
                 ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r m x$i)
                                            (x$i)):A^2) IN
                     ring_vector_line r (lambda i. P$i$1))
        ==> ring_matrix_vector_mul r m (lambda i. P$i$1) =
            (lambda i. ring_mul r (ring_matrix_det r m) (P$i$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_SUB_1] THEN
  SUBGOAL_THEN
   `(P:A^2^2)$1$1 IN ring_carrier r /\ P$1$2 IN ring_carrier r /\
    P$2$1 IN ring_carrier r /\ P$2$2 IN ring_carrier r /\
    (m:A^2^2)$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
    m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_vector r ((lambda i. (P:A^2^2)$i$1):A^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_EQ_2; RING_MATRIX_TRACE_DET_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  STRIP_TAC THEN CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The first column of a matrix with unit determinant over a field is a      *)
(* nonzero vector.                                                           *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_UNIT_DET_COLUMN_NONZERO_2 = prove
 (`!(f:A ring) (P:A^2^2).
        field f /\ ring_matrix f P /\ ring_unit f (ring_matrix_det f P)
        ==> ring_vector f ((lambda i. P$i$1):A^2) /\
            ~(((lambda i. P$i$1):A^2) = (lambda i. ring_0 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:A^2^2)$1$1 IN ring_carrier f /\ P$1$2 IN ring_carrier f /\
    P$2$1 IN ring_carrier f /\ P$2$2 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_VECTOR_EQ_0_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_unit f (ring_matrix_det f (P:A^2^2))` THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_SUB_REFL; RING_0; RING_UNIT_0; TRIVIAL_RING_10;
               FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The twist of a 2 x 2 matrix R by its determinant d when d d = 1 (in the   *)
(* use: d = 1 or -1, the value of a quadratic character): d R has the        *)
(* determinant d again, twisting twice gives R back, and a vector is fixed   *)
(* by R exactly when d R multiplies it by d.                                 *)
(* ------------------------------------------------------------------------- *)

let MLL3_TWIST_SYM = prove
 (`!(f:K ring) (R:K^2^2).
        ring_matrix f R /\
        ring_mul f (ring_matrix_det f R) (ring_matrix_det f R) = ring_1 f
        ==> ring_matrix_det f
              (ring_matrix_mul f
                (ring_matrix_scalar f (ring_matrix_det f R)) R) =
            ring_matrix_det f R /\
            ring_matrix_mul f (ring_matrix_scalar f (ring_matrix_det f R))
              (ring_matrix_mul f
                (ring_matrix_scalar f (ring_matrix_det f R)) R) = R`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `d = ring_matrix_det f (R:K^2^2)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d:K) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[RING_MATRIX_DET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_MUL; DIMINDEX_2; RING_POW_2;
                 RING_MUL_LID];
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
                 RING_MATRIX_SCALAR_MUL; RING_MATRIX_SCALAR_1;
                 RING_MATRIX_MUL_LID]]);;

let MLL3_VEC2_SCALE_EQ = prove
 (`!(f:K ring) d (x:K^2) (y:K^2).
        d IN ring_carrier f /\ ring_mul f d d = ring_1 f /\
        ring_vector f x /\ ring_vector f y
        ==> (((lambda i. ring_mul f d (y$i)):K^2) =
             (lambda i. ring_mul f d (x$i)) <=>
             y = x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_vector; CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN RING_TAC);;

let MLL3_TWIST_VECTOR = prove
 (`!(f:K ring) (R:K^2^2) d (x:K^2).
        ring_matrix f R /\ d IN ring_carrier f /\
        ring_mul f d d = ring_1 f /\ ring_vector f x
        ==> (ring_matrix_vector_mul f
               (ring_matrix_mul f (ring_matrix_scalar f d) R) x =
             (lambda i. ring_mul f d (x$i)) <=>
             ring_matrix_vector_mul f R x = x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_SCALAR;
               RING_MATRIX_VECTOR_MUL_SCALAR;
               RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  MATCH_MP_TAC MLL3_VEC2_SCALE_EQ THEN
  ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL]);;

(* ------------------------------------------------------------------------- *)
(* If the twist d R, d = det R, d d = 1, acts trivially on the quotient by   *)
(* the line of the first column u of P, then R fixes u: d R acts on u by     *)
(* its determinant d (the lemma above), so R u = u.                          *)
(* ------------------------------------------------------------------------- *)

let MLL3_LINE_FIXED = prove
 (`!(f:K ring) (R:K^2^2) (P:K^2^2).
        ring_matrix f R /\
        ring_mul f (ring_matrix_det f R) (ring_matrix_det f R) = ring_1 f /\
        ring_matrix f P /\ ring_unit f (ring_matrix_det f P) /\
        (!x:K^2. ring_vector f x
                 ==> ((lambda i. ring_sub f
                        (ring_matrix_vector_mul f
                          (ring_matrix_mul f
                            (ring_matrix_scalar f (ring_matrix_det f R)) R)
                          x$i) (x$i)):K^2) IN
                     ring_vector_line f (lambda i. P$i$1))
        ==> ring_matrix_vector_mul f R (lambda i. P$i$1) =
            (lambda i. P$i$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:K ring`; `P:K^2^2`;
                 `ring_matrix_mul f
                   (ring_matrix_scalar f (ring_matrix_det f (R:K^2^2))) R`]
    RING_VECTOR_LINE_COLUMN_2_SUB_1_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
  MP_TAC(ISPECL [`f:K ring`; `R:K^2^2`] MLL3_TWIST_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:K ring`; `R:K^2^2`; `ring_matrix_det f (R:K^2^2)`;
                 `(lambda i. (P:K^2^2)$i$1):K^2`] MLL3_TWIST_VECTOR) THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_VECTOR_MATRIX_COLUMN THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

(* ========================================================================= *)
(* The twist of a representation by its determinant.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Scalar factors of a product of matrices can be collected.                 *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_SCALAR_MUL_MUL = prove
 (`!(a:R ring) c d (m1:R^N^N) (m2:R^N^N).
        c IN ring_carrier a /\ d IN ring_carrier a /\
        ring_matrix a m1 /\ ring_matrix a m2
        ==> ring_matrix_mul a
              (ring_matrix_mul a (ring_matrix_scalar a c) m1)
              (ring_matrix_mul a (ring_matrix_scalar a d) m2) =
            ring_matrix_mul a (ring_matrix_scalar a (ring_mul a c d))
                              (ring_matrix_mul a m1 m2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix a (ring_matrix_scalar a c:R^N^N) /\
    ring_matrix a (ring_matrix_scalar a d:R^N^N)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul a (ring_matrix_scalar a c:R^N^N)
      (ring_matrix_mul a (ring_matrix_scalar a d)
         (ring_matrix_mul a (m1:R^N^N) (m2:R^N^N)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL;
                 RING_MATRIX_SCALAR_MUL; RING_MATRIX_SCALAR; RING_MUL]] THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul a (ring_matrix_scalar a c:R^N^N)
      (ring_matrix_mul a (m1:R^N^N)
         (ring_matrix_mul a (ring_matrix_scalar a d) (m2:R^N^N)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_REWRITE_TAC[RING_MATRIX_MUL];
    ALL_TAC] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism into GL_N(a) takes values in the matrices with unit        *)
(* determinant; g |-> det(r g) r(g) is again a homomorphism into GL_N(a).    *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_HOMOMORPHISM_UNIT_DET = prove
 (`!(G:H group) (a:R ring) (r:H->R^N^N) g.
        group_homomorphism (G,general_linear_group a) r /\
        g IN group_carrier G
        ==> ring_matrix a (r g) /\ ring_unit a (ring_matrix_det a (r g))`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let GENERAL_LINEAR_GROUP_HOMOMORPHISM_DET_TWIST = prove
 (`!(G:H group) (a:R ring) (r:H->R^N^N).
        group_homomorphism (G,general_linear_group a) r
        ==> group_homomorphism (G,general_linear_group a)
              (\g. ring_matrix_mul a
                     (ring_matrix_scalar a (ring_matrix_det a (r g))) (r g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gl") (LABEL_TAC "mul")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    mll3_use_tac "gl" [`g:H`] THEN
    STRIP_TAC THEN REWRITE_TAC[RING_MATRIX_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_MUL; RING_MATRIX_DET;
                 RING_UNIT_MUL; RING_UNIT_POW];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:H`; `y:H`] THEN STRIP_TAC THEN
  mll3_use_tac "mul" [`x:H`; `y:H`] THEN DISCH_THEN SUBST1_TAC THEN
  mll3_use_tac "gl" [`x:H`] THEN STRIP_TAC THEN
  mll3_use_tac "gl" [`y:H`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_MUL_MUL THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET]);;

(* ------------------------------------------------------------------------- *)
(* The twist of a residual representation by its determinant is a residual   *)
(* representation (it is trivial where the representation is).               *)
(* ------------------------------------------------------------------------- *)

let RESIDUAL_GALOIS_REP_DET_TWIST = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^N^N).
        residual_galois_rep (k,l) h a r
        ==> residual_galois_rep (k,l) h a
              (\g. ring_matrix_mul a
                     (ring_matrix_scalar a (ring_matrix_det a (r g))) (r g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[residual_galois_rep] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_DET_TWIST] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [galois_rep_finite_level]) THEN
  REWRITE_TAC[galois_rep_finite_level] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:B->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B->B` THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_DET_1;
              RING_MATRIX_SCALAR_1] THEN
  SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_1]);;

(* ------------------------------------------------------------------------- *)
(* The twist by the determinant of an absolutely irreducible representation  *)
(* is absolutely irreducible: every matrix is a linear combination of the    *)
(* r g (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION), hence of the det(r g) r(g),   *)
(* with the coefficients divided by the determinants.                        *)
(* ------------------------------------------------------------------------- *)

let MLL3_RING_TWIST_CANCEL = prove
 (`!(a:R ring) c d e x.
        c IN ring_carrier a /\ d IN ring_carrier a /\
        e IN ring_carrier a /\ x IN ring_carrier a /\
        ring_mul a d e = ring_1 a
        ==> ring_mul a (ring_mul a c e) (ring_mul a d x) = ring_mul a c x`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_DET_TWIST = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^N^N).
        field a /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_absolutely_irreducible (k,l) h a r
        ==> galois_rep_absolutely_irreducible (k,l) h a
              (\g. ring_matrix_mul a
                     (ring_matrix_scalar a (ring_matrix_det a (r g))) (r g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_absolutely_irreducible] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  USE_THEN "hom" (ASSUME_TAC o
    MATCH_MP GENERAL_LINEAR_GROUP_HOMOMORPHISM_DET_TWIST) THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[th; ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION]) THEN
  DISCH_TAC THEN X_GEN_TAC `m:R^N^N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:R^N^N`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->B)->bool`
   (X_CHOOSE_THEN `c:(B->B)->R` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `s:(B->B)->bool` THEN
  EXISTS_TAC
   `\g:B->B. ring_mul a (c g)
               (ring_inv a (ring_matrix_det a ((r:(B->B)->R^N^N) g)))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g:B->B. g IN s
             ==> ring_matrix a ((r:(B->B)->R^N^N) g) /\
                 ring_unit a (ring_matrix_det a (r g))`
  (LABEL_TAC "gl") THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_UNIT_DET THEN
    EXISTS_TAC `galois_group (k:A ring,l:B ring) h` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_INV THEN REWRITE_TAC[RING_MATRIX_DET];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_sum")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  mll3_use_tac "gl" [`g:B->B`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; RING_MATRIX_DET; LAMBDA_BETA] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLL3_RING_TWIST_CANCEL THEN
  ASM_SIMP_TAC[RING_MATRIX_DET; RING_INV; RING_MUL_RINV] THEN
  UNDISCH_TAC `ring_matrix a ((r:(B->B)->R^N^N) g)` THEN
  REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Flatness at p is invariant under equivalence.                             *)
(* The matrices of GL_N(b) act on the free module b^N                        *)
(* (GROUP_MODULE_MATRIX_ACTION at the identity homomorphism); the action of  *)
(* a matrix c that intertwines two families m1, m2 is an isomorphism of the  *)
(* modules with action, and FLAT_GALOIS_MODULE_ISOMORPHIC transports         *)
(* flatness.                                                                 *)
(* ========================================================================= *)

let MLL3_GL_OPS = prove
 (`(!r:A ring. group_id(general_linear_group r:(A^N^N)group) =
               ring_matrix_1 r) /\
   (!r:A ring. group_inv(general_linear_group r:(A^N^N)group) =
               ring_matrix_inv r) /\
   (!r:A ring. group_mul(general_linear_group r:(A^N^N)group) =
               ring_matrix_mul r)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let MLL3_GL_ACTION = prove
 (`!(b:S ring).
        group_module b (general_linear_group b:(S^N^N)group)
          (free_module b {i | i < dimindex(:N)})
          (matrix_action b (\m:S^N^N. m))`,
  GEN_TAC THEN MATCH_MP_TAC GROUP_MODULE_MATRIX_ACTION THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_ID]);;

let MLL3_GL_ACT = prove
 (`!(b:S ring).
      (!x. x IN group_carrier(FST(free_module b {i | i < dimindex(:N)}))
           ==> matrix_action b (\m:S^N^N. m) (ring_matrix_1 b) x = x) /\
      (!m n x.
           m IN group_carrier(general_linear_group b) /\
           n IN group_carrier(general_linear_group b) /\
           x IN group_carrier(FST(free_module b {i | i < dimindex(:N)}))
           ==> matrix_action b (\m:S^N^N. m) (ring_matrix_mul b m n) x =
               matrix_action b (\m:S^N^N. m) m
                 (matrix_action b (\m:S^N^N. m) n x)) /\
      (!m. m IN group_carrier(general_linear_group b)
           ==> group_homomorphism
                (FST(free_module b {i | i < dimindex(:N)}),
                 FST(free_module b {i | i < dimindex(:N)}))
                (matrix_action b (\m:S^N^N. m) m))`,
   GEN_TAC THEN MP_TAC(ISPEC `b:S ring` MLL3_GL_ACTION) THEN
   REWRITE_TAC[group_module; group_action; MLL3_GL_OPS] THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `m:S^N^N` THEN DISCH_TAC THEN
   MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
    [`b:S ring`;
     `FST(free_module (b:S ring) {i | i < dimindex(:N)})`;
     `SND(free_module (b:S ring) {i | i < dimindex(:N)})`;
     `FST(free_module (b:S ring) {i | i < dimindex(:N)})`;
     `SND(free_module (b:S ring) {i | i < dimindex(:N)})`;
     `matrix_action (b:S ring) (\m:S^N^N. m) m`]
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)) THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MLL3_GL_ACT_1 = GEN_ALL(CONJUNCT1(SPEC_ALL MLL3_GL_ACT));;
let MLL3_GL_ACT_MUL =
  GEN_ALL(CONJUNCT1(CONJUNCT2(SPEC_ALL MLL3_GL_ACT)));;
let MLL3_GL_ACT_HOM =
  GEN_ALL(CONJUNCT2(CONJUNCT2(SPEC_ALL MLL3_GL_ACT)));;

let MLL3_MAP_GL = prove
 (`!(a:R ring) (b:S ring) (f:R->S) (m:R^N^N).
        ring_homomorphism(a,b) f /\
        m IN group_carrier(general_linear_group a)
        ==> ring_matrix_map f m IN group_carrier(general_linear_group b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_UNIT_DET THEN
  EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[]);;

let MLL3_MAP_GL_MUL = prove
 (`!(a:R ring) (b:S ring) (f:R->S) (m:R^N^N) (n:R^N^N).
        ring_homomorphism(a,b) f /\
        m IN group_carrier(general_linear_group a) /\
        n IN group_carrier(general_linear_group a)
        ==> ring_matrix_mul b (ring_matrix_map f m) (ring_matrix_map f n) =
            ring_matrix_map f (ring_matrix_mul a m n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
  ASM_REWRITE_TAC[]);;

let MLL3_HOM_IN_CARRIER = prove
 (`!(G:A group) (G':B group) (f:A->B) x.
        group_homomorphism (G,G') f /\ x IN group_carrier G
        ==> f x IN group_carrier G'`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

let FLAT_GALOIS_MODULE_MATRIX_ACTION_CONJUGATE = prove
 (`!(r:A ring) (w:D ring) (u:A->D) (b:S ring) (c:S^N^N)
    (m1:(D->D)->S^N^N) (m2:(D->D)->S^N^N).
        ring_homomorphism(r,w) u /\
        c IN group_carrier(general_linear_group b) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> m1 g IN group_carrier(general_linear_group b) /\
                 m2 g IN group_carrier(general_linear_group b) /\
                 ring_matrix_mul b c (m1 g) = ring_matrix_mul b (m2 g) c) /\
        flat_galois_module (r,w) u
          (FST(free_module b {i | i < dimindex(:N)})) (matrix_action b m1)
        ==> flat_galois_module (r,w) u
              (FST(free_module b {i | i < dimindex(:N)}))
              (matrix_action b m2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tw") ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_matrix_inv b (c:S^N^N) IN group_carrier(general_linear_group b)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group (b:S ring):(S^N^N)group`;
                   `c:S^N^N`] GROUP_INV) THEN
    ASM_REWRITE_TAC[MLL3_GL_OPS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul b (ring_matrix_inv b (c:S^N^N)) c = ring_matrix_1 b /\
    ring_matrix_mul b c (ring_matrix_inv b c) = ring_matrix_1 b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group (b:S ring):(S^N^N)group`;
                   `c:S^N^N`] GROUP_MUL_LINV) THEN
    MP_TAC(ISPECL [`general_linear_group (b:S ring):(S^N^N)group`;
                   `c:S^N^N`] GROUP_MUL_RINV) THEN
    ASM_REWRITE_TAC[MLL3_GL_OPS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`;
    `FST(free_module (b:S ring) {i | i < dimindex(:N)})`;
    `matrix_action (b:S ring) (m1:(D->D)->S^N^N)`;
    `FST(free_module (b:S ring) {i | i < dimindex(:N)})`;
    `matrix_action (b:S ring) (m2:(D->D)->S^N^N)`;
    `matrix_action (b:S ring) (\m:S^N^N. m) c`]
   FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[group_isomorphism] THEN
    EXISTS_TAC
     `matrix_action (b:S ring) (\m:S^N^N. m) (ring_matrix_inv b c)` THEN
    REWRITE_TAC[group_isomorphisms] THEN
    ASM_SIMP_TAC[MLL3_GL_ACT_HOM] THEN
    CONJ_TAC THEN X_GEN_TAC `x:num->S` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`b:S ring`; `ring_matrix_inv b (c:S^N^N)`; `c:S^N^N`;
                     `x:num->S`] MLL3_GL_ACT_MUL);
      MP_TAC(ISPECL [`b:S ring`; `c:S^N^N`; `ring_matrix_inv b (c:S^N^N)`;
                     `x:num->S`] MLL3_GL_ACT_MUL)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MLL3_GL_ACT_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:D->D`; `x:num->S`] THEN STRIP_TAC THEN
  USE_THEN "tw" (MP_TAC o SPEC `g:D->D`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `matrix_action b (m1:(D->D)->S^N^N) g =
    matrix_action b (\m:S^N^N. m) (m1 g) /\
    matrix_action b (m2:(D->D)->S^N^N) g =
    matrix_action b (\m:S^N^N. m) (m2 g)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; matrix_action]; ALL_TAC] THEN
  MP_TAC(ISPECL [`b:S ring`; `c:S^N^N`; `(m1:(D->D)->S^N^N) g`;
                 `x:num->S`] MLL3_GL_ACT_MUL) THEN
  MP_TAC(ISPECL [`b:S ring`; `(m2:(D->D)->S^N^N) g`; `c:S^N^N`;
                 `x:num->S`] MLL3_GL_ACT_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let GALOIS_REP_FLAT_AT_EQUIV = prove
 (`!(l:B ring) (a:R ring) j (r1:(B->B)->R^N^N) r2 p.
        field l /\ ring_char l = 0 /\ prime p /\
        group_homomorphism
         (galois_group(subfield_generated l {},l) I,
          general_linear_group a) r1 /\
        group_homomorphism
         (galois_group(subfield_generated l {},l) I,
          general_linear_group a) r2 /\
        galois_rep_equiv (subfield_generated l {},l) I a r1 r2 /\
        galois_rep_flat_at (subfield_generated l {},l) I a j r1 p
        ==> galois_rep_flat_at (subfield_generated l {},l) I a j r2 p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_flat_at] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `J:R->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `J:R->bool`) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `galois_rep_equiv (subfield_generated l {},l) I (a:R ring)
      (r1:(B->B)->R^N^N) r2` THEN
  ASM_SIMP_TAC[GALOIS_REP_EQUIV_INTERTWINING] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:R^N^N` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`a:R ring`; `J:R->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FLAT_GALOIS_MODULE_MATRIX_ACTION_CONJUGATE THEN
  EXISTS_TAC `ring_matrix_map (ring_coset (a:R ring) J) (c:R^N^N)` THEN
  EXISTS_TAC
   `\g:B->B. ring_matrix_map (ring_coset (a:R ring) J)
               ((r1:(B->B)->R^N^N) g)` THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RING_MONOMORPHISM_INCLUSION;
           RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MLL3_MAP_GL THEN EXISTS_TAC `a:R ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(r1:(B->B)->R^N^N) g IN group_carrier(general_linear_group a) /\
    (r2:(B->B)->R^N^N) g IN group_carrier(general_linear_group a)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MLL3_HOM_IN_CARRIER THEN
    EXISTS_TAC `galois_group (subfield_generated (l:B ring) {},l) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLL3_MAP_GL THEN EXISTS_TAC `a:R ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLL3_MAP_GL THEN EXISTS_TAC `a:R ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:R ring`; `quotient_ring (a:R ring) J`; `ring_coset (a:R ring) J`;
    `c:R^N^N`; `(r1:(B->B)->R^N^N) g`] MLL3_MAP_GL_MUL) THEN
  MP_TAC(ISPECL
   [`a:R ring`; `quotient_ring (a:R ring) J`; `ring_coset (a:R ring) J`;
    `(r2:(B->B)->R^N^N) g`; `c:R^N^N`] MLL3_MAP_GL_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE GALOIS LEMMA: the twist of the 3-torsion by the cyclotomic character  *)
(* mod 3 is neither flat at 3 nor has a line with inertia trivial on the     *)
(* quotient, when no nonzero 3-torsion point is fixed by inertia.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Z/3 and the cube roots of unity: a unit of Z/3 has square 1; so has the   *)
(* determinant of the image of an invertible matrix over Z/3 in a ring over  *)
(* Z/3; an automorphism of an algebraically closed field of characteristic 0 *)
(* acts on the cube roots of unity by a power; the determinant of a          *)
(* representation with cyclotomic determinant mod 3 is that exponent.        *)
(* ------------------------------------------------------------------------- *)

let MLL3_UNIT_SQ_MOD_3 = prove
 (`!x:int. ring_unit (integer_mod_ring 3) x
           ==> ring_mul (integer_mod_ring 3) x x =
               ring_1 (integer_mod_ring 3)`,
  GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o
    MATCH_MP (last(CONJUNCTS MLEF_MOD_3))) THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN CONV_TAC INT_REDUCE_CONV);;

let MLL3_DET_MAP_SQ = prove
 (`!(kf:K ring) (iota:int->K) (m:int^2^2).
        ring_homomorphism(integer_mod_ring 3,kf) iota /\
        ring_matrix (integer_mod_ring 3) m /\
        ring_unit (integer_mod_ring 3)
                  (ring_matrix_det (integer_mod_ring 3) m)
        ==> ring_mul kf (ring_matrix_det kf (ring_matrix_map iota m))
                        (ring_matrix_det kf (ring_matrix_map iota m)) =
            ring_1 kf`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring 3`; `kf:K ring`; `iota:int->K`;
                 `m:int^2^2`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring 3`; `kf:K ring`; `iota:int->K`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_matrix_det (integer_mod_ring 3) (m:int^2^2)`;
    `ring_matrix_det (integer_mod_ring 3) (m:int^2^2)`]) THEN
  REWRITE_TAC[RING_MATRIX_DET] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[MLL3_UNIT_SQ_MOD_3] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_1]);;

let MLL3_CUBE_ROOT_EXPONENT = prove
 (`!(k:A ring) sg.
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_automorphism k sg
        ==> ?c. !y. y IN ring_carrier k /\ ring_pow k y 3 = ring_1 k
                    ==> sg y = ring_pow k y c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `3`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `3`; `z:A`; `sg:A->A`] CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH_EQ; FIELD_IMP_INTEGRAL_DOMAIN;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC `num_of_int(cyclotomic_character (k:A ring) 3 sg)` THEN
    ACCEPT_TAC(CONJUNCT2 th)));;

let MLL3_DET_EXPONENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (rb:(B->B)->int^2^2) sg c.
        galois_rep_det_cyclotomic (k,l) h (integer_mod_ring 3)
          {ring_0(integer_mod_ring 3)} rb 3 /\
        sg IN group_carrier(galois_group(k,l) h) /\
        (!y. y IN ring_carrier l /\ ring_pow l y 3 = ring_1 l
             ==> sg y = ring_pow l y c)
        ==> ring_matrix_det (integer_mod_ring 3) (rb sg) =
            ring_of_num (integer_mod_ring 3) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_det_cyclotomic] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPECL [`1`; `sg:B->B`; `c:num`] o CONJUNCT2)
   STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[EXP_1] THEN
  SUBGOAL_THEN
   `ring_of_num (integer_mod_ring 3) 3 = ring_0 (integer_mod_ring 3)`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[IDEAL_GENERATED_0; IN_SING] THEN
  SIMP_TAC[RING_SUB_EQ_0; RING_MATRIX_DET; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The form of the twist that the proofs use. Let rb be a representation     *)
(* over Z/3 with cyclotomic determinant and r a family of matrices over kf   *)
(* with r sg = c (iota o rb)(sg) whenever sg acts on the cube roots of unity *)
(* by the power c. Then for every sg of the Galois group, with               *)
(* R = ring_matrix_map iota (rb sg): det R has square 1 and r sg is the      *)
(* twist of R by its determinant.                                            *)
(* ------------------------------------------------------------------------- *)

let MLL3_TWIST_FORM = prove
 (`!(k:A ring) (kf:K ring) (iota:int->K) (rb:(A->A)->int^2^2)
    (r:(A->A)->K^2^2) sg.
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_homomorphism(integer_mod_ring 3,kf) iota /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group(integer_mod_ring 3)) rb /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          (integer_mod_ring 3) {ring_0(integer_mod_ring 3)} rb 3 /\
        (!sg c. sg IN group_carrier
                       (galois_group(subfield_generated k {},k) I) /\
                (!y. y IN ring_carrier k /\ ring_pow k y 3 = ring_1 k
                     ==> sg y = ring_pow k y c)
                ==> r sg = ring_matrix_mul kf
                             (ring_matrix_scalar kf (ring_of_num kf c))
                             (ring_matrix_map iota (rb sg))) /\
        sg IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ring_matrix kf (ring_matrix_map iota (rb sg)) /\
            ring_mul kf (ring_matrix_det kf (ring_matrix_map iota (rb sg)))
                        (ring_matrix_det kf (ring_matrix_map iota (rb sg))) =
            ring_1 kf /\
            r sg = ring_matrix_mul kf
                     (ring_matrix_scalar kf
                       (ring_matrix_det kf (ring_matrix_map iota (rb sg))))
                     (ring_matrix_map iota (rb sg))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated (k:A ring) {},k) I`;
    `integer_mod_ring 3`; `rb:(A->A)->int^2^2`; `sg:A->A`]
   GENERAL_LINEAR_GROUP_HOMOMORPHISM_UNIT_DET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] MLL3_CUBE_ROOT_EXPONENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(sg:A->A) IN
      group_carrier(galois_group(subfield_generated (k:A ring) {},k) I)` THEN
    SIMP_TAC[IN_GALOIS_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
  SUBGOAL_THEN
   `ring_matrix_det kf
      (ring_matrix_map (iota:int->K) ((rb:(A->A)->int^2^2) sg)) =
    ring_of_num kf c`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring 3`; `kf:K ring`; `iota:int->K`;
                   `(rb:(A->A)->int^2^2) sg`] RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `rb:(A->A)->int^2^2`; `sg:A->A`; `c:num`] MLL3_DET_EXPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `integer_mod_ring 3` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLL3_DET_MAP_SQ THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The two cases with a line. Here s is any set of indices (in the use: an   *)
(* inertia group), R sg are matrices over the field kf whose determinants    *)
(* have square 1, and r sg is the twist of R sg by its determinant.          *)
(* If the r sg act trivially on the quotient by the line of the first        *)
(* column of P, that column is a nonzero vector fixed by all the R sg.       *)
(* ------------------------------------------------------------------------- *)

let MLL3_PRIME_3 = prove
 (`prime 3`,
  REWRITE_TAC[PRIME_CONV `prime 3`]);;

let MLL3_GAL_LINE = prove
 (`!(kf:K ring) (s:(A->A)->bool) (R:(A->A)->K^2^2) (r:(A->A)->K^2^2)
    (P:K^2^2).
        (!sg. sg IN s
              ==> ring_matrix kf (R sg) /\
                  ring_mul kf (ring_matrix_det kf (R sg))
                              (ring_matrix_det kf (R sg)) = ring_1 kf /\
                  r sg = ring_matrix_mul kf
                           (ring_matrix_scalar kf (ring_matrix_det kf (R sg)))
                           (R sg)) /\
        (!sg x. sg IN s /\ ring_vector kf x
                ==> ((lambda i. ring_sub kf
                        (ring_matrix_vector_mul kf (r sg) x$i) (x$i)):K^2) IN
                    ring_vector_line kf (lambda i. P$i$1)) /\
        field kf /\ ring_matrix kf P /\ ring_unit kf (ring_matrix_det kf P)
        ==> ring_vector kf ((lambda i. P$i$1):K^2) /\
            ~(((lambda i. P$i$1):K^2) = (lambda i. ring_0 kf)) /\
            !sg. sg IN s
                 ==> ring_matrix_vector_mul kf (R sg) (lambda i. P$i$1) =
                     (lambda i. P$i$1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tw")
   (CONJUNCTS_THEN2 (LABEL_TAC "line") STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[RING_MATRIX_UNIT_DET_COLUMN_NONZERO_2] THEN
  X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
  mll3_use_tac "tw" [`t:A->A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC MLL3_LINE_FIXED THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:K^2` THEN DISCH_TAC THEN
  mll3_use_tac "line" [`t:A->A`; `x:K^2`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twist relation is symmetric: if r sg is the twist of R sg then R sg   *)
(* is the twist of r sg, with the same determinant.                          *)
(* ------------------------------------------------------------------------- *)

let MLL3_TWIST_FAMILY_SYM = prove
 (`!(kf:K ring) (s:(A->A)->bool) (R:(A->A)->K^2^2) (r:(A->A)->K^2^2).
        (!sg. sg IN s
              ==> ring_matrix kf (R sg) /\
                  ring_mul kf (ring_matrix_det kf (R sg))
                              (ring_matrix_det kf (R sg)) = ring_1 kf /\
                  r sg = ring_matrix_mul kf
                           (ring_matrix_scalar kf (ring_matrix_det kf (R sg)))
                           (R sg))
        ==> !sg. sg IN s
                 ==> ring_matrix kf (r sg) /\
                     ring_matrix_det kf (r sg) = ring_matrix_det kf (R sg) /\
                     ring_mul kf (ring_matrix_det kf (r sg))
                                 (ring_matrix_det kf (r sg)) = ring_1 kf /\
                     R sg = ring_matrix_mul kf
                              (ring_matrix_scalar kf
                                (ring_matrix_det kf (r sg))) (r sg)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "tw") THEN
  X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
  mll3_use_tac "tw" [`t:A->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kf:K ring`; `(R:(A->A)->K^2^2) t`] MLL3_TWIST_SYM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MATRIX_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The flat case with an ordinary line of R. If the R sg (sg in the inertia  *)
(* group at a place over 3) act trivially on the quotient by the line of     *)
(* the first column u of P, the twists r sg fix u. If r is flat at 3 and     *)
(* some det r sg is not 1, there is a second vector u' on which the r sg     *)
(* act by their determinants (GALOIS_REP_FLAT_INERTIA_FIXED_SPLIT), and u'   *)
(* is fixed by the R sg.                                                     *)
(* ------------------------------------------------------------------------- *)

let MLL3_GAL_ORD = prove
 (`!(k:A ring) (kf:K ring) (R:(A->A)->K^2^2) (r:(A->A)->K^2^2) v m
    (P:K^2^2).
        (!sg. sg IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m)
              ==> ring_matrix kf (R sg) /\
                  ring_mul kf (ring_matrix_det kf (R sg))
                              (ring_matrix_det kf (R sg)) = ring_1 kf /\
                  r sg = ring_matrix_mul kf
                           (ring_matrix_scalar kf (ring_matrix_det kf (R sg)))
                           (R sg)) /\
        (!sg x. sg IN group_carrier
                       (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m) /\
                ring_vector kf x
                ==> ((lambda i. ring_sub kf
                        (ring_matrix_vector_mul kf (R sg) x$i) (x$i)):K^2) IN
                    ring_vector_line kf (lambda i. P$i$1)) /\
        (?sg. sg IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m) /\
              ~(ring_matrix_det kf (R sg) = ring_1 kf)) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        field kf /\ FINITE(ring_carrier kf) /\ ring_char kf = 3 /\
        residual_galois_rep (subfield_generated k {},k) I kf r /\
        galois_rep_flat_at (subfield_generated k {},k) I kf {ring_0 kf} r 3 /\
        valuation_lies_over k (v,m) 3 /\
        ring_matrix kf P /\ ring_unit kf (ring_matrix_det kf P)
        ==> ?u:K^2. ring_vector kf u /\ ~(u = (lambda i. ring_0 kf)) /\
                    !sg. sg IN group_carrier
                                (inertia_group(subfield_generated k {},k) I
                                   (subring_generated k v) m)
                         ==> ring_matrix_vector_mul kf (R sg) u = u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tw")
   (CONJUNCTS_THEN2 (LABEL_TAC "line")
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `sg0:A->A` STRIP_ASSUME_TAC)
        STRIP_ASSUME_TAC))) THEN
  USE_THEN "tw" (LABEL_TAC "sym" o MATCH_MP MLL3_TWIST_FAMILY_SYM) THEN
  MP_TAC(ISPECL
   [`kf:K ring`;
    `group_carrier(inertia_group(subfield_generated (k:A ring) {},k) I
                     (subring_generated k v) m)`;
    `r:(A->A)->K^2^2`; `R:(A->A)->K^2^2`; `P:K^2^2`] MLL3_GAL_LINE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
      mll3_use_tac "sym" [`t:A->A`] THEN CONV_TAC TAUT;
      CONJ_TAC THENL [USE_THEN "line" ACCEPT_TAC; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `kf:K ring`; `r:(A->A)->K^2^2`; `3`; `v:A->bool`;
    `m:A->bool`; `(lambda i. (P:K^2^2)$i$1):K^2`]
   GALOIS_REP_FLAT_INERTIA_FIXED_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MLL3_PRIME_3; ARITH_EQ] THEN
    TRY(CONJ_TAC THENL [USE_THEN "fix" ACCEPT_TAC; ALL_TAC]) THEN
    EXISTS_TAC `sg0:A->A` THEN ASM_REWRITE_TAC[] THEN
    mll3_use_tac "sym" [`sg0:A->A`] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u':K^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eig")))) THEN
  EXISTS_TAC `u':K^2` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
  mll3_use_tac "tw" [`t:A->A`] THEN STRIP_TAC THEN
  mll3_use_tac "eig" [`t:A->A`] THEN
  mll3_use_tac "sym" [`t:A->A`] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `(R:(A->A)->K^2^2) t`;
    `ring_matrix_det kf ((R:(A->A)->K^2^2) t)`; `u':K^2`]
   MLL3_TWIST_VECTOR) THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twist descends to Z/3 with its flatness: if r is on the Galois group  *)
(* the twist of iota o rb by its determinant and r is flat at 3 over the     *)
(* finite field kf, then the twist r0 of rb by its determinant is flat at 3  *)
(* over Z/3 (r = iota o r0 on the Galois group; GALOIS_REP_FLAT_AT_JOINT     *)
(* along the injective homomorphism iota).                                   *)
(* ------------------------------------------------------------------------- *)

let MLL3_TWIST_MAP = prove
 (`!(kf:K ring) (iota:int->K) (m:int^2^2).
        ring_homomorphism(integer_mod_ring 3,kf) iota /\
        ring_matrix (integer_mod_ring 3) m
        ==> ring_matrix_map iota
              (ring_matrix_mul (integer_mod_ring 3)
                (ring_matrix_scalar (integer_mod_ring 3)
                  (ring_matrix_det (integer_mod_ring 3) m)) m) =
            ring_matrix_mul kf
              (ring_matrix_scalar kf
                (ring_matrix_det kf (ring_matrix_map iota m)))
              (ring_matrix_map iota m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring 3`; `kf:K ring`; `iota:int->K`;
    `ring_matrix_scalar (integer_mod_ring 3)
       (ring_matrix_det (integer_mod_ring 3) (m:int^2^2)):int^2^2`;
    `m:int^2^2`] RING_MATRIX_MAP_MUL) THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_DET] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring 3`; `kf:K ring`; `iota:int->K`;
                 `m:int^2^2`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[]);;

let MLL3_IOTA_INJECTIVE = prove
 (`!(kf:K ring) (iota:int->K) x.
        field kf /\ ring_homomorphism(integer_mod_ring 3,kf) iota /\
        x IN ring_carrier(integer_mod_ring 3) /\ iota x = ring_0 kf
        ==> x = ring_0(integer_mod_ring 3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`kf:K ring`; `iota:int->K`; `3`] MLEF_IOTA) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism] o
             CONJUNCT1) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
  CONV_TAC SYM_CONV THEN ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let MLL3_TWIST_FLAT_DESCENT = prove
 (`!(k:A ring) (kf:K ring) (iota:int->K) (rb:(A->A)->int^2^2)
    (r:(A->A)->K^2^2).
        (!sg. sg IN group_carrier
                     (galois_group(subfield_generated k {},k) I)
              ==> r sg = ring_matrix_mul kf
                           (ring_matrix_scalar kf
                             (ring_matrix_det kf
                               (ring_matrix_map iota (rb sg))))
                           (ring_matrix_map iota (rb sg))) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        field kf /\ FINITE(ring_carrier kf) /\
        ring_homomorphism(integer_mod_ring 3,kf) iota /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group(integer_mod_ring 3)) rb /\
        galois_rep_flat_at (subfield_generated k {},k) I kf {ring_0 kf} r 3
        ==> galois_rep_flat_at (subfield_generated k {},k) I
              (integer_mod_ring 3) {ring_0(integer_mod_ring 3)}
              (\g. ring_matrix_mul (integer_mod_ring 3)
                     (ring_matrix_scalar (integer_mod_ring 3)
                       (ring_matrix_det (integer_mod_ring 3) (rb g)))
                     (rb g)) 3`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tw") STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `3`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring 3`; `{ring_0(integer_mod_ring 3)}`;
    `kf:K ring`; `{ring_0 (kf:K ring)}`; `kf:K ring`; `{ring_0 (kf:K ring)}`;
    `iota:int->K`; `iota:int->K`;
    `\g:A->A. ring_matrix_mul (integer_mod_ring 3)
                (ring_matrix_scalar (integer_mod_ring 3)
                  (ring_matrix_det (integer_mod_ring 3)
                    ((rb:(A->A)->int^2^2) g))) (rb g)`; `3`]
   GALOIS_REP_FLAT_AT_JOINT) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3; RING_MATRIX_MUL] THEN
  SUBGOAL_THEN
   `galois_rep_flat_at (subfield_generated (k:A ring) {},k) I kf {ring_0 kf}
      (\g. ring_matrix_map (iota:int->K)
             (ring_matrix_mul (integer_mod_ring 3)
               (ring_matrix_scalar (integer_mod_ring 3)
                 (ring_matrix_det (integer_mod_ring 3)
                   ((rb:(A->A)->int^2^2) g))) (rb g))) 3`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `kf:K ring`;
      `{ring_0 (kf:K ring)}`;
      `\g:A->A. ring_matrix_map (iota:int->K)
             (ring_matrix_mul (integer_mod_ring 3)
               (ring_matrix_scalar (integer_mod_ring 3)
                 (ring_matrix_det (integer_mod_ring 3)
                   ((rb:(A->A)->int^2^2) g))) (rb g))`;
      `r:(A->A)->K^2^2`; `3`] GALOIS_REP_FLAT_AT_CONG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      mll3_use_tac "tw" [`g:A->A`] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC MLL3_TWIST_MAP THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated (k:A ring) {},k) I` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:int` THEN STRIP_TAC THEN
    MATCH_MP_TAC MLL3_IOTA_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`kf:K ring`; `iota:int->K`] THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[QUOTIENT_RING; RING_IDEAL_0; SIMPLE_IMAGE] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN
    REWRITE_TAC[FINITE_INTEGER_MOD_RING; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The supersingular case. At a place (v,m) over 3 with residue field        *)
(* kap = v/m and z with z^8 = 3, th = tame_character (k,v,m) z. For an       *)
(* inertia element g the determinant of rb g, read in kap, is th(g)^4        *)
(* (it is the exponent of g on the cube roots of unity:                      *)
(* TAME_CHARACTER_POW_CYCLOTOMIC at f = 2).                                  *)
(* ------------------------------------------------------------------------- *)

let MLL3_SS_DET = prove
 (`!(k:A ring) (rb:(A->A)->int^2^2) v m z g.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group(integer_mod_ring 3)) rb /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          (integer_mod_ring 3) {ring_0(integer_mod_ring 3)} rb 3 /\
        valuation_lies_over k (v,m) 3 /\
        z IN ring_carrier k /\ ring_pow k z 8 = ring_of_num k 3 /\
        g IN group_carrier(inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m)
        ==> ring_homomorphism
             (integer_mod_ring 3,quotient_ring (subring_generated k v) m)
             (ring_of_int (quotient_ring (subring_generated k v) m)) /\
            ring_matrix (integer_mod_ring 3) (rb g) /\
            tame_character (k,v,m) z g IN
            ring_carrier(quotient_ring (subring_generated k v) m) /\
            ring_matrix_det (quotient_ring (subring_generated k v) m)
              (ring_matrix_map
                (ring_of_int (quotient_ring (subring_generated k v) m))
                (rb g)) =
            ring_pow (quotient_ring (subring_generated k v) m)
                     (tame_character (k,v,m) z g) 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `3`; `v:A->bool`; `m:A->bool`] MLFW_PLACE) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN STRIP_TAC THEN
  ABBREV_TAC `kap = quotient_ring (subring_generated (k:A ring) v) m` THEN
  SUBGOAL_THEN
   `ring_homomorphism (integer_mod_ring 3,kap)
                      (ring_of_int (kap:(A->bool)ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `3`; `g:A->A`]
    ORA_INERTIA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix (integer_mod_ring 3) ((rb:(A->A)->int^2^2) g)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (k:A ring) {},k) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "kap" THEN MATCH_MP_TAC TCH_TAME_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->A`] MLL3_CUBE_ROOT_EXPONENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(g:A->A) IN
      group_carrier(galois_group(subfield_generated (k:A ring) {},k) I)` THEN
    SIMP_TAC[IN_GALOIS_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
  MP_TAC(ISPECL [`integer_mod_ring 3`; `kap:(A->bool)ring`;
                 `ring_of_int (kap:(A->bool)ring)`;
                 `(rb:(A->A)->int^2^2) g`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `rb:(A->A)->int^2^2`; `g:A->A`; `c:num`] MLL3_DET_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring 3`; `kap:(A->bool)ring`;
                 `ring_of_int (kap:(A->bool)ring)`]
    RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `3`; `v:A->bool`; `m:A->bool`; `2`; `z:A`;
                 `g:A->A`; `c:num`] TAME_CHARACTER_POW_CYCLOTOMIC) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Where rb g has the eigenvalue th(g)^e on a vector w over kap, the twist   *)
(* of rb g by its determinant has the eigenvalue th(g)^(4 + e).              *)
(* ------------------------------------------------------------------------- *)

let MLL3_SS_EIGEN = prove
 (`!(k:A ring) (rb:(A->A)->int^2^2) v m z (w:(A->bool)^2) g e.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group(integer_mod_ring 3)) rb /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          (integer_mod_ring 3) {ring_0(integer_mod_ring 3)} rb 3 /\
        valuation_lies_over k (v,m) 3 /\
        z IN ring_carrier k /\ ring_pow k z 8 = ring_of_num k 3 /\
        g IN group_carrier(inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m) /\
        ring_vector (quotient_ring (subring_generated k v) m) w /\
        ring_matrix_vector_mul (quotient_ring (subring_generated k v) m)
          (ring_matrix_map
            (ring_of_int (quotient_ring (subring_generated k v) m)) (rb g))
          w =
        (lambda i. ring_mul (quotient_ring (subring_generated k v) m)
                     (ring_pow (quotient_ring (subring_generated k v) m)
                               (tame_character (k,v,m) z g) e) (w$i))
        ==> ring_matrix_vector_mul (quotient_ring (subring_generated k v) m)
              (ring_matrix_map
                (ring_of_int (quotient_ring (subring_generated k v) m))
                (ring_matrix_mul (integer_mod_ring 3)
                  (ring_matrix_scalar (integer_mod_ring 3)
                    (ring_matrix_det (integer_mod_ring 3) (rb g))) (rb g)))
              w =
            (lambda i. ring_mul (quotient_ring (subring_generated k v) m)
                         (ring_pow (quotient_ring (subring_generated k v) m)
                                   (tame_character (k,v,m) z g) (4 + e))
                         (w$i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `rb:(A->A)->int^2^2`; `v:A->bool`; `m:A->bool`;
                 `z:A`; `g:A->A`] MLL3_SS_DET) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kap = quotient_ring (subring_generated (k:A ring) v) m` THEN
  ABBREV_TAC `th = tame_character (k:A ring,v,m) z g` THEN
  ABBREV_TAC
   `M:(A->bool)^2^2 =
    ring_matrix_map (ring_of_int (kap:(A->bool)ring))
                    ((rb:(A->A)->int^2^2) g)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix kap (M:(A->bool)^2^2)` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `integer_mod_ring 3` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kap:(A->bool)ring`; `ring_of_int (kap:(A->bool)ring)`;
                 `(rb:(A->A)->int^2^2) g`] MLL3_TWIST_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 2 ==> (w:(A->bool)^2)$i IN ring_carrier kap`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_vector kap (w:(A->bool)^2)` THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kap:(A->bool)ring`;
    `ring_matrix_scalar kap (ring_pow kap th 4):(A->bool)^2^2`;
    `M:(A->bool)^2^2`; `w:(A->bool)^2`] RING_MATRIX_VECTOR_MUL_ASSOC) THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_vector kap
     ((lambda i. ring_mul kap (ring_pow kap th e)
                              ((w:(A->bool)^2)$i)):(A->bool)^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RING_MUL; RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; RING_POW] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_ASSOC; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* An element x of exact order 8 has x^5 and x^7 different from x^j for the  *)
(* exponents j = a 0 + 3 a 1 with digits a 0, a 1 <= 1 (j = 0, 1, 3, 4).     *)
(* ------------------------------------------------------------------------- *)

let MLL3_SS_WEIGHT = prove
 (`!(R:B ring) x (a:num->num) e0.
        x IN ring_carrier R /\ ring_order R x = 8 /\
        (e0 = 1 \/ e0 = 3) /\ (!i. a i <= 1) /\
        ring_pow R x (4 + e0) =
        ring_pow R x (nsum {i | i < 2} (\i. a i * 3 EXP i))
        ==> F`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `nsum {i | i < 2} (\i. (a:num->num) i * 3 EXP i) = a 0 + 3 * a 1`
  SUBST1_TAC THENL
   [REWRITE_TAC[num_CONV `2`; num_CONV `1`; NSUM_CLAUSES_NUMSEG_LT] THEN
    REWRITE_TAC[EXP; ADD_CLAUSES; MULT_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dig") (LABEL_TAC "H"))))) THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [SUBGOAL_THEN `ring_pow R (x:B) ((a 0 + 3 * a 1) + 3) = ring_1 R`
    MP_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `x:B`; `a 0 + 3 * a 1`; `3`]
        RING_POW_ADD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REMOVE_THEN "H" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL];
      ALL_TAC];
    SUBGOAL_THEN `ring_pow R (x:B) ((a 0 + 3 * a 1) + 1) = ring_1 R`
    MP_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `x:B`; `a 0 + 3 * a 1`; `1`]
        RING_POW_ADD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REMOVE_THEN "H" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL];
      ALL_TAC]] THEN
  ASM_SIMP_TAC[RING_POW_EQ_1] THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` MP_TAC) THEN
  USE_THEN "dig" (fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
  MP_TAC(ARITH_RULE `d = 0 \/ 1 <= d`) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The flat case with a tame eigenvector of rb (the supersingular case).     *)
(* The twist r0 of rb by its determinant is a residual representation over   *)
(* Z/3, flat at 3, with an eigenvector over kap for the character th^5 or    *)
(* th^7 of the inertia group; the weights of a flat representation are       *)
(* th^(a 0 + 3 a 1) with digits at most 1                                    *)
(* (GALOIS_REP_FLAT_INERTIA_TAME_WEIGHTS at f = 2), and th has exact order 8 *)
(* at some inertia element (TAME_CHARACTER_PRIMITIVE_ROOT).                  *)
(* ------------------------------------------------------------------------- *)

let MLL3_SS_EXPONENT = prove
 (`!(k:A ring) (rb:(A->A)->int^2^2) v m z (w:(A->bool)^2).
        ((!g. g IN group_carrier(inertia_group(subfield_generated k {},k) I
                                   (subring_generated k v) m)
              ==> ring_matrix_vector_mul
                    (quotient_ring (subring_generated k v) m)
                    (ring_matrix_map
                      (ring_of_int (quotient_ring (subring_generated k v) m))
                      (rb g)) w =
                  (lambda i. ring_mul (quotient_ring (subring_generated k v) m)
                               (tame_character (k,v,m) z g) (w$i))) \/
         (!g. g IN group_carrier(inertia_group(subfield_generated k {},k) I
                                   (subring_generated k v) m)
              ==> ring_matrix_vector_mul
                    (quotient_ring (subring_generated k v) m)
                    (ring_matrix_map
                      (ring_of_int (quotient_ring (subring_generated k v) m))
                      (rb g)) w =
                  (lambda i. ring_mul (quotient_ring (subring_generated k v) m)
                               (ring_pow
                                 (quotient_ring (subring_generated k v) m)
                                 (tame_character (k,v,m) z g) 3) (w$i)))) /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> ?e0. (e0 = 1 \/ e0 = 3) /\
                 !g. g IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                               (subring_generated k v) m)
                     ==> ring_matrix_vector_mul
                           (quotient_ring (subring_generated k v) m)
                           (ring_matrix_map
                             (ring_of_int
                               (quotient_ring (subring_generated k v) m))
                             (rb g)) w =
                         (lambda i. ring_mul
                             (quotient_ring (subring_generated k v) m)
                             (ring_pow
                               (quotient_ring (subring_generated k v) m)
                               (tame_character (k,v,m) z g) e0) (w$i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN (LABEL_TAC "e1"))
                             STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `1`; EXISTS_TAC `3`] THEN
  REWRITE_TAC[ARITH_EQ] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_POW_1; TCH_TAME_CARRIER] THEN
  mll3_use_tac "e1" [`g:A->A`] THEN REWRITE_TAC[]);;

let MLL3_GAL_SS = prove
 (`!(k:A ring) (kf:K ring) (iota:int->K) (rb:(A->A)->int^2^2)
    (r:(A->A)->K^2^2) v m z (w:(A->bool)^2) e0.
        (!sg. sg IN group_carrier
                     (galois_group(subfield_generated k {},k) I)
              ==> r sg = ring_matrix_mul kf
                           (ring_matrix_scalar kf
                             (ring_matrix_det kf
                               (ring_matrix_map iota (rb sg))))
                           (ring_matrix_map iota (rb sg))) /\
        (!g. g IN group_carrier(inertia_group(subfield_generated k {},k) I
                                  (subring_generated k v) m)
             ==> ring_matrix_vector_mul
                   (quotient_ring (subring_generated k v) m)
                   (ring_matrix_map
                     (ring_of_int (quotient_ring (subring_generated k v) m))
                     (rb g)) w =
                 (lambda i. ring_mul (quotient_ring (subring_generated k v) m)
                              (ring_pow
                                (quotient_ring (subring_generated k v) m)
                                (tame_character (k,v,m) z g) e0) (w$i))) /\
        (e0 = 1 \/ e0 = 3) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        field kf /\ FINITE(ring_carrier kf) /\
        ring_homomorphism(integer_mod_ring 3,kf) iota /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rb /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          (integer_mod_ring 3) {ring_0(integer_mod_ring 3)} rb 3 /\
        galois_rep_flat_at (subfield_generated k {},k) I kf {ring_0 kf} r 3 /\
        valuation_lies_over k (v,m) 3 /\
        z IN ring_carrier k /\ ring_pow k z 8 = ring_of_num k 3 /\
        ring_vector (quotient_ring (subring_generated k v) m) w /\
        ~(w = (lambda i. ring_0 (quotient_ring (subring_generated k v) m)))
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tw")
   (CONJUNCTS_THEN2 (LABEL_TAC "eig")
     (CONJUNCTS_THEN2 (LABEL_TAC "e0") STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  MP_TAC(ISPECL [`k:A ring`; `3`; `v:A->bool`; `m:A->bool`] MLFW_PLACE) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN STRIP_TAC THEN
  ABBREV_TAC
   `r0 = \g:A->A. ring_matrix_mul (integer_mod_ring 3)
           (ring_matrix_scalar (integer_mod_ring 3)
             (ring_matrix_det (integer_mod_ring 3)
               ((rb:(A->A)->int^2^2) g))) (rb g)` THEN
  SUBGOAL_THEN
   `residual_galois_rep (subfield_generated (k:A ring) {},k) I
      (integer_mod_ring 3) (r0:(A->A)->int^2^2) /\
    galois_rep_flat_at (subfield_generated (k:A ring) {},k) I
      (integer_mod_ring 3) {ring_0(integer_mod_ring 3)}
      (r0:(A->A)->int^2^2) 3`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r0" THEN CONJ_TAC THENL
     [MATCH_MP_TAC RESIDUAL_GALOIS_REP_DET_TWIST THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLL3_TWIST_FLAT_DESCENT THEN
      MAP_EVERY EXISTS_TAC
       [`kf:K ring`; `iota:int->K`; `r:(A->A)->K^2^2`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(inertia_group(subfield_generated (k:A ring) {},k)
                             I (subring_generated k v) m)
        ==> tame_character (k,v,m) z g IN
            ring_carrier(quotient_ring (subring_generated k v) m) /\
            ring_pow (quotient_ring (subring_generated k v) m)
                     (tame_character (k,v,m) z g) 8 =
            ring_1 (quotient_ring (subring_generated k v) m) /\
            ring_matrix_vector_mul (quotient_ring (subring_generated k v) m)
              (ring_matrix_map
                (ring_of_int (quotient_ring (subring_generated k v) m))
                ((r0:(A->A)->int^2^2) g)) (w:(A->bool)^2) =
            (lambda i. ring_mul (quotient_ring (subring_generated k v) m)
                         (ring_pow (quotient_ring (subring_generated k v) m)
                                   (tame_character (k,v,m) z g) (4 + e0))
                         (w$i))`
  (LABEL_TAC "g") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TCH_TAME_CARRIER] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `3`; `v:A->bool`; `m:A->bool`; `z:A`;
                     `g:A->A`] TAME_CHARACTER_POW_SQ_SUB_1) THEN
      ASM_REWRITE_TAC[MLL3_PRIME_3] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "r0" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC MLL3_SS_EIGEN THEN ASM_REWRITE_TAC[] THEN
      mll3_use_tac "eig" [`g:A->A`] THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `r0:(A->A)->int^2^2`; `3`; `v:A->bool`; `m:A->bool`; `2`;
    `z:A`;
    `\g:A->A. ring_pow (quotient_ring (subring_generated (k:A ring) v) m)
                       (tame_character (k,v,m) z g) (4 + e0)`;
    `w:(A->bool)^2`] GALOIS_REP_FLAT_INERTIA_TAME_WEIGHTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MLL3_PRIME_3] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    mll3_use_tac "g" [`g:A->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wt"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `3`; `v:A->bool`; `m:A->bool`; `z:A`; `8`]
    TAME_CHARACTER_PRIMITIVE_ROOT) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN REWRITE_TAC[DIVIDES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:A->A` STRIP_ASSUME_TAC) THEN
  mll3_use_tac "g" [`g1:A->A`] THEN STRIP_TAC THEN
  mll3_use_tac "wt" [`g1:A->A`] THEN
  CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`quotient_ring (subring_generated (k:A ring) v) m`;
    `tame_character (k:A ring,v,m) z g1`; `a:num->num`; `e0:num`]
   MLL3_SS_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "e0" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The three cases, for a representation rb over Z/3 and the twist r of      *)
(* iota o rb by its determinant, under the clause "no nonzero vector of kf^2 *)
(* is fixed by iota o rb on the inertia group at the place".                 *)
(* Case 1: a line with inertia trivial on the quotient for r.                *)
(* ------------------------------------------------------------------------- *)

let MLL3_GAL_CASE_LINE = prove
 (`!(k:A ring) (kf:K ring) (iota:int->K) (rb:(A->A)->int^2^2)
    (r:(A->A)->K^2^2) v m (P0:K^2^2).
        (!sg. sg IN group_carrier
                     (galois_group(subfield_generated k {},k) I)
              ==> ring_matrix kf (ring_matrix_map iota (rb sg)) /\
                  ring_mul kf
                    (ring_matrix_det kf (ring_matrix_map iota (rb sg)))
                    (ring_matrix_det kf (ring_matrix_map iota (rb sg))) =
                  ring_1 kf /\
                  r sg = ring_matrix_mul kf
                           (ring_matrix_scalar kf
                             (ring_matrix_det kf
                               (ring_matrix_map iota (rb sg))))
                           (ring_matrix_map iota (rb sg))) /\
        (!sg x. sg IN group_carrier
                       (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m) /\
                ring_vector kf x
                ==> ((lambda i. ring_sub kf
                        (ring_matrix_vector_mul kf (r sg) x$i) (x$i)):K^2) IN
                    ring_vector_line kf (lambda i. P0$i$1)) /\
        (!x. ring_vector kf x /\
             (!sg. sg IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m)
                   ==> ring_matrix_vector_mul kf
                         (ring_matrix_map iota (rb sg)) x = x)
             ==> x = (lambda i. ring_0 kf)) /\
        ring_char k = 0 /\ galois_extension(subfield_generated k {},k) I /\
        valuation_lies_over k (v,m) 3 /\
        field kf /\ ring_matrix kf P0 /\ ring_unit kf (ring_matrix_det kf P0)
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "twg")
   (CONJUNCTS_THEN2 (LABEL_TAC "line")
     (CONJUNCTS_THEN2 (LABEL_TAC "clause") STRIP_ASSUME_TAC))) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`kf:K ring`;
    `group_carrier(inertia_group(subfield_generated (k:A ring) {},k) I
                     (subring_generated k v) m)`;
    `\sg:A->A. ring_matrix_map (iota:int->K) ((rb:(A->A)->int^2^2) sg)`;
    `r:(A->A)->K^2^2`; `P0:K^2^2`] MLL3_GAL_LINE)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
      USE_THEN "twg" MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `3`; `t:A->A`]
        ORA_INERTIA_FACTS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      CONJ_TAC THENL [USE_THEN "line" ACCEPT_TAC; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix"))) THEN
  USE_THEN "clause" (MP_TAC o SPEC `(lambda i. (P0:K^2^2)$i$1):K^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Case 2: r flat at 3 and rb ordinary at 3. An inertia element whose        *)
(* determinant is not 1 exists by hypothesis ("surj").                       *)
(* ------------------------------------------------------------------------- *)

let MLL3_GAL_CASE_ORD = prove
 (`!(k:A ring) (kf:K ring) (iota:int->K) (rb:(A->A)->int^2^2)
    (r:(A->A)->K^2^2).
        (!sg. sg IN group_carrier
                     (galois_group(subfield_generated k {},k) I)
              ==> ring_matrix kf (ring_matrix_map iota (rb sg)) /\
                  ring_mul kf
                    (ring_matrix_det kf (ring_matrix_map iota (rb sg)))
                    (ring_matrix_det kf (ring_matrix_map iota (rb sg))) =
                  ring_1 kf /\
                  r sg = ring_matrix_mul kf
                           (ring_matrix_scalar kf
                             (ring_matrix_det kf
                               (ring_matrix_map iota (rb sg))))
                           (ring_matrix_map iota (rb sg))) /\
        (!v m x. valuation_lies_over k (v,m) 3 /\ ring_vector kf x /\
                 (!sg. sg IN group_carrier
                              (inertia_group(subfield_generated k {},k) I
                                 (subring_generated k v) m)
                       ==> ring_matrix_vector_mul kf
                             (ring_matrix_map iota (rb sg)) x = x)
                 ==> x = (lambda i. ring_0 kf)) /\
        (!v m. valuation_lies_over k (v,m) 3
               ==> ?g. g IN group_carrier
                              (inertia_group(subfield_generated k {},k) I
                                 (subring_generated k v) m) /\
                       ring_matrix_det (integer_mod_ring 3) (rb g) = &2) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        field kf /\ FINITE(ring_carrier kf) /\
        ring_homomorphism(integer_mod_ring 3,kf) iota /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group(integer_mod_ring 3)) rb /\
        galois_rep_ordinary_at (subfield_generated k {},k) I
          (integer_mod_ring 3) rb 3 /\
        residual_galois_rep (subfield_generated k {},k) I kf r /\
        galois_rep_flat_at (subfield_generated k {},k) I kf {ring_0 kf} r 3
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "twg")
   (CONJUNCTS_THEN2 (LABEL_TAC "clause")
     (CONJUNCTS_THEN2 (LABEL_TAC "surj") STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`kf:K ring`; `iota:int->K`; `3`] MLEF_IOTA) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `3`] SER_PLACE_EXISTS) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_TAC `m:A->bool`)) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(inertia_group(subfield_generated (k:A ring) {},k)
                             I (subring_generated k v) m)
        ==> t IN group_carrier(galois_group(subfield_generated k {},k) I)`
  (LABEL_TAC "gi") THENL
   [X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `3`; `t:A->A`]
      ORA_INERTIA_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring 3`; `kf:K ring`; `iota:int->K`;
    `rb:(A->A)->int^2^2`; `3`] GALOIS_REP_ORDINARY_AT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[galois_rep_ordinary_at] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P1:K^2^2` STRIP_ASSUME_TAC) THEN
  mll3_use_tac "surj" [`v:A->bool`; `m:A->bool`] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(ring_matrix_det kf
        (ring_matrix_map (iota:int->K) ((rb:(A->A)->int^2^2) g0)) =
      ring_1 kf)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLEF_DET_MAP_NE_1 THEN EXISTS_TAC `integer_mod_ring 3` THEN
    ASM_REWRITE_TAC[MLEF_MOD_3] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (k:A ring) {},k) I` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "gi" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `kf:K ring`;
    `\sg:A->A. ring_matrix_map (iota:int->K) ((rb:(A->A)->int^2^2) sg)`;
    `r:(A->A)->K^2^2`; `v:A->bool`; `m:A->bool`; `P1:K^2^2`]
   MLL3_GAL_ORD)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
      USE_THEN "twg" MATCH_MP_TAC THEN USE_THEN "gi" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `g0:A->A` THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:K^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix")))) THEN
  USE_THEN "clause" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `u:K^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

let MLL3_TWO_UNIT = prove
 (`(&2:int) IN group_carrier(unit_group(integer_mod_ring 3))`,
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit;
              IN_INTEGER_MOD_RING_CARRIER] THEN
  CONJ_TAC THENL
   [CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `&2:int` THEN REWRITE_TAC[MLEF_MOD_3] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE GALOIS FORM. w an integral model with nonzero discriminant, of        *)
(* multiplicative reduction at 3 if 3 divides the discriminant, with no      *)
(* nonzero 3-torsion point fixed by an inertia group at 3; rb its            *)
(* representation on a basis of the 3-torsion; r a residual representation   *)
(* over a finite field kf of characteristic 3 with r sg = c (iota o rb)(sg)  *)
(* whenever sg acts on the cube roots of unity by the power c. Then r is not *)
(* flat at 3, and no line of kf^2 has an inertia group at 3 acting trivially *)
(* on the quotient.                                                          *)
(* ------------------------------------------------------------------------- *)

let ML_ATP_TWIST3_GAL = prove
 (`!(k:A ring) (kf:K ring) iota A1 A2 A3 A4 A6 P Q (r:(A->A)->K^2^2).
     algebraically_closed_field k /\ ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\ field kf /\
     FINITE(ring_carrier kf) /\
     ring_homomorphism(integer_mod_ring 3,kf) iota /\
     ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
     ((&3:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
      ==> ~((&3:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
     ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) 3 (P,Q) /\
     ec_no_inertia_fixed_torsion k (A1,A2,A3,A4,A6) 3 /\
     residual_galois_rep (subfield_generated k {},k) I kf r /\
     (!sg c. sg IN group_carrier
                    (galois_group(subfield_generated k {},k) I) /\
             (!y. y IN ring_carrier k /\ ring_pow k y 3 = ring_1 k
                  ==> sg y = ring_pow k y c)
             ==> r sg = ring_matrix_mul kf
                          (ring_matrix_scalar kf (ring_of_num kf c))
                          (ring_matrix_map iota
                            (ec_galois_rep
                              (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) 3 (P,Q) sg))) /\
     (galois_rep_flat_at (subfield_generated k {},k) I kf {ring_0 kf} r 3 \/
      (?v m (P0:K^2^2).
          valuation_lies_over k (v,m) 3 /\
          ring_matrix kf P0 /\ ring_unit kf (ring_matrix_det kf P0) /\
          (!sg x. sg IN group_carrier
                         (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m) /\
                  ring_vector kf x
                  ==> ((lambda i. ring_sub kf
                          (ring_matrix_vector_mul kf (r sg) x$i)
                          (x$i)):K^2) IN
                      ring_vector_line kf (lambda i. P0$i$1))))
     ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `qbar_setting (k:A ring)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[qbar_setting]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `3`;
    `P:(A#A)option`; `Q:(A#A)option`] ML_RESREP_EC_REP) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `3`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_DET_CYCLOTOMIC)) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN DISCH_TAC THEN
  ABBREV_TAC
   `rb = ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                       3 (P,Q)` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated (k:A ring) {},k) I,
      general_linear_group(integer_mod_ring 3)) (rb:(A->A)->int^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `residual_galois_rep (subfield_generated (k:A ring) {},k) I
        (integer_mod_ring 3) (rb:(A->A)->int^2^2)` THEN
    SIMP_TAC[residual_galois_rep];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                (galois_group(subfield_generated (k:A ring) {},k) I)
         ==> ring_matrix kf
               (ring_matrix_map (iota:int->K) ((rb:(A->A)->int^2^2) sg)) /\
             ring_mul kf
               (ring_matrix_det kf (ring_matrix_map iota (rb sg)))
               (ring_matrix_det kf (ring_matrix_map iota (rb sg))) =
             ring_1 kf /\
             (r:(A->A)->K^2^2) sg =
             ring_matrix_mul kf
               (ring_matrix_scalar kf
                 (ring_matrix_det kf (ring_matrix_map iota (rb sg))))
               (ring_matrix_map iota (rb sg))`
  (LABEL_TAC "twg") THENL
   [X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN MATCH_MP_TAC MLL3_TWIST_FORM THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v m (x:K^2).
        valuation_lies_over (k:A ring) (v,m) 3 /\ ring_vector kf x /\
        (!sg. sg IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m)
              ==> ring_matrix_vector_mul kf
                    (ring_matrix_map (iota:int->K)
                                     ((rb:(A->A)->int^2^2) sg)) x = x)
        ==> x = (lambda i. ring_0 kf)`
  (LABEL_TAC "clause") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EC_NO_INERTIA_FIXED_TORSION_GALOIS_REP THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `iota:int->K`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
      `A6:int`; `3`; `P:(A#A)option`; `Q:(A#A)option`; `v:A->bool`;
      `m:A->bool`] THEN
    ASM_REWRITE_TAC[MLL3_PRIME_3];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC o
    check (is_disj o concl)) THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
     (X_CHOOSE_THEN `P0:K^2^2` STRIP_ASSUME_TAC))) THEN
    MATCH_MP_TAC MLL3_GAL_CASE_LINE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `kf:K ring`; `iota:int->K`; `rb:(A->A)->int^2^2`;
      `r:(A->A)->K^2^2`; `v:A->bool`; `m:A->bool`; `P0:K^2^2`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:K^2` THEN STRIP_TAC THEN
    USE_THEN "clause" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC
   `(&3:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) \/
    ~((&3:int) divides
      ec_trace(integer_mod_ring 3,A1 rem &3,A2 rem &3,A3 rem &3,
               A4 rem &3,A6 rem &3))` THENL
   [MATCH_MP_TAC MLL3_GAL_CASE_ORD THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `kf:K ring`; `iota:int->K`; `rb:(A->A)->int^2^2`;
      `r:(A->A)->K^2^2`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `3`;
        `P:(A#A)option`; `Q:(A#A)option`; `v:A->bool`; `m:A->bool`;
        `&2:int`] EC_GALOIS_REP_DET_INERTIA_SURJECTIVE) THEN
      ASM_REWRITE_TAC[MLL3_PRIME_3; MLL3_TWO_UNIT];
      MP_TAC(ISPECL
       [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `3`;
        `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_ORDINARY_AT) THEN
      ASM_REWRITE_TAC[MLL3_PRIME_3; ARITH_EQ]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM] o
    check (fun th -> is_neg(concl th) && is_disj(rand(concl th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `3`] SER_PLACE_EXISTS) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_TAC `m:A->bool`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num (k:A ring) 3`; `8`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_REWRITE_TAC[RING_OF_NUM; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `3`;
    `P:(A#A)option`; `Q:(A#A)option`; `v:A->bool`; `m:A->bool`; `z:A`]
   EC_SUPERSINGULAR_TAME_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(A->bool)^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `rb:(A->A)->int^2^2`; `v:A->bool`; `m:A->bool`; `z:A`;
    `w:(A->bool)^2`] MLL3_SS_EXPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:num` (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  MATCH_MP_TAC MLL3_GAL_SS THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `kf:K ring`; `iota:int->K`; `rb:(A->A)->int^2^2`;
    `r:(A->A)->K^2^2`; `v:A->bool`; `m:A->bool`; `z:A`; `w:(A->bool)^2`;
    `e0:num`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
  mll3_use_tac "twg" [`sg:A->A`] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* THE TWIST IS EXCLUDED: no eigenform of level 3 M', 3 not dividing M', is  *)
(* congruent to the twist l |-> l a_l(w) of the system of w.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The determinant of iota o rb at an element that acts on the cube roots of *)
(* unity by the power c is the image of c.                                   *)
(* ------------------------------------------------------------------------- *)

let MLL3_DET_MAP_EXPONENT = prove
 (`!(k:A ring) (kf:K ring) (iota:int->K) (rb:(A->A)->int^2^2) sg c.
        ring_homomorphism(integer_mod_ring 3,kf) iota /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group(integer_mod_ring 3)) rb /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          (integer_mod_ring 3) {ring_0(integer_mod_ring 3)} rb 3 /\
        sg IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        (!y. y IN ring_carrier k /\ ring_pow k y 3 = ring_1 k
             ==> sg y = ring_pow k y c)
        ==> ring_matrix_det kf (ring_matrix_map iota (rb sg)) =
            ring_of_num kf c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring 3`; `kf:K ring`; `iota:int->K`;
                 `(rb:(A->A)->int^2^2) sg`] RING_MATRIX_DET_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (k:A ring) {},k) I` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `rb:(A->A)->int^2^2`; `sg:A->A`; `c:num`] MLL3_DET_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Trace and determinant of the twist of a 2 x 2 matrix by its determinant   *)
(* d, when d d = 1.                                                          *)
(* ------------------------------------------------------------------------- *)

let MLL3_TWIST_TRACE_DET = prove
 (`!(f:K ring) (R:K^2^2).
        ring_matrix f R /\
        ring_mul f (ring_matrix_det f R) (ring_matrix_det f R) = ring_1 f
        ==> ring_matrix_trace f
              (ring_matrix_mul f
                (ring_matrix_scalar f (ring_matrix_det f R)) R) =
            ring_mul f (ring_matrix_det f R) (ring_matrix_trace f R) /\
            ring_matrix_det f
              (ring_matrix_mul f
                (ring_matrix_scalar f (ring_matrix_det f R)) R) =
            ring_matrix_det f R`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_TRACE_SCALAR_MUL THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET];
    MP_TAC(ISPECL [`f:K ring`; `R:K^2^2`] MLL3_TWIST_SYM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The twisted representation. Over a field kf of characteristic 3 the       *)
(* twist r of the 3-torsion of the curve (read in kf) by its determinant,    *)
(* the cyclotomic character mod 3, is a residual representation, absolutely  *)
(* irreducible when the 3-torsion is irreducible, with trace q a_q and       *)
(* determinant q at the Frobenius elements of the good primes q other than   *)
(* 3, and r sg = c (3-torsion)(sg) when sg acts on the cube roots of unity   *)
(* by the power c.                                                           *)
(* ------------------------------------------------------------------------- *)

let MLL3_TWISTED_REP = prove
 (`!(k:A ring) (kf:K ring) A1 A2 A3 A4 A6 P Q.
        qbar_setting k /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) 3 /\
        field kf /\ ring_char kf = 3 /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) 3 (P,Q)
        ==> ?r:(A->A)->K^2^2.
              residual_galois_rep (subfield_generated k {},k) I kf r /\
              galois_rep_absolutely_irreducible
                (subfield_generated k {},k) I kf r /\
              (!q v m t.
                  prime q /\ ~(q = 3) /\
                  ec_good_prime_for (A1,A2,A3,A4,A6) q /\
                  valuation_lies_over k (v,m) q /\
                  is_frobenius_at (subfield_generated k {},k) I (v,m) q t
                  ==> ring_matrix_trace kf (r t) =
                      ring_of_int kf (&q * ec_ap (A1,A2,A3,A4,A6) q) /\
                      ring_matrix_det kf (r t) = ring_of_num kf q) /\
              (!sg c. sg IN group_carrier
                             (galois_group(subfield_generated k {},k) I) /\
                      (!y. y IN ring_carrier k /\ ring_pow k y 3 = ring_1 k
                           ==> sg y = ring_pow k y c)
                      ==> r sg = ring_matrix_mul kf
                                   (ring_matrix_scalar kf (ring_of_num kf c))
                                   (ring_matrix_map (ring_of_int kf)
                                     (ec_galois_rep
                                       (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) 3 (P,Q) sg)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `kf:K ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
    `A6:int`; `3`; `P:(A#A)option`; `Q:(A#A)option`]
   ML_RESREP_EC_RESIDUAL) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3; ARITH_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frob"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `3`;
    `P:(A#A)option`; `Q:(A#A)option`] ML_RESREP_EC_REP) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `3`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_DET_CYCLOTOMIC)) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN DISCH_TAC THEN
  ABBREV_TAC
   `rb = ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                       3 (P,Q)` THEN
  SUBGOAL_THEN
   `ring_homomorphism (integer_mod_ring 3,kf) (ring_of_int (kf:K ring)) /\
    group_homomorphism
     (galois_group(subfield_generated (k:A ring) {},k) I,
      general_linear_group(integer_mod_ring 3)) (rb:(A->A)->int^2^2) /\
    group_homomorphism
     (galois_group(subfield_generated (k:A ring) {},k) I,
      general_linear_group kf)
     (\t. ring_matrix_map (ring_of_int (kf:K ring))
                          ((rb:(A->A)->int^2^2) t))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    DIVIDES_REFL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[residual_galois_rep]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\t:A->A. ring_matrix_mul kf
      (ring_matrix_scalar kf
        (ring_matrix_det kf
          (ring_matrix_map (ring_of_int (kf:K ring))
                           ((rb:(A->A)->int^2^2) t))))
      (ring_matrix_map (ring_of_int kf) (rb t))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `kf:K ring`;
      `\t:A->A. ring_matrix_map (ring_of_int (kf:K ring))
                                ((rb:(A->A)->int^2^2) t)`]
     RESIDUAL_GALOIS_REP_DET_TWIST)) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(BETA_RULE(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `kf:K ring`;
      `\t:A->A. ring_matrix_map (ring_of_int (kf:K ring))
                                ((rb:(A->A)->int^2^2) t)`]
     GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_DET_TWIST)) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(t:A->A) IN
      group_carrier(galois_group(subfield_generated (k:A ring) {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated (k:A ring) {},k) I
          ((v:A->bool),(m:A->bool)) q (t:A->A)` THEN
      SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:A ring) {},k) I`;
      `integer_mod_ring 3`; `rb:(A->A)->int^2^2`; `t:A->A`]
     GENERAL_LINEAR_GROUP_HOMOMORPHISM_UNIT_DET) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`kf:K ring`;
      `ring_matrix_map (ring_of_int (kf:K ring))
                       ((rb:(A->A)->int^2^2) t)`] MLL3_TWIST_TRACE_DET) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN
        EXISTS_TAC `integer_mod_ring 3` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MLL3_DET_MAP_SQ THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    mll3_use_tac "frob" [`q:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_OF_NUM];
    MAP_EVERY X_GEN_TAC [`sg:A->A`; `c:num`] THEN STRIP_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC MLL3_DET_MAP_EXPONENT THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The case of a newform h0 of level N0 with 3 dividing N0 exactly once      *)
(* whose system is the twisted one. O is a complete discrete valuation ring  *)
(* with a homomorphism iota from a ring s0 of coefficients, r a residual     *)
(* representation over O/j with the properties of MLL3_TWISTED_REP, and      *)
(* "cong" the congruence read in O/j. The residual form of the line at 3     *)
(* (ML_NEWFORM_MULT_LINE_RESIDUAL) gives r a line with inertia trivial on    *)
(* the quotient, against ML_ATP_TWIST3_GAL.                                  *)
(* ------------------------------------------------------------------------- *)

let MLL3_TWIST3_NEW = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 P Q N0 (h0:complex->complex) Sp (O:R ring) j
    (s0:complex->bool) (iota:complex->R) (r:(A->A)->(R->bool)^2^2).
        (!q v m t.
            prime q /\ ~(q = 3) /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\
            valuation_lies_over k (v,m) q /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) q t
            ==> ring_matrix_trace (quotient_ring O j) (r t) =
                ring_of_int (quotient_ring O j)
                            (&q * ec_ap (A1,A2,A3,A4,A6) q) /\
                ring_matrix_det (quotient_ring O j) (r t) =
                ring_of_num (quotient_ring O j) q) /\
        (!sg c. sg IN group_carrier
                       (galois_group(subfield_generated k {},k) I) /\
                (!y. y IN ring_carrier k /\ ring_pow k y 3 = ring_1 k
                     ==> sg y = ring_pow k y c)
                ==> r sg = ring_matrix_mul (quotient_ring O j)
                             (ring_matrix_scalar (quotient_ring O j)
                               (ring_of_num (quotient_ring O j) c))
                             (ring_matrix_map
                               (ring_of_int (quotient_ring O j))
                               (ec_galois_rep
                                 (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) 3 (P,Q) sg))) /\
        (!l. prime l /\ ~(l IN Sp)
             ==> ring_coset O j (iota (qcoefficient (&1) h0 l)) =
                 ring_of_int (quotient_ring O j)
                             (&l * ec_ap (A1,A2,A3,A4,A6) l)) /\
        qbar_setting k /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_semistable_model (A1,A2,A3,A4,A6) /\
        ec_no_inertia_fixed_torsion k (A1,A2,A3,A4,A6) 3 /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) 3 (P,Q) /\
        ~(N0 = 0) /\ newform N0 2 h0 /\ qcoefficient (&1) h0 1 = Cx(&1) /\
        FINITE Sp /\ 3 IN Sp /\
        (!q. prime q /\ q divides N0 ==> q IN Sp) /\
        (!q. prime q /\ ~(ec_good_prime_for (A1,A2,A3,A4,A6) q)
             ==> q IN Sp) /\
        3 divides N0 /\ ~(3 EXP 2 divides N0) /\
        DVR O /\ maximal_ideal O j /\ adically_complete O j /\
        FINITE(ring_carrier(quotient_ring O j)) /\ ring_char O = 0 /\
        ring_of_num O 3 IN j /\
        s0 subring_of complex_ring /\ (!n. qcoefficient (&1) h0 n IN s0) /\
        ring_homomorphism(subring_generated complex_ring s0,O) iota /\
        residual_galois_rep (subfield_generated k {},k) I
          (quotient_ring O j) r /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          (quotient_ring O j) r
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "frob")
   (CONJUNCTS_THEN2 (LABEL_TAC "tw")
     (CONJUNCTS_THEN2 (LABEL_TAC "cong") STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN
   `ring_ideal (O:R ring) j /\ local_ring O /\
    field(quotient_ring O j) /\ ring_char(quotient_ring O j) = 3`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c /\ d) ==> a /\ b /\ c /\ d`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN CONJ_TAC THENL
       [UNDISCH_TAC `DVR (O:R ring)` THEN SIMP_TAC[DVR];
        MATCH_MP_TAC QUOTIENT_RING_CHAR_PRIME THEN
        ASM_REWRITE_TAC[MLL3_PRIME_3]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `residue_map (O:R ring,quotient_ring O j) (ring_coset O j)`
  ASSUME_TAC THENL
   [REWRITE_TAC[residue_map] THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; RING_KERNEL_RING_COSET] THEN
    MP_TAC(ISPECL [`O:R ring`; `j:R->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&3:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
    ==> ~((&3:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ec_semistable_model (A1,A2,A3,A4,A6)` THEN
    REWRITE_TAC[ec_semistable_model] THEN
    DISCH_THEN(MP_TAC o SPEC `3`) THEN REWRITE_TAC[MLL3_PRIME_3];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `3`] SER_PLACE_EXISTS) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_TAC `m:A->bool`)) THEN
  ABBREV_TAC `kf = quotient_ring (O:R ring) j` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N0:num`; `h0:complex->complex`; `3`; `Sp:num->bool`;
    `O:R ring`; `j:R->bool`; `iota:complex->R`; `kf:(R->bool)ring`;
    `ring_coset (O:R ring) j`; `v:A->bool`; `m:A->bool`;
    `r:(A->A)->(R->bool)^2^2`]
   ML_NEWFORM_MULT_LINE_RESIDUAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MLL3_PRIME_3; ARITH_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT THEN
      EXISTS_TAC `s0:complex->bool` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`q:num`; `v':A->bool`; `m':A->bool`; `sg:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ec_good_prime_for (A1,A2,A3,A4,A6) q` ASSUME_TAC THENL
     [UNDISCH_TAC
       `!q. prime q /\ ~(ec_good_prime_for (A1,A2,A3,A4,A6) q)
            ==> q IN Sp` THEN
      DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(q = 3)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(3 IN (Sp:num->bool))` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    mll3_use_tac "frob" [`q:num`; `v':A->bool`; `m':A->bool`; `sg:A->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "cong" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:(R->bool)^2^2`
   (X_CHOOSE_THEN `ep:R->bool`
     (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `kf:(R->bool)ring`; `ring_of_int (kf:(R->bool)ring)`;
    `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `P:(A#A)option`;
    `Q:(A#A)option`; `r:(A->A)->(R->bool)^2^2`] ML_ATP_TWIST3_GAL) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                  DIVIDES_REFL] THEN
  DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `P0:(R->bool)^2^2`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two facts on divisibility for the level of the newform.                   *)
(* ------------------------------------------------------------------------- *)

let MLL3_SQUARE_DIVIDES = prove
 (`!p n m. ~(p = 0) /\ p EXP 2 divides n /\ n divides p * m
           ==> p divides m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p EXP 2 divides p * m` MP_TAC THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ARITH_RULE `p EXP 2 = p * p`] THEN
    ASM_SIMP_TAC[DIVIDES_LMUL2_EQ]]);;

let MLL3_PRIME_DIVIDES_LEVEL = prove
 (`!q n m. prime q /\ q divides n /\ n divides 3 * m
           ==> q = 3 \/ q divides m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q divides 3 * m` MP_TAC THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; MLL3_PRIME_3]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_p_level3_saved_interface;;
type_invention_error := ml_p_level3_saved_tie;;
