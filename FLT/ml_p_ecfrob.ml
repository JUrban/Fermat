(* ========================================================================= *)
(* Modularity lifting, at p: THE RESIDUAL REPRESENTATION                     *)
(* OF THE CURVE AT A GOOD p, THE INERTIA CLAUSE, AND A PRIME l = 2 MOD 3     *)
(* WITH a_l <> 0 MOD 3.                                                      *)
(*                                                                           *)
(* Throughout: k an algebraically closed field of characteristic 0, Galois   *)
(* over its prime field (a Q-bar), an integral Weierstrass model A1..A6      *)
(* with nonzero discriminant, (P,Q) a basis of its p-torsion, rb =           *)
(* ec_galois_rep .. p (P,Q) with values in GL2(Z/p) (its columns are the     *)
(* coordinates of g P and g Q), (v,m) a place of k over p, kf a field with   *)
(* a ring homomorphism iota from Z/p. The statements:                        *)
(*                                                                           *)
(*   EC_EXISTS_PRIME_TWO_MOD_THREE_TRACE_NONZERO   a semistable model with   *)
(*     irreducible 3-torsion has, outside every finite set, a good prime     *)
(*     l = 2 mod 3 with 3 not dividing a_l                                   *)
(*   EC_GALOIS_REP_FROBENIUS_QUOTIENT   p odd, good, p not | a_p: a          *)
(*     Frobenius element at (v,m) acts by a_p modulo any line of kf^2 with   *)
(*     inertia trivial on the quotient                                       *)
(*   EC_GALOIS_REP_SUPERSINGULAR_NO_UNRAMIFIED_QUOTIENT, _NO_INERTIA_FIXED   *)
(*     p odd, good, p | a_p: no line of kf^2 has inertia trivial on the      *)
(*     quotient, and inertia fixes no nonzero vector of kf^2                 *)
(*   EC_NO_INERTIA_FIXED_TORSION_GALOIS_REP   ec_no_inertia_fixed_torsion    *)
(*     in matrix form over kf                                                *)
(*   ML_ATP_GOOD   p odd, good, a line as above on whose quotient a          *)
(*     Frobenius element acts by z with z z = 1 ==> p | a_p - 1 or a_p + 1   *)
(*                                                                           *)
(* How the proofs go.                                                        *)
(*  (0) 2 x 2 linear algebra in the polynomial form of the lemmas on lines   *)
(*      of FLT/galrepcond.ml (first section).                                *)
(*  (1) The prime l: u = the kernel of det rb = the cyclotomic character     *)
(*      mod 3 has index 2. If tr rb vanished off u, rb restricted to u       *)
(*      would not be absolutely irreducible (galrepindex2.ml), against       *)
(*      EC_GALOIS_REP_RESTRICT_INDEX_2. So some g0 has det -1 and trace      *)
(*      <> 0. The tree's density theorem gives a Frobenius element f at a    *)
(*      good l outside the given set with rb(g0) conjugate to rb(f)^j; if    *)
(*      tr rb(f) were 0 then, det rb(f) being -1, rb(f) would be an          *)
(*      involution and rb(f)^j one of 1, rb(f): neither has det -1 and       *)
(*      trace <> 0.                                                          *)
(*  (2) Reduction at a good p is a homomorphism on ALL points                *)
(*      (ORA_VREDUCE_GOOD), a Frobenius element acts on reductions as the    *)
(*      p-power map fr (EC_VREDUCE_FROBENIUS_ALL), and fr fr = [a_p] fr -    *)
(*      [p] on the reduced curve (EC_QFROB_CHAR_EQ); as fr is injective, fr  *)
(*      = [a_p] on the reduced p-torsion, so f R - [a_p] R lies in the       *)
(*      kernel of reduction for R in E[p] (EC_REDUCTION_KERNEL_FROBENIUS).   *)
(*      For p not | a_p that kernel meets E[p] in a line, which gives the    *)
(*      line of Z/p^2 with the Frobenius scalar a_p                          *)
(*      (EC_GALOIS_REP_ORDINARY_LINE_FROBENIUS). Any line of kf^2 with       *)
(*      inertia trivial on the quotient is its image, because some inertia   *)
(*      element has determinant <> 1.                                        *)
(*  (3) p | a_p: an inertia element whose tame character has order p^2 - 1   *)
(*      has an eigenvalue of that order on the residue field                 *)
(*      (EC_SUPERSINGULAR_TAME_EIGENVECTOR), so 1 is not a root of its       *)
(*      characteristic polynomial: tr <> 1 + det                             *)
(*      (EC_SUPERSINGULAR_INERTIA_TRACE_DET).                                *)
(*  (4) The clause: a common fixed vector over kf gives one over Z/p         *)
(*      (RING_MATRIX_COMMON_FIXED_VECTOR_DESCENT_2), i.e. a point of E[p]    *)
(*      fixed by inertia (EC_GALOIS_REP_FIXED_VECTOR_POINT).                 *)
(*  (5) ML_ATP_GOOD joins (2) and (3): if p | a_p there is no such line;     *)
(*      otherwise z = a_p in kf by the uniqueness of the quotient scalar.    *)
(*                                                                           *)
(* No new constant. The last two needs lines bring the notions of the texts  *)
(* (qbar_setting; ec_semistable_model, ec_mod_rep_irreducible,               *)
(* ec_good_prime_for, ec_ap, ec_no_inertia_fixed_torsion). The file pins     *)
(* the numeral priorities after its needs lines and restores the interface   *)
(* at its end.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 43 theorems of this file are kept.  *)

let ml_p_ecfrob_saved_tie = !type_invention_error;;
(* The needs lines, each with one cited theorem or constant of that file:    *)
(*   Elliptic/ecgalcond.ml       ORG_VC_MAP (and ORG_LINE_DATA, ORG_VC_SURJ) *)
(*   Elliptic/ecordinary.ml      EC_TORSION_INTEGRAL_ORDINARY                *)
(*   Elliptic/ecoddtame.ml       EC_SUPERSINGULAR_TAME_EIGENVECTOR           *)
(*   FLT/tamecharacter.ml   TAME_CHARACTER_PRIMITIVE_ROOT                    *)
(*   Elliptic/ecindextwo.ml      EC_GALOIS_REP_RESTRICT_INDEX_2              *)
(*   FLT/qbarclosure.ml     the constant qbar_setting                        *)
(*   FLT/ecnotions.ml       the constants ec_ap, ec_good_prime_for,          *)
(*                               ec_semistable_model, ec_mod_rep_irreducible *)
(*                               and ec_no_inertia_fixed_torsion             *)
type_invention_error := false;;
needs "Elliptic/ecgalcond.ml";;
type_invention_error := false;;
needs "Elliptic/ecordinary.ml";;
type_invention_error := false;;
needs "Elliptic/ecoddtame.ml";;
type_invention_error := false;;
needs "FLT/tamecharacter.ml";;
type_invention_error := false;;
needs "Elliptic/ecindextwo.ml";;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/ecnotions.ml";;
type_invention_error := true;;

let ml_p_ecfrob_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* 2 x 2 matrices over a ring, in the polynomial form of the lemmas on lines *)
(* of FLT/galrepcond.ml.                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Components: m x = y and x = 0 for 2 x 2 matrices and vectors of length 2. *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_VECTOR_MUL_EQ_2 = prove
 (`!(r:A ring) (m:A^2^2) (x:A^2) (y:A^2).
        ring_matrix r m /\ ring_vector r x
        ==> (ring_matrix_vector_mul r m x = y <=>
             ring_add r (ring_mul r (m$1$1) (x$1))
                        (ring_mul r (m$1$2) (x$2)) = y$1 /\
             ring_add r (ring_mul r (m$2$1) (x$1))
                        (ring_mul r (m$2$2) (x$2)) = y$2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENTS_2]);;

let RING_VECTOR_EQ_0_2 = prove
 (`!(r:A ring) (x:A^2).
        x = (lambda i. ring_0 r) <=> x$1 = ring_0 r /\ x$2 = ring_0 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The scalar 1 in RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR: m acts trivially on *)
(* the quotient by the line of the first column of P iff two polynomials in  *)
(* the entries vanish. Then tr m = 1 + det m (over any commutative ring).    *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_LINE_COLUMN_2_SUB_1 = prove
 (`!(r:A ring) (P:A^2^2) (m:A^2^2).
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r m
        ==> ((!x:A^2. ring_vector r x
                      ==> ((lambda i. ring_sub r
                                       (ring_matrix_vector_mul r m x$i)
                                       (x$i)):A^2) IN
                          ring_vector_line r (lambda i. P$i$1)) <=>
             ring_sub r (ring_mul r (P$1$1) (m$2$1))
                        (ring_mul r (P$2$1)
                                    (ring_sub r (m$1$1) (ring_1 r))) =
             ring_0 r /\
             ring_sub r (ring_mul r (P$1$1)
                                    (ring_sub r (m$2$2) (ring_1 r)))
                        (ring_mul r (P$2$1) (m$1$2)) =
             ring_0 r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A^2^2`; `m:A^2^2`; `ring_1 r:A`]
    RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:A^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A^2`) THEN
  ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB_MUL_1]);;

let RING_VECTOR_LINE_COLUMN_2_SUB_1_TRACE_DET = prove
 (`!(r:A ring) (P:A^2^2) (m:A^2^2).
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r m /\
        (!x:A^2. ring_vector r x
                 ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r m x$i)
                                            (x$i)):A^2) IN
                     ring_vector_line r (lambda i. P$i$1))
        ==> ring_matrix_trace r m =
            ring_add r (ring_1 r) (ring_matrix_det r m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_SUB_1; RING_MATRIX_TRACE_DET_2] THEN
  SUBGOAL_THEN
   `(P:A^2^2)$1$1 IN ring_carrier r /\ P$1$2 IN ring_carrier r /\
    P$2$1 IN ring_carrier r /\ P$2$2 IN ring_carrier r /\
    (m:A^2^2)$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
    m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_unit r (ring_matrix_det r (P:A^2^2))` THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Over an integral domain an eigenvalue of a 2 x 2 matrix is a root of      *)
(* X^2 - (tr m) X + det m, and a matrix with a nonzero fixed vector has      *)
(* tr m = 1 + det m.                                                         *)
(* ------------------------------------------------------------------------- *)

let MLEF_ALG_EIGEN = prove
 (`!(r:A ring) a b h d x1 x2 c.
        integral_domain r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        h IN ring_carrier r /\ d IN ring_carrier r /\
        x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        c IN ring_carrier r /\
        ring_add r (ring_mul r a x1) (ring_mul r b x2) = ring_mul r c x1 /\
        ring_add r (ring_mul r h x1) (ring_mul r d x2) = ring_mul r c x2 /\
        ~(x1 = ring_0 r /\ x2 = ring_0 r)
        ==> ring_add r
              (ring_sub r (ring_mul r c c) (ring_mul r (ring_add r a d) c))
              (ring_sub r (ring_mul r a d) (ring_mul r b h)) = ring_0 r`,
  REPEAT GEN_TAC THEN CONV_TAC INTEGRAL_DOMAIN_RULE);;

let RING_MATRIX_EIGENVALUE_CHARPOLY_2 = prove
 (`!(r:A ring) (m:A^2^2) (x:A^2) c.
        integral_domain r /\ ring_matrix r m /\ ring_vector r x /\
        ~(x = lambda i. ring_0 r) /\ c IN ring_carrier r /\
        ring_matrix_vector_mul r m x = (lambda i. ring_mul r c (x$i))
        ==> ring_add r
              (ring_sub r (ring_mul r c c)
                          (ring_mul r (ring_matrix_trace r m) c))
              (ring_matrix_det r m) = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(m:A^2^2)$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
    m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r /\
    (x:A^2)$1 IN ring_carrier r /\ x$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; ring_vector; DIMINDEX_2;
                                FORALL_1_2_2; FORALL_1_2]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_EQ_2; RING_VECTOR_EQ_0_2;
               RING_MATRIX_TRACE_DET_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC MLEF_ALG_EIGEN THEN
  MAP_EVERY EXISTS_TAC [`(x:A^2)$1`; `(x:A^2)$2`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the line with trivial quotient, in the form used: if a      *)
(* matrix n with det n <> 1 acts trivially modulo the lines of P and of P',  *)
(* then a quotient scalar z of any m for the line of P' is one for the line  *)
(* of P. (The two first columns are proportional: both are proportional to   *)
(* the columns of n - 1, and n - 1 <> 0; integral domain.)                   *)
(* ------------------------------------------------------------------------- *)

let MLEF_ALG_LINES = prove
 (`!(r:A ring) p1 p2 q1 q2 a b c d.
        integral_domain r /\
        p1 IN ring_carrier r /\ p2 IN ring_carrier r /\
        q1 IN ring_carrier r /\ q2 IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_sub r (ring_mul r p1 c)
                   (ring_mul r p2 (ring_sub r a (ring_1 r))) = ring_0 r /\
        ring_sub r (ring_mul r p1 (ring_sub r d (ring_1 r)))
                   (ring_mul r p2 b) = ring_0 r /\
        ring_sub r (ring_mul r q1 c)
                   (ring_mul r q2 (ring_sub r a (ring_1 r))) = ring_0 r /\
        ring_sub r (ring_mul r q1 (ring_sub r d (ring_1 r)))
                   (ring_mul r q2 b) = ring_0 r /\
        ~(ring_sub r (ring_mul r a d) (ring_mul r b c) = ring_1 r)
        ==> ring_mul r p1 q2 = ring_mul r p2 q1`,
  REPEAT GEN_TAC THEN CONV_TAC INTEGRAL_DOMAIN_RULE);;

let RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_TRANSFER = prove
 (`!(r:A ring) (P:A^2^2) (P':A^2^2) (n:A^2^2) (m:A^2^2) z.
        integral_domain r /\
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r P' /\ ring_unit r (ring_matrix_det r P') /\
        ring_matrix r n /\ ~(ring_matrix_det r n = ring_1 r) /\
        ring_matrix r m /\ z IN ring_carrier r /\
        (!x:A^2. ring_vector r x
                 ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r n x$i)
                                            (x$i)):A^2) IN
                     ring_vector_line r (lambda i. P$i$1)) /\
        (!x:A^2. ring_vector r x
                 ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r n x$i)
                                            (x$i)):A^2) IN
                     ring_vector_line r (lambda i. P'$i$1)) /\
        (!x:A^2. ring_vector r x
                 ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r m x$i)
                                            (ring_mul r z (x$i))):A^2) IN
                     ring_vector_line r (lambda i. P'$i$1))
        ==> !x:A^2. ring_vector r x
                    ==> ((lambda i. ring_sub r
                                     (ring_matrix_vector_mul r m x$i)
                                     (ring_mul r z (x$i))):A^2) IN
                        ring_vector_line r (lambda i. P$i$1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(P:A^2^2)$1$1 IN ring_carrier r /\ P$1$2 IN ring_carrier r /\
    P$2$1 IN ring_carrier r /\ P$2$2 IN ring_carrier r /\
    (P':A^2^2)$1$1 IN ring_carrier r /\ P'$1$2 IN ring_carrier r /\
    P'$2$1 IN ring_carrier r /\ P'$2$2 IN ring_carrier r /\
    (n:A^2^2)$1$1 IN ring_carrier r /\ n$1$2 IN ring_carrier r /\
    n$2$1 IN ring_carrier r /\ n$2$2 IN ring_carrier r /\
    (m:A^2^2)$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
    m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_forall o concl))) THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR;
               RING_VECTOR_LINE_COLUMN_2_SUB_1] THEN
  REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
  UNDISCH_TAC `ring_unit r (ring_matrix_det r (P':A^2^2))` THEN
  UNDISCH_TAC `~(ring_matrix_det r (n:A^2^2) = ring_1 r)` THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN REWRITE_TAC[ring_unit] THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_mul r ((P:A^2^2)$1$1) ((P':A^2^2)$2$1) =
    ring_mul r (P$2$1) (P'$1$1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLEF_ALG_LINES THEN
    MAP_EVERY EXISTS_TAC
     [`(n:A^2^2)$1$1`; `(n:A^2^2)$1$2`; `(n:A^2^2)$2$1`; `(n:A^2^2)$2$2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Descent of a common fixed vector along a monomorphism f : a -> b of       *)
(* integral domains: if the images under f of the 2 x 2 matrices of a set s  *)
(* over a have a common nonzero fixed vector x over b, the matrices of s     *)
(* have one over a. (If every m in s is the identity, take (1,0); otherwise  *)
(* a nonzero row (s1,s2) of some m0 - 1 annihilates x, every row of every    *)
(* m - 1 is proportional to it, and (s2,-s1) is fixed.)                      *)
(* ------------------------------------------------------------------------- *)

let MLEF_ALG_DESCENT = prove
 (`!(r:A ring) a11 a12 a21 a22 s1 s2 x1 x2.
        integral_domain r /\
        a11 IN ring_carrier r /\ a12 IN ring_carrier r /\
        a21 IN ring_carrier r /\ a22 IN ring_carrier r /\
        s1 IN ring_carrier r /\ s2 IN ring_carrier r /\
        x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        ring_add r (ring_mul r a11 x1) (ring_mul r a12 x2) = x1 /\
        ring_add r (ring_mul r a21 x1) (ring_mul r a22 x2) = x2 /\
        ring_add r (ring_mul r s1 x1) (ring_mul r s2 x2) = ring_0 r /\
        ~(x1 = ring_0 r /\ x2 = ring_0 r)
        ==> ring_add r (ring_mul r a11 s2)
                       (ring_mul r a12 (ring_neg r s1)) = s2 /\
            ring_add r (ring_mul r a21 s2)
                       (ring_mul r a22 (ring_neg r s1)) = ring_neg r s1`,
  REPEAT GEN_TAC THEN CONV_TAC INTEGRAL_DOMAIN_RULE);;

let MLEF_DESCENT_EQS = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (m:A^2^2) (x:B^2).
        ring_homomorphism(a,b) f /\ ring_matrix a m /\ ring_vector b x /\
        ring_matrix_vector_mul b (ring_matrix_map f m) x = x
        ==> m$1$1 IN ring_carrier a /\ m$1$2 IN ring_carrier a /\
            m$2$1 IN ring_carrier a /\ m$2$2 IN ring_carrier a /\
            f(m$1$1) IN ring_carrier b /\ f(m$1$2) IN ring_carrier b /\
            f(m$2$1) IN ring_carrier b /\ f(m$2$2) IN ring_carrier b /\
            x$1 IN ring_carrier b /\ x$2 IN ring_carrier b /\
            ring_add b (ring_mul b (f(m$1$1)) (x$1))
                       (ring_mul b (f(m$1$2)) (x$2)) = x$1 /\
            ring_add b (ring_mul b (f(m$2$1)) (x$1))
                       (ring_mul b (f(m$2$2)) (x$2)) = x$2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix b (ring_matrix_map (f:A->B) (m:A^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `a:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_EQ_2] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(m:A^2^2)$1$1 IN ring_carrier a /\ m$1$2 IN ring_carrier a /\
    m$2$1 IN ring_carrier a /\ m$2$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix a (m:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_vector b (x:B^2)` THEN
  REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let MLEF_DESCENT_ROW = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (s:(A^2^2)->bool) (x:B^2) s1 s2.
        integral_domain b /\ ring_monomorphism(a,b) f /\
        (!m. m IN s ==> ring_matrix a m) /\
        ring_vector b x /\ ~(x = lambda i. ring_0 b) /\
        (!m. m IN s
             ==> ring_matrix_vector_mul b (ring_matrix_map f m) x = x) /\
        s1 IN ring_carrier a /\ s2 IN ring_carrier a /\
        ~(s1 = ring_0 a /\ s2 = ring_0 a) /\
        ring_add b (ring_mul b (f s1) (x$1)) (ring_mul b (f s2) (x$2)) =
        ring_0 b
        ==> ?y:A^2. ring_vector a y /\ ~(y = lambda i. ring_0 a) /\
                    !m. m IN s ==> ring_matrix_vector_mul a m y = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mat") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fix")
        STRIP_ASSUME_TAC)))))) THEN
  REWRITE_TAC[RING_VECTOR_EQ_0_2] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(LABEL_TAC "inj" o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  EXISTS_TAC `(lambda i. if i = 1 then s2 else ring_neg a s1):A^2` THEN
  SUBGOAL_THEN
   `ring_vector a ((lambda i. if i = 1 then s2 else ring_neg a s1):A^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_VECTOR_EQ_0_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_EQ_0] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `m:A^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`; `m:A^2^2`; `x:B^2`]
    MLEF_DESCENT_EQS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_matrix a (m:A^2^2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->B) s1 IN ring_carrier b /\ f s2 IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_EQ_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `(f:A->B) ((m:A^2^2)$1$1)`; `(f:A->B) ((m:A^2^2)$1$2)`;
    `(f:A->B) ((m:A^2^2)$2$1)`; `(f:A->B) ((m:A^2^2)$2$2)`;
    `(f:A->B) s1`; `(f:A->B) s2`; `(x:B^2)$1`; `(x:B^2)$2`]
   MLEF_ALG_DESCENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_NEG] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_NEG th;
                 RING_MUL; RING_NEG]));;

let RING_MATRIX_COMMON_FIXED_VECTOR_DESCENT_2 = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (s:(A^2^2)->bool).
        integral_domain a /\ integral_domain b /\
        ring_monomorphism(a,b) f /\
        (!m. m IN s ==> ring_matrix a m) /\
        (?x:B^2. ring_vector b x /\ ~(x = lambda i. ring_0 b) /\
                 !m. m IN s
                     ==> ring_matrix_vector_mul b (ring_matrix_map f m) x =
                         x)
        ==> ?y:A^2. ring_vector a y /\ ~(y = lambda i. ring_0 a) /\
                    !m. m IN s ==> ring_matrix_vector_mul a m y = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mat")
     (X_CHOOSE_THEN `x:B^2` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix")))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_CASES_TAC
   `!m:A^2^2. m IN s
              ==> m$1$1 = ring_1 a /\ m$1$2 = ring_0 a /\
                  m$2$1 = ring_0 a /\ m$2$2 = ring_1 a`
  THENL
   [POP_ASSUM(LABEL_TAC "one") THEN
    EXISTS_TAC `(lambda i. if i = 1 then ring_1 a else ring_0 a):A^2` THEN
    SUBGOAL_THEN
     `ring_vector a ((lambda i. if i = 1 then ring_1 a else ring_0 a):A^2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_0; RING_1];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_VECTOR_EQ_0_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[INTEGRAL_DOMAIN_NONTRIVIAL]; ALL_TAC] THEN
    X_GEN_TAC `m:A^2^2` THEN DISCH_TAC THEN
    USE_THEN "mat" (MP_TAC o SPEC `m:A^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "one" (MP_TAC o SPEC `m:A^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_EQ_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO; RING_ADD_LZERO;
             RING_0; RING_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`; `m0:A^2^2`; `x:B^2`]
    MLEF_DESCENT_EQS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(m0:A^2^2)$1$1 = ring_1 a /\ m0$1$2 = ring_0 a` THENL
   [SUBGOAL_THEN
     `ring_sub a ((m0:A^2^2)$2$2) (ring_1 a) IN ring_carrier a /\
      ~(m0$2$1 = ring_0 a /\ ring_sub a (m0$2$2) (ring_1 a) = ring_0 a)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add b (ring_mul b ((f:A->B)((m0:A^2^2)$2$1)) ((x:B^2)$1))
                 (ring_mul b (f(ring_sub a (m0$2$2) (ring_1 a))) (x$2)) =
      ring_0 b`
    ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                     MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]) THEN
      RING_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MLEF_DESCENT_ROW THEN
    MAP_EVERY EXISTS_TAC
     [`b:B ring`; `f:A->B`; `x:B^2`; `(m0:A^2^2)$2$1`;
      `ring_sub a ((m0:A^2^2)$2$2) (ring_1 a)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub a ((m0:A^2^2)$1$1) (ring_1 a) IN ring_carrier a /\
    ~(ring_sub a (m0$1$1) (ring_1 a) = ring_0 a /\ m0$1$2 = ring_0 a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add b (ring_mul b ((f:A->B)(ring_sub a ((m0:A^2^2)$1$1) (ring_1 a)))
                           ((x:B^2)$1))
               (ring_mul b (f(m0$1$2)) (x$2)) = ring_0 b`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]) THEN
    RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MLEF_DESCENT_ROW THEN
  MAP_EVERY EXISTS_TAC
   [`b:B ring`; `f:A->B`; `x:B^2`;
    `ring_sub a ((m0:A^2^2)$1$1) (ring_1 a)`; `(m0:A^2^2)$1$2`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A 2 x 2 matrix with trace 0 and determinant -1 is an involution           *)
(* (Cayley-Hamilton), and "tr m = 1 + det m" descends along a monomorphism.  *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_INVOLUTION_TRACE_DET_2 = prove
 (`!(r:A ring) (m:A^2^2).
        ring_matrix r m /\ ring_matrix_trace r m = ring_0 r /\
        ring_matrix_det r m = ring_neg r (ring_1 r)
        ==> ring_matrix_mul r m m = ring_matrix_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(m:A^2^2)$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
    m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN
  SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2; ARITH] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let MLEF_TRACE_DET_MAP = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (m:A^2^2).
        ring_monomorphism(a,b) f /\ ring_matrix a m /\
        ring_matrix_trace b (ring_matrix_map f m) =
        ring_add b (ring_1 b) (ring_matrix_det b (ring_matrix_map f m))
        ==> ring_matrix_trace a m =
            ring_add a (ring_1 a) (ring_matrix_det a m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER] THEN
  SIMP_TAC[RING_ADD; RING_1; RING_MATRIX_DET] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[RING_MATRIX_TRACE_MAP; RING_MATRIX_DET_MAP;
                 MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_1 th; RING_1; RING_MATRIX_DET]));;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism iota from Z/p into a field kf: it is injective, kf    *)
(* has characteristic p, and iota(n rem p) is the image of n in kf.          *)
(* ------------------------------------------------------------------------- *)

let MLEF_IOTA = prove
 (`!(kf:K ring) (iota:int->K) p.
        prime p /\ field kf /\ ring_homomorphism(integer_mod_ring p,kf) iota
        ==> ring_monomorphism(integer_mod_ring p,kf) iota /\
            ring_char kf = p /\
            (!n. iota(n rem &p) = ring_of_int kf n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(integer_mod_ring p,kf) (iota:int->K)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`; `kf:K ring`; `iota:int->K`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1(integer_mod_ring p)`) THEN
    REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CHAR] THEN MESON_TAC[];
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)]) THEN
    REWRITE_TAC[INTEGER_MOD_RING_OF_INT]]);;

(* ========================================================================= *)
(* A PRIME l = 2 MOD 3 WITH a_l <> 0 MOD 3 (r2's lemma B3).                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Z/3: its units are 1 and 2 = -1. A homomorphism chi of a group G into     *)
(* the units of Z/3 that takes the value 2 has a kernel of index 2.          *)
(* ------------------------------------------------------------------------- *)

let MLEF_MOD_3 = prove
 (`ring_0(integer_mod_ring 3) = (&0:int) /\
   ring_1(integer_mod_ring 3) = (&1:int) /\
   ring_neg (integer_mod_ring 3) (&1:int) = &2 /\
   ring_mul (integer_mod_ring 3) (&2:int) (&1) = &2 /\
   ring_mul (integer_mod_ring 3) (&2:int) (&2) = &1 /\
   (!a:int. ring_unit (integer_mod_ring 3) a ==> a = &1 \/ a = &2)`,
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[INTEGER_MOD_RING_UNIT; IN_INTEGER_MOD_RING_CARRIER] THEN
  CONV_TAC INT_REDUCE_CONV THEN X_GEN_TAC `a:int` THEN
  ASM_CASES_TAC `a:int = &0` THENL
   [ASM_REWRITE_TAC[INT_COPRIME_0; INT_DIVIDES_ONE] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN POP_ASSUM MP_TAC THEN
    INT_ARITH_TAC]);;

let MLEF_KERNEL_INDEX_2_MOD_3 = prove
 (`!(G:A group) (chi:A->int) c.
        group_homomorphism(G,unit_group(integer_mod_ring 3)) chi /\
        c IN group_carrier G /\ chi c = &2
        ==> group_kernel(G,unit_group(integer_mod_ring 3)) chi
            subgroup_of G /\
            {left_coset G x
               (group_kernel(G,unit_group(integer_mod_ring 3)) chi) |
             x | x IN group_carrier G} HAS_SIZE 2 /\
            (!x. x IN group_carrier G ==> chi x = &1 \/ chi x = &2) /\
            (!x. x IN group_kernel(G,unit_group(integer_mod_ring 3)) chi <=>
                 x IN group_carrier G /\ chi x = &1) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> chi(group_mul G x y) = (chi x * chi y) rem &3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `u = group_kernel(G,unit_group(integer_mod_ring 3)) (chi:A->int)` THEN
  SUBGOAL_THEN `(u:A->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G ==> chi x = (&1:int) \/ chi x = &2`
  (LABEL_TAC "val") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(last(CONJUNCTS MLEF_MOD_3)) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN u <=> x IN group_carrier G /\ chi x = (&1:int)`
  (LABEL_TAC "inu") THENL
   [EXPAND_TAC "u" THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM; UNIT_GROUP; MLEF_MOD_3];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN group_carrier G /\ y IN group_carrier G
            ==> chi(group_mul G x y) = (chi x * chi y) rem &3`
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
    REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBGROUP_INDEX_2_COSET THEN EXISTS_TAC `c:A` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul G c (group_mul G (group_inv G c) (x:A)) = x /\
    group_mul G (group_inv G c) x IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID;
                 GROUP_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `y = group_mul G (group_inv G c) (x:A)` THEN
  SUBGOAL_THEN `(chi:A->int) x = (&2 * chi(y:A)) rem &3` MP_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL [`c:A`; `y:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "val" (MP_TAC o SPEC `y:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The claim: some g0 has det rb(g0) = -1 and tr rb(g0) <> 0. Otherwise the  *)
(* trace vanishes on the coset c u of the kernel u of the cyclotomic         *)
(* character mod 3 (c a complex conjugation), and rb restricted to u is not  *)
(* absolutely irreducible, against EC_GALOIS_REP_RESTRICT_INDEX_2.           *)
(* ------------------------------------------------------------------------- *)

let MLEF_B3_CLAIM = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ec_galois_irreducible (subfield_generated k {},k) I
          (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
           ring_of_int k A4,ring_of_int k A6) 3 /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) 3 (P,Q)
        ==> ?g0. g0 IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                 ring_matrix_det (integer_mod_ring 3)
                   (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) 3 (P,Q) g0) = &2 /\
                 ~(ring_matrix_trace (integer_mod_ring 3)
                    (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) 3 (P,Q) g0) = &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "semi") STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `3`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `3`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_DET)) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(LABEL_TAC "det") THEN
  MP_TAC(ISPECL [`k:A ring`; `3`] ALGEBRAIC_CLOSURE_CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[ARITH_EQ; group_epimorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` QBAR_COMPLEX_CONJUGATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `emb:A->complex`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `3`;
    `P:(A#A)option`; `Q:(A#A)option`; `c:A->A`]
   EC_GALOIS_REP_INVOLUTION_TRACE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PRIME_3]; STRIP_TAC] THEN
  SUBGOAL_THEN `cyclotomic_character (k:A ring) 3 c = &2` ASSUME_TAC THENL
   [USE_THEN "det" (MP_TAC o SPEC `c:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[MLEF_MOD_3];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated (k:A ring) {},k) I`;
    `cyclotomic_character (k:A ring) 3`; `c:A->A`]
   MLEF_KERNEL_INDEX_2_MOD_3) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u = group_kernel(galois_group(subfield_generated (k:A ring) {},k) I,
                     unit_group(integer_mod_ring 3))
                    (cyclotomic_character k 3)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "inu")
     (LABEL_TAC "mul"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `3`; `P:(A#A)option`; `Q:(A#A)option`;
                 `u:(A->A)->bool`] EC_GALOIS_REP_RESTRICT_INDEX_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PRIME_3; ARITH_EQ]; DISCH_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring 3`;
    `galois_group(subfield_generated (k:A ring) {},k) I`;
    `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   3 (P,Q)`;
    `u:(A->A)->bool`; `c:A->A`]
   NOT_ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_TRACE_ZERO_COSET) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[MLEF_MOD_3; INT_OF_NUM_EQ; ARITH_EQ] THEN
  X_GEN_TAC `h:A->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated (k:A ring) {},k) I) c h IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `group_mul (galois_group(subfield_generated (k:A ring) {},k) I) c h` o
   GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "det" (MP_TAC o SPEC
   `group_mul (galois_group(subfield_generated (k:A ring) {},k) I) c h`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "mul" (MP_TAC o SPECL [`c:A->A`; `h:A->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The step through powers (v2, entry B3): if b^j has determinant -1 and     *)
(* trace <> 0 in GL2(Z/3), so has b. (det b = 1 would give det b^j = 1; and  *)
(* with tr b = 0 the matrix b is an involution, so b^j is b or 1.)           *)
(* ------------------------------------------------------------------------- *)

let MLEF_B3_FROB = prove
 (`!(b:int^2^2) j.
        b IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_det (integer_mod_ring 3)
          (group_pow (general_linear_group(integer_mod_ring 3)) b j) = &2 /\
        ~(ring_matrix_trace (integer_mod_ring 3)
            (group_pow (general_linear_group(integer_mod_ring 3)) b j) = &0)
        ==> ring_matrix_det (integer_mod_ring 3) b = &2 /\
            ~(ring_matrix_trace (integer_mod_ring 3) b = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring 3) (b:int^2^2) /\
    ring_unit (integer_mod_ring 3) (ring_matrix_det (integer_mod_ring 3) b)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(b:int^2^2) IN
      group_carrier(general_linear_group(integer_mod_ring 3))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_det (integer_mod_ring 3) (b:int^2^2) = &2`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o
      MATCH_MP (last(CONJUNCTS MLEF_MOD_3))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "group_pow"))
          (concl th))) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_DET_POW] THEN
    REWRITE_TAC[GSYM(el 1 (CONJUNCTS MLEF_MOD_3)); RING_POW_ONE] THEN
    REWRITE_TAC[MLEF_MOD_3] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring 3`; `b:int^2^2`]
    RING_MATRIX_INVOLUTION_TRACE_DET_2) THEN
  ASM_REWRITE_TAC[MLEF_MOD_3] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(integer_mod_ring 3):(int^2^2)group`;
    `b:int^2^2`; `j:num`] INV_GROUP_POW_INVOLUTION) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  REWRITE_TAC[RING_MATRIX_DET_1; MLEF_MOD_3] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let MLEF_HOM_CONJ_POW = prove
 (`!(G:A group) (H:B group) (r:A->B) d f j.
        group_homomorphism(G,H) r /\
        d IN group_carrier G /\ f IN group_carrier G
        ==> r(group_conjugation G d (group_pow G f j)) =
            group_conjugation H (r d) (group_pow H (r f) j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_conjugation] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_INV th;
                 MATCH_MP GROUP_HOMOMORPHISM_POW th;
                 GROUP_MUL; GROUP_INV; GROUP_POW]));;

(* ------------------------------------------------------------------------- *)
(* The statement. The density theorem of the tree gives a Frobenius          *)
(* element f at a good prime l outside S0 and 3 with rb(g0) conjugate to     *)
(* rb(f)^j; then det rb(f) = l and tr rb(f) = a_l modulo 3.                  *)
(* ------------------------------------------------------------------------- *)

let EC_EXISTS_PRIME_TWO_MOD_THREE_TRACE_NONZERO = prove
 (`!(k:A ring) w S0.
   qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
     ec_semistable_model w /\
   ec_mod_rep_irreducible k w 3 /\ FINITE S0
   ==> ?l. prime l /\ ~(l IN S0) /\ ec_good_prime_for w l /\ (l == 2)
     (mod 3) /\
           ~((&3:int) divides ec_ap w l)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `S0:num->bool`] THEN
  REWRITE_TAC[qbar_setting; ec_semistable_model; ec_mod_rep_irreducible;
              ec_good_prime_for; ec_ap] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `3`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT; DIVIDES_ZERO; ARITH_EQ] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`P:(A#A)option`; `Q:(A#A)option`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `P:(A#A)option`; `Q:(A#A)option`]
    MLEF_B3_CLAIM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `3`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `3`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_FINITE_LEVEL)) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN REWRITE_TAC[galois_rep_finite_level] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker")))) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `s:A->bool`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
               (galois_group(subfield_generated k {},k) I) /\
         (!x. x IN e ==> sg x = x)
         ==> ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) 3 (P,Q) sg =
             group_id(general_linear_group(integer_mod_ring 3))`
  (LABEL_TAC "kere") THENL
   [X_GEN_TAC `sg:A->A` THEN STRIP_TAC THEN USE_THEN "ker" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    REMOVE_THEN "ker" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `g0:A->A`;
     `S0 UNION {q | q = 3 \/
                    (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)}`]
    FROBENIUS_DENSITY_GALOIS_GROUP_UNCOND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; CPF_FINITE_BAD]; ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `m:A->bool` (X_CHOOSE_THEN `f:A->A`
   (X_CHOOSE_THEN `d:A->A` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) l (f:A->A)` THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) 3 (P,Q) z IN
            group_carrier(general_linear_group(integer_mod_ring 3))`
  (LABEL_TAC "car") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                   ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                  3 (P,Q) g0 =
    group_conjugation (general_linear_group(integer_mod_ring 3))
     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) 3 (P,Q) d)
     (group_pow (general_linear_group(integer_mod_ring 3))
       (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) 3 (P,Q) f) j)`
  SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:A ring) {},k) I`;
      `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
      `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                     3 (P,Q)`;
      `d:A->A`; `f:A->A`; `j:num`] MLEF_HOM_CONJ_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
      `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                     3 (P,Q)`;
      `e:A->bool`] GALOIS_REP_FIXED_SET_AGREE) THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring 3`;
    `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   3 (P,Q) d`;
    `group_pow (general_linear_group(integer_mod_ring 3))
      (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                     3 (P,Q) f) j`] INV_GL_CONJUGATION_TRACE_DET) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL
   [`ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   3 (P,Q) f`; `j:num`] MLEF_B3_FROB) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `l:num`; `3`; `P:(A#A)option`; `Q:(A#A)option`;
                 `v:A->bool`; `m:A->bool`; `f:A->A`]
    EC_GALOIS_REP_FROBENIUS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_3; ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN STRIP_TAC THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[ec_trace] THEN
  ASM_SIMP_TAC[CARD_INTEGER_MOD_RING; PRIME_IMP_NZ] THEN CONJ_TAC THENL
   [REWRITE_TAC[num_congruent; GSYM INT_REM_EQ] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[GSYM INT_REM_EQ_0] THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* REDUCTION AT A GOOD p AND THE FROBENIUS ELEMENTS.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A Frobenius element at a place over q acts on the reductions of ALL       *)
(* points as the q-power map (EC_VREDUCE_FROBENIUS of Elliptic/ecgalfrob.ml  *)
(* is the case of torsion prime to q at a good q). A point with a            *)
(* coordinate outside v is mapped to such a point, as the decomposition      *)
(* group preserves v.                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_VREDUCE_FROBENIUS_ALL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m f R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R
        ==> ec_vreduce k v m (ec_map f R) =
            ec_qfrob (quotient_ring (subring_generated k v) m) q
                     (ec_vreduce k v m R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [is_frobenius_at]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  UNDISCH_TAC
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R` THEN
  SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_vreduce;
              ec_qfrob] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[ec_curve] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `ring_pow k x q IN v /\ ring_pow k (y:A) q IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_pow k x q:A`;
                 `(f:A->A) x`] GFD_VCOSET) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_pow k y q:A`;
                 `(f:A->A) y`] GFD_VCOSET) THEN
  ASM_SIMP_TAC[GFD_VCOSET_POW]);;

(* ------------------------------------------------------------------------- *)
(* The group theory of "frq = [a] on the q-torsion". Let red : G -> H be a   *)
(* homomorphism, frq an injective endomorphism of H with frq(frq y) =        *)
(* frq(y)^a y^(-q), and sg a map of G with red(sg x) = frq(red x). Then      *)
(* red(sg(x) x^(-a)) = 1 for every x with x^q = 1.                           *)
(* ------------------------------------------------------------------------- *)

let MLEF_FROBENIUS_RELATION_KERNEL = prove
 (`!(G:A group) (H:B group) (red:A->B) (sg:A->A) (frq:B->B) a q x.
        group_homomorphism(G,H) red /\ group_homomorphism(H,H) frq /\
        (!y. y IN group_carrier H /\ frq y = group_id H
             ==> y = group_id H) /\
        (!y. y IN group_carrier H
             ==> frq(frq y) =
                 group_mul H (group_zpow H (frq y) a)
                             (group_zpow H y (-- &q))) /\
        x IN group_carrier G /\ sg x IN group_carrier G /\
        red(sg x) = frq(red x) /\
        group_pow G x q = group_id G
        ==> red(group_mul G (sg x) (group_zpow G x (--a))) = group_id H`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "red") (CONJUNCTS_THEN2
   (LABEL_TAC "frq") (CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2
     (LABEL_TAC "rel") STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `(!z. z IN group_carrier G ==> (red:A->B) z IN group_carrier H) /\
    (!z. z IN group_carrier H ==> (frq:B->B) z IN group_carrier H)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "red" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    USE_THEN "frq" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(red:A->B) x IN group_carrier H /\
    (frq:B->B)(red x) IN group_carrier H`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_pow H ((red:A->B) x) q = group_id H` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `H:B group`; `red:A->B`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:A`; `q:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[group_homomorphism];
    ALL_TAC] THEN
  USE_THEN "rel" (MP_TAC o SPEC `(red:A->B) x`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW; GROUP_INV_ID] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_ZPOW] THEN DISCH_TAC THEN
  USE_THEN "red" (fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_ZPOW th; GROUP_ZPOW]) THEN
  USE_THEN "inj" MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
  USE_THEN "frq" (fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_ZPOW th; GROUP_ZPOW]) THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD; INT_ADD_RINV; GROUP_ZPOW_0]);;

(* ------------------------------------------------------------------------- *)
(* At a good prime p, for R in E[p] and a Frobenius element f at a place     *)
(* over p, the point f R - [a_p] R reduces to O: reduction is a homomorphism *)
(* on all points (ORA_VREDUCE_GOOD), f acts on reductions as the p-power map *)
(* frq, and frq frq = [a_p] frq - [p] on the reduced curve                   *)
(* (EC_QFROB_CHAR_EQ). So f R - [a_p] R lies in the kernel of reduction on   *)
(* E[p] (EC_REDUCTION_KERNEL_FROBENIUS, in the form of                       *)
(* EC_REDUCTION_KERNEL_INERTIA and EC_ATP_FILTRATION_GOOD).                  *)
(* ------------------------------------------------------------------------- *)

let EC_VREDUCE_FROBENIUS_TRACE_TORSION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m f R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p
        ==> ec_vreduce k v m
             (group_mul (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6))
                (ec_map f R)
                (group_zpow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) R
                   (--(ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,
                                A3 rem &p,A4 rem &p,A6 rem &p))))) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    ORA_VREDUCE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (K ALL_TAC))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                 `R:(A#A)option`] EC_VREDUCE_FROBENIUS_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [is_frobenius_at]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)
             (ec_map (f:A->A) R)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOL_CURVE_MAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `kb = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD o
    check (fun th -> concl th = `algebraically_closed_field
                                  (kb:(A->bool) ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
    GXB_FQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`kb:(A->bool) ring`; `ring_of_int kb A1:A->bool`;
                 `ring_of_int kb A2:A->bool`; `ring_of_int kb A3:A->bool`;
                 `ring_of_int kb A4:A->bool`; `ring_of_int kb A6:A->bool`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  SUBGOAL_THEN
   `ring_monomorphism(integer_mod_ring p,kb)
      (ring_of_int (kb:(A->bool) ring)) /\
    (!n. ring_of_int (kb:(A->bool) ring) (n rem &p) = ring_of_int kb n)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_MONOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    RING_OF_INT_EQ; INT_CONG_LREM; INT_CONG_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `kb:(A->bool) ring`;
    `ring_of_int (kb:(A->bool) ring)`; `A1 rem &p`; `A2 rem &p`;
    `A3 rem &p`; `A4 rem &p`; `A6 rem &p`] EC_QFROB_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM o last o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `kb:(A->bool) ring`;
    `ring_of_int (kb:(A->bool) ring)`; `A1 rem &p`; `A2 rem &p`;
    `A3 rem &p`; `A4 rem &p`; `A6 rem &p`] EC_QFROB_CHAR_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rel") THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)`;
    `ec_group(kb:(A->bool) ring,ring_of_int kb A1,ring_of_int kb A2,
              ring_of_int kb A3,ring_of_int kb A4,ring_of_int kb A6)`;
    `ec_vreduce (k:A ring) v m`;
    `ec_map (f:A->A):(A#A)option->(A#A)option`;
    `ec_qfrob (kb:(A->bool) ring) p`;
    `ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
              A4 rem &p,A6 rem &p)`;
    `p:num`; `R:(A#A)option`] MLEF_FROBENIUS_RELATION_KERNEL) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_qfrob; ec_map;
                option_DISTINCT];
    X_GEN_TAC `y:((A->bool)#(A->bool))option` THEN DISCH_TAC THEN
    USE_THEN "rel" MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
    ASM_REWRITE_TAC[IN];
    ASM_REWRITE_TAC[IN];
    ASM_REWRITE_TAC[IN];
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]]);;

let EC_REDUCTION_KERNEL_FROBENIUS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m f R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p
        ==> group_mul (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6))
              (ec_map f R)
              (group_zpow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6)) R
                 (--(ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,
                              A3 rem &p,A4 rem &p,A6 rem &p)))) IN
            {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) p /\
                 (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))` THEN
    ASM_REWRITE_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    ORA_VREDUCE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "ker" o last o CONJUNCTS))) THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) p (f:A->A)` THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `f:A->A`] ORG_QBAR_GALOIS_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`p:num`; `R:(A#A)option`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                 `R:(A#A)option`] EC_VREDUCE_FROBENIUS_TRACE_TORSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)`;
    `ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) p`;
    `ec_map (f:A->A) R`;
    `group_zpow (ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) R
       (--(ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                    A4 rem &p,A6 rem &p)))`] IN_SUBGROUP_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_ZPOW]; DISCH_TAC] THEN
  ABBREV_TAC
   `pt = group_mul
          (ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
          (ec_map (f:A->A) R)
          (group_zpow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)) R
            (--(ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                         A4 rem &p,A6 rem &p))))` THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ker" (MP_TAC o SPEC `pt:(A#A)option`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `(pt:(A#A)option) IN
      ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The ordinary line with its Frobenius scalar, over Z/p: for p good with p  *)
(* not dividing a_p there is M in GL2(Z/p) whose first column spans a line   *)
(* stable under the decomposition group, with inertia trivial on the         *)
(* quotient (so far EC_GALOIS_REP_ORDINARY_AT) AND with every Frobenius      *)
(* element at the place acting on the quotient by a_p. The line is the       *)
(* kernel of reduction on E[p] (order p: EC_ATP_FILTRATION_GOOD), in the     *)
(* coordinates of ORG_LINE_DATA.                                             *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_ORDINARY_LINE_FROBENIUS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q v m f.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~((&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p)) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        valuation_lies_over k (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p f
        ==> ?M:int^2^2.
              ring_matrix (integer_mod_ring p) M /\
              ring_unit (integer_mod_ring p)
                (ring_matrix_det (integer_mod_ring p) M) /\
              (!sg. sg IN group_carrier
                           (decomposition_group
                             (subfield_generated k {},k) I m)
                    ==> ring_matrix_vector_mul (integer_mod_ring p)
                          (ec_galois_rep
                            (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p (P,Q) sg)
                          (lambda i. M$i$1) IN
                        ring_vector_line (integer_mod_ring p)
                          (lambda i. M$i$1)) /\
              (!sg x. sg IN group_carrier
                             (inertia_group (subfield_generated k {},k) I
                               (subring_generated k v) m) /\
                      ring_vector (integer_mod_ring p) x
                      ==> (lambda i. ring_sub (integer_mod_ring p)
                             (ring_matrix_vector_mul (integer_mod_ring p)
                               (ec_galois_rep
                                 (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) p (P,Q) sg) x$i)
                             (x$i)):int^2 IN
                          ring_vector_line (integer_mod_ring p)
                            (lambda i. M$i$1)) /\
              (!x. ring_vector (integer_mod_ring p) x
                   ==> (lambda i. ring_sub (integer_mod_ring p)
                          (ring_matrix_vector_mul (integer_mod_ring p)
                            (ec_galois_rep
                              (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) p (P,Q) f) x$i)
                          (ring_mul (integer_mod_ring p)
                            (ec_trace(integer_mod_ring p,A1 rem &p,
                                      A2 rem &p,A3 rem &p,A4 rem &p,
                                      A6 rem &p) rem &p)
                            (x$i))):int^2 IN
                       ring_vector_line (integer_mod_ring p)
                         (lambda i. M$i$1))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_char (k:A ring) divides p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  ABBREV_TAC
   `ap = ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                  A4 rem &p,A6 rem &p)` THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_TORSION_INTEGRAL_ORDINARY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `1`]
    EC_ATP_FILTRATION_GOOD) THEN
  ASM_REWRITE_TAC[EXP_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_REDUCTION_KERNEL_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `L = {R | R IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p /\
             (R = NONE \/ ?x y. R = SOME(x:A,y:A) /\ ~(x IN v))}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dec") (LABEL_TAC "ine")))) THEN
  SUBGOAL_THEN
   `(L:(A#A)option->bool) subgroup_of
    ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) /\
    L SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC; EXPAND_TAC "L" THEN SIMP_TAC[SUBSET; IN_ELIM_THM]] THEN
    SUBGOAL_THEN
     `L = {R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) R /\
               (R = NONE \/ ?x y. R = SOME(x:A,y:A) /\ ~(x IN v))} INTER
          ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,
                   ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) p`
    SUBST1_TAC THENL
     [EXPAND_TAC "L" THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; ec_tors] THEN
      SMT_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(L = {NONE:(A#A)option}) /\
    ~(L = ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,
                   ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `CARD:((A#A)option->bool)->num`) THEN
    ASM_REWRITE_TAC[CARD_SING] THENL
     [ASM_SMT_TAC[PRIME_1];
      ONCE_REWRITE_TAC[ARITH_RULE `(p:num) = p EXP 2 <=> p * 1 = p * p`] THEN
      REWRITE_TAC[EQ_MULT_LCANCEL] THEN ASM_SMT_TAC[PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(decomposition_group (subfield_generated k {},k) I
                    (m:A->bool)) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I) /\
    group_carrier(inertia_group (subfield_generated k {},k) I
                    (subring_generated k v) (m:A->bool)) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[DECOMPOSITION_GROUP; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[ORA_INERTIA_FACTS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `L:(A#A)option->bool`;
                 `group_carrier(decomposition_group
                    (subfield_generated k {},k) I (m:A->bool))`;
                 `group_carrier(inertia_group
                    (subfield_generated k {},k) I
                    (subring_generated k v) (m:A->bool))`]
    ORG_LINE_DATA) THEN
  REWRITE_TAC[I_THM] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:(A#A)option` (X_CHOOSE_THEN `M:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
      (LABEL_TAC "col" o ONCE_REWRITE_RULE[EQ_SYM_EQ])
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))))) THEN
  EXISTS_TAC `M:int^2^2` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:int^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(R0:(A#A)option) IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) p /\
    (f:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I) /\
    (!pt. pt IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) p
          ==> pt IN
              group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `is_frobenius_at (subfield_generated k {},k) I (v,m) p (f:A->A)` THEN
      REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `f:A->A`]
   EC_GALOIS_GROUP_EC_MAP)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM)
   (ASSUME_TAC o SPEC `p:num`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `x:int^2`] ORG_VC_SURJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(A#A)option`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[ec_galois_rep] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `ec_map (f:A->A):(A#A)option->(A#A)option`;
                 `R:(A#A)option`] ORG_VC_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                 `R:(A#A)option`] EC_REDUCTION_KERNEL_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "pow" (MP_TAC o SPEC
   `group_mul (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6))
      (ec_map (f:A->A) R)
      (group_zpow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) R (--ap))`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)`;
    `ec_map (f:A->A) R`; `R:(A#A)option`;
    `group_pow (ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6)) R0 t`;
    `ap:int`] ORG_GROUP_ZPOW_SHIFT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `R0:(A#A)option`; `R:(A#A)option`;
                 `&t:int`; `ap:int`] ORG_VC_ZLINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ORG_VECTOR_SUB_MUL] THEN
  USE_THEN "col" (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!a b:int. ((&t * a + ap * b) rem &p - (ap rem &p) * b) rem &p =
              (&t * a) rem &p`
   (fun th -> REWRITE_TAC[th; ORG_LINE_SCALAR]) THEN
  REPEAT GEN_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The statement over kf (EC_GALOIS_REP_FROBENIUS_QUOTIENT). The line of     *)
(* Z/p^2 above goes to kf along iota; an inertia element g0 with det         *)
(* rb(g0) = 2 <> 1 (EC_GALOIS_REP_DET_INERTIA_SURJECTIVE) acts trivially     *)
(* modulo that line and modulo the given line, so the two lines agree        *)
(* (RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_TRANSFER). The stability of the     *)
(* given line under the decomposition group is not used.                     *)
(* ------------------------------------------------------------------------- *)

let MLEF_DET_MAP_NE_1 = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (m:A^N^N).
        ring_monomorphism(a,b) f /\ ring_matrix a m /\
        ~(ring_matrix_det a m = ring_1 a)
        ==> ~(ring_matrix_det b (ring_matrix_map f m) = ring_1 b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`; `m:A^N^N`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o
    SPECL [`ring_matrix_det a (m:A^N^N)`; `ring_1 a:A`] o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET; RING_1]);;

let MLEF_REP_FACTS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        valuation_lies_over k (v,m) p
        ==> (!sg. sg IN group_carrier
                         (galois_group(subfield_generated k {},k) I)
                  ==> ring_matrix (integer_mod_ring p)
                        (ec_galois_rep
                          (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p (P,Q) sg) /\
                      ring_unit (integer_mod_ring p)
                       (ring_matrix_det (integer_mod_ring p)
                         (ec_galois_rep
                           (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) p (P,Q) sg))) /\
            (!sg. sg IN group_carrier
                         (inertia_group (subfield_generated k {},k) I
                           (subring_generated k v) m)
                  ==> sg IN group_carrier
                             (galois_group(subfield_generated k {},k) I))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  DISCH_TAC THEN CONJ_TAC THEN X_GEN_TAC `sg:A->A` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `sg:A->A`] ORA_INERTIA_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let EC_GALOIS_REP_FROBENIUS_QUOTIENT = prove
 (`!(k:A ring) (kf:K ring) iota A1 A2 A3 A4 A6 p P Q v m frb (P0:K^2^2).
   algebraically_closed_field k /\ ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\ field kf /\
     ring_homomorphism(integer_mod_ring p,kf) iota /\
     ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
   prime p /\ ~(p = 2) /\ ~((&p:int) divides
     ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\ ~((&p:int) divides
     ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,A4 rem
     &p,A6 rem &p)) /\ ec_torsion_basis (k,ring_of_int k A1,ring_of_int
     k A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
     valuation_lies_over k (v,m) p /\
   is_frobenius_at (subfield_generated k {},k) I (v,m) p frb /\
   ring_matrix kf P0 /\ ring_unit kf (ring_matrix_det kf P0) /\
   (!sg. sg IN group_carrier(decomposition_group(subfield_generated k
     {},k) I (m INTER ring_carrier(ring_of_integers k))) ==>
     ring_matrix_vector_mul kf (ring_matrix_map iota (ec_galois_rep
     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
     A4,ring_of_int k A6) p (P,Q) sg)) (lambda i. P0$i$1) IN
     ring_vector_line kf (lambda i. P0$i$1)) /\
   (!sg x. sg IN group_carrier(inertia_group(subfield_generated k {},k)
     I (subring_generated k v) m) /\ ring_vector kf x ==> ((lambda i.
     ring_sub kf (ring_matrix_vector_mul kf (ring_matrix_map iota
     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) p (P,Q) sg)) x$i) (x$i)):K^2)
     IN ring_vector_line kf (lambda i. P0$i$1))
   ==> (!x. ring_vector kf x ==> ((lambda i. ring_sub kf
     (ring_matrix_vector_mul kf (ring_matrix_map iota (ec_galois_rep
     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
     A4,ring_of_int k A6) p (P,Q) frb)) x$i) (ring_mul kf (ring_of_int
     kf (ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,A4
     rem &p,A6 rem &p))) (x$i))):K^2) IN ring_vector_line kf (lambda i.
     P0$i$1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  POP_ASSUM(fun th -> POP_ASSUM(K ALL_TAC) THEN LABEL_TAC "iner" th) THEN
  SUBGOAL_THEN `1 < p /\ 2 < p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(2,p)` ASSUME_TAC THENL
   [MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[PRIME_2] THEN
    UNDISCH_TAC `2 < p` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:K ring`; `iota:int->K`; `p:num`] MLEF_IOTA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain (kf:K ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `v:A->bool`; `m:A->bool`] MLEF_REP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `v:A->bool`; `m:A->bool`; `frb:A->A`]
    EC_GALOIS_REP_ORDINARY_LINE_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "ine") (LABEL_TAC "frob")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `v:A->bool`; `m:A->bool`; `&2:int`]
    EC_GALOIS_REP_DET_INERTIA_SURJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                    IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_LE;
                    INT_OF_NUM_LT; INT_OF_NUM_EQ; GSYM num_coprime; LE_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(frb:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) p (frb:A->A)` THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring p)
      (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                     p (P,Q) g0) /\
    ring_matrix (integer_mod_ring p)
      (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                     p (P,Q) frb)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `kf:K ring`; `iota:int->K`;
                 `M:int^2^2`] RING_MATRIX_MAP_UNIT_DET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `kf:K ring`; `iota:int->K`;
    `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   p (P,Q) g0`] RING_MATRIX_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `kf:K ring`; `iota:int->K`;
    `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   p (P,Q) frb`] RING_MATRIX_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `kf:K ring`; `iota:int->K`;
    `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   p (P,Q) g0`] MLEF_DET_MAP_NE_1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_OF_NUM_REM] THEN
    ASM_SIMP_TAC[MOD_LT; INT_OF_NUM_EQ] THEN ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `kf:K ring`; `iota:int->K`; `M:int^2^2`;
    `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   p (P,Q) g0`] RING_VECTOR_LINE_COLUMN_2_SUB_1_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int^2` THEN DISCH_TAC THEN
    USE_THEN "ine" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `kf:K ring`; `iota:int->K`; `M:int^2^2`;
    `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   p (P,Q) frb`;
    `ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
              A4 rem &p,A6 rem &p) rem &p`]
   RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_TRANSFER THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_map (iota:int->K) (M:int^2^2)`;
    `ring_matrix_map (iota:int->K)
      (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                     p (P,Q) g0)`] THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  X_GEN_TAC `x:K^2` THEN DISCH_TAC THEN
  USE_THEN "iner" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE SUPERSINGULAR CASE: NO UNRAMIFIED QUOTIENT, NO FIXED VECTOR           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Arithmetic of n = p^2 - 1, the order of the fundamental character of      *)
(* level 2, and the two roots of X^2 - (1 + d) X + d.                        *)
(* ------------------------------------------------------------------------- *)

let MLEF_SS_ARITH = prove
 (`!p. 2 <= p
       ==> ~(p EXP 2 - 1 = 0) /\ ~(p divides (p EXP 2 - 1)) /\
           ~((p EXP 2 - 1) divides (p - 1)) /\
           ~((p EXP 2 - 1) divides (p * (p - 1)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 * p <= p * p` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
  REWRITE_TAC[EXP_2; LEFT_SUB_DISTRIB; MULT_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `p * p - 1`; `1`] DIVIDES_ADD_REVR) THEN
    ASM_REWRITE_TAC[DIVIDES_ONE] THEN
    SUBGOAL_THEN `(p * p - 1) + 1 = p * p` SUBST1_TAC THENL
     [ALL_TAC; SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL]];
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE);
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE)] THEN
  UNDISCH_TAC `2 * p <= p * p` THEN UNDISCH_TAC `2 <= p` THEN ARITH_TAC);;

let MLEF_ALG_ROOT = prove
 (`!(r:A ring) c d.
        integral_domain r /\ c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_add r (ring_sub r (ring_mul r c c)
                               (ring_mul r (ring_add r (ring_1 r) d) c))
                   d = ring_0 r
        ==> c = ring_1 r \/ c = d`,
  REPEAT GEN_TAC THEN CONV_TAC INTEGRAL_DOMAIN_RULE);;

(* ------------------------------------------------------------------------- *)
(* Fermat in Z/p, and: an eigenvalue c, in a field b of characteristic p, of *)
(* a matrix of GL2(Z/p) with tr = 1 + det has c^(p-1) = 1 (the eigenvalues   *)
(* are 1 and det, both in the prime field).                                  *)
(* ------------------------------------------------------------------------- *)

let MLEF_FERMAT_UNIT = prove
 (`!p u. prime p /\ ring_unit (integer_mod_ring p) u
         ==> ring_pow (integer_mod_ring p) u (p - 1) =
             ring_1 (integer_mod_ring p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `(u:int) IN ring_carrier(integer_mod_ring p) /\
    ~(u = ring_0(integer_mod_ring p))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`; `u:int`] FIELD_UNIT) THEN
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `u:int`]
    FINITE_INTEGRAL_DOMAIN_POW_CARD_SUB_1) THEN
  ASM_SIMP_TAC[CARD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               INTEGRAL_DOMAIN_INTEGER_MOD_RING]);;

let MLEF_EIGENVALUE_FERMAT = prove
 (`!(b:B ring) p (mm:int^2^2) (w:B^2) c.
        prime p /\ field b /\ ring_char b = p /\
        ring_matrix (integer_mod_ring p) mm /\
        ring_unit (integer_mod_ring p)
                  (ring_matrix_det (integer_mod_ring p) mm) /\
        ring_matrix_trace (integer_mod_ring p) mm =
        ring_add (integer_mod_ring p) (ring_1 (integer_mod_ring p))
                 (ring_matrix_det (integer_mod_ring p) mm) /\
        ring_vector b w /\ ~(w = lambda i. ring_0 b) /\
        c IN ring_carrier b /\
        ring_matrix_vector_mul b (ring_matrix_map (ring_of_int b) mm) w =
        (lambda i. ring_mul b c (w$i))
        ==> ring_pow b c (p - 1) = ring_1 b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (integer_mod_ring p,b) (ring_of_int (b:B ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int (b:B ring)
     (ring_add (integer_mod_ring p) (ring_1 (integer_mod_ring p))
               (ring_matrix_det (integer_mod_ring p) (mm:int^2^2))) =
    ring_add b (ring_1 b)
             (ring_of_int b (ring_matrix_det (integer_mod_ring p) mm))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`; `b:B ring`;
                   `ring_of_int (b:B ring)`] RING_HOMOMORPHISM_ADD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_1 (integer_mod_ring p)`;
      `ring_matrix_det (integer_mod_ring p) (mm:int^2^2)`]) THEN
    REWRITE_TAC[RING_1; RING_MATRIX_DET] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `b:B ring`; `ring_of_int (b:B ring)`;
                 `mm:int^2^2`] RING_MATRIX_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `b:B ring`; `ring_of_int (b:B ring)`;
                 `mm:int^2^2`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `b:B ring`; `ring_of_int (b:B ring)`;
                 `mm:int^2^2`] RING_MATRIX_TRACE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `integral_domain (b:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `ring_matrix_map (ring_of_int (b:B ring)) (mm:int^2^2)`;
    `w:B^2`; `c:B`] RING_MATRIX_EIGENVALUE_CHARPOLY_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`b:B ring`; `c:B`;
    `ring_of_int (b:B ring)
       (ring_matrix_det (integer_mod_ring p) (mm:int^2^2))`]
   MLEF_ALG_ROOT) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[RING_POW_ONE] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `b:B ring`; `ring_of_int (b:B ring)`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_matrix_det (integer_mod_ring p) (mm:int^2^2)`; `p - 1`]) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET; MLEF_FERMAT_UNIT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The core of the supersingular case: some element of inertia at the place  *)
(* has tr <> 1 + det on E[p]. Inertia acts on a line of E[p] (x) kb through  *)
(* the fundamental character of level 2 or its p-th power                    *)
(* (EC_SUPERSINGULAR_TAME_EIGENVECTOR), which takes a value of order p^2 - 1 *)
(* (TAME_CHARACTER_PRIMITIVE_ROOT), and neither that value nor its p-th      *)
(* power has order dividing p - 1.                                           *)
(* ------------------------------------------------------------------------- *)

let EC_SUPERSINGULAR_INERTIA_TRACE_DET = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q) /\
        valuation_lies_over k (v,m) p
        ==> ?sg. sg IN group_carrier
                        (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m) /\
                 ~(ring_matrix_trace (integer_mod_ring p)
                     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                        p (P,Q) sg) =
                   ring_add (integer_mod_ring p)
                     (ring_1 (integer_mod_ring p))
                     (ring_matrix_det (integer_mod_ring p)
                       (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q) sg)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPEC `p:num` MLEF_SS_ARITH) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num (k:A ring) p`; `p EXP 2 - 1`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`]
    TCH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `v:A->bool`; `m:A->bool`; `z:A`]
    EC_SUPERSINGULAR_TAME_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(A->bool)^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eig")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`;
                 `p EXP 2 - 1`] TAME_CHARACTER_PRIMITIVE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_SUBRING_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg0:A->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `sg0:A->A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring p)
      (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                     p (P,Q) sg0) /\
    ring_unit (integer_mod_ring p)
      (ring_matrix_det (integer_mod_ring p)
        (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                       p (P,Q) sg0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
                   `v:A->bool`; `m:A->bool`] MLEF_REP_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC(CONJUNCT1 th) THEN MATCH_MP_TAC(CONJUNCT2 th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tame_character (k:A ring,v,m) z sg0 IN
    ring_carrier (quotient_ring (subring_generated k v) m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TCH_TAME_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. c IN
        ring_carrier (quotient_ring (subring_generated k (v:A->bool)) m) /\
        ~(ring_pow (quotient_ring (subring_generated k v) m) c (p - 1) =
          ring_1 (quotient_ring (subring_generated k v) m)) /\
        ring_matrix_vector_mul (quotient_ring (subring_generated k v) m)
          (ring_matrix_map
            (ring_of_int (quotient_ring (subring_generated k v) m))
            (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                           p (P,Q) sg0)) w =
        (lambda i. ring_mul (quotient_ring (subring_generated k v) m)
                            c (w$i))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "eig" (DISJ_CASES_THEN (MP_TAC o SPEC `sg0:A->A`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [EXISTS_TAC `tame_character (k:A ring,v,m) z sg0`;
      EXISTS_TAC
       `ring_pow (quotient_ring (subring_generated k (v:A->bool)) m)
                 (tame_character (k,v,m) z sg0) p`] THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
    ASM_SIMP_TAC[RING_POW_EQ_1];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(ring_pow (quotient_ring (subring_generated k (v:A->bool)) m) c (p - 1) =
      ring_1 (quotient_ring (subring_generated k v) m))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MLEF_EIGENVALUE_FERMAT THEN
  MAP_EVERY EXISTS_TAC
   [`ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   p (P,Q) sg0`;
    `w:(A->bool)^2`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a supersingular p no line of kf^2 has inertia at the place acting      *)
(* trivially on the quotient (such a line forces tr = 1 + det over kf, hence *)
(* over Z/p).                                                                *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_SUPERSINGULAR_NO_UNRAMIFIED_QUOTIENT = prove
 (`!(k:A ring) (kf:K ring) iota A1 A2 A3 A4 A6 p P Q v m (P0:K^2^2).
   algebraically_closed_field k /\ ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\ field kf /\
     ring_homomorphism(integer_mod_ring p,kf) iota /\
     ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
   prime p /\ ~(p = 2) /\ ~((&p:int) divides
     ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\ (&p:int) divides
     ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,A4 rem
     &p,A6 rem &p) /\ ec_torsion_basis (k,ring_of_int k A1,ring_of_int k
     A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
     valuation_lies_over k (v,m) p /\
   ring_matrix kf P0 /\ ring_unit kf (ring_matrix_det kf P0)
   ==> ~(!sg x. sg IN group_carrier(inertia_group(subfield_generated k
     {},k) I (subring_generated k v) m) /\ ring_vector kf x ==> ((lambda
     i. ring_sub kf (ring_matrix_vector_mul kf (ring_matrix_map iota
     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) p (P,Q) sg)) x$i) (x$i)):K^2)
     IN ring_vector_line kf (lambda i. P0$i$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "iner") THEN
  MP_TAC(ISPECL [`kf:K ring`; `iota:int->K`; `p:num`] MLEF_IOTA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `v:A->bool`; `m:A->bool`]
    EC_SUPERSINGULAR_INERTIA_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg0:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring p)
      (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                     p (P,Q) sg0) /\
    ring_unit (integer_mod_ring p)
      (ring_matrix_det (integer_mod_ring p)
        (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                       p (P,Q) sg0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
                   `v:A->bool`; `m:A->bool`] MLEF_REP_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC(CONJUNCT1 th) THEN MATCH_MP_TAC(CONJUNCT2 th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix kf
     (ring_matrix_map (iota:int->K)
       (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                       ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                      p (P,Q) sg0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `integer_mod_ring p` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `kf:K ring`; `iota:int->K`;
    `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   p (P,Q) sg0`] MLEF_TRACE_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_VECTOR_LINE_COLUMN_2_SUB_1_TRACE_DET THEN
  EXISTS_TAC `P0:K^2^2` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:K^2` THEN DISCH_TAC THEN
  USE_THEN "iner" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE INERTIA CLAUSE IN MATRIX FORM                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Coordinates in a basis of E[n]: they determine the point, and the point   *)
(* at infinity has coordinates (0,0).                                        *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION_COORDS_INJECTIVE = prove
 (`!f a1 a2 a3 a4 a6 n P Q R R':(A#A)option.
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n /\
        R' IN ec_tors (f,a1,a2,a3,a4,a6) n /\
        FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) =
        FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R') /\
        SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R) =
        SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R')
        ==> R = R'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `R':(A#A)option`] EC_TORSION_COORDS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `R:(A#A)option`] EC_TORSION_COORDS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let EC_TORSION_COORDS_NONE = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)
        ==> ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) NONE = (0,0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`; `0`; `0`]
                GRC_COORDS_POWS) THEN
  ASM_REWRITE_TAC[group_pow; MOD_0] THEN
  SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN
  ASM_SIMP_TAC[EC_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* A point of E[n] whose coordinate vector is fixed by rb(sg) is fixed by    *)
(* sg (the columns of rb(sg) are the coordinates of sg P and sg Q:           *)
(* ORG_VC_MAP).                                                              *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_FIXED_VECTOR_POINT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n P Q sg R.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ~(n = 0) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) n (P,Q) /\
        sg IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) n /\
        ring_matrix_vector_mul (integer_mod_ring n)
          (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) n (P,Q) sg)
          (vector
            [&(FST(ec_torsion_coords
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) n (P,Q) R));
             &(SND(ec_torsion_coords
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) n (P,Q) R))]) =
        vector
         [&(FST(ec_torsion_coords
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) n (P,Q) R));
          &(SND(ec_torsion_coords
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) n (P,Q) R))]
        ==> ec_map sg R = R`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN POP_ASSUM MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `sg:A->A`]
   EC_GALOIS_GROUP_EC_MAP)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM)
   (ASSUME_TAC o SPEC `n:num`)) THEN
  REWRITE_TAC[ec_galois_rep] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `n:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `ec_map (sg:A->A):(A#A)option->(A#A)option`;
                 `R:(A#A)option`] ORG_VC_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ORG_VECTOR_EQ; INT_OF_NUM_EQ] THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_TORSION_COORDS_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
    `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
    `n:num`; `P:(A#A)option`; `Q:(A#A)option`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Under ec_no_inertia_fixed_torsion no nonzero vector of kf^2 is fixed by   *)
(* inertia at a place over p. A fixed vector over kf gives one over Z/p (the *)
(* descent lemma of the first section), which is the coordinate vector of a  *)
(* point of E[p] (ORG_VC_SURJ) fixed by inertia; that point is O, with       *)
(* coordinates (0,0).                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_NO_INERTIA_FIXED_TORSION_GALOIS_REP = prove
 (`!(k:A ring) (kf:K ring) iota A1 A2 A3 A4 A6 p P Q v m (x:K^2).
   algebraically_closed_field k /\ ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\ field kf /\
     ring_homomorphism(integer_mod_ring p,kf) iota /\
     ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
     ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
   ec_no_inertia_fixed_torsion k (A1,A2,A3,A4,A6) p /\
     valuation_lies_over k (v,m) p /\
   ring_vector kf x /\
   (!sg. sg IN group_carrier(inertia_group(subfield_generated k {},k) I
     (subring_generated k v) m)
         ==> ring_matrix_vector_mul kf (ring_matrix_map iota
           (ec_galois_rep (k,ring_of_int k A1,ring_of_int k
           A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
           p (P,Q) sg)) x = x)
   ==> x = (lambda i. ring_0 (kf))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  POP_ASSUM(LABEL_TAC "fix") THEN
  ASM_CASES_TAC `x:K^2 = lambda i. ring_0 kf` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`kf:K ring`; `iota:int->K`; `p:num`] MLEF_IOTA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `v:A->bool`; `m:A->bool`] MLEF_REP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mat") (LABEL_TAC "sub")) THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier(inertia_group(subfield_generated k {},k) I
                              (subring_generated k v) m)
         ==> ring_matrix (integer_mod_ring p)
              (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p (P,Q) sg)`
  (LABEL_TAC "matI") THENL
   [X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
    USE_THEN "sub" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "mat" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_domain (integer_mod_ring p) /\ integral_domain (kf:K ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_INTEGER_MOD_RING;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[FORALL_IN_IMAGE] (ISPECL
   [`integer_mod_ring p`; `kf:K ring`; `iota:int->K`;
    `IMAGE (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p (P,Q))
           (group_carrier(inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m))`]
   RING_MATRIX_COMMON_FIXED_VECTOR_DESCENT_2)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `x:K^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ynz") (LABEL_TAC "fixy")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `y:int^2`] ORG_VC_SURJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(A#A)option`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  UNDISCH_TAC `ec_no_inertia_fixed_torsion (k:A ring) (A1,A2,A3,A4,A6) p` THEN
  REWRITE_TAC[ec_no_inertia_fixed_torsion] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `R:(A#A)option`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
    USE_THEN "sub" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "fixy" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MATCH_MP_TAC EC_GALOIS_REP_FIXED_VECTOR_POINT THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `p:num`; `P:(A#A)option`; `Q:(A#A)option`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] EC_TORSION_COORDS_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "ynz" MP_TAC THEN
  ASM_REWRITE_TAC[RING_VECTOR_EQ_0_2; VECTOR_2; FST; SND] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES]);;

(* ========================================================================= *)
(* ML_ATP_GOOD (LOCAL FORM): THE JOINING                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* p odd and good, a line of kf^2 stable under the decomposition group with  *)
(* inertia trivial on the quotient, and a Frobenius element acting on the    *)
(* quotient by z with z z = 1. If p | a_p there is no such line              *)
(* (EC_GALOIS_REP_SUPERSINGULAR_NO_UNRAMIFIED_QUOTIENT). Otherwise the       *)
(* Frobenius element acts by a_p (EC_GALOIS_REP_FROBENIUS_QUOTIENT), so z =  *)
(* a_p in kf (uniqueness of the quotient scalar), a_p^2 = 1 in kf, and kf    *)
(* has characteristic p.                                                     *)
(* ------------------------------------------------------------------------- *)

let ML_ATP_GOOD = prove
 (`!(k:A ring) (kf:K ring) iota A1 A2 A3 A4 A6 p P Q v m frb (P0:K^2^2) z.
   algebraically_closed_field k /\ ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\ field kf /\
     ring_homomorphism(integer_mod_ring p,kf) iota /\
     ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
   prime p /\ ~(p = 2) /\ ~((&p:int) divides
     ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\ ec_torsion_basis
     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
     A4,ring_of_int k A6) p (P,Q) /\ valuation_lies_over k (v,m) p /\
   is_frobenius_at (subfield_generated k {},k) I (v,m) p frb /\
   ring_matrix kf P0 /\ ring_unit kf (ring_matrix_det kf P0) /\
   (!sg. sg IN group_carrier(decomposition_group(subfield_generated k
     {},k) I (m INTER ring_carrier(ring_of_integers k))) ==>
     ring_matrix_vector_mul kf (ring_matrix_map iota (ec_galois_rep
     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
     A4,ring_of_int k A6) p (P,Q) sg)) (lambda i. P0$i$1) IN
     ring_vector_line kf (lambda i. P0$i$1)) /\
   (!sg x. sg IN group_carrier(inertia_group(subfield_generated k {},k)
     I (subring_generated k v) m) /\ ring_vector kf x ==> ((lambda i.
     ring_sub kf (ring_matrix_vector_mul kf (ring_matrix_map iota
     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) p (P,Q) sg)) x$i) (x$i)):K^2)
     IN ring_vector_line kf (lambda i. P0$i$1)) /\
   z IN ring_carrier kf /\ ring_mul kf z z = ring_1 kf /\
   (!x. ring_vector kf x ==> ((lambda i. ring_sub kf
     (ring_matrix_vector_mul kf (ring_matrix_map iota (ec_galois_rep
     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
     A4,ring_of_int k A6) p (P,Q) frb)) x$i) (ring_mul kf (z)
     (x$i))):K^2) IN ring_vector_line kf (lambda i. P0$i$1))
   ==> (&p:int) divides (ec_trace(integer_mod_ring p,A1 rem &p,A2 rem
     &p,A3 rem &p,A4 rem &p,A6 rem &p) - &1) \/ (&p:int) divides
     (ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,A4 rem
     &p,A6 rem &p) + &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  POP_ASSUM(fun frz -> POP_ASSUM(fun zsq -> POP_ASSUM(fun zin ->
    POP_ASSUM(fun iner -> POP_ASSUM(fun dec ->
      LABEL_TAC "dec" dec THEN LABEL_TAC "iner" iner THEN
      ASSUME_TAC zin THEN LABEL_TAC "zsq" zsq THEN
      LABEL_TAC "frz" frz))))) THEN
  ASM_CASES_TAC
   `(&p:int) divides
    ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
             A4 rem &p,A6 rem &p)`
  THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `kf:K ring`; `iota:int->K`; `A1:int`; `A2:int`; `A3:int`;
      `A4:int`; `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
      `v:A->bool`; `m:A->bool`; `P0:K^2^2`]
     EC_GALOIS_REP_SUPERSINGULAR_NO_UNRAMIFIED_QUOTIENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `kf:K ring`; `iota:int->K`; `A1:int`; `A2:int`; `A3:int`;
    `A4:int`; `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
    `v:A->bool`; `m:A->bool`; `frb:A->A`; `P0:K^2^2`]
   EC_GALOIS_REP_FROBENIUS_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fra")] THEN
  MP_TAC(ISPECL [`kf:K ring`; `iota:int->K`; `p:num`] MLEF_IOTA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(frb:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) p (frb:A->A)` THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix kf
     (ring_matrix_map (iota:int->K)
       (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                       ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                      p (P,Q) frb))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `integer_mod_ring p` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
                   `v:A->bool`; `m:A->bool`] MLEF_REP_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `frb:A->A` o CONJUNCT1) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `P0:K^2^2`;
    `ring_matrix_map (iota:int->K)
      (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                     p (P,Q) frb)`;
    `z:K`;
    `ring_of_int (kf:K ring)
      (ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                A4 rem &p,A6 rem &p))`]
   RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_UNIQUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  REMOVE_THEN "zsq" MP_TAC THEN
  REWRITE_TAC[GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_1; RING_OF_INT_EQ] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`p:num`;
    `ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
              A4 rem &p,A6 rem &p) - &1:int`;
    `ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
              A4 rem &p,A6 rem &p) + &1:int`] PRIME_INT_DIVPROD_EQ) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                     A4 rem &p,A6 rem &p)`,`ap:int`) THEN
  CONV_TAC INTEGER_RULE);;

the_interface := ml_p_ecfrob_saved_interface;;
type_invention_error := ml_p_ecfrob_saved_tie;;
