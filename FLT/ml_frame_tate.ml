(* ========================================================================= *)
(* The Tate module of an elliptic curve as a point of the deformation        *)
(* problems of modularity lifting, and the Tate module at a prime of         *)
(* multiplicative reduction: the line, the Frobenius scalars, the trace.     *)
(*                                                                           *)
(* E is an integral Weierstrass model (A1,A2,A3,A4,A6) of nonzero            *)
(* discriminant, k an algebraic closure of Q (qbar_setting k), rho =         *)
(* ec_tate_rep E p (P,Q) the representation on the Tate module T_p(E) over   *)
(* Z_p = padic_integer_ring p, q a prime with q | disc and q not dividing    *)
(* c4 (multiplicative reduction), (v,m) a place of k over q with             *)
(* decomposition group D and inertia group I.                                *)
(*                                                                           *)
(* General statements, standard names:                                       *)
(*                                                                           *)
(*   RING_MATRIX_TRACE_2_EIGEN_QUOTIENT: a 2 x 2 matrix that fixes the line  *)
(*   of the first column of a matrix of unit determinant with scalar x and   *)
(*   acts on the quotient by z has trace x + z.                              *)
(*   PADIC_INTEGER_MAP_RING_OF_INT, PADIC_INTEGER_EQ_MOD_ALL_POWERS: the     *)
(*   integers of Z_p; equality modulo every power of p.                      *)
(*   IS_FROBENIUS_AT_ROOTS_OF_UNITY, INERTIA_GROUP_ROOTS_OF_UNITY: a         *)
(*   Frobenius element at a place over q raises the n-th roots of unity, q   *)
(*   not dividing n, to the power q; an inertia element fixes them.          *)
(*   EC_TATE_REP_FROBENIUS_LINE_MULTIPLICATIVE: for p <> q the line of       *)
(*   T_p(E) at (v,m) (EC_TATE_REP_LINE_MULTIPLICATIVE of FLT/                *)
(*   ml_p_ectate.ml, with its sign character psi) is fixed pointwise by I,   *)
(*   a Frobenius element sg at (v,m) acts on it by q psi(sg) and on the      *)
(*   quotient by psi(sg), and has trace psi(sg) (q + 1).                     *)
(*   EC_CURVE_SINGULAR_POINTS, EC_CURVE_CARD_SINGULAR: the points of a       *)
(*   Weierstrass cubic over a field with a singular point, by the slopes of  *)
(*   the lines through that point; over a finite field F there are           *)
(*   |F| + 2 - r of them (the point at infinity and the singular point       *)
(*   counted), r the number of tangent slopes at the singular point that     *)
(*   lie in F.                                                               *)
(*   ABELIAN_GROUP_MUL_DIV_SQUARE: (x y) (x y^-1)^-1 = y^2.                  *)
(*   EC_AP_FROBENIUS_TANGENT: ec_ap E q = 1 if a Frobenius element at (v,m)  *)
(*   fixes the lifted tangent slopes at the node, -1 if it swaps them.       *)
(*   EC_SIGN_CHARACTER_FROBENIUS: psi(sg) = ec_ap E q for a Frobenius        *)
(*   element sg at (v,m), for every psi with values 1, -1 and                *)
(*   sg R - psi(sg) R in E_0 on all points.                                  *)
(*   EC_AP_MULTIPLICATIVE: ec_ap E q is 1 or -1 at a multiplicative prime.   *)
(*   EC_TATE_REP_FROBENIUS_TRACE_MULTIPLICATIVE: the trace of a Frobenius    *)
(*   element at q on T_p(E), p <> q, is ec_ap E q * (q + 1).                 *)
(*                                                                           *)
(* The statements used by modularity lifting (prefix ML_PTW_):               *)
(*                                                                           *)
(*   ML_PTW_BASE: the base change of rho along f : Z_p -> O is adic for an   *)
(*   ideal jO containing f(p), and reduces modulo jO to the image of         *)
(*   ec_galois_rep E p (P 1,Q 1).                                            *)
(*   ML_PTW_UNIP: it is unipotent on inertia at a multiplicative q <> p.     *)
(*   ML_PTW_FROB_TRACE: the trace of a Frobenius element at a                *)
(*   multiplicative q <> lam on T_lam(E) is e (q + 1), e = 1 or -1.          *)
(*   ML_PTW_FROB_TRACE_AP: the same with e = ec_ap E q.                      *)
(*   ML_PTW_LINE: the line at every place over q, with the Frobenius         *)
(*   scalars q * ec_ap E q on the line and ec_ap E q on the quotient.        *)
(*                                                                           *)
(* Proofs. The line and its two characters are those of ml_p_ectate.ml: the  *)
(* line character x satisfies x - c psi(sg) in (p^n) when sg raises the      *)
(* p^n-th roots of unity to the power c; c = q at a Frobenius element and    *)
(* c = 1 on inertia, for every n, so x = q psi(sg), resp. x = 1. The sign    *)
(* psi(sg) is 1 if sg fixes the two tangent slopes a, b at the node (lifted  *)
(* to k) and -1 if it swaps them, and it is determined by the sign clause    *)
(* on points (some point R has 2 R outside E_0). A Frobenius element fixes   *)
(* a exactly when the residue of a lies in F_q (the fixed points of the      *)
(* q-th power map of the residue field, FROBENIUS_FIXED of Library/          *)
(* ringtheory.ml), that is, when the tangent slopes of the reduced cubic     *)
(* are rational; the node itself is rational because the decomposition       *)
(* group fixes its lift; and the lines through the node count the points     *)
(* of the reduced cubic: |F_q| + 2 - r with r = 2 or 0.                      *)
(*                                                                           *)
(* The lemmas with the prefixes ECN_ (the cubic with a singular point) and   *)
(* ECT_ (the residue field of the place, the sign on points) are local.      *)
(*                                                                           *)
(* Needs: FLT/ml_p_ectate.ml (the line of T_p(E) at a multiplicative         *)
(* prime, EC_TATE_REP_LINE_MULTIPLICATIVE, with the sign character on all    *)
(* points and its two cases ECS_SIGN_ANTIPODAL, ECS_SIGN_SHALLOW; it loads   *)
(* Elliptic/ecgalcond.ml and FLT/strictpoints.ml);                           *)
(* FLT/qbarclosure.ml (the constant qbar_setting; QBAR_SETTING_EXISTS);      *)
(* FLT/ecnotions.ml (the constant ec_ap).                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 30 theorems of this file are kept.   *)

needs "FLT/ml_p_ectate.ml";;

(* The body runs under the settings of the Elliptic files (num, then real    *)
(* on top; type_invention_error on); the caller's interface and flag are     *)
(* saved here and restored at the end. FLT/qbarclosure.ml (the               *)
(* constant qbar_setting) and FLT/ecnotions.ml (the constant ec_ap),         *)
(* two files that do not pin their numeral priorities, are read, if they     *)
(* are not loaded yet, with type_invention_error off and the priorities      *)
(* under which fresh loads read them (their closures are loaded by then:     *)
(* only the two files themselves are read here).                             *)
let ml_frame_tate_iface = !the_interface;;
let ml_frame_tate_tie = !type_invention_error;;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/qbarclosure.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/ecnotions.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The trace of a 2 x 2 matrix with a stable line: the companion of          *)
(* RING_MATRIX_DET_2_EIGEN_QUOTIENT (FLT/strictpoints.ml). With b the        *)
(* first column of P, T = trace m - x - z satisfies T b1 = T b2 = 0 by the   *)
(* polynomial forms of the line conditions, so T det P = 0.                  *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_TRACE_2_EIGEN_QUOTIENT = prove
 (`!(r:A ring) (P:A^2^2) (m:A^2^2) x z.
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r m /\ x IN ring_carrier r /\ z IN ring_carrier r /\
        ring_matrix_vector_mul r m (lambda i. P$i$1) =
        (lambda i. ring_mul r x (P$i$1)) /\
        (!w:A^2. ring_vector r w
                 ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r m w$i)
                                            (ring_mul r z (w$i))):A^2) IN
                     ring_vector_line r (lambda i. P$i$1))
        ==> ring_matrix_trace r m = ring_add r x z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:A^2^2)$1$1 IN ring_carrier r /\ P$1$2 IN ring_carrier r /\
    P$2$1 IN ring_carrier r /\ P$2$2 IN ring_carrier r /\
    (m:A^2^2)$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
    m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_matrix_vector_mul r (m:A^2^2) (lambda i. (P:A^2^2)$i$1) =
    (lambda i. ring_mul r (x:A) (P$i$1))` THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH;
           RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `ring_unit r (ring_matrix_det r (P:A^2^2))` THEN
  ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2;
               TRA_RING_MATRIX_TRACE_2] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two facts on Z_p = padic_integer_ring p: its integers, and equality       *)
(* modulo every power of p (the form of LTD_PADIC_SUB_IN_IDEAL of            *)
(* Elliptic/ecgalcond.ml that Krull's intersection theorem gives in          *)
(* general).                                                                 *)
(* ------------------------------------------------------------------------- *)

let PADIC_INTEGER_MAP_RING_OF_INT = prove
 (`!p x. prime p
         ==> padic_integer_map p x = ring_of_int (padic_integer_ring p) x`,
  SIMP_TAC[ECS_ZP_OF_INT; TRA_PADIC_INTEGER_MAP]);;

let PADIC_INTEGER_EQ_MOD_ALL_POWERS = prove
 (`!p x y.
        prime p /\
        x IN ring_carrier(padic_integer_ring p) /\
        y IN ring_carrier(padic_integer_ring p) /\
        (!n. ring_sub (padic_integer_ring p) x y IN
             ideal_generated (padic_integer_ring p)
              {ring_of_num (padic_integer_ring p) (p EXP n)})
        ==> x = y`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[LTD_PADIC_SUB_IN_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius and inertia elements at a place (v,m) of k over q on the n-th   *)
(* roots of unity, q not dividing n: QBAR_CYCLOTOMIC_CONGRUENCE and          *)
(* QBAR_CYCLOTOMIC_INERTIA of FLT/cyclochar.ml in the notions                *)
(* is_frobenius_at and inertia_group at (v,m).                               *)
(* ------------------------------------------------------------------------- *)

let IS_FROBENIUS_AT_ROOTS_OF_UNITY = prove
 (`!(k:A ring) q v m sg n.
        prime q /\ valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q sg /\
        ~(q divides n)
        ==> !y. y IN ring_carrier k /\ ring_pow k y n = ring_1 k
                ==> sg y = ring_pow k y q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_frobenius_at]) THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))
    (LABEL_TAC "frob")) THEN
  MATCH_MP_TAC QBAR_CYCLOTOMIC_CONGRUENCE THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `q:num`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REMOVE_THEN "frob" MATCH_MP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_SUBRING_RING_OF_INTEGERS) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let INERTIA_GROUP_ROOTS_OF_UNITY = prove
 (`!(k:A ring) q v m sg n.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ valuation_lies_over k (v,m) q /\
        sg IN group_carrier
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v) m) /\
        ~(q divides n)
        ==> !y. y IN ring_carrier k /\ ring_pow k y n = ring_1 k
                ==> sg y = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `n:num`;
                 `sg:A->A`] QBAR_CYCLOTOMIC_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The line of T_p(E) at a place over a multiplicative prime q <> p: the     *)
(* clauses of EC_TATE_REP_LINE_MULTIPLICATIVE (FLT/ml_p_ectate.ml)           *)
(* with the same psi and M, and three more: inertia fixes the line           *)
(* pointwise, and a Frobenius element sg at the place acts on the line by    *)
(* q psi(sg) and has trace psi(sg) (q + 1). The line character x of sg       *)
(* satisfies x - c psi(sg) in (p^n) when sg raises the p^n-th roots of unity *)
(* to the power c: c = 1 on inertia and c = q at a Frobenius element, for    *)
(* every n.                                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_FROBENIUS_LINE_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q p P Q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime q /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\ prime p /\ ~(q = p) /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> ?(psi:(A->A)->int) (M:(num->int->bool)^2^2).
              (!sg. sg IN group_carrier
                          (decomposition_group(subfield_generated k {},
                                               k) I m)
                    ==> psi sg = &1 \/ psi sg = -- &1) /\
              (!sg t. sg IN group_carrier
                            (decomposition_group(subfield_generated k
                                                  {},k) I m) /\
                      t IN group_carrier
                            (decomposition_group(subfield_generated k
                                                  {},k) I m)
                      ==> psi(sg o t) = psi sg * psi t) /\
              (!sg. sg IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m)
                    ==> psi sg = &1) /\
              (!sg R.
                  sg IN group_carrier
                         (decomposition_group(subfield_generated k {},
                                              k) I m) /\
                  ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) R
                  ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                       (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                         (ec_map sg R)
                         (if psi sg = &1
                          then ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) R
                          else R))) /\
              ring_matrix (padic_integer_ring p) M /\
              ring_unit (padic_integer_ring p)
                (ring_matrix_det (padic_integer_ring p) M) /\
              (!sg. sg IN group_carrier
                          (decomposition_group(subfield_generated k {},
                                               k) I m)
                    ==> ring_matrix_vector_mul (padic_integer_ring p)
                          (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) p (P,Q) sg)
                          (lambda i. M$i$1) IN
                        ring_vector_line (padic_integer_ring p)
                          (lambda i. M$i$1)) /\
              (!sg w. sg IN group_carrier
                            (decomposition_group(subfield_generated k {},
                                                 k) I m) /\
                      ring_vector (padic_integer_ring p) w
                      ==> ((lambda i. ring_sub (padic_integer_ring p)
                              (ring_matrix_vector_mul (padic_integer_ring p)
                                (ec_tate_rep
                                  (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p (P,Q) sg)
                                w$i)
                              (ring_mul (padic_integer_ring p)
                                (ring_of_int (padic_integer_ring p) (psi sg))
                                (w$i))):(num->int->bool)^2) IN
                          ring_vector_line (padic_integer_ring p)
                            (lambda i. M$i$1)) /\
              (!sg. sg IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m)
                    ==> ring_matrix_vector_mul (padic_integer_ring p)
                          (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) p (P,Q) sg)
                          (lambda i. M$i$1) =
                        (lambda i. M$i$1)) /\
              (!sg. is_frobenius_at (subfield_generated k {},k) I (v,m) q sg
                    ==> ring_matrix_vector_mul (padic_integer_ring p)
                          (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) p (P,Q) sg)
                          (lambda i. M$i$1) =
                        (lambda i. ring_mul (padic_integer_ring p)
                                    (padic_integer_map p (&q * psi sg))
                                    (M$i$1)) /\
                        ring_matrix_trace (padic_integer_ring p)
                          (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) p (P,Q) sg) =
                        padic_integer_map p (psi sg * (&q + &1)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ~(q divides p EXP n)` ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `q:num`; `p:num`] PRIME_DIVEXP) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`; `v:A->bool`; `m:A->bool`]
    EC_TATE_REP_LINE_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:(A->A)->int` (X_CHOOSE_THEN
   `M:(num->int->bool)^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "pm") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "iner") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "stab") (CONJUNCTS_THEN2
        (LABEL_TAC "quot") (LABEL_TAC "eig"))))))))))) THEN
  MAP_EVERY EXISTS_TAC [`psi:(A->A)->int`; `M:(num->int->bool)^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
               (decomposition_group(subfield_generated k {},k) I m)
         ==> (sg:A->A) IN group_carrier
                           (galois_group(subfield_generated k {},k) I)`
  (LABEL_TAC "gal") THENL
   [SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`;
                   `sg:A->A`] ORA_INERTIA_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "eig" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num->int->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "cong")))) THEN
    SUBGOAL_THEN `x = ring_1 (padic_integer_ring p)` SUBST1_TAC THENL
     [MATCH_MP_TAC PADIC_INTEGER_EQ_MOD_ALL_POWERS THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[RING_1] THEN
      X_GEN_TAC `n:num` THEN
      REMOVE_THEN "cong" (MP_TAC o SPECL [`n:num`; `1`]) THEN
      ANTS_TAC THENL
       [X_GEN_TAC `y:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_1] THEN
        MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`;
                       `sg:A->A`; `p EXP n`]
          INERTIA_GROUP_ROOTS_OF_UNITY) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      USE_THEN "iner" (MP_TAC o SPEC `sg:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SIMP_TAC[RING_OF_NUM_1; RING_OF_INT_1; RING_MUL_LID; RING_1];
      ALL_TAC] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    UNDISCH_TAC
     `ring_matrix (padic_integer_ring p) (M:(num->int->bool)^2^2)` THEN
    REWRITE_TAC[TRA_RING_MATRIX_2] THEN SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [is_frobenius_at]) THEN
  USE_THEN "gal" (MP_TAC o SPEC `sg:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "eig" (MP_TAC o SPEC `sg:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->int->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cong")))) THEN
  SUBGOAL_THEN `x = padic_integer_map p (&q * (psi:(A->A)->int) sg)`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC PADIC_INTEGER_EQ_MOD_ALL_POWERS THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[PADIC_INTEGER_MAP_RING_OF_INT; RING_OF_INT] THEN
    X_GEN_TAC `n:num` THEN
    REMOVE_THEN "cong" (MP_TAC o SPECL [`n:num`; `q:num`]) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC IS_FROBENIUS_AT_ROOTS_OF_UNITY THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_OF_NUM]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `M:(num->int->bool)^2^2`;
    `ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) p (P,Q) (sg:A->A)`;
    `padic_integer_map p (&q * (psi:(A->A)->int) sg)`;
    `ring_of_int (padic_integer_ring p) ((psi:(A->A)->int) sg)`]
   RING_MATRIX_TRACE_2_EIGEN_QUOTIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
        `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
        `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
        `P:num->(A#A)option`; `Q:num->(A#A)option`; `sg:A->A`]
       TRA_EC_TATE_REP_MATRIX) THEN
      ASM_REWRITE_TAC[I_THM];
      X_GEN_TAC `w:(num->int->bool)^2` THEN DISCH_TAC THEN
      USE_THEN "quot" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[PADIC_INTEGER_MAP_RING_OF_INT; GSYM RING_OF_INT_ADD] THEN
  AP_TERM_TAC THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* The Tate module as a point: the statements used by modularity lifting.    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* ML_PTW_BASE: the base change of T_p(E) along a ring homomorphism f from   *)
(* Z_p to O is adic for every ideal jO of O that contains f(p)               *)
(* (EC_TATE_REP_ADIC, GALOIS_REP_ADIC_BASE_CHANGE), and its reduction        *)
(* modulo jO is the image of the representation on E[p] in the basis         *)
(* (P 1,Q 1) (EC_TATE_REP_RESIDUAL carried along f).                         *)
(* ------------------------------------------------------------------------- *)

let ML_PTW_BASE = prove
 (`!(k:A ring) (O:C ring) jO f (A1:int) (A2:int) (A3:int) (A4:int) (A6:int)
    p P Q.
     qbar_setting k /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
       prime p /\
     ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
       A3,ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
     ring_homomorphism (padic_integer_ring p,O) f /\ ring_ideal O jO /\
     IMAGE f (ideal_generated (padic_integer_ring p)
                {padic_integer_map p (&p)}) SUBSET jO
     ==> galois_rep_adic (subfield_generated k {},k) I O jO
           (\sg. ring_matrix_map f (ec_tate_rep (k,ring_of_int k
             A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
             A4,ring_of_int k A6) p (P,Q) sg)) /\
         (!sg. sg IN group_carrier
                      (galois_group (subfield_generated k {},k) I)
               ==> ring_matrix_map (ring_coset O jO)
                     (ring_matrix_map f (ec_tate_rep (k,ring_of_int k
                       A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
                       A4,ring_of_int k A6) p (P,Q) sg)) =
                   ring_matrix_map
                     (\x. ring_coset O jO (f (padic_integer_map p x)))
                     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k
                       A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k
                       A6) p (P 1,Q 1) sg))`,
  REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ADIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC
     [`padic_integer_ring p`;
      `ideal_generated (padic_integer_ring p)
         {padic_integer_map p (&p)}`] THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
      `P:num->(A#A)option`; `Q:num->(A#A)option`] EC_TATE_REP_ADIC) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:num->(A#A)option`; `Q:num->(A#A)option`; `sg:A->A`]
   EC_TATE_REP_RESIDUAL) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:num->(A#A)option`; `Q:num->(A#A)option`; `sg:A->A`]
   TRA_EC_TATE_REP_MATRIX) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `O:C ring`; `f:(num->int->bool)->C`;
    `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`;
    `jO:C->bool`;
    `ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) p (P,Q) (sg:A->A)`;
    `ring_matrix_map (padic_integer_map p)
      (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p
                     ((P:num->(A#A)option) 1,(Q:num->(A#A)option) 1)
                     (sg:A->A))`]
   RING_MATRIX_MAP_RING_COSET_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `integer_ring` THEN
      ASM_REWRITE_TAC[ring_matrix; INTEGER_RING; IN_UNIV];
      SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT]];
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT]]);;

(* ------------------------------------------------------------------------- *)
(* ML_PTW_UNIP: unipotent on inertia at a multiplicative q <> p, after base  *)
(* change (EC_TATE_REP_UNIPOTENT_ON_INERTIA_MULTIPLICATIVE of Elliptic/      *)
(* ecgalcond.ml and GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_BASE_CHANGE).         *)
(* ------------------------------------------------------------------------- *)

let ML_PTW_UNIP = prove
 (`!(k:A ring) (O:C ring) f (A1:int) (A2:int) (A3:int) (A4:int) (A6:int)
    p P Q q.
     qbar_setting k /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
       prime p /\
     ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
       A3,ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
     ring_homomorphism (padic_integer_ring p,O) f /\
     prime q /\ ~(q = p) /\
     (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
     ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))
     ==> galois_rep_unipotent_on_inertia_at (subfield_generated k {},k) I O
           (\sg. ring_matrix_map f (ec_tate_rep (k,ring_of_int k
             A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
             A4,ring_of_int k A6) p (P,Q) sg)) q`,
  REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_BASE_CHANGE THEN
  EXISTS_TAC `padic_integer_ring p` THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
      `P:num->(A#A)option`; `Q:num->(A#A)option`]
     EC_TATE_REP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[I_THM];
    MATCH_MP_TAC EC_TATE_REP_UNIPOTENT_ON_INERTIA_MULTIPLICATIVE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ML_PTW_FROB_TRACE: the trace of a Frobenius element at a multiplicative   *)
(* prime q <> lam on T_lam(E) is e (q + 1) with e = 1 or -1: e is the value  *)
(* at the Frobenius element of the sign character of the place. (The         *)
(* hypothesis ~(lam = 2) is not used: ML_PTW_FROB_TRACE_AP below is the      *)
(* statement without it and with e = ec_ap E q.)                             *)
(* ------------------------------------------------------------------------- *)

let ML_PTW_FROB_TRACE = prove
 (`!(k:A ring) (A1:int) (A2:int) (A3:int) (A4:int) (A6:int) lam P Q q
    v m sg.
     qbar_setting k /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
       prime lam /\ ~(lam = 2) /\
     prime q /\ ~(q = lam) /\
     (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
     ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
     ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
       A3,ring_of_int k A4,ring_of_int k A6) lam (P,Q) /\
     valuation_lies_over k (v,m) q /\
     is_frobenius_at (subfield_generated k {},k) I (v,m) q sg
     ==> ?e. (e = &1 \/ e = -- &1) /\
             ring_matrix_trace (padic_integer_ring lam)
               (ec_tate_rep (k,ring_of_int k A1,ring_of_int k
                 A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                 lam (P,Q) sg) =
             padic_integer_map lam (e * (&q + &1))`,
  REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `lam:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`; `v:A->bool`; `m:A->bool`]
    EC_TATE_REP_FROBENIUS_LINE_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:(A->A)->int` (X_CHOOSE_THEN
   `M:(num->int->bool)^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "pm") (MP_TAC o last o CONJUNCTS)))) THEN
  DISCH_THEN(MP_TAC o SPEC `sg:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `(psi:(A->A)->int) sg` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "pm" MATCH_MP_TAC THEN
  FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [is_frobenius_at]));;

(* ------------------------------------------------------------------------- *)
(* ML_PTW_LINE: at every place (v,m) over a multiplicative prime q <> lam    *)
(* the Tate module T_lam(E) has a line (spanned by the first column of a     *)
(* matrix M of unit determinant) that is stable under the decomposition      *)
(* group of the place and fixed pointwise by inertia, with inertia trivial   *)
(* on the quotient; a Frobenius element at the place acts on the line by     *)
(* q * ec_ap E q and on the quotient by ec_ap E q. (The decomposition group  *)
(* is the one at m, as in is_frobenius_at; TOL_DECOMPOSITION_EQ of           *)
(* Elliptic/ecgalcond.ml passes to the form of the conditions of             *)
(* FLT/galrepcond.ml.)                                                       *)
(* ------------------------------------------------------------------------- *)

(* The caller's interface and type_invention_error again.                    *)
the_interface := ml_frame_tate_iface;;
type_invention_error := ml_frame_tate_tie;;
