(* ========================================================================= *)
(* Modularity lifting: THE LINES OF A RUNG OF LINE TYPE over the image ring  *)
(* of the upper level. For a level N, the image ring (Ti, sT, eI) of its     *)
(* local Hecke algebra Th in the endomorphisms of the localized module, the  *)
(* representation g |-> ring_matrix_map sT (rT g) over Ti and a prime t of   *)
(* line type of the level (t divides N exactly once, t is not p, the system  *)
(* of the level has a value z0 = thetabar (INL t) at U_t with z0 <> 0 and    *)
(* z0^2 <> t in the residue field): there is a z of Ti over z0 such that     *)
(* the representation has ml_galois_rep_line_at at t with the scalar z (a    *)
(* line stable under the decomposition group at every place over t, modulo   *)
(* which the inertia group acts trivially and every Frobenius element acts   *)
(* by z).                                                                    *)
(*                                                                           *)
(* MAIN STATEMENTS                                                           *)
(*  ML_GALOIS_REP_LINE_AT_JOINTLY_INJECTIVE: the line with                   *)
(*    the scalar z over a local ring Tr from the lines with the scalars      *)
(*    chi i z at jointly injective points chi i, when at every place over t  *)
(*    some Frobenius element g has tr (rT g) - 2 z a unit. The twin of       *)
(*    GALOIS_REP_ORDINARY_AT_JOINTLY_INJECTIVE (FLT/ordinarypoints.ml):      *)
(*    the first column of P is a column of rT g - z with a unit entry.       *)
(*  ML_GALOIS_REP_LINE_AT_OF_UNRAMIFIED: a representation                    *)
(*    over a local ring that is unramified at t has the line with the scalar *)
(*    z for a root z of the characteristic polynomial of a Frobenius element *)
(*    g0 with tr - 2 z a unit: the eigenline of the other root.              *)
(*  ML_NEWFORM_LINE_AT: a representation rho over a complete discrete        *)
(*    valuation ring with the Frobenius traces of a newform f whose level    *)
(*    holds t exactly once, residually absolutely irreducible, t not the     *)
(*    residue characteristic, has the line at t with the scalar ep = 1 or -1 *)
(*    = a_t (f), by MG_G5_ORDQ_SELF (the local shape at t of the             *)
(*    representation of f). The twin at t of ML_NEWFORM_MULT_LINE            *)
(*    (FLT/ml_p_split.ml).                                                   *)
(*  ML_POINTS_LINE_AT: Tr a complete local ring that receives the Hecke      *)
(*    algebra of the level N, rT adic over Tr with the traces of the Hecke   *)
(*    operators, finitely many jointly injective points into complete        *)
(*    discrete valuation rings; at a point whose newform is new at t the     *)
(*    sign a_t reduces to z0. Then rT has the line at t                      *)
(*    with a scalar over z0.                                                 *)
(*  ML_RUNG_LN_LINE_AT: the statement of the first paragraph. Of rT it asks  *)
(*    four clauses of ML_T1_RHO: adic, the residual representation, the      *)
(*    traces of the Frobenius elements, the cyclotomic determinant.          *)
(*  ML_RUNG_LN_LINES: at the upper level N * tl jx of a rung of line type,   *)
(*    the lines at all the primes tl j, jx <= j < nl (the clause on the      *)
(*    lines of the rung). ML_RUNG_LN_TSIDE_LINES: ML_RUNG_LN_TSIDE with that *)
(*    clause discharged.                                                     *)
(*                                                                           *)
(* How the main proof goes. z is the root over z0 of the characteristic      *)
(* polynomial of one Frobenius element at t (two different roots in the      *)
(* residue field, z0 and t / z0: Hensel). At a point of Ti whose newform is  *)
(* new at t the line of ML_NEWFORM_LINE_AT has the scalar a_t (f) = 1 or -1, *)
(* which reduces to z0 because U_t is that sign on the classes of the system *)
(* (MLHK_UQ_SIGN_AT_POINT) and is congruent to z0 on the localized module    *)
(* (MLCL_UR_SCALAR_AT_POINT); so it is the image of z. At a point whose      *)
(* newform is old at t the representation is unramified at t (it is          *)
(* conjugate to the one of a character of the Hecke algebra of the level     *)
(* N DIV t) and ML_GALOIS_REP_LINE_AT_OF_UNRAMIFIED applies. The points are  *)
(* jointly injective (MLCL_IMAGE_POINTS).                                    *)
(*                                                                           *)
(* The file defines no constant, pins the numeral priorities after its needs *)
(* lines and restores the interface at its end.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 31 theorems of this file are kept.  *)

let ml_aut_rungln_lines_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* MG_G5_ORDQ_SELF *)
needs "FLT/mg_g5_ordq.ml";;
type_invention_error := false;;
(* ML_RUNG_LN_TSIDE with the terms of its statement, MLRLNT_LINE_FROBENIUS_  *)
(* ROOT, MLRLNT_IMAGE_RING_CLAUSES; in its closure ml_galois_rep_line_at,    *)
(* MLCL_IMAGE_POINTS, MLCL_UR_SCALAR_AT_POINT, ML_T1_CORNER_OCC_NONZERO      *)
(* (FLT/ml_aut_cornermult_ln.ml), MLHK_UQ_SIGN_AT_POINT, the files of        *)
(* the representations and FLT/ml_inputs.ml, ml_p_points.ml.                 *)
needs "FLT/ml_aut_rungln_tside.ml";;
(* RESIDUE_MAP_QUADRATIC_ROOTS_LIFT *)
type_invention_error := false;;
needs "FLT/ml_aut_frobidem.ml";;
(* MG_ES0_OF_G1_LEVEL *)
type_invention_error := false;;
needs "FLT/mg_es0_of_g1.ml";;

let ml_aut_rungln_lines_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. Lines through a column of a 2 x 2 matrix.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If chi (M) acts on R^2 modulo the line of the first column of Q by the    *)
(* scalar chi z, then the j-th column of chi (M - z) is a multiple of that   *)
(* column (RING_MATRIX_SUB_1_COLUMN_IN_LINE_2 is the case z = 1).            *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_SUB_SCALAR_COLUMN_IN_LINE_2 = prove
 (`!(Tr:E ring) (R:X ring) (chi:E->X) (M:E^2^2) (Q:X^2^2) z j.
        ring_homomorphism(Tr,R) chi /\ ring_matrix Tr M /\ ring_matrix R Q /\
        z IN ring_carrier Tr /\ 1 <= j /\ j <= 2 /\
        (!y:X^2. ring_vector R y
                 ==> ((lambda k. ring_sub R
                        (ring_matrix_vector_mul R (ring_matrix_map chi M) y$k)
                        (ring_mul R (chi z) (y$k))):X^2) IN
                     ring_vector_line R (lambda k. Q$k$1))
        ==> ?c. c IN ring_carrier R /\
                chi (ring_sub Tr (M$1$j)
                       (if j = 1 then z else ring_0 Tr)) =
                ring_mul R c (Q$1$1) /\
                chi (ring_sub Tr (M$2$j)
                       (if j = 2 then z else ring_0 Tr)) =
                ring_mul R c (Q$2$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2
          ==> ring_matrix_map (chi:E->X) (M:E^2^2)$a$b = chi(M$a$b) /\
              chi(M$a$b) IN ring_carrier R`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
    MATCH_MP_TAC(ISPECL [`Tr:E ring`; `R:X ring`; `chi:E->X`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SMT_TAC[ring_matrix; DIMINDEX_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi:E->X) z IN ring_carrier R` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `Tr:E ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(lambda k. if j = k then ring_1 R else ring_0 R):X^2`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REPEAT CONJ_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:X` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  SUBGOAL_THEN `j = 1 \/ j = 2` MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_SUM_1_2; RING_MUL;
               RING_0; RING_1;
               RING_MUL_RID; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
               RING_SUB_RZERO; RING_SUB;
               MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
                `ring_homomorphism(Tr:E ring,R:X ring) chi`);
               MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
                `ring_homomorphism(Tr:E ring,R:X ring) chi`)]);;

(* ------------------------------------------------------------------------- *)
(* Over a local ring, if tr m - 2 z is a unit then a column of m - z has a   *)
(* unit entry (else the diagonal entries of m - z and their sum would be     *)
(* non-units).                                                               *)
(* ------------------------------------------------------------------------- *)

let MLRLL_UNIT_COLUMN = prove
 (`!(r:A ring) (m:A^2^2) z.
        local_ring r /\ ring_matrix r m /\ z IN ring_carrier r /\
        ring_unit r (ring_sub r (ring_matrix_trace r m) (ring_add r z z))
        ==> ?j. (j = 1 \/ j = 2) /\
                (ring_unit r (ring_sub r (m$1$j)
                                (if j = 1 then z else ring_0 r)) \/
                 ring_unit r (ring_sub r (m$2$j)
                                (if j = 2 then z else ring_0 r)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  SUBGOAL_THEN
   `ring_unit r (ring_sub r ((m:A^2^2)$1$1) z) \/
    ring_unit r (ring_sub r (m$2$2) z)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~a /\ ~b ==> F) ==> a \/ b`) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_sub r ((m:A^2^2)$1$1) z`;
                   `ring_sub r ((m:A^2^2)$2$2) z`] MLCL_LOCAL_NONUNITS) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN RING_TAC;
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[ARITH_EQ];
    EXISTS_TAC `2` THEN ASM_REWRITE_TAC[ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Let z be a root of the characteristic polynomial of m and let the first   *)
(* column of P (of unit determinant) be the j-th column of m - z. Then m     *)
(* acts by z modulo the line of that column (MLRLL_EIGEN_COLUMN), and a      *)
(* matrix that commutes with m keeps the line (MLRLL_COMMUTING_COLUMN).      *)
(* ------------------------------------------------------------------------- *)

let MLRLL_EIGEN_COLUMN = prove
 (`!(r:A ring) (m:A^2^2) (P:A^2^2) z j.
        ring_matrix r m /\ z IN ring_carrier r /\
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        (j = 1 \/ j = 2) /\
        P$1$1 = ring_sub r (m$1$j) (if j = 1 then z else ring_0 r) /\
        P$2$1 = ring_sub r (m$2$j) (if j = 2 then z else ring_0 r) /\
        ring_add r (ring_sub r (ring_mul r z z)
                               (ring_mul r (ring_matrix_trace r m) z))
                   (ring_matrix_det r m) = ring_0 r
        ==> !x:A^2. ring_vector r x
                    ==> ((lambda i. ring_sub r
                            (ring_matrix_vector_mul r m x$i)
                            (ring_mul r z (x$i))):A^2) IN
                        ring_vector_line r (lambda i. P$i$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let MLRLL_COMMUTING_COLUMN = prove
 (`!(r:A ring) (m:A^2^2) (s:A^2^2) (P:A^2^2) z j.
        ring_matrix r m /\ ring_matrix r s /\ z IN ring_carrier r /\
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        (j = 1 \/ j = 2) /\
        P$1$1 = ring_sub r (m$1$j) (if j = 1 then z else ring_0 r) /\
        P$2$1 = ring_sub r (m$2$j) (if j = 2 then z else ring_0 r) /\
        ring_add r (ring_sub r (ring_mul r z z)
                               (ring_mul r (ring_matrix_trace r m) z))
                   (ring_matrix_det r m) = ring_0 r /\
        ring_matrix_mul r s m = ring_matrix_mul r m s
        ==> ring_matrix_vector_mul r s (lambda i. P$i$1) IN
            ring_vector_line r (lambda i. P$i$1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(LABEL_TAC "comm" o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_mul")) (concl th))) THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_STABLE] THEN
  SUBGOAL_THEN
   `!a b. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2
          ==> ring_add r (ring_mul r ((s:A^2^2)$a$1) ((m:A^2^2)$1$b))
                         (ring_mul r (s$a$2) (m$2$b)) =
              ring_add r (ring_mul r (m$a$1) (s$1$b))
                         (ring_mul r (m$a$2) (s$2$b))`
  MP_TAC THENL
   [REWRITE_TAC[FORALL_1_2_2] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A^2^2`; `m:A^2^2`] RING_MATRIX_MUL_2) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`; `s:A^2^2`] RING_MATRIX_MUL_2) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    REMOVE_THEN "comm" (K ALL_TAC)] THEN
  REWRITE_TAC[FORALL_1_2_2] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A root w of (X - a) (X - b) with w - b a unit is a.                       *)
(* ------------------------------------------------------------------------- *)

let MLRLL_ROOT_UNIQUE = prove
 (`!(r:A ring) w a b.
        w IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_add r (ring_sub r (ring_mul r w w)
                               (ring_mul r (ring_add r a b) w))
                   (ring_mul r a b) = ring_0 r /\
        ring_unit r (ring_sub r w b)
        ==> w = a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_unit] THEN STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A matrix whose image under an injective ring homomorphism is the          *)
(* identity is the identity.                                                 *)
(* ------------------------------------------------------------------------- *)

let MLRLL_MATRIX_MAP_EQ_1 = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (m:A^2^2).
        ring_homomorphism (a,b) f /\
        (!x. x IN ring_carrier a /\ f x = ring_0 b ==> x = ring_0 a) /\
        ring_matrix a m /\
        ring_matrix_map f m = ring_matrix_1 b
        ==> m = ring_matrix_1 a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(fun inj ->
    REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(m:A^2^2)$i$j IN ring_carrier a` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_matrix a (m:A^2^2)` THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\M:B^2^2. M$i$j` o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) = `:B^2^2`)) THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; RING_MATRIX_1_COMPONENT;
                 DIMINDEX_2] THEN
    COND_CASES_TAC THEN POP_ASSUM(K ALL_TAC) THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`a:A ring`; `(m:A^2^2)$i$j`; `ring_1 a:A`]
        RING_SUB_EQ_0);
      MP_TAC(ISPECL [`a:A ring`; `(m:A^2^2)$i$j`; `ring_0 a:A`]
        RING_SUB_EQ_0)] THEN
    ASM_REWRITE_TAC[RING_0; RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC inj THEN
    ASM_SIMP_TAC[RING_SUB; RING_0; RING_1; RING_SUB_REFL;
      MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
       `ring_homomorphism (a:A ring,b:B ring) f`);
      MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
       `ring_homomorphism (a:A ring,b:B ring) f`);
      MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
       `ring_homomorphism (a:A ring,b:B ring) f`)]));;

(* ========================================================================= *)
(* Section 2. THE LINE FROM THE POINTS. Let Tr be local, chi i : Tr -> R i   *)
(* jointly injective, rT into GL_2(Tr), z in Tr. If every place over t has a *)
(* Frobenius element g with tr (rT g) - 2 z a unit, and every base change    *)
(* chi i (rT) has the line at t with the scalar chi i z, then rT has the     *)
(* line at t with the scalar z. A column j of rT g - z with a unit entry is  *)
(* the first column of P. At each point it lies on the line of the point     *)
(* (the Frobenius clause at g and the j-th basis vector), so the line        *)
(* conditions for P hold there by the transfer, and over Tr by the descent   *)
(* (the proof of GALOIS_REP_ORDINARY_AT_JOINTLY_INJECTIVE of                 *)
(* FLT/ordinarypoints.ml with the Frobenius element in the place of the      *)
(* inertia element).                                                         *)
(* ========================================================================= *)

let ML_GALOIS_REP_LINE_AT_JOINTLY_INJECTIVE =
  let hom_tac : tactic =
    MP_TAC(MATCH_MP (ASSUME
         `!i. i < n ==> ring_homomorphism(Tr,(R:num->X ring) i)
                                          ((chi:num->E->X) i)`)
      (ASSUME `i:num < n`)) THEN
    DISCH_TAC
  and q_tac : tactic =
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i:num < n`) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "ml_galois_rep_line_at")) (concl th))) THEN
    REWRITE_TAC[ml_galois_rep_line_at] THEN
    DISCH_THEN(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:X^2^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`; `(chi:num->E->X) i`;
         `(rT:(B->B)->E^2^2) g`; `Q:X^2^2`; `z:E`; `j:num`]
      RING_MATRIX_SUB_SCALAR_COLUMN_IN_LINE_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `c:X` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `(chi:num->E->X) i z IN ring_carrier (R i)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `Tr:E ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC]
  and transfer_tac (zz:term) : tactic =
    MP_TAC(ISPECL
       [`(R:num->X ring) i`; `Q:X^2^2`;
        `ring_matrix_map ((chi:num->E->X) i) (P:E^2^2)`;
        `ring_matrix_map ((chi:num->E->X) i) ((rT:(B->B)->E^2^2) s)`;
        zz; `c:X`]
      RING_VECTOR_LINE_COLUMN_2_TRANSFER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_1] THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP;
        RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      ASM_MESON_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP];
      ALL_TAC]
  and points_tac (zz:term) : tactic =
    SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^2^2) s)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Tr:E ring`; `R:num->X ring`; `chi:num->E->X`; `n:num`;
         `P:E^2^2`; `(rT:(B->B)->E^2^2) s`; zz]
      RING_VECTOR_LINE_COLUMN_2_POINTS) THEN
    ASM_REWRITE_TAC[RING_1] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tr:E ring) (R:num->X ring)
    (chi:num->E->X) n (rT:(B->B)->E^2^2) t z.
        local_ring Tr /\
        (!i. i < n ==> ring_homomorphism(Tr,R i) (chi i)) /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tr) rT /\
        z IN ring_carrier Tr /\
        (!v m. valuation_lies_over l (v,m) t
               ==> ?g. is_frobenius_at (k,l) h (v,m) t g /\
                       ring_unit Tr
                        (ring_sub Tr (ring_matrix_trace Tr (rT g))
                                     (ring_add Tr z z))) /\
        (!i. i < n
             ==> ml_galois_rep_line_at (k,l) h (R i)
                   (\g. ring_matrix_map (chi i) (rT g)) t (chi i z))
        ==> ml_galois_rep_line_at (k,l) h Tr rT t z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ml_galois_rep_line_at] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC o
    C MATCH_MP (ASSUME `valuation_lies_over l (v:B->bool,m) t`)) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_matrix Tr ((rT:(B->B)->E^2^2) s)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s. s IN group_carrier
              (inertia_group(k,l) (h:A->B) (subring_generated l v) m)
         ==> s IN group_carrier(galois_group(k,l) h)) /\
    (!s. s IN group_carrier
              (decomposition_group(k,l) (h:A->B)
                 (m INTER ring_carrier(ring_of_integers l)))
         ==> s IN group_carrier(galois_group(k,l) h)) /\
    (!s. is_frobenius_at (k,l) (h:A->B) (v,m) t s
         ==> s IN group_carrier(galois_group(k,l) h))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[inertia_group; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET;
              MLRF_FROBENIUS_IN_GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^2^2) g)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `(rT:(B->B)->E^2^2) g`; `z:E`]
    MLRLL_UNIT_COLUMN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ABBREV_TAC
   `x = (lambda k. ring_sub Tr ((rT:(B->B)->E^2^2) g$k$j)
                    (if j = k then z else ring_0 Tr)):E^2` THEN
  SUBGOAL_THEN
   `(x:E^2)$1 = ring_sub Tr ((rT:(B->B)->E^2^2) g$1$j)
                  (if j = 1 then z else ring_0 Tr) /\
    x$2 = ring_sub Tr (rT g$2$j) (if j = 2 then z else ring_0 Tr)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:E^2)$1 IN ring_carrier Tr /\ x$2 IN ring_carrier Tr`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_matrix Tr ((rT:(B->B)->E^2^2) g)`) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (fun th ->
        is_disj(concl th) && is_eq(lhand(concl th)))) THEN
    ASM_SIMP_TAC[ARITH; RING_SUB; RING_0; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `x:E^2`] RING_VECTOR_2_UNIMODULAR_COLUMN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:E^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(P:E^2^2)$1$1 = (x:E^2)$1 /\ P$2$1 = x$2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `((lambda i. (P:E^2^2)$i$1):E^2) = x` THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  EXISTS_TAC `P:E^2^2` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= j /\ j <= 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN points_tac `ring_1 Tr:E` THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN hom_tac THEN q_tac THEN
    transfer_tac `ring_1 ((R:num->X ring) i)` THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`s:B->B`; `y:E^2`] THEN STRIP_TAC THEN
    points_tac `ring_1 Tr:E` THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN hom_tac THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
        `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`)] THEN
      q_tac THEN transfer_tac `ring_1 ((R:num->X ring) i)` THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      X_GEN_TAC `w:X^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB_MUL_1];
      DISCH_THEN(MP_TAC o SPEC `y:E^2`) THEN
      ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB_MUL_1]];
    MAP_EVERY X_GEN_TAC [`s:B->B`; `y:E^2`] THEN STRIP_TAC THEN
    points_tac `z:E` THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN hom_tac THEN q_tac THEN
      transfer_tac `(chi:num->E->X) i z` THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      X_GEN_TAC `w:X^2` THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `y:E^2`) THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Section 3. THE LINE OF AN UNRAMIFIED REPRESENTATION.                      *)
(* ========================================================================= *)

(* The matrix P of a column of m - z with a unit entry. *)

let MLRLL_UNIT_COLUMN_MATRIX = prove
 (`!(r:A ring) (m:A^2^2) z.
        local_ring r /\ ring_matrix r m /\ z IN ring_carrier r /\
        ring_unit r (ring_sub r (ring_matrix_trace r m) (ring_add r z z))
        ==> ?(P:A^2^2) j.
                ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
                (j = 1 \/ j = 2) /\
                P$1$1 = ring_sub r (m$1$j) (if j = 1 then z else ring_0 r) /\
                P$2$1 = ring_sub r (m$2$j) (if j = 2 then z else ring_0 r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) o
    MATCH_MP MLRLL_UNIT_COLUMN) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(ISPECL [`r:A ring`;
     `(lambda k. ring_sub r ((m:A^2^2)$k$j)
                   (if j = k then z else ring_0 r)):A^2`]
    RING_VECTOR_2_UNIMODULAR_COLUMN) THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `1 <= j /\ j <= 2` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ring_matrix r (m:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_SUB THEN
    (CONJ_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH];
       COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`P:A^2^2`; `j:num`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && type_of(lhs(concl th)) = `:A^2`)) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]);;

(* The image of a conjugate under a homomorphism into GL_2. *)

let MLRLL_REP_CONJUGATE = prove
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
(* A representation r over a local ring a, unramified at t; g0 a Frobenius   *)
(* element at one place over t; z a root of the characteristic polynomial    *)
(* of r g0 with tr (r g0) - 2 z a unit. Then r has the line at t with the    *)
(* scalar z. At a place (v,m) take a Frobenius element g: r g is conjugate   *)
(* to r g0 (GALOIS_REP_FROBENIUS_CONJUGATE), so z is a root for it too; the  *)
(* first column of P is a column of r g - z with a unit entry. An element s  *)
(* of the decomposition group conjugates g to a Frobenius element of the     *)
(* same place (IS_FROBENIUS_AT_CONJUGATE), which has the same image          *)
(* (GALOIS_REP_FROBENIUS_UNIQUE): r s commutes with r g and keeps the line.  *)
(* The inertia group acts trivially, and every Frobenius element as r g.     *)
(* ------------------------------------------------------------------------- *)

let ML_GALOIS_REP_LINE_AT_OF_UNRAMIFIED = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^2^2) t z v0 m0 g0.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime t /\ local_ring a /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r /\
        galois_rep_unramified_at (subfield_generated k {},k) I
          (general_linear_group a) r t /\
        valuation_lies_over k (v0,m0) t /\
        is_frobenius_at (subfield_generated k {},k) I (v0,m0) t g0 /\
        z IN ring_carrier a /\
        ring_add a (ring_sub a (ring_mul a z z)
                               (ring_mul a (ring_matrix_trace a (r g0)) z))
                   (ring_matrix_det a (r g0)) = ring_0 a /\
        ring_unit a (ring_sub a (ring_matrix_trace a (r g0))
                                (ring_add a z z))
        ==> ml_galois_rep_line_at (subfield_generated k {},k) I a r t z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ml_galois_rep_line_at] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(subfield_generated k {},k) (I:A->A))
        ==> ring_matrix a ((r:(A->A)->R^2^2) s) /\
            ring_unit a (ring_matrix_det a (r s))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g:A->A`) THEN
  SUBGOAL_THEN
   `(g0:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I) /\
    (g:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MLRF_FROBENIUS_IN_GALOIS_GROUP THENL
     [MAP_EVERY EXISTS_TAC [`v0:A->bool`; `m0:A->bool`; `t:num`];
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `t:num`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (a:R ring):(R^2^2)group`;
    `r:(A->A)->R^2^2`; `t:num`; `v0:A->bool`; `m0:A->bool`; `v:A->bool`;
    `m:A->bool`; `g0:A->A`; `g:A->A`] GALOIS_REP_FROBENIUS_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cj"))) THEN
  SUBGOAL_THEN
   `ring_add a (ring_sub a (ring_mul a z z)
        (ring_mul a (ring_matrix_trace a ((r:(A->A)->R^2^2) g)) z))
        (ring_matrix_det a (r g)) = ring_0 a /\
    ring_unit a (ring_sub a (ring_matrix_trace a (r g)) (ring_add a z z))`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "cj" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated k {},k) (I:A->A)`; `a:R ring`;
      `r:(A->A)->R^2^2`; `f:A->A`; `g0:A->A`] MLRLL_REP_CONJUGATE) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE; RING_MATRIX_DET_CONJUGATE];
    REMOVE_THEN "cj" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`a:R ring`; `(r:(A->A)->R^2^2) g`; `z:R`]
    MLRLL_UNIT_COLUMN_MATRIX) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` (X_CHOOSE_THEN `j:num`
   (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)))) THEN
  EXISTS_TAC `P:R^2^2` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:A->A` THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `t:num`; `v:A->bool`; `m:A->bool`; `v:A->bool`;
      `m:A->bool`; `s:A->A`; `g:A->A`; `t:num`]
     IS_FROBENIUS_AT_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (a:R ring):(R^2^2)group`;
      `r:(A->A)->R^2^2`; `t:num`; `v:A->bool`; `m:A->bool`;
      `(s:A->A) o (g:A->A) o inverse s`; `g:A->A`]
     GALOIS_REP_FROBENIUS_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated k {},k) (I:A->A)`; `a:R ring`;
      `r:(A->A)->R^2^2`; `s:A->A`; `g:A->A`] MLRLL_REP_CONJUGATE) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group (a:R ring):(R^2^2)group`;
      `(r:(A->A)->R^2^2) s`; `(r:(A->A)->R^2^2) g`]
     (REWRITE_RULE[group_conjugation] GROUP_CONJUGATION_EQ_SELF)) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`a:R ring`; `(r:(A->A)->R^2^2) g`; `(r:(A->A)->R^2^2) s`; `P:R^2^2`;
      `z:R`; `j:num`] MLRLL_COMMUTING_COLUMN) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`s:A->A`; `x:R^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r:(A->A)->R^2^2) s = ring_matrix_1 a` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `s:A->A`] o
        GEN_REWRITE_RULE I [galois_rep_unramified_at]) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_1] THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE] THEN EXISTS_TAC `ring_0 a:R` THEN
    REWRITE_TAC[RING_0] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:R^2)$i IN ring_carrier a /\ (P:R^2^2)$i$1 IN ring_carrier a`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `ring_vector a (x:R^2)` THEN
        REWRITE_TAC[ring_vector; DIMINDEX_2] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `ring_matrix a (P:R^2^2)` THEN
        REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH]];
      ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO]];
    MAP_EVERY X_GEN_TAC [`s:A->A`; `x:R^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (a:R ring):(R^2^2)group`;
      `r:(A->A)->R^2^2`; `t:num`; `v:A->bool`; `m:A->bool`; `s:A->A`;
      `g:A->A`] GALOIS_REP_FROBENIUS_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`a:R ring`; `(r:(A->A)->R^2^2) g`; `P:R^2^2`; `z:R`; `j:num`]
     MLRLL_EIGEN_COLUMN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Section 4. THE LINE OF A NEWFORM AT A PRIME q THAT DIVIDES ITS LEVEL      *)
(* EXACTLY ONCE, q not the residue characteristic lam.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* At one place (v,m) over q. The theorem MG_G5_ORDQ_SELF gives a DVR b      *)
(* over O (hh : O -> b injective, unit reflecting) and rb over b with the    *)
(* traces of f, a line at (v,m) on whose quotient the Frobenius elements act *)
(* by eb = 1 or -1 = a_q (f), and an inertia element s0 that does not act    *)
(* trivially. The base change of rho to b is residually absolutely           *)
(* irreducible and has the characteristic polynomials of rb at the Frobenius *)
(* elements outside Sp, M and lam, so it is conjugate to rb; rho (s0) is not *)
(* 1; the line is transported (MLPT_LINE_CONJUGATE) and descends to O        *)
(* (MLPT_LINE_VALUATION_DESCENT). The proof of ML_NEWFORM_MULT_LINE          *)
(* (FLT/ml_p_split.ml), with the inertia element of that statement.          *)
(* The ring b of MG_G5_ORDQ_SELF stands on the type of O.                    *)
(* ------------------------------------------------------------------------- *)

let MLRLL_NEWFORM_LINE_PLACE = prove
 (`!(k:A ring) M (f:complex->complex) lam Sp (O:B ring) j
        (iota:complex->B) q v m (rho:(A->A)->B^2^2).
        qbar_setting k /\ ~(M = 0) /\ newform M 2 f /\
        qcoefficient (&1) f 1 = Cx(&1) /\ prime lam /\ FINITE Sp /\
        DVR O /\ maximal_ideal O j /\ adically_complete O j /\
        FINITE(ring_carrier(quotient_ring O j)) /\ ring_char O = 0 /\
        ring_of_num O lam IN j /\
        ring_homomorphism
         (subring_generated complex_ring
           {qcoefficient (&1) f l | prime l /\ ~(l divides M) /\ ~(l IN Sp)},O)
         iota /\
        prime q /\ ~(q = lam) /\ q divides M /\ ~(q EXP 2 divides M) /\
        valuation_lies_over k (v,m) q /\
        galois_rep_adic (subfield_generated k {},k) I O j rho /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          (quotient_ring O j)
          (\sg. ring_matrix_map (ring_coset O j) (rho sg)) /\
        (!l v' m' sg.
            prime l /\ ~(l divides M) /\ ~(l IN Sp) /\ ~(l = lam) /\
            valuation_lies_over k (v',m') l /\
            is_frobenius_at (subfield_generated k {},k) I (v',m') l sg
            ==> ring_matrix_trace O (rho sg) = iota(qcoefficient (&1) f l) /\
                ring_matrix_det O (rho sg) = ring_of_num O l)
        ==> ?(P:B^2^2) ep.
              ((qcoefficient (&1) f q = Cx(&1) /\ ep = ring_1 O) \/
               (qcoefficient (&1) f q = --Cx(&1) /\
                ep = ring_neg O (ring_1 O))) /\
              ring_matrix O P /\ ring_unit O (ring_matrix_det O P) /\
              (!sg. sg IN group_carrier
                           (decomposition_group(subfield_generated k {},k) I
                              (m INTER ring_carrier(ring_of_integers k)))
                    ==> ring_matrix_vector_mul O (rho sg) (lambda i. P$i$1) IN
                        ring_vector_line O (lambda i. P$i$1)) /\
              (!sg x. sg IN group_carrier
                             (inertia_group(subfield_generated k {},k) I
                                (subring_generated k v) m) /\
                      ring_vector O x
                      ==> ((lambda i. ring_sub O
                              (ring_matrix_vector_mul O (rho sg) x$i)
                              (x$i)):B^2) IN
                          ring_vector_line O (lambda i. P$i$1)) /\
              (!sg x. is_frobenius_at (subfield_generated k {},k) I
                        (v,m) q sg /\
                      ring_vector O x
                      ==> ((lambda i. ring_sub O
                              (ring_matrix_vector_mul O (rho sg) x$i)
                              (ring_mul O ep (x$i))):B^2) IN
                          ring_vector_line O (lambda i. P$i$1))`,
  LABEL_TAC "g5" (INST_TYPE [`:A`,`:Q`] MG_G5_ORDQ_SELF) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "trO" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  (* 1 the representation rb over b with its line *)
  REMOVE_THEN "g5" (MP_TAC o SPECL [`k:A ring`; `O:B ring`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`M:num`; `f:complex->complex`; `lam:num`; `Sp:num->bool`;
    `j:B->bool`; `iota:complex->B`; `q:num`; `v:A->bool`; `m:A->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B ring` (X_CHOOSE_THEN `hh:B->B`
   (X_CHOOSE_THEN `jb:B->bool` (X_CHOOSE_THEN `rb:(A->A)->B^2^2`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "trb" o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `rb:(A->A)->B^2^2`)) (concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Pb:B^2^2` (X_CHOOSE_THEN `eb:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "sign") STRIP_ASSUME_TAC)) o
   check (fun th -> is_exists(concl th) &&
                    type_of(fst(dest_exists(concl th))) = `:B^2^2`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s0:A->A` (X_CHOOSE_THEN `x0:B^2`
   STRIP_ASSUME_TAC) o check (is_exists o concl)) THEN
  (* 2 the sign e0 over O with hh e0 = eb *)
  SUBGOAL_THEN
   `?e0. e0 IN ring_carrier O /\ (hh:B->B) e0 = eb /\
         ((qcoefficient (&1) f q = Cx(&1) /\ e0 = ring_1 O) \/
          (qcoefficient (&1) f q = --Cx(&1) /\ e0 = ring_neg O (ring_1 O)))`
  (X_CHOOSE_THEN `e0:B` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (LABEL_TAC "signO")))) THENL
   [USE_THEN "sign" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_1 O:B` THEN
      ASM_REWRITE_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
        `ring_homomorphism(O,b) (hh:B->B)`)];
      EXISTS_TAC `ring_neg O (ring_1 O):B` THEN
      ASM_SIMP_TAC[RING_NEG; RING_1;
        MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
         `ring_homomorphism(O,b) (hh:B->B)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(O,b) (hh:B->B)`)]];
    ALL_TAC] THEN
  (* 3 ring facts *)
  SUBGOAL_THEN
   `PID (O:B ring) /\ local_ring O /\ PID (b:B ring) /\ local_ring b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (O:B ring)`) THEN MP_TAC(ASSUME `DVR (b:B ring)`) THEN
    REWRITE_TAC[DVR] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `noetherian_ring (O:B ring) /\ integral_domain O /\ valuation_ring O /\
    noetherian_ring (b:B ring) /\ integral_domain b /\
    ring_ideal O j /\ proper_ideal O j /\ ring_ideal b jb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; PID_IMP_INTEGRAL_DOMAIN;
                 DVR_IMP_VALUATION_RING; MAXIMAL_IMP_RING_IDEAL;
                 MAXIMAL_IMP_PROPER_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(hh:B->B) e0 IN ring_carrier b` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 4 the homomorphisms *)
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:A->A),
      general_linear_group (O:B ring)) (rho:(A->A)->B^2^2) /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) (I:A->A),
      general_linear_group (b:B ring)) (rb:(A->A)->B^2^2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `galois_rep_adic (subfield_generated k {},k) (I:A->A) (O:B ring) j
          (rho:(A->A)->B^2^2)`;
      UNDISCH_TAC
       `galois_rep_adic (subfield_generated k {},k) (I:A->A) (b:B ring) jb
          (rb:(A->A)->B^2^2)`] THEN
    SIMP_TAC[galois_rep_adic];
    ALL_TAC] THEN
  (* 5 hh maps j into jb; the base change of rho to b is adic *)
  SUBGOAL_THEN `IMAGE (hh:B->B) j SUBSET jb`
  (fun th -> ASSUME_TAC th THEN
     ASSUME_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] th)) THENL
   [MATCH_MP_TAC MLPT_LOCAL_HOMOMORPHISM_IMAGE_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC [`O:B ring`; `b:B ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_adic (subfield_generated k {},k) (I:A->A) (b:B ring) jb
      (\s. ring_matrix_map (hh:B->B) ((rho:(A->A)->B^2^2) s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ADIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`O:B ring`; `j:B->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [galois_rep_adic])
  THEN
  (* 6 the residual representation of the base change is absolutely
       irreducible *)
  SUBGOAL_THEN
   `galois_rep_absolutely_irreducible (subfield_generated k {},k) (I:A->A)
      (quotient_ring (b:B ring) jb)
      (\s. ring_matrix_map (ring_coset b jb)
             (ring_matrix_map (hh:B->B) ((rho:(A->A)->B^2^2) s)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `O:B ring`; `j:B->bool`; `b:B ring`; `jb:B->bool`; `hh:B->B`;
      `rho:(A->A)->B^2^2`]
     GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 7 rb and the base change of rho are conjugate over b *)
  SUBGOAL_THEN
   `galois_rep_equiv (subfield_generated k {},k) (I:A->A) (b:B ring)
      (rb:(A->A)->B^2^2)
      (\s. ring_matrix_map (hh:B->B) ((rho:(A->A)->B^2^2) s))`
  MP_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_SYM THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_REP_ADIC_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND THEN
    MAP_EVERY EXISTS_TAC
     [`jb:B->bool`;
      `lam INSERT ((Sp:num->bool) UNION {d | d divides M})`] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[FINITE_INSERT; FINITE_UNION] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `v':A->bool`; `m':A->bool`; `t:A->A`] THEN
    REWRITE_TAC[IN_INSERT; IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(t:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`]
        MLPT_GALOIS_SUBSETS) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (O:B ring) ((rho:(A->A)->B^2^2) t) /\
      ring_matrix (b:B ring) ((rb:(A->A)->B^2^2) t)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_CHARPOLY_EQ_2 o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`O:B ring`; `b:B ring`; `hh:B->B`;
                   `(rho:(A->A)->B^2^2) t`] RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`O:B ring`; `b:B ring`; `hh:B->B`;
                   `(rho:(A->A)->B^2^2) t`] RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    USE_THEN "trO" (MP_TAC o SPECL
     [`l:num`; `v':A->bool`; `m':A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    USE_THEN "trb" (MP_TAC o SPECL
     [`l:num`; `v':A->bool`; `m':A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
      `ring_homomorphism(O,b) (hh:B->B)`)];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_equiv] THEN BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cj"))) THEN
  (* 8 the inertia element s0 of step 1 does not act trivially by rho *)
  SUBGOAL_THEN
   `(s0:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      MLPT_GALOIS_SUBSETS) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((rho:(A->A)->B^2^2) s0 = ring_matrix_1 O)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "cj" (MP_TAC o SPEC `s0:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_1 (ASSUME
      `ring_homomorphism(O,b) (hh:B->B)`)] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN `(rb:(A->A)->B^2^2) s0 = ring_matrix_1 b` ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group (b:B ring):(B^2^2)group`; `c:B^2^2`;
        `(rb:(A->A)->B^2^2) s0`]
       (REWRITE_RULE[group_conjugation] GROUP_CONJUGATION_EQ_ID)) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ASSUME
       `group_homomorphism
         (galois_group(subfield_generated k {},k) (I:A->A),
          general_linear_group (b:B ring)) (rb:(A->A)->B^2^2)`) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC
     `~(ring_matrix_vector_mul b ((rb:(A->A)->B^2^2) s0) x0 = x0)` THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_1];
    ALL_TAC] THEN
  (* 9 the line of rb transported to the base change of rho *)
  MP_TAC(BETA_RULE(ISPECL
   [`b:B ring`; `c:B^2^2`; `rb:(A->A)->B^2^2`;
    `\s:A->A. ring_matrix_map (hh:B->B) ((rho:(A->A)->B^2^2) s)`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:A->A)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:A->A)
         (subring_generated k v) m)`;
    `{s:A->A | is_frobenius_at (subfield_generated k {},k) I (v,m) q s}`;
    `(hh:B->B) e0`; `Pb:B^2^2`] MLPT_LINE_CONJUGATE)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `b:B ring`; `rb:(A->A)->B^2^2`;
                   `v:A->bool`; `m:A->bool`; `q:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "cj" (MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "cj" (K ALL_TAC) THEN STRIP_TAC] THEN
  (* 10 the descent to O *)
  MP_TAC(BETA_RULE(ISPECL
   [`O:B ring`; `b:B ring`; `hh:B->B`; `rho:(A->A)->B^2^2`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:A->A)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:A->A)
         (subring_generated k v) m)`;
    `{s:A->A | is_frobenius_at (subfield_generated k {},k) I (v,m) q s}`;
    `s0:A->A`; `e0:B`; `ring_matrix_mul (b:B ring) (c:B^2^2) (Pb:B^2^2)`]
   MLPT_LINE_VALUATION_DESCENT)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `O:B ring`; `rho:(A->A)->B^2^2`;
                   `v:A->bool`; `m:A->bool`; `q:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:B^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`P0:B^2^2`; `e0:B`] THEN
  USE_THEN "signO" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[]);;

let MLRLL_CX_ONE_NE_NEG = prove
 (`~(Cx(&1) = --Cx(&1)) /\ ~(--Cx(&1) = Cx(&1))`,
  REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* ML_NEWFORM_LINE_AT: at every place over q, with one sign ep = a_q (f)     *)
(* (the sign of MLRLL_NEWFORM_LINE_PLACE is 1 or -1 as a_q (f) is).          *)
(* ------------------------------------------------------------------------- *)

let ML_NEWFORM_LINE_AT = prove
 (`!(k:A ring) M (f:complex->complex) lam Sp (O:B ring) j
        (iota:complex->B) q (rho:(A->A)->B^2^2).
        qbar_setting k /\ ~(M = 0) /\ newform M 2 f /\
        qcoefficient (&1) f 1 = Cx(&1) /\ prime lam /\ FINITE Sp /\
        DVR O /\ maximal_ideal O j /\ adically_complete O j /\
        FINITE(ring_carrier(quotient_ring O j)) /\ ring_char O = 0 /\
        ring_of_num O lam IN j /\
        ring_homomorphism
         (subring_generated complex_ring
           {qcoefficient (&1) f l | prime l /\ ~(l divides M) /\ ~(l IN Sp)},O)
         iota /\
        prime q /\ ~(q = lam) /\ q divides M /\ ~(q EXP 2 divides M) /\
        galois_rep_adic (subfield_generated k {},k) I O j rho /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          (quotient_ring O j)
          (\sg. ring_matrix_map (ring_coset O j) (rho sg)) /\
        (!l v' m' sg.
            prime l /\ ~(l divides M) /\ ~(l IN Sp) /\ ~(l = lam) /\
            valuation_lies_over k (v',m') l /\
            is_frobenius_at (subfield_generated k {},k) I (v',m') l sg
            ==> ring_matrix_trace O (rho sg) = iota(qcoefficient (&1) f l) /\
                ring_matrix_det O (rho sg) = ring_of_num O l)
        ==> ?ep. ep IN ring_carrier O /\
                 ((qcoefficient (&1) f q = Cx(&1) /\ ep = ring_1 O) \/
                  (qcoefficient (&1) f q = --Cx(&1) /\
                   ep = ring_neg O (ring_1 O))) /\
                 ml_galois_rep_line_at (subfield_generated k {},k) I O rho
                   q ep`,
  let place_tac (v:term) (m:term) : tactic =
    USE_THEN "pl" (MP_TAC o SPECL
     [`k:A ring`; `M:num`; `f:complex->complex`; `lam:num`; `Sp:num->bool`;
      `O:B ring`; `j:B->bool`; `iota:complex->B`; `q:num`; v; m;
      `rho:(A->A)->B^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  LABEL_TAC "pl" MLRLL_NEWFORM_LINE_PLACE THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] MLPT_VALUATION_LIES_OVER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_THEN `m0:A->bool`
    ASSUME_TAC)) THEN
  place_tac `v0:A->bool` `m0:A->bool` THEN
  DISCH_THEN(X_CHOOSE_THEN `P1:B^2^2` (X_CHOOSE_THEN `ep:B`
    (CONJUNCTS_THEN2 (LABEL_TAC "sg") (K ALL_TAC)))) THEN
  EXISTS_TAC `ep:B` THEN
  CONJ_TAC THENL
   [USE_THEN "sg" (DISJ_CASES_THEN (SUBST1_TAC o CONJUNCT2)) THEN
    SIMP_TAC[RING_1; RING_NEG];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "sg" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ml_galois_rep_line_at] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  place_tac `v:A->bool` `m:A->bool` THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B^2^2` (X_CHOOSE_THEN `ep':B`
    (CONJUNCTS_THEN2 (LABEL_TAC "sg'") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ep':B = ep` SUBST_ALL_TAC THENL
   [USE_THEN "sg" (DISJ_CASES_THEN
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "sg'" (DISJ_CASES_THEN
      (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
    ASM_REWRITE_TAC[MLRLL_CX_ONE_NE_NEG];
    ALL_TAC] THEN
  EXISTS_TAC `P:B^2^2` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 5. THE LINE OVER A RING THAT RECEIVES THE HECKE ALGEBRA, FROM ITS *)
(* POINTS.                                                                   *)
(* ========================================================================= *)

(* the conjuncts of a theorem, each labelled (in the order of the labels) *)
let mlrll_label_tac (labs:string list) (th:thm) : tactic =
  MAP_EVERY (fun (s,c) -> LABEL_TAC s c) (zip labs (CONJUNCTS th));;

(* The level N DIV t for a prime t that divides N exactly once. *)

let MLRLL_LEVEL_DIV = prove
 (`!N t M0.
        ~(N = 0) /\ prime t /\ t divides N /\ ~(t EXP 2 divides N)
        ==> ~(N DIV t = 0) /\ (N DIV t) divides N /\ ~(t divides N DIV t) /\
            (!q. prime q /\ q divides N DIV t ==> q divides N) /\
            (M0 divides N /\ ~(t divides M0) ==> M0 divides N DIV t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `L:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0];
    CONV_TAC NUMBER_RULE;
    UNDISCH_TAC `~(t EXP 2 divides t * L)` THEN
    REWRITE_TAC[EXP_2; CONTRAPOS_THM] THEN CONV_TAC NUMBER_RULE;
    GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN CONV_TAC NUMBER_RULE;
    STRIP_TAC THEN
    SUBGOAL_THEN `coprime(M0:num,t)` MP_TAC THENL
     [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    UNDISCH_TAC `M0 divides t * L` THEN CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The representations of the characters of the Hecke algebra of the level   *)
(* N DIV t away from sp, with values in complete discrete valuation rings a  *)
(* of the type X: the text of the antecedent on the points of                *)
(* HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM (FLT/pointdatum.ml) at that          *)
(* algebra, beta-reduced, with the rings b of the representations on the     *)
(* type num->X, where MG_ES0_OF_G1_LEVEL (FLT/mg_es0_of_g1.ml) gives         *)
(* them. Free: k, N, t, sp, p.                                               *)
(* ------------------------------------------------------------------------- *)

let mlrll_es_tm =
 `!(a:X ring) j al cha.
      DVR a /\ maximal_ideal a j /\ adically_complete a j /\
      FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
      ring_of_num a p IN j /\
      ring_homomorphism(gamma0_hecke_algebra (N DIV t) sp,a) cha /\
      (!q. al q = cha(heckerest (N DIV t) (hecke q 2)))
      ==> ?(b:(num->X) ring) hh jb (rb:(A->A)->(num->X)^2^2).
            ring_homomorphism(a,b) hh /\
            (!x. x IN ring_carrier a /\ hh x = ring_0 b ==> x = ring_0 a) /\
            (!x. x IN ring_carrier a /\ ring_unit b (hh x)
                 ==> ring_unit a x) /\
            finite_algebra (a,b) hh /\
            DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
            FINITE(ring_carrier(quotient_ring b jb)) /\ ring_char b = 0 /\
            galois_rep_adic (subfield_generated (k:A ring) {},k) I b jb rb /\
            (!q v m f.
                prime q /\ ~(q divides (N DIV t)) /\ ~(q IN sp) /\
                valuation_lies_over k (v,m) q /\
                is_frobenius_at (subfield_generated k {},k) I (v,m) q f
                ==> ring_matrix_trace b (rb f) = hh(al q) /\
                    ring_matrix_det b (rb f) = ring_of_num b q) /\
            (!q. prime q /\ ~(q divides (N DIV t)) /\ ~(q = p)
                 ==> galois_rep_unramified_at (subfield_generated k {},k) I
                       (general_linear_group b) rb q)`;;

(* ------------------------------------------------------------------------- *)
(* ONE POINT. Tr with residue map pT onto kf receives the Hecke algebra of   *)
(* the level N by pr; rT is adic over Tr with residual representation rbar   *)
(* (absolutely irreducible) and the traces pr (T_q); chx : Tr -> Rx is a     *)
(* point into a complete discrete valuation ring; g0 is a Frobenius element  *)
(* at a place over t and z, z' in Tr are the roots of the characteristic     *)
(* polynomial of rT g0, with z' - z a unit and pT z = z0. If the newform of  *)
(* the point is new at t, its sign at t reduces to z0. Then the base change  *)
(* of rT to Rx has the line at t with the scalar chx z.                      *)
(* ------------------------------------------------------------------------- *)

let mlrll_point_hyps =
 `qbar_setting (k:A ring) /\ prime p /\ FINITE (sp:num->bool) /\ p IN sp /\
  ~(N = 0) /\ (!q. prime q /\ q divides N ==> q IN sp) /\
  residue_map (Tr:E ring,kf:K ring) pT /\
  ring_of_num kf p = ring_0 kf /\
  ring_homomorphism(gamma0_hecke_algebra N sp,Tr)
    (pr:((complex->complex)->complex->complex)->E) /\
  group_homomorphism
   (galois_group(subfield_generated k {},k) I,general_linear_group kf)
   (rbar:(A->A)->K^2^2) /\
  galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
    rbar /\
  galois_rep_adic (subfield_generated k {},k) I Tr
    (ring_kernel (Tr,kf) pT) (rT:(A->A)->E^2^2) /\
  (!sg. sg IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ring_matrix_map pT (rT sg) = rbar sg) /\
  (!q v m sg.
       prime q /\ ~(q IN sp) /\ valuation_lies_over k (v,m) q /\
       is_frobenius_at (subfield_generated k {},k) I (v,m) q sg
       ==> ring_matrix_trace Tr (rT sg) = pr(heckerest N (hecke q 2)) /\
           ring_matrix_det Tr (rT sg) = ring_of_num Tr q) /\
  DVR (Rx:X ring) /\ maximal_ideal Rx Jx /\ adically_complete Rx Jx /\
  FINITE(ring_carrier(quotient_ring Rx Jx)) /\ ring_char Rx = 0 /\
  ring_homomorphism(Tr,Rx) (chx:E->X) /\
  (!x. x IN ring_carrier Tr /\ ring_unit Rx (chx x) ==> ring_unit Tr x) /\
  prime t /\ ~(t = p) /\ t divides N /\ ~(t EXP 2 divides N) /\
  valuation_lies_over k (v0,m0) t /\
  is_frobenius_at (subfield_generated k {},k) I (v0,m0) t g0 /\
  z IN ring_carrier Tr /\ z' IN ring_carrier Tr /\
  ring_add Tr z z' = ring_matrix_trace Tr (rT g0) /\
  ring_mul Tr z z' = ring_matrix_det Tr (rT g0) /\
  ring_unit Tr (ring_sub Tr z' z) /\
  pT z = (z0:K) /\
  (!M0 f0 e.
       M0 divides N /\ newform M0 2 f0 /\
       qcoefficient (&1) f0 1 = Cx(&1) /\
           gamma0_normalized_eigenform M0 2 f0 /\
       ring_monomorphism
        (subring_generated complex_ring
          {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)},
         Rx) e /\
       (!l. prime l /\ ~(l IN sp)
            ==> e(qcoefficient (&1) f0 l) = chx (pr(heckerest N (hecke l 2))))
                /\
       t divides M0
       ==> (qcoefficient (&1) f0 t = Cx(&1) ==> z0 = ring_1 kf) /\
           (qcoefficient (&1) f0 t = --Cx(&1)
            ==> z0 = ring_neg kf (ring_1 kf)))`;;

let mlrll_point_labs =
  ["qs"; "pp"; "fsp"; "psp"; "n0"; "prsp"; "resT"; "pk0"; "prh"; "rbh";
   "rbi"; "adic"; "resid"; "frob"; "dvrR"; "maxR"; "cplR"; "finR"; "chR";
   "chih"; "chiu"; "pt"; "tnp"; "tdiv"; "tsq"; "vl0"; "fr0"; "zc"; "zc'";
   "zsum"; "zprod"; "zun"; "pz"; "sign"; "es"];;

let mlrll_point_tm =
  let con =
   `ml_galois_rep_line_at (subfield_generated (k:A ring) {},k) I (Rx:X ring)
      (\g. ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) g)) t (chx z)` in
  let body =
    mk_imp(list_mk_conj(conjuncts mlrll_point_hyps),con) in
  let fv s = find (fun x -> fst(dest_var x) = s) (frees body) in
  list_mk_forall(map fv
   ["k"; "Tr"; "kf"; "pT"; "pr"; "N"; "sp"; "rbar"; "p"; "rT"; "Rx"; "Jx";
    "chx"; "t"; "z0"; "v0"; "m0"; "g0"; "z"; "z'"],body);;

(* The setup of the proof: the rings, the image of the maximal ideal, p in   *)
(* Jx, the base change of rT to Rx (adic, residually absolutely irreducible) *)
(* and its traces at the Frobenius elements outside sp. The last label, es,  *)
(* is the text mlrll_es_tm, a theorem under the hypotheses (the primes of    *)
(* N DIV t divide N).                                                        *)

let MLRLL_POINT_SETUP_TAC : tactic =
  LABEL_TAC "nfl" (INST_TYPE [`:X`,`:B`] ML_NEWFORM_LINE_AT) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    mlrll_label_tac mlrll_point_labs
     (CONJ th (mlt1_point_from MG_ES0_OF_G1_LEVEL (CONJUNCTS th)
        mlrll_es_tm))) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "resT" (fun th ->
    LABEL_TAC "locT" (MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING th) THEN
    LABEL_TAC "maxT" (MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th) THEN
    LABEL_TAC "pTh" (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
      (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] th)))) THEN
  USE_THEN "maxT" (LABEL_TAC "idT" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  USE_THEN "adic" (LABEL_TAC "rTh" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  USE_THEN "dvrR" (fun th ->
    let th' = GEN_REWRITE_RULE I [DVR] th in
    LABEL_TAC "pidR" (CONJUNCT1 th') THEN
    LABEL_TAC "domR" (MATCH_MP PID_IMP_INTEGRAL_DOMAIN (CONJUNCT1 th')) THEN
    LABEL_TAC "locR" (CONJUNCT1(CONJUNCT2 th'))) THEN
  USE_THEN "maxR" (LABEL_TAC "idR" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `IMAGE (chx:E->X) (ring_kernel (Tr:E ring,kf:K ring) pT) SUBSET Jx`
  (fun th -> LABEL_TAC "img" th THEN
     LABEL_TAC "imgx" (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] th)) THENL
   [MATCH_MP_TAC MLPT_LOCAL_HOMOMORPHISM_IMAGE_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC [`Tr:E ring`; `Rx:X ring`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (Rx:X ring) p IN (Jx:X->bool)`
  (LABEL_TAC "pJ") THENL
   [SUBGOAL_THEN
     `ring_of_num (Rx:X ring) p:X = chx (ring_of_num (Tr:E ring) p)`
    SUBST1_TAC THENL
     [USE_THEN "chih" (fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
      USE_THEN "imgx" MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`Tr:E ring`; `kf:K ring`; `pT:E->K`; `p:num`]
        RESIDUE_MAP_RING_OF_NUM_KERNEL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; DIVIDES_REFL])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_adic (subfield_generated (k:A ring) {},k) I (Rx:X ring) Jx
      (\g. ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) g))`
  (fun th -> LABEL_TAC "adicR" th THEN
     LABEL_TAC "rRh" (CONJUNCT1(GEN_REWRITE_RULE I [galois_rep_adic] th)))
  THENL
   [MATCH_MP_TAC GALOIS_REP_ADIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC
     [`Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) pT`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_absolutely_irreducible (subfield_generated (k:A ring) {},k) I
      (quotient_ring (Rx:X ring) Jx)
      (\g. ring_matrix_map (ring_coset Rx Jx)
             (ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) g)))`
  (LABEL_TAC "irrR") THENL
   [MATCH_MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) pT`;
      `Rx:X ring`; `Jx:X->bool`; `chx:E->X`; `rT:(A->A)->E^2^2`]
     GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE THEN
    EXISTS_TAC `rbar:(A->A)->K^2^2` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* The traces of the point ("frobR"), its newform (M0,f0,e), and the facts   *)
(* of z, z' at the point: "rs", "rp" (their sum and product are the trace    *)
(* and the determinant at g0), "ru" (the difference is a unit), "pne" (the   *)
(* residues differ).                                                         *)

let MLRLL_POINT_FROB_TAC : tactic =
  SUBGOAL_THEN
   `!q v m sg.
        prime q /\ ~(q IN sp) /\ valuation_lies_over (k:A ring) (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q sg
        ==> ring_matrix_trace (Rx:X ring)
              (ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) sg)) =
            chx ((pr:((complex->complex)->complex->complex)->E)
                     (heckerest N (hecke q 2))) /\
            ring_matrix_det Rx (ring_matrix_map chx (rT sg)) =
            ring_of_num Rx q`
  (LABEL_TAC "frobR") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (Tr:E ring) ((rT:(A->A)->E^2^2) sg)`
    (LABEL_TAC "mat") THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group (subfield_generated (k:A ring) {},k) I` THEN
      CONJ_TAC THENL [USE_THEN "rTh" ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MLRF_FROBENIUS_IN_GALOIS_GROUP THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `q:num`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "chih" (fun th -> USE_THEN "mat" (fun mth ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_TRACE_MAP (CONJ th mth);
                  MATCH_MP RING_MATRIX_DET_MAP (CONJ th mth)])) THEN
    USE_THEN "frob" (MP_TAC o SPECL
     [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    USE_THEN "chih" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `Rx:X ring`;
    `(chx:E->X) o (pr:((complex->complex)->complex->complex)->E)`]
   MLPT_POINT_NEWFORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `Tr:E ring` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `f0:complex->complex`
   (X_CHOOSE_THEN `e:complex->X` (mlrll_label_tac
     ["m0d"; "newf"; "a1"; "eig"; "emono"; "eval"])))) THEN
  SUBGOAL_THEN
   `(g0:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  (LABEL_TAC "g0in") THENL
   [MATCH_MP_TAC MLRF_FROBENIUS_IN_GALOIS_GROUP THEN
    MAP_EVERY EXISTS_TAC [`v0:A->bool`; `m0:A->bool`; `t:num`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (Tr:E ring) ((rT:(A->A)->E^2^2) g0)`
  (LABEL_TAC "mat0") THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (k:A ring) {},k) I` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "chih" (fun h -> USE_THEN "zc" (fun zc -> USE_THEN "zc'"
   (fun zc' -> USE_THEN "mat0" (fun mt -> USE_THEN "zsum" (fun zs ->
    USE_THEN "zprod" (fun zp -> USE_THEN "zun" (fun zu ->
     let ad = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_ADD h) (CONJ zc zc')
     and ml = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL h) (CONJ zc zc')
     and sb = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB h) (CONJ zc' zc) in
     LABEL_TAC "czc" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ h zc)) THEN
     LABEL_TAC "czc'" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ h zc'))
     THEN
     LABEL_TAC "rs" (TRANS (MATCH_MP RING_MATRIX_TRACE_MAP (CONJ h mt))
       (TRANS (AP_TERM `chx:E->X` (SYM zs)) ad)) THEN
     LABEL_TAC "rp" (TRANS (MATCH_MP RING_MATRIX_DET_MAP (CONJ h mt))
       (TRANS (AP_TERM `chx:E->X` (SYM zp)) ml)) THEN
     LABEL_TAC "ru" (EQ_MP (AP_TERM `ring_unit (Rx:X ring)` sb)
       (MATCH_MP RING_UNIT_HOMOMORPHIC_IMAGE (CONJ h zu)))))))))) THEN
  SUBGOAL_THEN `~((pT:E->K) z' = pT z)` (LABEL_TAC "pne") THENL
   [DISCH_THEN(LABEL_TAC "eq") THEN USE_THEN "zun" MP_TAC THEN
    MP_TAC(ISPECL [`Tr:E ring`; `kf:K ring`; `pT:E->K`;
                   `ring_sub Tr (z':E) z`] RESIDUE_MAP_UNIT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN
    USE_THEN "pTh" (fun h -> USE_THEN "zc'" (fun a -> USE_THEN "zc" (fun b ->
      SUBST1_TAC(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB h) (CONJ a b)))))
    THEN REMOVE_THEN "eq" SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `Tr:E ring` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* The case where t divides M0: the line of ML_NEWFORM_LINE_AT with the sign *)
(* ep; ep is a root of the characteristic polynomial at g0 ("root"); the     *)
(* sign is the image of u = 1 or -1 of Tr, with residue z0 ("uc", "ue",      *)
(* "up"); u - z' is a unit, so ep - chx z' is one, and ep = chx z.           *)

let MLRLL_POINT_NEW_TAC : tactic =
  SUBGOAL_THEN `~(M0 = 0) /\ ~(t EXP 2 divides M0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "m0d" MP_TAC THEN
      REWRITE_TAC[DIVIDES_ZERO] THEN USE_THEN "n0" ACCEPT_TAC;
      DISCH_TAC THEN USE_THEN "tsq" MP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "nfl" (MP_TAC o SPECL
   [`k:A ring`; `M0:num`; `f0:complex->complex`; `p:num`; `sp:num->bool`;
    `Rx:X ring`; `Jx:X->bool`; `e:complex->X`; `t:num`;
    `\g:A->A. ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) g)`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "emono"
       (ACCEPT_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM);
      MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
      STRIP_TAC THEN
      USE_THEN "frobR" (MP_TAC o SPECL
       [`l:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "eval" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ep:X` (CONJUNCTS_THEN2 (LABEL_TAC "epc")
    (CONJUNCTS_THEN2 (LABEL_TAC "sg") (LABEL_TAC "ln")))) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `Rx:X ring`;
    `\g:A->A. ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) g)`;
    `t:num`; `ep:X`; `v0:A->bool`; `m0:A->bool`; `g0:A->A`]
   MLRLNT_LINE_FROBENIUS_ROOT)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `Tr:E ring` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "rs" (fun th -> USE_THEN "rp" (fun th2 ->
    REWRITE_TAC[th; th2])) THEN
  DISCH_THEN(LABEL_TAC "root") THEN
  SUBGOAL_THEN
   `?u. u IN ring_carrier Tr /\ (chx:E->X) u = ep /\ (pT:E->K) u = z0`
  (X_CHOOSE_THEN `u:E` (mlrll_label_tac ["uc"; "ue"; "up"])) THENL
   [USE_THEN "sign" (MP_TAC o SPECL
     [`M0:num`; `f0:complex->complex`; `e:complex->X`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "sg" (DISJ_CASES_THEN
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_REWRITE_TAC[MLRLL_CX_ONE_NE_NEG] THEN DISCH_TAC THENL
     [EXISTS_TAC `ring_1 Tr:E`; EXISTS_TAC `ring_neg Tr (ring_1 Tr):E`] THEN
    USE_THEN "chih" (fun h -> USE_THEN "pTh" (fun h2 ->
      ASM_SIMP_TAC[RING_1; RING_NEG;
        MATCH_MP RING_HOMOMORPHISM_1 h; MATCH_MP RING_HOMOMORPHISM_1 h2;
        MATCH_MP RING_HOMOMORPHISM_NEG h; MATCH_MP RING_HOMOMORPHISM_NEG h2]));
    ALL_TAC];;

let MLRLL_POINT_NEW2_TAC : tactic =
  SUBGOAL_THEN `ring_unit Tr (ring_sub Tr (u:E) z')` (LABEL_TAC "uu") THENL
   [MP_TAC(ISPECL [`Tr:E ring`; `kf:K ring`; `pT:E->K`;
                   `ring_sub Tr (u:E) z'`] RESIDUE_MAP_UNIT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pTh" (fun h -> USE_THEN "uc" (fun a -> USE_THEN "zc'" (fun b ->
      SUBST1_TAC(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB h) (CONJ a b)))))
    THEN
    USE_THEN "up" SUBST1_TAC THEN USE_THEN "pz" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`kf:K ring`; `(pT:E->K) z`; `(pT:E->K) z'`]
      RING_SUB_EQ_0) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `Tr:E ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pne" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit Rx (ring_sub Rx (ep:X) ((chx:E->X) z'))`
  (LABEL_TAC "eu") THENL
   [USE_THEN "chih" (fun h -> USE_THEN "uu" (fun uu -> USE_THEN "uc"
     (fun a -> USE_THEN "zc'" (fun b ->
       MP_TAC(EQ_MP
        (AP_TERM `ring_unit (Rx:X ring)`
          (MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB h) (CONJ a b)))
        (MATCH_MP RING_UNIT_HOMOMORPHIC_IMAGE (CONJ h uu))))))) THEN
    USE_THEN "ue" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(ep:X) = (chx:E->X) z` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC MLRLL_ROOT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`Rx:X ring`; `(chx:E->X) z'`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "ln" ACCEPT_TAC];;

(* The case where t does not divide M0. First part: the level N DIV t; the   *)
(* character x' of its Hecke algebra with the values e (a_l (f0)) ("xh",     *)
(* "xv": MLPT_POINT_OF_NEWFORM); its representation rb over b ("hhh" ..      *)
(* "unb"); the base change of the point to b is adic and residually          *)
(* absolutely irreducible ("ad2", "r2h", "irr2").                            *)

let MLRLL_POINT_OLD_TAC : tactic =
  MP_TAC(SPECL [`N:num`; `t:num`; `M0:num`] MLRLL_LEVEL_DIV) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(mlrll_label_tac ["l0"; "ldiv"; "tl"; "lpr"; "lm0"]) THEN
  SUBGOAL_THEN `M0 divides N DIV t` (LABEL_TAC "m0l") THENL
   [USE_THEN "lm0" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N DIV t`; `M0:num`; `sp:num->bool`; `Rx:X ring`; `f0:complex->complex`;
    `e:complex->X`] MLPT_POINT_OF_NEWFORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "prsp" MATCH_MP_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "lpr" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "emono"
       (ACCEPT_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':((complex->complex)->complex->complex)->X`
    (CONJUNCTS_THEN2 (LABEL_TAC "xh") (LABEL_TAC "xv"))) THEN
  USE_THEN "es" (MP_TAC o SPECL
   [`Rx:X ring`; `Jx:X->bool`;
    `\q:num. (x':((complex->complex)->complex->complex)->X)
             (heckerest (N DIV t) (hecke q 2))`;
    `x':((complex->complex)->complex->complex)->X`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(num->X) ring` (X_CHOOSE_THEN `hh:X->(num->X)`
   (X_CHOOSE_THEN `jb:(num->X)->bool` (X_CHOOSE_THEN `rb:(A->A)->(num->X)^2^2`
     (mlrll_label_tac
       ["hhh"; "hinj"; "hun"; "hfin"; "dvrb"; "maxb"; "cplb"; "finb";
        "chb"; "adb"; "trb"; "unb"]))))) THEN
  USE_THEN "dvrb" (fun th ->
    let th' = GEN_REWRITE_RULE I [DVR] th in
    LABEL_TAC "locb" (CONJUNCT1(CONJUNCT2 th')) THEN
    LABEL_TAC "noeb" (MATCH_MP PID_IMP_NOETHERIAN_RING (CONJUNCT1 th')))
  THEN
  USE_THEN "maxb" (LABEL_TAC "idb" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `IMAGE (hh:X->(num->X)) Jx SUBSET jb`
  (fun th -> LABEL_TAC "img2" th THEN
     LABEL_TAC "img2x" (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] th)) THENL
   [MATCH_MP_TAC MLPT_LOCAL_HOMOMORPHISM_IMAGE_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC [`Rx:X ring`; `b:(num->X) ring`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `Rx:X ring`;
    `Jx:X->bool`; `b:(num->X) ring`; `jb:(num->X)->bool`; `hh:X->(num->X)`;
    `\g:A->A. ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) g)`]
   GALOIS_REP_ADIC_BASE_CHANGE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "ad2" th THEN
    LABEL_TAC "r2h" (CONJUNCT1(GEN_REWRITE_RULE I [galois_rep_adic] th)))
  THEN
  MP_TAC(BETA_RULE(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `Rx:X ring`;
    `Jx:X->bool`; `b:(num->X) ring`; `jb:(num->X)->bool`; `hh:X->(num->X)`;
    `\g:A->A. ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) g)`]
   GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "irr2");;

(* Second part: rb is conjugate to the base change ("eqv": the same          *)
(* characteristic polynomials at the Frobenius elements outside sp and N),   *)
(* which is then unramified at t ("un2"), and so is the point ("unR").       *)

let MLRLL_POINT_OLD2_TAC : tactic =
  let gal = `galois_group (subfield_generated (k:A ring) {},k) I`
  and rr = `\g:A->A. ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) g)` in
  let repmat_tac : tactic =
    MP_TAC(ISPECL [gal; `Rx:X ring`; rr; `s:A->A`] MLRLNT_REP_MATRIX) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "rRh" ACCEPT_TAC; ALL_TAC] in
  USE_THEN "adb" (LABEL_TAC "rbh2" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  SUBGOAL_THEN
   `galois_rep_equiv (subfield_generated (k:A ring) {},k) I (b:(num->X) ring)
      (rb:(A->A)->(num->X)^2^2)
      (\g. ring_matrix_map (hh:X->(num->X))
             (ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) g)))`
  (LABEL_TAC "eqv") THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_SYM THEN
    CONJ_TAC THENL [USE_THEN "r2h" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC GALOIS_REP_ADIC_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND THEN
    MAP_EVERY EXISTS_TAC
     [`jb:(num->X)->bool`; `(sp:num->bool) UNION {d | d divides N}`] THEN
    BETA_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_SIMP_TAC[FINITE_UNION; FINITE_DIVISORS]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `s:A->A`] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->A) IN group_carrier(galois_group
                    (subfield_generated k {},k) I)` ASSUME_TAC THENL
     [MATCH_MP_TAC MLRF_FROBENIUS_IN_GALOIS_GROUP THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `l:num`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (Rx:X ring)
        (ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) s))`
    (LABEL_TAC "ms") THENL
     [repmat_tac THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix (b:(num->X) ring) ((rb:(A->A)->(num->X)^2^2) s)`
    (LABEL_TAC "mb") THENL
     [MATCH_MP_TAC MLRLNT_REP_MATRIX THEN EXISTS_TAC gal THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(l divides N DIV t)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(l divides N)` THEN REWRITE_TAC[] THEN
      USE_THEN "lpr" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_CHARPOLY_EQ_2 o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `Rx:X ring` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "hhh" (fun h -> USE_THEN "ms" (fun mt ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_TRACE_MAP (CONJ h mt);
                  MATCH_MP RING_MATRIX_DET_MAP (CONJ h mt)])) THEN
    USE_THEN "frobR" (MP_TAC o SPECL
     [`l:num`; `v:A->bool`; `m:A->bool`; `s:A->A`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    USE_THEN "trb" (MP_TAC o SPECL
     [`l:num`; `v:A->bool`; `m:A->bool`; `s:A->A`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    USE_THEN "xv" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "eval" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "hhh" (fun h ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM h]);
    ALL_TAC];;

let MLRLL_SUM_ROOT = RING_RULE
 `!r a b:A.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_add r (ring_sub r (ring_mul r a a)
                                   (ring_mul r (ring_add r a b) a))
                       (ring_mul r a b) = ring_0 r`;;

let MLRLL_SUM_SUB = RING_RULE
 `!r a b:A.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_sub r (ring_add r a b) (ring_add r a a) = ring_sub r b a`;;

let MLRLL_POINT_OLD3_TAC : tactic =
  let gal = `galois_group (subfield_generated (k:A ring) {},k) I`
  and rr = `\g:A->A. ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) g)` in
  SUBGOAL_THEN
   `galois_rep_unramified_at (subfield_generated (k:A ring) {},k) I
      (general_linear_group (b:(num->X) ring))
      (\g. ring_matrix_map (hh:X->(num->X))
             (ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) g))) t`
  (LABEL_TAC "un2") THENL
   [MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_EQUIV THEN
    EXISTS_TAC `rb:(A->A)->(num->X)^2^2` THEN
    CONJ_TAC THENL [USE_THEN "eqv" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "unb" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_unramified_at (subfield_generated (k:A ring) {},k) I
      (general_linear_group (Rx:X ring))
      (\g. ring_matrix_map (chx:E->X) ((rT:(A->A)->E^2^2) g)) t`
  (LABEL_TAC "unR") THENL
   [REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `s:A->A`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`Rx:X ring`; `b:(num->X) ring`; `hh:X->(num->X)`]
      MLRLL_MATRIX_MAP_EQ_1) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MP_TAC(ISPECL [gal; `Rx:X ring`; rr; `s:A->A`] MLRLNT_REP_MATRIX) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [USE_THEN "rRh" ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
        MLPT_GALOIS_SUBSETS) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "un2" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `s:A->A`] o
        GEN_REWRITE_RULE I [galois_rep_unramified_at]) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `Rx:X ring`; rr; `t:num`; `(chx:E->X) z`; `v0:A->bool`;
    `m0:A->bool`; `g0:A->A`] ML_GALOIS_REP_LINE_AT_OF_UNRAMIFIED)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "rs" (fun th -> USE_THEN "rp" (fun th2 ->
    REWRITE_TAC[th; th2])) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC MLRLL_SUM_ROOT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "czc" (fun a -> USE_THEN "czc'" (fun b ->
      REWRITE_TAC[MATCH_MP MLRLL_SUM_SUB (CONJ a b)])) THEN
    USE_THEN "ru" ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* The line at a point.                                                      *)
(* ------------------------------------------------------------------------- *)

let MLRLL_POINT_LINE = prove
 (mlrll_point_tm,
  MLRLL_POINT_SETUP_TAC THEN MLRLL_POINT_FROB_TAC THEN
  ASM_CASES_TAC `(t:num) divides M0` THENL
   [MLRLL_POINT_NEW_TAC THEN MLRLL_POINT_NEW2_TAC;
    MLRLL_POINT_OLD_TAC THEN MLRLL_POINT_OLD2_TAC THEN
    MLRLL_POINT_OLD3_TAC]);;

(* ------------------------------------------------------------------------- *)
(* ML_POINTS_LINE_AT. Four identities on a root z of X^2 - a X + n.          *)
(* ------------------------------------------------------------------------- *)

let MLRLL_RES1 = RING_RULE
 `!r z a n:A.
        z IN ring_carrier r /\ a IN ring_carrier r /\ n IN ring_carrier r /\
        ring_add r (ring_sub r (ring_mul r z z) (ring_mul r a z)) n =
        ring_0 r /\
        z = ring_sub r a z
        ==> ring_mul r z z = n`;;

let MLRLL_RES2 = RING_RULE
 `!r z a:A.
        z IN ring_carrier r /\ a IN ring_carrier r
        ==> a = ring_add r z (ring_sub r a z)`;;

let MLRLL_RES3 = RING_RULE
 `!r z a n:A.
        z IN ring_carrier r /\ a IN ring_carrier r /\ n IN ring_carrier r /\
        ring_add r (ring_sub r (ring_mul r z z) (ring_mul r a z)) n =
        ring_0 r
        ==> n = ring_mul r z (ring_sub r a z)`;;

let MLRLL_RES4 = RING_RULE
 `!r z a n:A.
        z IN ring_carrier r /\ a IN ring_carrier r /\ n IN ring_carrier r /\
        ring_add r (ring_sub r (ring_mul r z z) (ring_mul r a z)) n =
        ring_0 r /\
        ring_sub r a (ring_add r z z) = ring_0 r
        ==> ring_mul r z z = n`;;

let mlrll_points_hyps =
 `qbar_setting (k:A ring) /\ prime p /\ FINITE (sp:num->bool) /\ p IN sp /\
  ~(N = 0) /\ (!q. prime q /\ q divides N ==> q IN sp) /\
  residue_map (Tr:E ring,kf:K ring) pT /\ noetherian_ring Tr /\
  adically_complete Tr (ring_kernel (Tr,kf) pT) /\
  ring_of_num kf p = ring_0 kf /\
  ring_homomorphism(gamma0_hecke_algebra N sp,Tr)
    (pr:((complex->complex)->complex->complex)->E) /\
  group_homomorphism
   (galois_group(subfield_generated k {},k) I,general_linear_group kf)
   (rbar:(A->A)->K^2^2) /\
  galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
    rbar /\
  galois_rep_adic (subfield_generated k {},k) I Tr
    (ring_kernel (Tr,kf) pT) (rT:(A->A)->E^2^2) /\
  galois_rep_det_cyclotomic (subfield_generated k {},k) I Tr
    (ring_kernel (Tr,kf) pT) rT p /\
  (!sg. sg IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ring_matrix_map pT (rT sg) = rbar sg) /\
  (!q v m sg.
       prime q /\ ~(q IN sp) /\ valuation_lies_over k (v,m) q /\
       is_frobenius_at (subfield_generated k {},k) I (v,m) q sg
       ==> ring_matrix_trace Tr (rT sg) = pr(heckerest N (hecke q 2)) /\
           ring_matrix_det Tr (rT sg) = ring_of_num Tr q) /\
  (!i. i < n
       ==> DVR((R:num->X ring) i) /\
           (?J. maximal_ideal (R i) J /\ adically_complete (R i) J /\
                FINITE(ring_carrier(quotient_ring (R i) J))) /\
           ring_char(R i) = 0 /\
           ring_homomorphism(Tr,R i) ((chi:num->E->X) i) /\
           (!x. x IN ring_carrier Tr /\ ring_unit (R i) (chi i x)
                ==> ring_unit Tr x)) /\
  (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
       ==> x = ring_0 Tr) /\
  prime t /\ ~(t = p) /\ t divides N /\ ~(t EXP 2 divides N) /\
  z0 IN ring_carrier kf /\
  ~(ring_mul kf z0 z0 = ring_of_num kf t) /\
  ml_galois_rep_line_at (subfield_generated k {},k) I kf rbar t z0 /\
  (!i M0 f0 e.
       i < n /\ M0 divides N /\ newform M0 2 f0 /\
       qcoefficient (&1) f0 1 = Cx(&1) /\
           gamma0_normalized_eigenform M0 2 f0 /\
       ring_monomorphism
        (subring_generated complex_ring
          {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)},
         R i) e /\
       (!l. prime l /\ ~(l IN sp)
            ==> e(qcoefficient (&1) f0 l) =
                chi i (pr(heckerest N (hecke l 2)))) /\
       t divides M0
       ==> (qcoefficient (&1) f0 t = Cx(&1) ==> z0 = ring_1 kf) /\
           (qcoefficient (&1) f0 t = --Cx(&1)
            ==> z0 = ring_neg kf (ring_1 kf)))`;;

let mlrll_points_labs =
  ["qs"; "pp"; "fsp"; "psp"; "n0"; "prsp"; "resT"; "noeT"; "cplT"; "pk0";
   "prh"; "rbh"; "rbi"; "adic"; "detc"; "resid"; "frob"; "pts0"; "inj";
   "pt"; "tnp"; "tdiv"; "tsq"; "z0k"; "z0t"; "rline"; "sign"];;

let mlrll_points_tm =
  let con =
   `?z. z IN ring_carrier (Tr:E ring) /\ (pT:E->K) z = z0 /\
        ml_galois_rep_line_at (subfield_generated (k:A ring) {},k) I Tr
          (rT:(A->A)->E^2^2) t z` in
  let body =
    mk_imp(list_mk_conj(conjuncts mlrll_points_hyps),con) in
  let fv s = find (fun x -> fst(dest_var x) = s) (frees body) in
  list_mk_forall(map fv
   ["k"; "Tr"; "kf"; "pT"; "pr"; "N"; "sp"; "rbar"; "p"; "rT"; "n"; "R";
    "chi"; "t"; "z0"],body);;

(* The setup: the rings; a place (v0,m0) over t with a Frobenius element g0; *)
(* at every Frobenius element g at t ("frt"): rT g is a matrix of            *)
(* determinant t (the determinant is cyclotomic) and z0 is a root of the     *)
(* reduction of its characteristic polynomial (the residual line).           *)

let MLRLL_POINTS_SETUP_TAC : tactic =
  let gal = `galois_group (subfield_generated (k:A ring) {},k) I` in
  LABEL_TAC "ptl" MLRLL_POINT_LINE THEN
  REPEAT GEN_TAC THEN DISCH_THEN(mlrll_label_tac mlrll_points_labs) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  USE_THEN "resT" (fun th ->
    LABEL_TAC "locT" (MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING th) THEN
    LABEL_TAC "maxT" (MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th) THEN
    LABEL_TAC "pTh" (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
      (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] th)))) THEN
  USE_THEN "adic" (LABEL_TAC "rTh" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:num`] MLPT_VALUATION_LIES_OVER_EXISTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_THEN `m0:A->bool`
    (LABEL_TAC "vl0"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:num`; `v0:A->bool`; `m0:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A->A` (LABEL_TAC "fr0")) THEN
  SUBGOAL_THEN
   `!v m g. valuation_lies_over (k:A ring) (v,m) t /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) t g
            ==> ring_matrix Tr ((rT:(A->A)->E^2^2) g) /\
                ring_matrix_det Tr (rT g) = ring_of_num Tr t /\
                ring_add kf
                 (ring_sub kf (ring_mul kf z0 z0)
                    (ring_mul kf ((pT:E->K) (ring_matrix_trace Tr (rT g)))
                                 z0))
                 (ring_of_num kf t) = ring_0 kf`
  (LABEL_TAC "frt") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:A->A) IN group_carrier(galois_group
                    (subfield_generated k {},k) I)` ASSUME_TAC THENL
     [MATCH_MP_TAC MLRF_FROBENIUS_IN_GALOIS_GROUP THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `t:num`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix (Tr:E ring) ((rT:(A->A)->E^2^2) g)`
    (LABEL_TAC "mg") THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC gal THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_det Tr ((rT:(A->A)->E^2^2) g) = ring_of_num Tr t`
    (LABEL_TAC "dg") THENL
     [MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `ring_kernel (Tr:E ring,kf:K ring) pT`; `p:num`;
        `v:A->bool`; `m:A->bool`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC MLRLNT_ROOTS_OF_UNITY THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC MAXIMAL_IMP_PROPER_IDEAL THEN
        USE_THEN "maxT" ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `kf:K ring`; `rbar:(A->A)->K^2^2`; `t:num`; `z0:K`;
      `v:A->bool`; `m:A->bool`; `g:A->A`] MLRLNT_LINE_FROBENIUS_ROOT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC gal THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "resid" (fun th -> FIRST_ASSUM(fun gin ->
      SUBST1_TAC(SYM(MATCH_MP th gin)))) THEN
    USE_THEN "pTh" (fun h -> USE_THEN "mg" (fun mt ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_TRACE_MAP (CONJ h mt);
                  MATCH_MP RING_MATRIX_DET_MAP (CONJ h mt)])) THEN
    USE_THEN "dg" SUBST1_TAC THEN
    USE_THEN "pTh" (fun h ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM h]) THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* The roots z, z' in Tr of the characteristic polynomial of rT g0, with     *)
(* residues z0 and tr - z0 (two different roots of the reduction: Hensel).   *)

let MLRLL_POINTS_HENSEL_TAC : tactic =
  let tr0 = `ring_matrix_trace Tr ((rT:(A->A)->E^2^2) g0)` in
  let a0 = mk_comb(`pT:E->K`,tr0) in
  USE_THEN "frt" (MP_TAC o SPECL [`v0:A->bool`; `m0:A->bool`; `g0:A->A`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(mlrll_label_tac ["m0g"; "d0g"; "r0g"]) THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(IN):K->(K->bool)->bool`,a0),
                        `ring_carrier (kf:K ring)`))
  (LABEL_TAC "ak") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `Tr:E ring` THEN
    CONJ_TAC THENL
     [USE_THEN "pTh" ACCEPT_TAC; REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Tr:E ring`; `kf:K ring`; `pT:E->K`; tr0; `ring_of_num Tr t:E`; `z0:K`;
    mk_comb(mk_comb(`ring_sub (kf:K ring)`,a0),`z0:K`)]
   RESIDUE_MAP_QUADRATIC_ROOTS_LIFT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_OF_NUM] THEN
    USE_THEN "pTh" (fun h ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM h]) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN USE_THEN "z0t" MP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC MLRLL_RES1 THEN EXISTS_TAC a0 THEN
      REWRITE_TAC[RING_OF_NUM] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC MLRLL_RES2 THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC MLRLL_RES3 THEN REWRITE_TAC[RING_OF_NUM] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:E` (X_CHOOSE_THEN `z':E`
   (mlrll_label_tac ["zc"; "zc'"; "zsum"; "zprod"; "pz"; "pz'"; "zun"])));;

(* The unit condition at every Frobenius element at t ("ung"), and the line  *)
(* at every point with the scalar chi i z ("pts": MLRLL_POINT_LINE).         *)

let MLRLL_POINTS_UNIT_TAC : tactic =
  SUBGOAL_THEN
   `!v m g. valuation_lies_over (k:A ring) (v,m) t /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) t g
            ==> ring_unit Tr
                 (ring_sub Tr (ring_matrix_trace Tr ((rT:(A->A)->E^2^2) g))
                              (ring_add Tr z z))`
  (LABEL_TAC "ung") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "frt" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(mlrll_label_tac ["mg"; "dg"; "rg"]) THEN
    MP_TAC(ISPECL
     [`Tr:E ring`; `kf:K ring`; `pT:E->K`;
      `ring_sub Tr (ring_matrix_trace Tr ((rT:(A->A)->E^2^2) g))
                   (ring_add Tr z z)`] RESIDUE_MAP_UNIT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "resT" ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER] THEN
      MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pTh" (fun h -> USE_THEN "zc" (fun zc ->
      let ad = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_ADD h) (CONJ zc zc) in
      let sb = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB h)
        (CONJ (ISPECL [`Tr:E ring`; `(rT:(A->A)->E^2^2) g`]
                 RING_MATRIX_TRACE_IN_CARRIER)
              (MATCH_MP RING_ADD (CONJ zc zc))) in
      REWRITE_TAC[sb; ad])) THEN
    USE_THEN "pz" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_TAC THEN USE_THEN "z0t" MP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MLRLL_RES4 THEN
    EXISTS_TAC `(pT:E->K) (ring_matrix_trace Tr ((rT:(A->A)->E^2^2) g))` THEN
    REWRITE_TAC[RING_OF_NUM] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `Tr:E ring` THEN
    REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER] THEN USE_THEN "pTh" ACCEPT_TAC;
    ALL_TAC];;

let MLRLL_POINTS_PTS_TAC : tactic =
  SUBGOAL_THEN
   `!i. i < n
        ==> ml_galois_rep_line_at (subfield_generated (k:A ring) {},k) I
              ((R:num->X ring) i)
              (\g. ring_matrix_map ((chi:num->E->X) i)
                                   ((rT:(A->A)->E^2^2) g)) t (chi i z)`
  (LABEL_TAC "pts") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pts0" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dvrR") (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `Jx:X->bool` (mlrll_label_tac ["maxR"; "cplR"; "finR"]))
     (mlrll_label_tac ["chR"; "chih"; "chiu"]))) THEN
    USE_THEN "ptl" (MATCH_MP_TAC o SPECL
     [`k:A ring`; `Tr:E ring`; `kf:K ring`; `pT:E->K`;
      `pr:((complex->complex)->complex->complex)->E`; `N:num`;
      `sp:num->bool`; `rbar:(A->A)->K^2^2`; `p:num`; `rT:(A->A)->E^2^2`;
      `(R:num->X ring) i`; `Jx:X->bool`; `(chi:num->E->X) i`; `t:num`;
      `z0:K`; `v0:A->bool`; `m0:A->bool`; `g0:A->A`; `z:E`; `z':E`]) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "zprod" (fun a -> USE_THEN "d0g" (fun b ->
        ACCEPT_TAC(TRANS a (SYM b))));
      MAP_EVERY X_GEN_TAC
       [`M0:num`; `f0:complex->complex`; `e:complex->X`] THEN
      STRIP_TAC THEN USE_THEN "sign" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`i:num`; `M0:num`; `e:complex->X`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* ML_POINTS_LINE_AT: the line over Tr from the points.                      *)
(* ------------------------------------------------------------------------- *)

let ML_POINTS_LINE_AT = prove
 (mlrll_points_tm,
  MLRLL_POINTS_SETUP_TAC THEN MLRLL_POINTS_HENSEL_TAC THEN
  MLRLL_POINTS_UNIT_TAC THEN MLRLL_POINTS_PTS_TAC THEN
  EXISTS_TAC `z:E` THEN
  CONJ_TAC THENL [USE_THEN "zc" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "pz" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ML_GALOIS_REP_LINE_AT_JOINTLY_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`R:num->X ring`; `chi:num->E->X`; `n:num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pts0" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `t:num`; `v:A->bool`; `m:A->bool`]
      IS_FROBENIUS_AT_EXISTS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ung" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 6. THE STATEMENTS AT THE HECKE DATA. Letters as in                *)
(* ML_RUNG_LN_TSIDE (FLT/ml_aut_rungln_tside.ml): l the coefficient          *)
(* ring, k its residue field; a level N with its local Hecke algebra Th, the *)
(* corner realization, the set LT of primes of line type, the image ring     *)
(* (Ti, sT, eI) with residue map pTi and point piTi, the representation rT   *)
(* over Th. The blocks of hypotheses are those of that theorem: the setting, *)
(* the 47 antecedents of ML_T1_CORNER_RANK_LN, the residue map of the image  *)
(* ring, four clauses of ML_T1_RHO. New: the residual representation r is a  *)
(* homomorphism and absolutely irreducible.                                  *)
(* ========================================================================= *)

let mlrll_outer,mlrll_blocks =
  let (ou,bl,_,_,_,_,_) = mlrlnt_parts in ou,bl;;
let mlrll_ov = mlrsqt_var mlrll_outer;;
let mlrll_setting = el 0 mlrll_blocks
and mlrll_lev = el 1 mlrll_blocks
and mlrll_lev' = el 2 mlrll_blocks
and mlrll_tie = el 0 (el 4 mlrll_blocks)
and mlrll_tie' = el 1 (el 4 mlrll_blocks)
and mlrll_rho = el 5 mlrll_blocks
and mlrll_rho' = el 6 mlrll_blocks
and mlrll_clause13 = el 2 (el 9 mlrll_blocks);;

(* Of the 8 clauses of ML_T1_RHO the four that are used here: adic, the     *)
(* residual representation, the traces and determinants of the Frobenius    *)
(* elements outside sp, the cyclotomic determinant. Not used: unramified    *)
(* outside the level and p, unipotent on inertia, ordinary at p, flat at p. *)
let mlrll_rho4 = map (fun i -> el i mlrll_rho) [0; 1; 2; 4]
and mlrll_rho4' = map (fun i -> el i mlrll_rho') [0; 1; 2; 4];;

(* the type of the rings of the points of the local Hecke algebras over l *)
let mlrll_px_ty = type_subst [`:L`,mlhk_r_ty] mlhk_px_ty;;

let mlrll_res =
 [`group_homomorphism
    (galois_group (subfield_generated (qb:A ring) {},qb) I,
     general_linear_group (k:K ring)) (r:(A->A)->K^2^2)`;
  `galois_rep_absolutely_irreducible (subfield_generated (qb:A ring) {},qb)
     I (k:K ring) (r:(A->A)->K^2^2)`];;

let mlrll_lineat_vars =
  map mlrll_ov
   ["qb"; "k"; "r"; "p"; "l"; "pl"; "N"; "sp"; "theta"; "thetabar"; "l0";
    "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e"; "LT"; "Ti"; "sT"; "eI";
    "pTi"; "piTi"; "rT"] @ [`t:num`];;

let mlrll_lineat_hyps =
  mlrlnt_uniq
   (mlrll_setting @ mlrll_lev @ [mlrll_tie] @ mlrll_rho4 @ mlrll_res @
    [`(t:num) IN (LT:num->bool)`; `~(t:num = p)`;
     `ml_galois_rep_line_at (subfield_generated (qb:A ring) {},qb) I
        (k:K ring) (r:(A->A)->K^2^2) t ((thetabar:num+int->K) (INL t))`]);;

let mlrll_lineat_concl =
  let ti = mlrll_ov "Ti" and st = mlrll_ov "sT" and pti = mlrll_ov "pTi"
  and rt = mlrll_ov "rT" in
  let tyz = hd(snd(dest_type(type_of ti))) in
  let gv = `g:A->A` in
  let ri = mk_abs(gv,list_mk_icomb "ring_matrix_map" [st; mk_comb(rt,gv)]) in
  let zv = mk_var("z",tyz) in
  mk_exists(zv,list_mk_conj
   [list_mk_icomb "IN" [zv; list_mk_icomb "ring_carrier" [ti]];
    mk_eq(mk_comb(pti,zv),`(thetabar:num+int->K) (INL t)`);
    list_mk_icomb "ml_galois_rep_line_at"
     [`(subfield_generated (qb:A ring) {},qb)`; `I:A->A`; ti; ri; `t:num`;
      zv]]);;

let mlrll_lineat_tm =
  list_mk_forall(mlrll_lineat_vars,
    mk_imp(list_mk_conj mlrll_lineat_hyps,mlrll_lineat_concl));;

(* The hypothesis on the primes of line type of the upper level. *)

let mlrll_family =
 `!j. jx <= j /\ j < nl
      ==> (tl:num->num) j IN (LT':num->bool) /\ ~(tl j = p) /\
          (thetabar':num+int->K) (INL (tl j)) = (zl:num->K) j /\
          ml_galois_rep_line_at (subfield_generated (qb:A ring) {},qb) I
            (k:K ring) (r:(A->A)->K^2^2) (tl j) (zl j)`;;

let mlrll_lines_vars =
  map mlrll_ov
   ["qb"; "k"; "r"; "p"; "l"; "pl"; "nl"; "tl"; "zl"; "jx"; "N"; "sp";
    "theta'"; "thetabar'"; "l0"; "eT'"; "bT'"; "n'"; "es'"; "ms'"; "i0'";
    "pik'"; "e'"; "LT'"; "Ti'"; "sT'"; "eI'"; "pTi'"; "piTi'"; "rT'"];;

let mlrll_lines_hyps =
  mlrlnt_uniq
   (mlrll_setting @ mlrll_lev' @ [mlrll_tie'] @ mlrll_rho4' @ mlrll_res @
    [mlrll_family]);;

let mlrll_lines_tm =
  list_mk_forall(mlrll_lines_vars,
    mk_imp(list_mk_conj mlrll_lines_hyps,mlrll_clause13));;

(* ML_RUNG_LN_TSIDE with the clause on the lines discharged. *)

let mlrll_tside_parts =
  let vs,bod = strip_forall(concl ML_RUNG_LN_TSIDE) in
  let hyps,con = dest_imp bod in
  vs,conjuncts hyps,con;;

let mlrll_tside_hyps =
  let _,hyps,_ = mlrll_tside_parts in
  mlrlnt_uniq
   (filter (fun h -> not(aconv h mlrll_clause13)) hyps @ mlrll_res @
    [mlrll_family]);;

let mlrll_tside_tm =
  let vs,_,con = mlrll_tside_parts in
  list_mk_forall(vs,
    mk_imp(list_mk_conj mlrll_tside_hyps,con));;

(* ========================================================================= *)
(* Section 7. THE SIGN AT A POINT THAT IS NEW AT t. A system (M0, f0, e0) of *)
(* a point Ap that has a nonzero class in the span of the corner, t a prime  *)
(* of line type of the level with t dividing M0: the coefficient of f0 at t  *)
(* is 1 or -1 and thetabar (INL t) is its residue. (U_t is that sign on the  *)
(* parabolic classes of the system: MLHK_UQ_SIGN_AT_POINT; an eigenvalue of  *)
(* U_t on the span of the corner is congruent to thetabar (INL t):           *)
(* MLCL_KILL_AT_POINT.) The hypotheses are those of MLCL_UR_SCALAR_AT_POINT  *)
(* (FLT/ml_aut_cornermult_ln.ml) and the proof starts as its proof.          *)
(* ========================================================================= *)

(* If hAp x - hAp c0 is not a unit then x and c0 have the same residue.      *)

let MLRLL_NONUNIT_RESIDUE = prove
 (`!(O:B ring) (kf:K ring) pl (Ap:P ring) hAp x c0.
        residue_map (O,kf) pl /\ ring_homomorphism (O,Ap) hAp /\
        x IN ring_carrier O /\ c0 IN ring_carrier O /\
        ~ring_unit Ap (ring_sub Ap (hAp x) (hAp c0))
        ==> pl x = pl c0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlrll_label_tac ["res"; "hA"; "xc"; "cc"; "nu"]) THEN
  USE_THEN "res" (LABEL_TAC "plh" o
    MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM o CONJUNCT1 o
    GEN_REWRITE_RULE I [residue_map]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  USE_THEN "nu" MP_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "hA" (fun h -> USE_THEN "xc" (fun a -> USE_THEN "cc" (fun b ->
    SUBST1_TAC(SYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB h)
      (CONJ a b)))))) THEN
  MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `O:B ring` THEN
  CONJ_TAC THENL [USE_THEN "hA" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `ring_sub O (x:B) c0`]
    RESIDUE_MAP_UNIT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "plh" (fun h -> USE_THEN "xc" (fun a -> USE_THEN "cc" (fun b ->
    SUBST1_TAC(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB h) (CONJ a b))))) THEN
  MP_TAC(ISPECL [`kf:K ring`; `(pl:B->K) x`; `(pl:B->K) c0`]
    RING_SUB_EQ_0) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O:B ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let mlrll_sign_tm =
  let vs,bod = strip_forall mlcl_scalar_tm in
  list_mk_forall(vs,mk_imp(lhand bod,
   `t divides M0
    ==> (qcoefficient (&1) (f0:complex->complex) t = Cx(&1)
         ==> (thetabar:num+int->K) (INL t) = ring_1 (k:K ring)) /\
        (qcoefficient (&1) f0 t = --Cx(&1)
         ==> thetabar (INL t) = ring_neg k (ring_1 k))`));;

let MLRLL_SIGN_AT_POINT = prove
 (mlrll_sign_tm,
  MLCL_SCALAR_START_TAC THEN MLCL_SCALAR_MID_TAC THEN
  DISCH_THEN(LABEL_TAC "tm") THEN
  MLRK_USE
   ["n0"; "finsp"; "primes"; "frac"; "chA"; "m0"; "nf"; "q1"; "eig"; "mono";
    "eval"; "pt"; "tm"; "tnsq"]
   (fun ths -> MP_TAC(MATCH_MP MLHK_UQ_SIGN_AT_POINT
     (end_itlist CONJ ths))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:P` (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "uin" (el 0 cs) THEN LABEL_TAC "usg" (el 2 cs) THEN
    LABEL_TAC "usc" (last cs))) THEN
  MLRK_USE ["usc"; "z0p"; "z0e"] (fun ths -> LABEL_TAC "uz0"
   (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  SUBGOAL_THEN `~ring_unit (Ap:P ring) (ring_sub Ap u ((hAp:R->P) c0))`
  (LABEL_TAC "ucong") THENL
   [DISCH_TAC THEN USE_THEN "z0n" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "kill" MATCH_MP_TAC THEN EXISTS_TAC `u:P` THEN
    MLRK_USE ["uin"; "z0s"; "uz0"] (fun ths -> REWRITE_TAC ths) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "usg" (DISJ_CASES_THEN
    (CONJUNCTS_THEN2 (LABEL_TAC "aeq") (LABEL_TAC "ueq"))) THEN
  USE_THEN "aeq" (fun th -> REWRITE_TAC[th; MLRLL_CX_ONE_NE_NEG]) THEN
  MLRK_USE ["res"; "hA"; "c0c"; "ucong"; "ueq"; "plhom"; "c0r"] (fun ths ->
    let res = el 0 ths and hA = el 1 ths and c0c = el 2 ths
    and uc = SUBS [el 4 ths] (el 3 ths) and plh = el 5 ths
    and c0r = el 6 ths in
    let one = ISPEC (rand(rand(concl c0c))) RING_1 in
    let ap = rand(rand(rator(concl hA)))
    and kk = rand(rand(rator(concl plh))) in
    let h1 = MATCH_MP RING_HOMOMORPHISM_1 hA
    and p1 = MATCH_MP RING_HOMOMORPHISM_1 plh in
    let conv = RAND_CONV o RAND_CONV o LAND_CONV in
    (fun gl ->
       let xth,uc',px =
         try one,GEN_REWRITE_RULE conv [SYM h1] uc,p1
         with Failure _ ->
           let hn =
             TRANS (MATCH_MP (MATCH_MP RING_HOMOMORPHISM_NEG hA) one)
                   (AP_TERM (list_mk_icomb "ring_neg" [ap]) h1)
           and pn =
             TRANS (MATCH_MP (MATCH_MP RING_HOMOMORPHISM_NEG plh) one)
                   (AP_TERM (list_mk_icomb "ring_neg" [kk]) p1) in
           MATCH_MP RING_NEG one,GEN_REWRITE_RULE conv [SYM hn] uc,pn in
       let th = MATCH_MP MLRLL_NONUNIT_RESIDUE
         (end_itlist CONJ [res; hA; xth; c0c; uc']) in
       ACCEPT_TAC(TRANS (SYM c0r) (TRANS (SYM th) px)) gl)));;

(* ========================================================================= *)
(* Section 8. THE LINE AT ONE PRIME OF LINE TYPE OVER THE IMAGE RING:        *)
(* ML_POINTS_LINE_AT at Tr = Ti, the points of MLCL_IMAGE_POINTS.            *)
(* ========================================================================= *)

(* Tools: the n conjuncts of a right-nested conjunction; a hypothesis of the *)
(* goal by its term; an existential theorem opened at given names.           *)

let mlrll_split_conj (n:int) (th:thm) =
  let rec go n th =
    if n <= 1 then [th] else CONJUNCT1 th :: go (n - 1) (CONJUNCT2 th) in
  go n th;;

let rec MLRLL_CHOOSE (names:string list) (ttac:thm_tactic) : thm_tactic =
  fun th ->
    match names with
      [] -> ttac th
    | s::rest ->
        let v = fst(dest_exists(concl th)) in
        X_CHOOSE_THEN (mk_var(s,type_of v)) (MLRLL_CHOOSE rest ttac) th;;

let mlrll_fv (asl:(string*thm) list) (lab:string) (s:string) =
  find (fun v -> fst(dest_var v) = s) (frees(concl(assoc lab asl)));;

(* The hypotheses as assumptions (in their order, with the labels h0 to h3   *)
(* and h5, h6, ..; the last three, on the prime t, with the labels tin, tnp, *)
(* tline).                                                                   *)

let MLRLL_LINEAT_INTRO_TAC : tactic =
  let n = length mlrll_lineat_hyps in
  let labs = map (fun i -> "h" ^ string_of_int i) ((0--3) @ (5--(n - 3))) @
             ["tin"; "tnp"; "tline"] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
      (zip labs (mlrll_split_conj n th)));;

(* The facts of the level over its image ring, by rules as in the proof of   *)
(* ML_RUNG_LN_TSIDE: the local algebra (ML_T1_RING), the image ring          *)
(* (MLRLNT_IMAGE_RING_CLAUSES), the base change of rT: adic, residual,       *)
(* cyclotomic determinant.                                                   *)

let MLRLL_LINEAT_FACTS_TAC : tactic = fun (asl,w) ->
  let pool0 = map snd asl in
  let ov = mlrll_ov in
  let l = ov "l" and k = ov "k" and pl = ov "pl" and qb = ov "qb"
  and p = ov "p" in
  let th = mlrsqt_th_n and ht = mlrsqt_ht_n and pt = mlrsqt_pt_n in
  let ti = ov "Ti" and st = ov "sT" and pti = ov "pTi" and rt = ov "rT" in
  let use = mlrsqt_use mlrll_outer in
  let hy t = mlrsqt_from_pool pool0 t in
  let qbs = CONJUNCTS(REWRITE_RULE[qbar_setting] (hy (el 0 mlrll_setting))) in
  let coeff = CONJUNCTS(use pool0 ["l",l; "k",k; "pl",pl]
                MLRSQT_COEFF_FACTS) in
  let fld = MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD (el 0 qbs) in
  let pool = fld :: coeff @ qbs @ pool0 in
  let ring = CONJUNCTS(use pool ["O",l] ML_T1_RING) in
  let epi = hy (el 42 mlrll_lev) and tie = hy mlrll_tie in
  let sth = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM epi in
  let irc = CONJUNCTS(use (ring @ pool)
    ["l",l; "k",k; "pl",pl; "a",th; "h",ht; "pa",pt; "b",ti; "f",st;
     "pb",pti] MLRLNT_IMAGE_RING_CLAUSES) in
  let adic = hy (el 0 mlrll_rho) in
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM adic in
  let gg = fst(dest_pair(rand(rator(concl hom)))) in
  let k0,idm =
    let kq = rand(rator(gg)) in fst(dest_pair kq),rand gg in
  let kid = MATCH_MP MLRSQT_KERNEL_IDEAL (el 0 ring)
  and kid' = MATCH_MP MLRSQT_KERNEL_IDEAL (el 0 irc) in
  let jt = rand(concl kid) and ji = rand(concl kid') in
  let kim = mlrlnt_subset_of_eq (use pool
    ["a",th; "b",ti; "k",k; "f",st; "pa",pt; "pb",pti]
    MLRLNT_IMAGE_KERNEL) in
  let adici = mlrsqt_mp [adic; sth; kid; kid'; kim]
    (ISPECL [k0; qb; idm; th; jt; ti; ji; st; rt]
      GALOIS_REP_ADIC_BASE_CHANGE) in
  let resi = mlrlnt_under (hy (el 1 mlrll_rho)) (fun f ha rf ->
    let m = MP (ISPECL [gg; th; rt; f] MLRLNT_REP_MATRIX) (CONJ hom ha) in
    TRANS (MP (ISPECL [th; st; pt; pti; mk_comb(rt,f)]
                MLRLNT_MATRIX_MAP_TIE) (CONJ tie m)) rf) in
  let c10 = mlrsqt_mp (sth :: kim :: hom :: pool)
    (ISPECL [k0; qb; idm; th; jt; ti; ji; st; rt; p]
      GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE) in
  (MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    ["pjh",el 6 ring; "sth",sth; "homT",hom; "resTi",el 0 irc;
     "noeTi",el 3 irc; "cplTi",el 4 irc; "adici",adici; "resi",resi;
     "c10",c10]) (asl,w);;

(* Three small lemmas: a number that is not a unit of a local ring is zero   *)
(* in the residue field; the Hecke operator at a prime outside sp lies in    *)
(* the Hecke algebra; trace and determinant under a ring homomorphism.       *)

let MLRLL_RESIDUE_NUM_ZERO = prove
 (`!(l:L ring) (k:K ring) pl n.
        residue_map (l,k) pl /\ ~ring_unit l (ring_of_num l n)
        ==> ring_of_num k n = ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l,k) (pl:L->K)` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (l,k) (pl:L->K)` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`;
                 `ring_of_num (l:L ring) n`] RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]));;

let MLRLL_TTL_CARRIER = prove
 (`!N (sp:num->bool) q.
        (!r1. prime r1 /\ r1 divides N ==> r1 IN sp) /\
        prime q /\ ~(q IN sp)
        ==> heckerest N (hecke q 2) IN
            ring_carrier (gamma0_hecke_algebra N sp)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `sp:num->bool`; `q:num`] MLT1_TTL_CARRIER) THEN
  ASM_SIMP_TAC[MLT1_TTL]);;

let MLRLL_TRACES_MAP = prove
 (`!(G:B group) (a:T ring) (b:U ring) (f:T->U) (r1:B->T^2^2) g x n.
        ring_homomorphism (a,b) f /\
        group_homomorphism (G,general_linear_group a) r1 /\
        g IN group_carrier G /\
        ring_matrix_trace a (r1 g) = x /\
        ring_matrix_det a (r1 g) = ring_of_num a n
        ==> ring_matrix_trace b (ring_matrix_map f (r1 g)) = f x /\
            ring_matrix_det b (ring_matrix_map f (r1 g)) = ring_of_num b n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((r1:B->T^2^2) g)` ASSUME_TAC THENL
   [MATCH_MP_TAC MLRLNT_REP_MATRIX THEN EXISTS_TAC `G:B group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:T ring`; `b:U ring`; `f:T->U`; `(r1:B->T^2^2) g`]
    RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`a:T ring`; `b:U ring`; `f:T->U`; `(r1:B->T^2^2) g`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]));;

(* A theorem at the letters of the goal (variables by name), its antecedent  *)
(* from the assumptions.                                                     *)

let MLRLL_USE (sub:(string*term) list) (th:thm) (ttac:thm_tactic) : tactic =
  fun (asl,w) ->
    let pool = map snd asl in
    let dflt = freesl (w :: map concl pool) in
    ttac (mlrsqt_use dflt pool sub th) (asl,w);;

(* The arithmetic at t from (LT); the residue of p; the map from the Hecke   *)
(* algebra to the image ring.                                                *)

let MLRLL_LINEAT_ARITH_TAC : tactic = fun (asl,w) ->
  let lab s = assoc s asl in
  let t = mk_var("t",`:num`) in
  let lt = CONJUNCTS(MP (SPEC t (lab "h25")) (lab "tin")) in
  let tpr = el 0 lt and tdv = el 1 lt in
  let z0p = MP (el 4 lt) (lab "tnp") in
  let inl = rand(lhand(rand(concl(el 3 lt)))) in
  let gens = el 1 (CONJUNCTS(ISPECL [mlrll_ov "N"; mlrll_ov "sp"]
                    MLLIFT_GENS)) in
  let z0k = MP (SPEC inl (lab "h12")) (MP (SPEC t gens) (CONJ tpr tdv)) in
  let z0m = SUBS [MATCH_MP RING_POW_2 z0k] z0p in
  let pk0 = MATCH_MP MLRLL_RESIDUE_NUM_ZERO (CONJ (lab "h9") (lab "h21")) in
  let prh = REWRITE_RULE[o_DEF]
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ (lab "pjh") (lab "sth"))) in
  (MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
    ["tpr",tpr; "tdv",tdv; "tsq",el 2 lt; "z0n",el 3 lt; "z0p",z0p;
     "z0k",z0k; "z0m",z0m; "pk0",pk0; "prh",prh]) (asl,w);;

(* The points of the local algebra (np, pa, ha, chi) and those of them that  *)
(* factor through the image ring (n1, fm, chq), jointly injective there.     *)

let MLRLL_LINEAT_POINTS_TAC : tactic =
  MLRLL_USE ["O",mlrll_ov "l"; "kf",mlrll_ov "k"; "M",mlrll_ov "N"]
    GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS
    (MLRLL_CHOOSE ["np"; "pa"; "ha"; "chi"] (LABEL_TAC "pts")) THEN
  MLRLL_USE ["O",mlrll_ov "l"] MLCL_IMAGE_POINTS
    (MLRLL_CHOOSE ["n1"; "fm"; "chq"] (fun th ->
       MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
         (zip ["occ"; "p1"; "p2"; "cond"; "ev"] (CONJUNCTS th))));;

(* ML_POINTS_LINE_AT at the image ring and these points: the instance.       *)

let mlrll_lineat_inst (asl:(string*thm) list) =
  let ov = mlrll_ov and fv = mlrll_fv asl in
  let lab s = concl(assoc s asl) in
  let m = mk_var("m",`:num`) in
  let rr = mk_abs(m,mk_comb(fv "p1" "pa",mk_comb(fv "p1" "fm",m))) in
  let th0 =
    INST_TYPE [mlrll_px_ty,`:X`] ML_POINTS_LINE_AT in
  BETA_RULE(ISPECL
    [ov "qb"; ov "Ti"; ov "k"; ov "pTi"; rand(lab "prh"); ov "N"; ov "sp";
     ov "r"; ov "p"; rand(lab "adici"); fv "p1" "n1"; rr; fv "p1" "chq";
     mk_var("t",`:num`); lhand(lab "z0k")] th0);;

let mlrll_lineat_ant (asl:(string*thm) list) (i:int) =
  el i (conjuncts(lhand(concl(mlrll_lineat_inst asl))));;

(* A clause !i. i < n ==> Q i by parts from a theorem !i. i < n ==> P i.     *)

let mlrll_restrict (pool:thm list) (th:thm) (tm:term) =
  let i,b = dest_forall tm in
  let a,c = dest_imp b in
  let cs = CONJUNCTS(MP (SPEC i th) (ASSUME a)) in
  GEN i (DISCH a (mlrsqt_from_pool (cs @ pool) c));;

(* The traces of the Frobenius elements over the image ring (from those over *)
(* the local algebra, MLRLL_TRACES_MAP), and the clause on the points.       *)

let MLRLL_LINEAT_FROB_TAC : tactic = fun (asl,w) ->
  let lab s = assoc s asl in
  let vs,b = strip_forall(mlrll_lineat_ant asl 16) in
  let ant = lhand b in
  let cs = CONJUNCTS(ASSUME ant) in
  let ttl = MP (SPECL [mlrll_ov "N"; mlrll_ov "sp"; el 0 vs] MLT1_TTL)
               (CONJ (el 0 cs) (el 1 cs)) in
  let tr = SUBS [ttl] (MP (SPECL vs (lab "h53")) (ASSUME ant)) in
  let gin = MATCH_MP MLRF_FROBENIUS_IN_GALOIS_GROUP (el 3 cs) in
  let th = MATCH_MP MLRLL_TRACES_MAP
    (CONJ (lab "sth") (CONJ (lab "homT") (CONJ gin tr))) in
  let frob = GENL vs (DISCH ant th) in
  let pts0 = mlrll_restrict [] (lab "p1") (mlrll_lineat_ant asl 17) in
  (LABEL_TAC "frobTi" frob THEN LABEL_TAC "pts0" pts0) (asl,w);;

(* The sign clause at a point i < n1 with a newform f0 of a level M0 that t  *)
(* divides: the facts of the point fm i, a field of fractions of its ring.   *)

let MLRLL_SIGN_POINT_TAC : tactic = fun (asl,w) ->
  let lab s = assoc s asl in
  let i = lhand(concl(lab "si")) in
  let occi = CONJUNCTS(MP (SPEC i (lab "occ")) (lab "si")) in
  let p1i = CONJUNCTS(MP (SPEC i (lab "p1")) (lab "si")) in
  let dom = MATCH_MP PID_IMP_INTEGRAL_DOMAIN
    (CONJUNCT1(GEN_REWRITE_RULE I [DVR] (el 0 p1i))) in
  (MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["o1"; "o2"] occi @
      zip ["q0"; "q1"; "q2"; "q3"; "q4"; "q5"; "q6"; "q7"; "q8"] p1i) THEN
   MLRLL_CHOOSE ["Fr"; "jf"] (LABEL_TAC "fof")
     (MATCH_MP MLRK_FRACTION_FIELD dom)) (asl,w);;

(* The point occurs in the corner: a nonzero class over the fraction field   *)
(* with the eigenvalues of the point (ML_T1_CORNER_OCC_NONZERO).             *)

let MLRLL_SIGN_NZ_TAC : tactic = fun (asl,w) ->
  let fmi = lhand(concl(assoc "o1" asl)) in
  MLRLL_USE ["O",mlrll_ov "l"; "i",fmi] ML_T1_CORNER_OCC_NONZERO
    (LABEL_TAC "nz" o REWRITE_RULE[IN_ELIM_THM]) (asl,w);;

(* The eigenvalues of the point through the image ring are those of the      *)
(* point fm i of the local algebra; then MLRLL_SIGN_AT_POINT.                *)

let MLRLL_SIGN_END_TAC : tactic = fun (asl,w) ->
  let lab s = assoc s asl in
  let ov = mlrll_ov in
  let i = lhand(concl(lab "si")) in
  let q,b = dest_forall(concl(lab "sev")) in
  let a = ASSUME(lhand b) in
  let car = MP (SPECL [ov "N"; ov "sp"; q] MLRLL_TTL_CARRIER)
               (CONJ (lab "h6") a) in
  let pjc = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ (lab "pjh") car) in
  let evi = MP (SPECL [i; lhand(concl pjc)] (lab "ev"))
               (CONJ (lab "si") pjc) in
  let sev2 = GEN q (DISCH (lhand b) (TRANS (MP (SPEC q (lab "sev")) a) evi)) in
  let pool = sev2 :: map snd asl in
  let dflt = freesl (w :: map concl pool) in
  let th = mlrsqt_use_beta dflt pool
    ["O",ov "l"; "Ap",rand(concl(lab "q0")); "hAp",rand(concl(lab "q3"));
     "c",mk_abs(q,rand(concl evi)); "e0",rand(concl(lab "smono"))]
    MLRLL_SIGN_AT_POINT in
  ACCEPT_TAC (MP th (lab "st")) (asl,w);;

let MLRLL_LINEAT_SIGN_TAC : tactic = fun (asl,w) ->
  (SUBGOAL_THEN (mlrll_lineat_ant asl 26) (LABEL_TAC "signTi") THENL
    [REPEAT GEN_TAC THEN
     DISCH_THEN(fun th -> MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
       (zip ["si"; "sdiv"; "snew"; "sone"; "seig"; "smono"; "sev"; "st"]
            (CONJUNCTS th))) THEN
     MLRLL_SIGN_POINT_TAC THEN MLRLL_SIGN_NZ_TAC THEN MLRLL_SIGN_END_TAC;
     ALL_TAC]) (asl,w);;

let MLRLL_LINEAT_END_TAC : tactic = fun (asl,w) ->
  ACCEPT_TAC (mlrsqt_mp (map snd asl) (mlrll_lineat_inst asl)) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* THE LINE AT ONE PRIME t OF LINE TYPE, OVER THE IMAGE RING OF ONE LEVEL.   *)
(* ------------------------------------------------------------------------- *)

let ML_RUNG_LN_LINE_AT = prove
 (mlrll_lineat_tm,
  MLRLL_LINEAT_INTRO_TAC THEN MLRLL_LINEAT_FACTS_TAC THEN
  MLRLL_LINEAT_ARITH_TAC THEN MLRLL_LINEAT_POINTS_TAC THEN
  MLRLL_LINEAT_FROB_TAC THEN MLRLL_LINEAT_SIGN_TAC THEN
  MLRLL_LINEAT_END_TAC);;

(* ========================================================================= *)
(* Section 9. THE LINES OVER THE UPPER IMAGE RING AT EVERY PRIME OF LINE     *)
(* TYPE OF THE UPPER LEVEL: the theorem of Section 8 at the level N * tl jx  *)
(* and the primes tl j, jx <= j < nl. Then the rung theorem with that clause *)
(* discharged.                                                               *)
(* ========================================================================= *)

(* By rules: for j with jx <= j < nl the hypothesis on the family gives      *)
(* tl j IN LT', tl j <> p, thetabar' (INL (tl j)) = zl j and the line of r   *)
(* at tl j; then ML_RUNG_LN_LINE_AT.                                         *)

let ML_RUNG_LN_LINES =
  let ov = mlrll_ov in
  let hyp_tm = list_mk_conj mlrll_lines_hyps in
  let pool = mlrll_split_conj (length mlrll_lines_hyps) (ASSUME hyp_tm) in
  let hy tm = mlrsqt_from_pool pool tm in
  let j,b = dest_forall mlrll_clause13 in
  let fam = CONJUNCTS(MP (SPEC j (hy mlrll_family)) (ASSUME(lhand b))) in
  let tin = el 0 fam and tnp = el 1 fam and zeq = el 2 fam
  and line = SUBS [SYM(el 2 fam)] (el 3 fam) in
  let tj = lhand(concl tin) and nu = mlrlnt_upt (ov "N") in
  let inst = ISPECL
   ([ov "qb"; ov "k"; ov "r"; ov "p"; ov "l"; ov "pl"; nu; ov "sp"] @
    map ov ["theta'"; "thetabar'"; "l0"; "eT'"; "bT'"; "n'"; "es'"; "ms'";
            "i0'"; "pik'"; "e'"; "LT'"; "Ti'"; "sT'"; "eI'"; "pTi'";
            "piTi'"; "rT'"] @ [tj])
   ML_RUNG_LN_LINE_AT in
  let th1 = mlrsqt_mp (tin :: tnp :: line :: pool) inst in
  let th2 = GEN j (DISCH (lhand b) (SUBS [zeq] th1)) in
  let th = GENL mlrll_lines_vars (DISCH hyp_tm th2) in
  if aconv (concl th) mlrll_lines_tm && hyp th = [] then th
  else failwith "ML_RUNG_LN_LINES";;

(* ------------------------------------------------------------------------- *)
(* THE RUNG OF LINE TYPE WITH THE CLAUSE ON THE LINES DISCHARGED:            *)
(* ML_RUNG_LN_TSIDE, its hypothesis on the lines over the upper image ring   *)
(* from ML_RUNG_LN_LINES.                                                    *)
(* ------------------------------------------------------------------------- *)

let ML_RUNG_LN_TSIDE_LINES =
  let vs,_,_ = mlrll_tside_parts in
  let hyp_tm = list_mk_conj mlrll_tside_hyps in
  let pool = mlrll_split_conj (length mlrll_tside_hyps) (ASSUME hyp_tm) in
  let hy tm = mlrsqt_from_pool pool tm in
  let lines =
    MP (SPECL mlrll_lines_vars ML_RUNG_LN_LINES)
       (hy (list_mk_conj mlrll_lines_hyps)) in
  let th1 = mlrsqt_mp (lines :: pool) (SPECL vs ML_RUNG_LN_TSIDE) in
  let th = GENL vs (DISCH hyp_tm th1) in
  if aconv (concl th) mlrll_tside_tm && hyp th = [] then th
  else failwith "ML_RUNG_LN_TSIDE_LINES";;

the_interface := ml_aut_rungln_lines_saved_interface;;
type_invention_error := ml_aut_rungln_lines_saved_tie;;
