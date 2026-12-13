(* ========================================================================= *)
(* THE LINE AT A PRIME PASSES TO THE TRACE ALGEBRA OF TWO LIFTS.             *)
(*                                                                           *)
(* A representation r of the Galois group in GL_2 of a ring a has the line   *)
(* at the prime t with the scalar z (ml_galois_rep_line_at of FLT/           *)
(* ml_rt_type2.ml) when at every place over t a line of a^2 is stable under  *)
(* the decomposition group, the inertia group acts trivially modulo the line *)
(* and every Frobenius element acts by z modulo the line.                    *)
(*                                                                           *)
(* Part 1 holds the general lemmas on such lines that this file uses, with   *)
(* the names, statements and proofs that they have in FLT/                   *)
(* ml_aut_rungln_lines.ml, ml_aut_rungln_tside.ml, ml_frame_lift2.ml,        *)
(* ml_aut_cornermult_ln.ml and ml_p_refine_trace.ml (files whose needs lines *)
(* bring much more than these lemmas want):                                  *)
(*   ML_GALOIS_REP_LINE_AT_JOINTLY_INJECTIVE  the line from the lines at     *)
(*       jointly injective points into rings of one type;                    *)
(*   ML_GALOIS_REP_LINE_AT_OF_UNRAMIFIED      the line of a representation   *)
(*       unramified at t, for a root z of the characteristic polynomial of   *)
(*       a Frobenius element with tr - 2 z a unit;                           *)
(*   ML_GALOIS_REP_LINE_AT_EQUIV              the line of a conjugate;       *)
(*   MLRLNT_LINE_FROBENIUS_ROOT               the scalar of a line is a root *)
(*       of the characteristic polynomial of every Frobenius element.        *)
(*                                                                           *)
(* Part 2 is new:                                                            *)
(*   RESIDUE_MAP_QUADRATIC_ROOT_LIFT    Hensel's lemma for one root of a     *)
(*       quadratic whose reduction has two roots;                            *)
(*   GALOIS_REP_FROBENIUS_PLACES        a representation has the same        *)
(*       determinant and trace at Frobenius elements of two places over one  *)
(*       prime;                                                              *)
(*   ML_GALOIS_REP_LINE_AT_JOINT_PAIR   the line from the lines of the       *)
(*       images under two jointly injective homomorphisms into rings of two  *)
(*       types;                                                              *)
(*   TRACE_PAIR_ALGEBRA_LINE            a lift over the trace algebra of two *)
(*       lifts (FLT/tracelifts.ml) whose projections are conjugate to        *)
(*       the two lifts has the line at t with a scalar over z0 when the two  *)
(*       lifts have it with scalars over z0 and the residual representation  *)
(*       has, at every place over t, a Frobenius determinant other than      *)
(*       z0^2 (two residual eigenvalues).                                    *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the overloading interface at its end.                                     *)
(* ========================================================================= *)

let tracelifts_line_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* trace_pair_algebra, TRACE_PAIR_ALGEBRA_RING, TRACE_PAIR_ALGEBRA_PROJECTIONS,
   mlxb_label_conjuncts (FLT/tracelifts.ml); RING_ISOMORPHISM_PROD_
   SINGLETON; RING_VECTOR_LINE_COLUMN_2_TRANSFER, RING_VECTOR_LINE_COLUMN_2_
   POINTS, RING_VECTOR_2_UNIMODULAR_COLUMN (FLT/ordinarypoints.ml) *)
needs "FLT/tracelifts_ord.ml";;
type_invention_error := false;;
(* ml_galois_rep_line_at, ML_GALOIS_REP_LINE_AT_BASE_CHANGE *)
needs "FLT/ml_rt_type2.ml";;
type_invention_error := false;;
(* RESIDUE_MAP_QUADRATIC_ROOTS_LIFT *)
needs "FLT/ml_aut_frobidem.ml";;
type_invention_error := true;;

let tracelifts_line_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* PART 1. Lines through a column of a 2 x 2 matrix; the line from the       *)
(* points; the line of an unramified representation; conjugates; the scalar  *)
(* as a root.                                                                *)
(* ========================================================================= *)

(* In a local ring the non-units form an ideal: sums and differences of      *)
(* non-units are non-units, a unit plus or minus a non-unit is a unit.       *)

let MLCL_LOCAL_NONUNITS = prove
 (`!(r:A ring) x y.
        local_ring r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        ~ring_unit r x /\ ~ring_unit r y
        ==> ~ring_unit r (ring_add r x y) /\ ~ring_unit r (ring_sub r x y)`,
  REWRITE_TAC[LOCAL_RING_IDEAL_NONUNITS] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `{x:A | x IN ring_carrier r /\ ~ring_unit r x}`; `x:A`;
    `y:A`] IN_RING_IDEAL_ADD) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `{x:A | x IN ring_carrier r /\ ~ring_unit r x}`; `x:A`;
    `y:A`] IN_RING_IDEAL_SUB) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

let MLRF_FROBENIUS_IN_GALOIS_GROUP = prove
 (`!(k0:A ring) (k:B ring) h v m q f.
        is_frobenius_at (k0,k) h (v,m) q f
        ==> f IN group_carrier(galois_group(k0,k) h)`,
  REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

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

(* ========================================================================= *)
(* THE LINE FROM THE POINTS, for rings of one type. Let Tr be local,         *)
(* chi i : Tr -> R i jointly injective, rT into GL_2(Tr), z in Tr. If every  *)
(* place over t has a Frobenius element g with tr (rT g) - 2 z a unit, and   *)
(* every base change chi i (rT) has the line at t with the scalar chi i z,   *)
(* then rT has the line at t with the scalar z. A column j of rT g - z with  *)
(* a unit entry is the first column of P. At each point it lies on the line  *)
(* of the point (the Frobenius clause at g and the j-th basis vector), so    *)
(* the line conditions for P hold there by the transfer, and over Tr by the  *)
(* descent (the proof of GALOIS_REP_ORDINARY_AT_JOINTLY_INJECTIVE of         *)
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

(* ------------------------------------------------------------------------- *)
(* Conjugate representations: if r2 g = c (r1 g) c^-1 on the Galois group    *)
(* and r1 has the line at t with the scalar z, so has r2 (the matrix c P;    *)
(* the three clauses by RING_VECTOR_LINE_CONJUGATE). The proof is that of    *)
(* GALOIS_REP_ORDINARY_AT_EQUIV (FLT/galrepcond.ml) with the clause on       *)
(* the Frobenius elements added.                                             *)
(* ------------------------------------------------------------------------- *)

let ML_GALOIS_REP_LINE_AT_EQUIV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^2^2) r2 t z.
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        galois_rep_equiv (k,l) h a r1 r2 /\ z IN ring_carrier a /\
        ml_galois_rep_line_at (k,l) h a r1 t z
        ==> ml_galois_rep_line_at (k,l) h a r2 t z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ml_galois_rep_line_at; galois_rep_equiv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c:R^2^2` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_matrix_mul a (c:R^2^2) (P:R^2^2)` THEN
  SUBGOAL_THEN `ring_matrix a (c:R^2^2) /\ ring_unit a (ring_matrix_det a c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:R^2^2) IN group_carrier(general_linear_group a)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gx. gx IN group_carrier(decomposition_group(k,l) h
                (m INTER ring_carrier(ring_of_integers l))) \/
        gx IN group_carrier(inertia_group(k,l) h (subring_generated l v) m) \/
        is_frobenius_at (k:A ring,l:B ring) h (v,m) t gx
        ==> gx IN group_carrier(galois_group(k:A ring,l:B ring) h) /\
            ring_matrix (a:R ring) ((r1:(B->B)->R^2^2) gx)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(TAUT `(p ==> q) /\ (q ==> r) ==> p ==> q /\ r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[is_frobenius_at; decomposition_group; inertia_group] THEN
      SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      DISCH_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_vector a ((lambda i. (P:R^2^2)$i$1):R^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_VECTOR_MATRIX_COLUMN THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_DET_MUL; RING_UNIT_MUL] THEN
  MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `P:R^2^2`; `1`]
    RING_MATRIX_MUL_COLUMN) THEN
  REWRITE_TAC[DIMINDEX_2; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `gx:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r1:(B->B)->R^2^2) gx`;
                   `(r2:(B->B)->R^2^2) gx`; `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `gx:B->B` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r1:(B->B)->R^2^2) gx`;
                   `(r2:(B->B)->R^2^2) gx`; `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `gx:B->B` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r1:(B->B)->R^2^2) gx`;
                   `(r2:(B->B)->R^2^2) gx`; `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `z:R` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A 2 x 2 matrix m such that m - z maps every vector into the line of the   *)
(* first column of an invertible matrix P: z is a root of the characteristic *)
(* polynomial of m.                                                          *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_MATRIX_LINE_ROOT = prove
 (`!(r:A ring) (P:A^2^2) (m:A^2^2) z.
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r m /\ z IN ring_carrier r /\
        (!x:A^2. ring_vector r x
                 ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r m x$i)
                                            (ring_mul r z (x$i))):A^2) IN
                     ring_vector_line r (lambda i. P$i$1))
        ==> ring_add r
              (ring_sub r (ring_mul r z z)
                          (ring_mul r (ring_matrix_trace r m) z))
              (ring_matrix_det r m) = ring_0 r`,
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
  UNDISCH_TAC `ring_unit r (ring_matrix_det r (P:A^2^2))` THEN
  ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2;
               GEN_ALL(DISCH_ALL(CONJUNCT1(UNDISCH(SPEC_ALL
                 RING_MATRIX_TRACE_DET_2))))] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A representation r1 over a ring a with the line at t for the scalar z: at *)
(* every Frobenius element s at a place over t, z is a root of the           *)
(* characteristic polynomial of r1 s.                                        *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_LINE_FROBENIUS_ROOT = prove
 (`!(qb:A ring) (a:R ring) (r1:(A->A)->R^2^2) t z v m s.
        valuation_lies_over qb (v,m) t /\
        ml_galois_rep_line_at (subfield_generated qb {},qb) I a r1 t z /\
        z IN ring_carrier a /\ ring_matrix a (r1 s) /\
        is_frobenius_at (subfield_generated qb {},qb) I (v,m) t s
        ==> ring_add a
              (ring_sub a (ring_mul a z z)
                          (ring_mul a (ring_matrix_trace a (r1 s)) z))
              (ring_matrix_det a (r1 s)) = ring_0 a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ml_galois_rep_line_at (subfield_generated qb {},qb) (I:A->A) (a:R ring)
      (r1:(A->A)->R^2^2) t z` THEN
  REWRITE_TAC[ml_galois_rep_line_at] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MLRLNT_MATRIX_LINE_ROOT THEN EXISTS_TAC `P:R^2^2` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:R^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 2. Roots of quadratics; Frobenius elements at two places; the line   *)
(* for two homomorphisms into rings of two types; the trace algebra.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism carries a root z of X^2 - t X + n to a root of the    *)
(* image polynomial.                                                         *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_QUADRATIC_ROOT = prove
 (`!(a:A ring) (b:B ring) (f:A->B) z t n.
        ring_homomorphism (a,b) f /\ z IN ring_carrier a /\
        t IN ring_carrier a /\ n IN ring_carrier a /\
        ring_add a (ring_sub a (ring_mul a z z) (ring_mul a t z)) n =
        ring_0 a
        ==> ring_add b (ring_sub b (ring_mul b (f z) (f z))
                                   (ring_mul b (f t) (f z))) (f n) =
            ring_0 b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o AP_TERM `f:A->B`)) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 RING_ADD; RING_SUB; RING_MUL]));;

(* ------------------------------------------------------------------------- *)
(* A root z of X^2 - x X + d with d not z^2: the other root x - z is not z,  *)
(* and x is not 2 z.                                                         *)
(* ------------------------------------------------------------------------- *)

let RING_QUADRATIC_ROOT_OTHER = prove
 (`!(k:K ring) z x d.
        z IN ring_carrier k /\ x IN ring_carrier k /\ d IN ring_carrier k /\
        ring_add k (ring_sub k (ring_mul k z z) (ring_mul k x z)) d =
        ring_0 k /\
        ~(d = ring_mul k z z)
        ==> x = ring_add k z (ring_sub k x z) /\
            d = ring_mul k z (ring_sub k x z) /\
            ~(z = ring_sub k x z) /\
            ~(ring_sub k x (ring_add k z z) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [RING_TAC;
    RING_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[] THEN RING_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[] THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Hensel's lemma for one root of a quadratic over a ring that is complete   *)
(* for the kernel of a residue map: a root z0 of the reduction of            *)
(* X^2 - t X + n with n not congruent to z0^2 lifts to a root al, and the    *)
(* other root be = t - al is not congruent to z0                             *)
(* (RESIDUE_MAP_QUADRATIC_ROOTS_LIFT of FLT/ml_aut_frobidem.ml).             *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_MAP_QUADRATIC_ROOT_LIFT = prove
 (`!(a:A ring) (k:K ring) (pa:A->K) t n z0.
        residue_map (a,k) pa /\ adically_complete a (ring_kernel (a,k) pa) /\
        t IN ring_carrier a /\ n IN ring_carrier a /\
        z0 IN ring_carrier k /\
        ring_add k (ring_sub k (ring_mul k z0 z0) (ring_mul k (pa t) z0))
                   (pa n) = ring_0 k /\
        ~(pa n = ring_mul k z0 z0)
        ==> ?al be. al IN ring_carrier a /\ be IN ring_carrier a /\
                    ring_add a al be = t /\ ring_mul a al be = n /\
                    pa al = z0 /\ ~(pa be = z0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (a:A ring,k:K ring) pa` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (a:A ring,k:K ring) pa` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pa:A->K) t IN ring_carrier k /\ pa n IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `a:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `z0:K`; `(pa:A->K) t`; `(pa:A->K) n`]
    RING_QUADRATIC_ROOT_OTHER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`a:A ring`; `k:K ring`; `pa:A->K`; `t:A`; `n:A`; `z0:K`;
    `ring_sub k ((pa:A->K) t) z0`] RESIDUE_MAP_QUADRATIC_ROOTS_LIFT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `al:A` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `be:A` THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius elements at two places over one prime. For a representation r   *)
(* of the Galois group of an algebraic closure of Q over a ring a, places    *)
(* (v0,m0) and (v,m) over the prime t and a Frobenius element f at (v,m):    *)
(* a conjugate of f is a Frobenius element at (v0,m0) (the Galois group is   *)
(* transitive on the places over t: QBAR_VALUATION_SUBRING_TRANSITIVE,       *)
(* IS_FROBENIUS_AT_CONJUGATE), so r has the same determinant and the same    *)
(* trace at some Frobenius element of (v0,m0) as at f.                       *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_FROBENIUS_PLACES = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^2^2) t v0 m0 v m f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime t /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r /\
        valuation_lies_over k (v0,m0) t /\ valuation_lies_over k (v,m) t /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) t f
        ==> ?f0. is_frobenius_at (subfield_generated k {},k) I (v0,m0) t f0 /\
                 ring_matrix_det a (r f0) = ring_matrix_det a (r f) /\
                 ring_matrix_trace a (r f0) = ring_matrix_trace a (r f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLRF_FROBENIUS_IN_GALOIS_GROUP THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `t:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `v0:A->bool`; `m0:A->bool`; `t:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `t:num`; `v:A->bool`; `m:A->bool`;
                 `v0:A->bool`; `m0:A->bool`]
    QBAR_VALUATION_SUBRING_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(s:A->A) o (f:A->A) o inverse s` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `t:num`; `v:A->bool`; `m:A->bool`;
                   `v0:A->bool`; `m0:A->bool`; `s:A->A`; `f:A->A`; `t:num`]
      IS_FROBENIUS_AT_CONJUGATE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated k {},k) (I:A->A)`; `a:R ring`;
    `r:(A->A)->R^2^2`; `s:A->A`; `f:A->A`] MLRLL_REP_CONJUGATE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE; RING_MATRIX_DET_CONJUGATE]);;

(* ------------------------------------------------------------------------- *)
(* The line for two homomorphisms into rings of two types: a representation  *)
(* r over a local ring c whose images under two jointly injective            *)
(* homomorphisms f1, f2 into rings b1, b2 have the line at t with the        *)
(* scalars f1 z and f2 z has the line at t with the scalar z, when every     *)
(* place over t has a Frobenius element s with tr (r s) - 2 z a unit. The    *)
(* two rings are seen on one type of pairs (RING_ISOMORPHISM_PROD_SINGLETON  *)
(* of FLT/tracelifts_ord.ml) and ML_GALOIS_REP_LINE_AT_JOINTLY_              *)
(* INJECTIVE applies to the two points.                                      *)
(* ------------------------------------------------------------------------- *)

let ML_GALOIS_REP_LINE_AT_JOINT_PAIR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (c:C ring) (b1:S ring) (b2:U ring)
    (f1:C->S) (f2:C->U) (r:(B->B)->C^2^2) t z.
        local_ring c /\
        ring_homomorphism (c,b1) f1 /\ ring_homomorphism (c,b2) f2 /\
        (!x. x IN ring_carrier c /\ f1 x = ring_0 b1 /\ f2 x = ring_0 b2
             ==> x = ring_0 c) /\
        group_homomorphism (galois_group (k,l) h,general_linear_group c) r /\
        z IN ring_carrier c /\
        (!v m. valuation_lies_over l (v,m) t
               ==> ?s. is_frobenius_at (k,l) h (v,m) t s /\
                       ring_unit c
                        (ring_sub c (ring_matrix_trace c (r s))
                                    (ring_add c z z))) /\
        ml_galois_rep_line_at (k,l) h b1 (\s. ring_matrix_map f1 (r s)) t
          (f1 z) /\
        ml_galois_rep_line_at (k,l) h b2 (\s. ring_matrix_map f2 (r s)) t
          (f2 z)
        ==> ml_galois_rep_line_at (k,l) h c r t z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["loc"; "h1"; "h2"; "inj"; "hr"; "zc"; "frob"; "l1"; "l2"]) THEN
  MP_TAC(ISPECL [`b1:S ring`; `ring_0 (b2:U ring)`]
    (CONJUNCT1 RING_ISOMORPHISM_PROD_SINGLETON)) THEN
  MP_TAC(ISPECL [`b2:U ring`; `ring_0 (b1:S ring)`]
    (CONJUNCT2 RING_ISOMORPHISM_PROD_SINGLETON)) THEN
  ABBREV_TAC
   `R1 = prod_ring (b1:S ring) (singleton_ring (ring_0 (b2:U ring)))` THEN
  ABBREV_TAC
   `R2 = prod_ring (singleton_ring (ring_0 (b1:S ring))) (b2:U ring)` THEN
  DISCH_THEN(LABEL_TAC "e2" o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(LABEL_TAC "e1" o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_0 (R1:(S#U) ring) = (ring_0 b1,ring_0 b2) /\
    ring_0 (R2:(S#U) ring) = (ring_0 b1,ring_0 b2)`
  (CONJUNCTS_THEN2 (LABEL_TAC "z1") (LABEL_TAC "z2")) THENL
   [MAP_EVERY EXPAND_TAC ["R1"; "R2"] THEN
    REWRITE_TAC[PROD_RING; SINGLETON_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (c:C ring,R1:(S#U) ring)
      (\x. (f1:C->S) x,ring_0 (b2:U ring)) /\
    ring_homomorphism (c,R2:(S#U) ring) (\x. ring_0 (b1:S ring),(f2:C->U) x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THENL
   [SUBGOAL_THEN
     `(\x. (f1:C->S) x,ring_0 (b2:U ring)) = (\x. x,ring_0 b2) o f1 /\
      (\x. ring_0 (b1:S ring),(f2:C->U) x) = (\x. ring_0 b1,x) o f2`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `b1:S ring`; EXISTS_TAC `b2:U ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f1:C->S) z IN ring_carrier b1 /\ (f2:C->U) z IN ring_carrier b2`
  (CONJUNCTS_THEN2 (LABEL_TAC "zb1") (LABEL_TAC "zb2")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ml_galois_rep_line_at (k:A ring,l:B ring) h (R1:(S#U) ring)
      (\s. ring_matrix_map (\x. (f1:C->S) x,ring_0 (b2:U ring))
             ((r:(B->B)->C^2^2) s)) t (f1 z,ring_0 b2) /\
    ml_galois_rep_line_at (k,l) h (R2:(S#U) ring)
      (\s. ring_matrix_map (\x. ring_0 (b1:S ring),(f2:C->U) x) (r s)) t
      (ring_0 b1,f2 z)`
  (CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2")) THENL
   [SUBGOAL_THEN
     `(!m:C^2^2. ring_matrix_map (\x:S. x,ring_0 (b2:U ring))
                   (ring_matrix_map (f1:C->S) m) =
                 ring_matrix_map (\x. f1 x,ring_0 b2) m) /\
      (!m:C^2^2. ring_matrix_map (\x:U. ring_0 (b1:S ring),x)
                   (ring_matrix_map (f2:C->U) m) =
                 ring_matrix_map (\x. ring_0 b1,f2 x) m)`
    (CONJUNCTS_THEN2 (LABEL_TAC "mm1") (LABEL_TAC "mm2")) THENL
     [SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism (galois_group (k:A ring,l:B ring) h,
                          general_linear_group (b1:S ring))
        (\s. ring_matrix_map (f1:C->S) ((r:(B->B)->C^2^2) s)) /\
      group_homomorphism (galois_group (k,l) h,
                          general_linear_group (b2:U ring))
        (\s. ring_matrix_map (f2:C->U) (r s))`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\s. ring_matrix_map (f1:C->S) ((r:(B->B)->C^2^2) s)) =
        ring_matrix_map f1 o r /\
        (\s. ring_matrix_map (f2:C->U) ((r:(B->B)->C^2^2) s)) =
        ring_matrix_map f2 o r`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group (c:C ring):(C^2^2) group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `b1:S ring`; `R1:(S#U) ring`;
        `(\x:S. x,ring_0 (b2:U ring))`;
        `(\s. ring_matrix_map (f1:C->S) ((r:(B->B)->C^2^2) s))`; `t:num`;
        `(f1:C->S) z`] ML_GALOIS_REP_LINE_AT_BASE_CHANGE);
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `b2:U ring`; `R2:(S#U) ring`;
        `(\x:U. ring_0 (b1:S ring),x)`;
        `(\s. ring_matrix_map (f2:C->U) ((r:(B->B)->C^2^2) s))`; `t:num`;
        `(f2:C->U) z`] ML_GALOIS_REP_LINE_AT_BASE_CHANGE)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `c:C ring`;
    `\i:num. if i = 0 then (R1:(S#U) ring) else R2`;
    `\(i:num) (x:C). if i = 0 then ((f1:C->S) x,ring_0 (b2:U ring))
                     else (ring_0 (b1:S ring),(f2:C->U) x)`;
    `2`; `r:(B->B)->C^2^2`; `t:num`; `z:C`]
   ML_GALOIS_REP_LINE_AT_JOINTLY_INJECTIVE) THEN
  REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* THE LINE PASSES TO THE TRACE ALGEBRA OF TWO LIFTS. Over an algebraic      *)
(* closure of Q: let rho be a lift of rb over the trace algebra of two lifts *)
(* rho1, rho2 whose projections are conjugate to rho1 and rho2, and let rho1 *)
(* and rho2 have the line at the prime t with scalars z1, z2 over the same   *)
(* z0 of k. If at every place over t the determinant of rb at a Frobenius    *)
(* element is not z0^2, then rho has the line at t with a scalar over z0.    *)
(* At a Frobenius element f the scalars z1, z2 are roots of the              *)
(* characteristic polynomials of the projections of rho f (MLRLNT_LINE_      *)
(* FROBENIUS_ROOT), whose reduction has the two roots z0 and tr - z0; the    *)
(* root al over z0 of the characteristic polynomial of rho f in the trace    *)
(* algebra (Hensel) projects to z1 and z2, tr (rho f) - 2 al is a unit, and  *)
(* ML_GALOIS_REP_LINE_AT_JOINT_PAIR applies to the two projections.          *)
(* ------------------------------------------------------------------------- *)

let TRACE_PAIR_ALGEBRA_LINE = prove
 (`!(qb:A ring) (l:L ring) (k:K ring) (pl:L->K)
    (b1:S ring) (h1:L->S) (p1:S->K) (b2:U ring) (h2:L->U) (p2:U->K)
    (rb:(A->A)->K^2^2) (rho1:(A->A)->S^2^2) (rho2:(A->A)->U^2^2) rho t
    z1 z2 z0.
     qbar_setting qb /\ prime t /\
     noetherian_ring l /\ residue_map (l,k) pl /\
     adically_complete l (ring_kernel (l,k) pl) /\
     finite_algebra (l,b1) h1 /\ residue_map (b1,k) p1 /\
     (!c. c IN ring_carrier l ==> p1 (h1 c) = pl c) /\
     finite_algebra (l,b2) h2 /\ residue_map (b2,k) p2 /\
     (!c. c IN ring_carrier l ==> p2 (h2 c) = pl c) /\
     (!s. s IN group_carrier (galois_group (subfield_generated qb {},qb) I)
          ==> p1 (ring_matrix_trace b1 (rho1 s)) =
              p2 (ring_matrix_trace b2 (rho2 s))) /\
     group_homomorphism
      (galois_group (subfield_generated qb {},qb) I,general_linear_group b1)
      rho1 /\
     group_homomorphism
      (galois_group (subfield_generated qb {},qb) I,general_linear_group b2)
      rho2 /\
     group_homomorphism
      (galois_group (subfield_generated qb {},qb) I,
       general_linear_group
        (trace_pair_algebra l (galois_group (subfield_generated qb {},qb) I)
           (b1,h1,rho1) (b2,h2,rho2))) rho /\
     (!s. s IN group_carrier (galois_group (subfield_generated qb {},qb) I)
          ==> ring_matrix_map (p1 o FST) (rho s) = rb s) /\
     galois_rep_equiv (subfield_generated qb {},qb) I b1 rho1
       (\s. ring_matrix_map FST (rho s)) /\
     galois_rep_equiv (subfield_generated qb {},qb) I b2 rho2
       (\s. ring_matrix_map SND (rho s)) /\
     z1 IN ring_carrier b1 /\ p1 z1 = z0 /\
     ml_galois_rep_line_at (subfield_generated qb {},qb) I b1 rho1 t z1 /\
     z2 IN ring_carrier b2 /\ p2 z2 = z0 /\
     ml_galois_rep_line_at (subfield_generated qb {},qb) I b2 rho2 t z2 /\
     (!v m f. valuation_lies_over qb (v,m) t /\
              is_frobenius_at (subfield_generated qb {},qb) I (v,m) t f
              ==> ~(ring_matrix_det k (rb f) = ring_mul k z0 z0))
     ==> ?z. z IN ring_carrier
                   (trace_pair_algebra l
                     (galois_group (subfield_generated qb {},qb) I)
                     (b1,h1,rho1) (b2,h2,rho2)) /\
             (p1 o FST) z = z0 /\
             ml_galois_rep_line_at (subfield_generated qb {},qb) I
               (trace_pair_algebra l
                 (galois_group (subfield_generated qb {},qb) I)
                 (b1,h1,rho1) (b2,h2,rho2)) rho t z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "pt"; "noe"; "resl"; "cpl"; "f1"; "res1"; "v1"; "f2"; "res2"; "v2";
    "trq"; "hr1"; "hr2"; "hr"; "lr"; "eq1"; "eq2"; "zb1"; "zr1"; "l1"; "zb2";
    "zr2"; "l2"; "two"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `k:K ring`; `pl:L->K`; `b1:S ring`; `h1:L->S`; `p1:S->K`;
    `rho1:(A->A)->S^2^2`; `b2:U ring`; `h2:L->U`; `p2:U->K`;
    `rho2:(A->A)->U^2^2`] TRACE_PAIR_ALGEBRA_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `galois_group (subfield_generated (qb:A ring) {},qb) I`;
    `b1:S ring`; `h1:L->S`; `rho1:(A->A)->S^2^2`; `b2:U ring`; `h2:L->U`;
    `rho2:(A->A)->U^2^2`] TRACE_PAIR_ALGEBRA_PROJECTIONS) THEN
  ABBREV_TAC
   `P = trace_pair_algebra (l:L ring)
          (galois_group (subfield_generated (qb:A ring) {},qb) I)
          (b1:S ring,h1:L->S,rho1:(A->A)->S^2^2)
          (b2:U ring,h2:L->U,rho2:(A->A)->U^2^2)` THEN
  DISCH_THEN(mlxb_label_conjuncts ["hf1"; "hf2"; "inj"]) THEN
  DISCH_THEN(mlxb_label_conjuncts ["pcar"; "pfa"; "pna"; "pres"; "pcpl"]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (b1:S ring,k:K ring) p1 /\
    ring_homomorphism (b2:U ring,k) p2 /\
    ring_homomorphism (P:(S#U) ring,k) ((p1:S->K) o FST) /\
    IMAGE ((p1:S->K) o FST) (ring_carrier (P:(S#U) ring)) = ring_carrier k`
  (mlxb_label_conjuncts ["hp1"; "hp2"; "hpp"; "surj"]) THENL
   [USE_THEN "res1" MP_TAC THEN USE_THEN "res2" MP_TAC THEN
    USE_THEN "pres" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  USE_THEN "pres" (LABEL_TAC "locp" o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING) THEN
  SUBGOAL_THEN `(z0:K) IN ring_carrier k` (LABEL_TAC "z0k") THENL
   [USE_THEN "zr1" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `b1:S ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ml_galois_rep_line_at (subfield_generated qb {},qb) I (b1:S ring)
      (\s. ring_matrix_map FST ((rho:(A->A)->(S#U)^2^2) s)) t z1 /\
    ml_galois_rep_line_at (subfield_generated qb {},qb) I (b2:U ring)
      (\s. ring_matrix_map SND (rho s)) t z2`
  (CONJUNCTS_THEN2 (LABEL_TAC "lf1") (LABEL_TAC "lf2")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC ML_GALOIS_REP_LINE_AT_EQUIV THENL
     [EXISTS_TAC `rho1:(A->A)->S^2^2`; EXISTS_TAC `rho2:(A->A)->U^2^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the facts at a Frobenius element *)
  SUBGOAL_THEN
   `!v m f.
       valuation_lies_over (qb:A ring) (v,m) t /\
       is_frobenius_at (subfield_generated qb {},qb) I (v,m) t f
       ==> ring_add k
             (ring_sub k (ring_mul k z0 z0)
                (ring_mul k
                   (((p1:S->K) o FST)
                      (ring_matrix_trace (P:(S#U) ring)
                         ((rho:(A->A)->(S#U)^2^2) f))) z0))
             ((p1 o FST) (ring_matrix_det P (rho f))) = ring_0 k /\
           ~((p1 o FST) (ring_matrix_det P (rho f)) = ring_mul k z0 z0) /\
           ring_add b1
             (ring_sub b1 (ring_mul b1 z1 z1)
                (ring_mul b1 (FST (ring_matrix_trace P (rho f))) z1))
             (FST (ring_matrix_det P (rho f))) = ring_0 b1 /\
           ring_add b2
             (ring_sub b2 (ring_mul b2 z2 z2)
                (ring_mul b2 (SND (ring_matrix_trace P (rho f))) z2))
             (SND (ring_matrix_det P (rho f))) = ring_0 b2`
  (LABEL_TAC "root") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:A->A) IN group_carrier
        (galois_group (subfield_generated (qb:A ring) {},qb) I)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MLRF_FROBENIUS_IN_GALOIS_GROUP THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `t:num`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (P:(S#U) ring) ((rho:(A->A)->(S#U)^2^2) f)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix b1 (ring_matrix_map FST ((rho:(A->A)->(S#U)^2^2) f)) /\
      ring_matrix b2 (ring_matrix_map SND (rho f)) /\
      ring_matrix_trace b1 (ring_matrix_map FST (rho f)) =
      FST (ring_matrix_trace (P:(S#U) ring) (rho f)) /\
      ring_matrix_det b1 (ring_matrix_map FST (rho f)) =
      FST (ring_matrix_det P (rho f)) /\
      ring_matrix_trace b2 (ring_matrix_map SND (rho f)) =
      SND (ring_matrix_trace P (rho f)) /\
      ring_matrix_det b2 (ring_matrix_map SND (rho f)) =
      SND (ring_matrix_det P (rho f)) /\
      ring_matrix_trace k (ring_matrix_map ((p1:S->K) o FST) (rho f)) =
      (p1 o FST) (ring_matrix_trace P (rho f)) /\
      ring_matrix_det k (ring_matrix_map ((p1:S->K) o FST) (rho f)) =
      (p1 o FST) (ring_matrix_det P (rho f))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `P:(S#U) ring`;
        MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `P:(S#U) ring`;
        MATCH_MP_TAC RING_MATRIX_TRACE_MAP;
        MATCH_MP_TAC RING_MATRIX_DET_MAP;
        MATCH_MP_TAC RING_MATRIX_TRACE_MAP;
        MATCH_MP_TAC RING_MATRIX_DET_MAP;
        MATCH_MP_TAC RING_MATRIX_TRACE_MAP;
        MATCH_MP_TAC RING_MATRIX_DET_MAP] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add b1
        (ring_sub b1 (ring_mul b1 z1 z1)
           (ring_mul b1
              (FST (ring_matrix_trace (P:(S#U) ring)
                      ((rho:(A->A)->(S#U)^2^2) f))) z1))
        (FST (ring_matrix_det P (rho f))) = ring_0 b1 /\
      ring_add b2
        (ring_sub b2 (ring_mul b2 z2 z2)
           (ring_mul b2 (SND (ring_matrix_trace P (rho f))) z2))
        (SND (ring_matrix_det P (rho f))) = ring_0 b2`
    (CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "r2")) THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`qb:A ring`; `b1:S ring`;
          `\s. ring_matrix_map FST ((rho:(A->A)->(S#U)^2^2) s):S^2^2`;
          `t:num`; `z1:S`; `v:A->bool`; `m:A->bool`; `f:A->A`]
         MLRLNT_LINE_FROBENIUS_ROOT);
        MP_TAC(ISPECL
         [`qb:A ring`; `b2:U ring`;
          `\s. ring_matrix_map SND ((rho:(A->A)->(S#U)^2^2) s):U^2^2`;
          `t:num`; `z2:U`; `v:A->bool`; `m:A->bool`; `f:A->A`]
         MLRLNT_LINE_FROBENIUS_ROOT)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "r1" (fun th -> USE_THEN "r2" (fun th' ->
      REWRITE_TAC[th; th'])) THEN
    SUBGOAL_THEN
     `((p1:S->K) o FST) (ring_matrix_det (P:(S#U) ring)
        ((rho:(A->A)->(S#U)^2^2) f)) =
      ring_matrix_det k ((rb:(A->A)->K^2^2) f) /\
      (p1 o FST) (ring_matrix_trace P (rho f)) = ring_matrix_trace k (rb f)`
    (CONJUNCTS_THEN2 (LABEL_TAC "dk") (LABEL_TAC "tk")) THENL
     [USE_THEN "lr" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
       `(f:A->A) IN group_carrier
          (galois_group (subfield_generated (qb:A ring) {},qb) I)`))]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      USE_THEN "dk" SUBST1_TAC THEN USE_THEN "two" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[]] THEN
    USE_THEN "zr1" (SUBST1_TAC o SYM) THEN REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_QUADRATIC_ROOT THEN
    EXISTS_TAC `b1:S ring` THEN
    USE_THEN "r1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "hp1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "zb1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pcar" (fun th -> SIMP_TAC[th; RING_MATRIX_TRACE_IN_CARRIER;
                                         RING_MATRIX_DET]);
    ALL_TAC] THEN
  ASM_CASES_TAC `?v m. valuation_lies_over (qb:A ring) (v:A->bool,m) t` THENL
   [ALL_TAC;
    USE_THEN "surj"
     (MP_TAC o SPEC `z0:K` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    USE_THEN "z0k" (fun th -> REWRITE_TAC[th; IN_IMAGE]) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:S#U` (CONJUNCTS_THEN2
      (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    EXISTS_TAC `z:S#U` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[ml_galois_rep_line_at] THEN
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    FIRST_ASSUM ACCEPT_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_THEN `m0:A->bool`
    (LABEL_TAC "pl0")) o check (is_exists o concl)) THEN
  MP_TAC(ISPECL [`qb:A ring`; `t:num`; `v0:A->bool`; `m0:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A->A` (LABEL_TAC "fr0")) THEN
  USE_THEN "root" (MP_TAC o SPECL [`v0:A->bool`; `m0:A->bool`; `g0:A->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(mlxb_label_conjuncts ["rk0"; "ne0"; "rt1"; "rt2"]) THEN
  MP_TAC(ISPECL
   [`P:(S#U) ring`; `k:K ring`; `(p1:S->K) o (FST:S#U->S)`;
    `ring_matrix_trace (P:(S#U) ring) ((rho:(A->A)->(S#U)^2^2) g0)`;
    `ring_matrix_det (P:(S#U) ring) ((rho:(A->A)->(S#U)^2^2) g0)`; `z0:K`]
   RESIDUE_MAP_QUADRATIC_ROOT_LIFT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:S#U` (X_CHOOSE_THEN `be:S#U`
   (mlxb_label_conjuncts ["alp"; "bep"; "sum"; "prd"; "alr"; "ber"]))) THEN
  USE_THEN "pcar" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `(al:S#U) IN ring_carrier P`)) THEN
    MP_TAC(MATCH_MP th (ASSUME `(be:S#U) IN ring_carrier P`))) THEN
  DISCH_THEN(mlxb_label_conjuncts ["be1"; "be2"; "be12"]) THEN
  DISCH_THEN(mlxb_label_conjuncts ["al1"; "al2"; "al12"]) THEN
  SUBGOAL_THEN
   `~((p1:S->K) (FST (be:S#U)) = z0) /\ ~((p2:U->K) (SND be) = z0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "nb1") (LABEL_TAC "nb2")) THENL
   [USE_THEN "be12" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ber" MP_TAC THEN SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `z1 = FST (al:S#U) /\ z2 = SND al`
  (CONJUNCTS_THEN2 (LABEL_TAC "zf1") (LABEL_TAC "zf2")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MLRLL_ROOT_UNIQUE THENL
     [MAP_EVERY EXISTS_TAC [`b1:S ring`; `FST (be:S#U)`] THEN
      USE_THEN "hf1" (fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_ADD th);
                     GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
      MP_TAC(ISPECL [`b1:S ring`; `k:K ring`; `p1:S->K`;
                     `ring_sub b1 z1 (FST (be:S#U))`] RESIDUE_MAP_UNIT) THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "hp1" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
      MP_TAC(ISPECL [`k:K ring`; `z0:K`; `(p1:S->K) (FST (be:S#U))`]
        RING_SUB_EQ_0) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `b1:S ring` THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN USE_THEN "nb1" MP_TAC THEN MESON_TAC[]];
      MAP_EVERY EXISTS_TAC [`b2:U ring`; `SND (be:S#U)`] THEN
      USE_THEN "hf2" (fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_ADD th);
                     GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
      MP_TAC(ISPECL [`b2:U ring`; `k:K ring`; `p2:U->K`;
                     `ring_sub b2 z2 (SND (be:S#U))`] RESIDUE_MAP_UNIT) THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "hp2" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
      MP_TAC(ISPECL [`k:K ring`; `z0:K`; `(p1:S->K) (FST (be:S#U))`]
        RING_SUB_EQ_0) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `b1:S ring` THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN USE_THEN "nb1" MP_TAC THEN MESON_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC `al:S#U` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ML_GALOIS_REP_LINE_AT_JOINT_PAIR THEN
  MAP_EVERY EXISTS_TAC
   [`b1:S ring`; `b2:U ring`; `FST:S#U->S`; `SND:S#U->U`] THEN
  USE_THEN "zf1" (SUBST1_TAC o SYM) THEN
  USE_THEN "zf2" (SUBST1_TAC o SYM) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `t:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "root" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `s:A->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJUNCT1 th) THEN MP_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`P:(S#U) ring`; `k:K ring`; `(p1:S->K) o (FST:S#U->S)`;
    `ring_sub (P:(S#U) ring)
       (ring_matrix_trace P ((rho:(A->A)->(S#U)^2^2) s))
       (ring_add P al al)`] RESIDUE_MAP_UNIT) THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MATRIX_TRACE_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "hpp" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_ADD th;
                 RING_ADD; RING_MATRIX_TRACE_IN_CARRIER]) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `z0:K`;
    `((p1:S->K) o FST)
       (ring_matrix_trace (P:(S#U) ring) ((rho:(A->A)->(S#U)^2^2) s))`;
    `((p1:S->K) o FST)
       (ring_matrix_det (P:(S#U) ring) ((rho:(A->A)->(S#U)^2^2) s))`]
   RING_QUADRATIC_ROOT_OTHER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `P:(S#U) ring` THEN
    ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[]]);;

the_interface := tracelifts_line_saved_interface;;
type_invention_error := tracelifts_line_saved_tie;;
