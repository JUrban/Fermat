(* ========================================================================= *)
(* Local conditions IV: ordinariness of a 2 x 2 representation over a local  *)
(* ring from that of its base changes along jointly injective ring           *)
(* homomorphisms, in galois_rep_ordinary_at. Generic; the file needs         *)
(* FLT/galrepcond.ml.                                                        *)
(*                                                                           *)
(*   RING_VECTOR_2_UNIMODULAR_COLUMN, RING_VECTOR_LINE_COLUMN_2_TRANSFER,    *)
(*   RING_VECTOR_LINE_COLUMN_2_POINTS and                                    *)
(*   RING_MATRIX_SUB_1_COLUMN_IN_LINE_2: lines through a column, their       *)
(*   transfer and their descent.                                             *)
(*                                                                           *)
(*   GALOIS_REP_ORDINARY_AT_JOINTLY_INJECTIVE,                               *)
(*   GALOIS_REP_DET_CYCLOTOMIC_INERTIA_RESIDUAL_NE_1 and                     *)
(*   GALOIS_REP_ORDINARY_AT_POINTS_CYCLOTOMIC: ordinary from the points.     *)
(* ========================================================================= *)

needs "FLT/galrepcond.ml";;

(* ------------------------------------------------------------------------- *)
(* Lines through a column (2 x 2, for the descent of ordinary lines).        *)
(* RING_VECTOR_2_UNIMODULAR_COLUMN: a vector of a^2 with a unit entry is the *)
(* first column of a matrix with unit determinant (ring_mat2).               *)
(* RING_VECTOR_LINE_COLUMN_2_TRANSFER: if the first column of Q is c times   *)
(* that of P (both of unit determinant), a line of P's column that m         *)
(* stabilises, or on whose quotient m acts by z, gives the same for Q: the   *)
(* conditions are polynomial in the column (RING_VECTOR_LINE_COLUMN_2_STABLE *)
(* and _SUB_SCALAR), the stability quadratic and the quotient conditions     *)
(* linear, and RING_TAC scales them by c^2 and c.                            *)
(* RING_VECTOR_LINE_COLUMN_2_POINTS: these conditions descend along jointly  *)
(* injective ring homomorphisms, the converse of the _MAP lemmas.            *)
(* RING_MATRIX_SUB_1_COLUMN_IN_LINE_2: if m acts trivially on a^2 modulo the *)
(* line of Q's first column, then the j-th column of chi(M) - 1 is a         *)
(* multiple c of that column.                                                *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_2_UNIMODULAR_COLUMN = prove
 (`!(r:A ring) (x:A^2).
        x$1 IN ring_carrier r /\ x$2 IN ring_carrier r /\
        (ring_unit r (x$1) \/ ring_unit r (x$2))
        ==> ?P:A^2^2. ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
                      (lambda i. P$i$1) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `ring_mat2 ((x:A^2)$1) (ring_0 r) (x$2) (ring_1 r)`;
    EXISTS_TAC `ring_mat2 ((x:A^2)$1) (ring_1 r) (x$2) (ring_0 r)`] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2; RING_0; RING_1] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH;
           RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID; RING_MUL_LID;
               RING_SUB_RZERO; RING_SUB_LZERO; RING_UNIT_NEG]);;

let RING_VECTOR_LINE_COLUMN_2_TRANSFER = prove
 (`!(r:A ring) (P:A^2^2) (Q:A^2^2) (m:A^2^2) z c.
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r Q /\ ring_unit r (ring_matrix_det r Q) /\
        ring_matrix r m /\ z IN ring_carrier r /\ c IN ring_carrier r /\
        Q$1$1 = ring_mul r c (P$1$1) /\ Q$2$1 = ring_mul r c (P$2$1)
        ==> (ring_matrix_vector_mul r m (lambda i. P$i$1) IN
             ring_vector_line r (lambda i. P$i$1)
             ==> ring_matrix_vector_mul r m (lambda i. Q$i$1) IN
                 ring_vector_line r (lambda i. Q$i$1)) /\
            ((!x:A^2. ring_vector r x
                      ==> ((lambda i. ring_sub r
                                       (ring_matrix_vector_mul r m x$i)
                                       (ring_mul r z (x$i))):A^2) IN
                          ring_vector_line r (lambda i. P$i$1))
             ==> (!x:A^2. ring_vector r x
                          ==> ((lambda i. ring_sub r
                                           (ring_matrix_vector_mul r m x$i)
                                           (ring_mul r z (x$i))):A^2) IN
                              ring_vector_line r (lambda i. Q$i$1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_STABLE;
               RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN RING_TAC);;

let RING_VECTOR_LINE_COLUMN_2_POINTS = prove
 (`!(Tr:E ring) (R:num->X ring) (chi:num->E->X) n (P:E^2^2) (m:E^2^2) z.
        (!i. i < n ==> ring_homomorphism(Tr,R i) (chi i)) /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr) /\
        ring_matrix Tr P /\ ring_unit Tr (ring_matrix_det Tr P) /\
        ring_matrix Tr m /\ z IN ring_carrier Tr
        ==> ((!i. i < n
                  ==> ring_matrix_vector_mul (R i) (ring_matrix_map (chi i) m)
                        (lambda k. ring_matrix_map (chi i) P$k$1) IN
                      ring_vector_line (R i)
                        (lambda k. ring_matrix_map (chi i) P$k$1))
             ==> ring_matrix_vector_mul Tr m (lambda k. P$k$1) IN
                 ring_vector_line Tr (lambda k. P$k$1)) /\
            ((!i. i < n
                  ==> !y:X^2. ring_vector (R i) y
                              ==> ((lambda k. ring_sub (R i)
                                     (ring_matrix_vector_mul (R i)
                                       (ring_matrix_map (chi i) m) y$k)
                                     (ring_mul (R i) (chi i z) (y$k))):X^2) IN
                                  ring_vector_line (R i)
                                    (lambda k. ring_matrix_map (chi i) P$k$1))
             ==> !x:E^2. ring_vector Tr x
                         ==> ((lambda k. ring_sub Tr
                                (ring_matrix_vector_mul Tr m x$k)
                                (ring_mul Tr z (x$k))):E^2) IN
                             ring_vector_line Tr (lambda k. P$k$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_matrix ((R:num->X ring) i)
              (ring_matrix_map ((chi:num->E->X) i) (P:E^2^2)) /\
            ring_unit (R i) (ring_matrix_det (R i)
              (ring_matrix_map (chi i) P)) /\
            ring_matrix (R i) (ring_matrix_map (chi i) (m:E^2^2)) /\
            chi i z IN ring_carrier (R i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MATRIX_MAP_UNIT_DET];
      ASM_SMT_TAC[RING_MATRIX_MAP_UNIT_DET];
      ASM_MESON_TAC[RING_MATRIX_MAP];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!x. x IN ring_carrier Tr /\
        (!i. i < n ==> (chi:num->E->X) i x = ring_0 (R i))
        ==> x = ring_0 Tr`
   (fun th ->
     ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_STABLE;
                  RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR] THEN
     ASSUME_TAC th) THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
  SUBGOAL_THEN
   `ring_add Tr (ring_mul Tr ((m:E^2^2)$2$1) ((P:E^2^2)$1$1))
                (ring_mul Tr (m$2$2) (P$2$1)) IN ring_carrier Tr /\
    ring_add Tr (ring_mul Tr (m$1$1) (P$1$1))
                (ring_mul Tr (m$1$2) (P$2$1)) IN ring_carrier Tr /\
    ring_sub Tr (m$1$1) z IN ring_carrier Tr /\
    ring_sub Tr (m$2$2) z IN ring_carrier Tr`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUB]; ALL_TAC] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    can (find_term ((=) `ring_0 (Tr:E ring)`)) (concl th))) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_ADD] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP (ASSUME
   `!i. i < n ==> ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`)
   (ASSUME `i:num < n`)) THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_ADD;
    MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
     `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`);
    MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`);
    MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME
     `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`)]);;

let RING_MATRIX_SUB_1_COLUMN_IN_LINE_2 = prove
 (`!(Tr:E ring) (R:X ring) (chi:E->X) (M:E^2^2) (Q:X^2^2) j.
        ring_homomorphism(Tr,R) chi /\ ring_matrix Tr M /\ ring_matrix R Q /\
        1 <= j /\ j <= 2 /\
        (!y:X^2. ring_vector R y
                 ==> ((lambda k. ring_sub R
                        (ring_matrix_vector_mul R (ring_matrix_map chi M) y$k)
                        (y$k)):X^2) IN
                     ring_vector_line R (lambda k. Q$k$1))
        ==> ?c. c IN ring_carrier R /\
                chi (ring_sub Tr (M$1$j)
                       (if j = 1 then ring_1 Tr else ring_0 Tr)) =
                ring_mul R c (Q$1$1) /\
                chi (ring_sub Tr (M$2$j)
                       (if j = 2 then ring_1 Tr else ring_0 Tr)) =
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
                `ring_homomorphism(Tr:E ring,R:X ring) chi`);
               MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
                `ring_homomorphism(Tr:E ring,R:X ring) chi`)]);;

(* ------------------------------------------------------------------------- *)
(* Ordinary from the points.                                                 *)
(* GALOIS_REP_ORDINARY_AT_JOINTLY_INJECTIVE: let T be local with maximal     *)
(* ideal mT, chi i : T -> R i jointly injective, and rT into GL_2(T). If     *)
(* every place over p has an inertia element g with rT(g) not 1 mod mT, and  *)
(* every base change chi i(rT) is ordinary at p, so is rT. A column j of     *)
(* rT(g) - 1 with a unit entry is the first column of P. At each point it    *)
(* lies on the point's ordinary line (the inertia condition at g and the     *)
(* j-th basis vector), so the line conditions for P hold there by the        *)
(* transfer, and over T by the descent.                                      *)
(* GALOIS_REP_DET_CYCLOTOMIC_INERTIA_RESIDUAL_NE_1 (a form of                *)
(* GALOIS_REP_DET_CYCLOTOMIC_RESIDUAL_INERTIA_NE_1, whose file loads full    *)
(* Multivariate): if the determinant is cyclotomic at p, the integers in mT  *)
(* are the multiples of p, and g acts on the p-th roots of unity by x |->    *)
(* x^a with a not 1 mod p, then rT(g) is not 1 mod mT.                       *)
(* GALOIS_REP_ORDINARY_AT_POINTS_CYCLOTOMIC: the two together, with such     *)
(* inertia elements at every place over p as a hypothesis in Qbar form       *)
(* (cycloinertia.ml gives them for p odd).                                   *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ORDINARY_AT_JOINTLY_INJECTIVE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tr:E ring) mT (R:num->X ring)
    (chi:num->E->X) n (rT:(B->B)->E^2^2) p.
        local_ring Tr /\ maximal_ideal Tr mT /\
        (!i. i < n ==> ring_homomorphism(Tr,R i) (chi i)) /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tr) rT /\
        (!v m. valuation_lies_over l (v,m) p
               ==> ?g. g IN group_carrier
                          (inertia_group(k,l) h (subring_generated l v) m) /\
                       ~(ring_matrix_map (ring_coset Tr mT) (rT g) =
                         ring_matrix_1 (quotient_ring Tr mT))) /\
        (!i. i < n
             ==> galois_rep_ordinary_at (k,l) h (R i)
                   (\g. ring_matrix_map (chi i) (rT g)) p)
        ==> galois_rep_ordinary_at (k,l) h Tr rT p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[galois_rep_ordinary_at] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC o
    C MATCH_MP (ASSUME `valuation_lies_over l (v:B->bool,m) p`)) THEN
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
         ==> s IN group_carrier(galois_group(k,l) h))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[inertia_group; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal Tr (mT:E->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:E. x IN ring_carrier Tr ==> (x IN mT <=> ~ring_unit Tr x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Tr:E ring`; `mT:E->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^2^2) g)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?j. (j = 1 \/ j = 2) /\
        (ring_unit Tr (ring_sub Tr ((rT:(B->B)->E^2^2) g$1$j)
                        (if j = 1 then ring_1 Tr else ring_0 Tr)) \/
         ring_unit Tr (ring_sub Tr (rT g$2$j)
                        (if j = 2 then ring_1 Tr else ring_0 Tr)))`
  MP_TAC THENL
   [UNDISCH_THEN
     `!x. x IN ring_carrier Tr /\
          (!i. i < n ==> (chi:num->E->X) i x = ring_0 (R i))
          ==> x = ring_0 Tr` (K ALL_TAC) THEN
    MP_TAC(ASSUME `ring_matrix Tr ((rT:(B->B)->E^2^2) g)`) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) && is_eq(rand(concl th)))) THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
     [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; QUOTIENT_RING_1; RING_COSET_EQ; RING_0;
      RING_1; RING_SUB; RING_COSET_EQ_IDEAL] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THENL
     [EXISTS_TAC `1`; EXISTS_TAC `2`; EXISTS_TAC `1`; EXISTS_TAC `2`] THEN
    ASM_SIMP_TAC[ARITH; RING_SUB_RZERO];
    DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN ASSUME_TAC))] THEN
  ABBREV_TAC
   `x = (lambda k. ring_sub Tr ((rT:(B->B)->E^2^2) g$k$j)
                    (if j = k then ring_1 Tr else ring_0 Tr)):E^2` THEN
  SUBGOAL_THEN
   `(x:E^2)$1 = ring_sub Tr ((rT:(B->B)->E^2^2) g$1$j)
                  (if j = 1 then ring_1 Tr else ring_0 Tr) /\
    x$2 = ring_sub Tr (rT g$2$j) (if j = 2 then ring_1 Tr else ring_0 Tr)`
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
  CONJ_TAC THENL
   [X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^2^2) s)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Tr:E ring`; `R:num->X ring`; `chi:num->E->X`; `n:num`;
         `P:E^2^2`; `(rT:(B->B)->E^2^2) s`; `ring_1 Tr:E`]
      RING_VECTOR_LINE_COLUMN_2_POINTS) THEN
    ASM_REWRITE_TAC[RING_1] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP (ASSUME
         `!i. i < n ==> ring_homomorphism(Tr,(R:num->X ring) i)
                                          ((chi:num->E->X) i)`)
      (ASSUME `i:num < n`)) THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i:num < n`) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "galois_rep_ordinary_at")) (concl th))) THEN
    REWRITE_TAC[galois_rep_ordinary_at] THEN
    DISCH_THEN(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:X^2^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`; `(chi:num->E->X) i`;
         `(rT:(B->B)->E^2^2) g`; `Q:X^2^2`; `j:num`]
      RING_MATRIX_SUB_1_COLUMN_IN_LINE_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `c:X` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL
       [`(R:num->X ring) i`; `Q:X^2^2`;
         `ring_matrix_map ((chi:num->E->X) i) (P:E^2^2)`;
         `ring_matrix_map ((chi:num->E->X) i) ((rT:(B->B)->E^2^2) s)`;
         `ring_1 ((R:num->X ring) i)`; `c:X`]
      RING_VECTOR_LINE_COLUMN_2_TRANSFER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_1] THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP;
        RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      ASM_MESON_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP];
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:B->B`; `y:E^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^2^2) s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `R:num->X ring`; `chi:num->E->X`; `n:num`;
       `P:E^2^2`; `(rT:(B->B)->E^2^2) s`; `ring_1 Tr:E`]
    RING_VECTOR_LINE_COLUMN_2_POINTS) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP (ASSUME
         `!i. i < n ==> ring_homomorphism(Tr,(R:num->X ring) i)
                                          ((chi:num->E->X) i)`)
      (ASSUME `i:num < n`)) THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`)] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i:num < n`) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "galois_rep_ordinary_at")) (concl th))) THEN
    REWRITE_TAC[galois_rep_ordinary_at] THEN
    DISCH_THEN(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:X^2^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`; `(chi:num->E->X) i`;
         `(rT:(B->B)->E^2^2) g`; `Q:X^2^2`; `j:num`]
      RING_MATRIX_SUB_1_COLUMN_IN_LINE_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `c:X` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL
       [`(R:num->X ring) i`; `Q:X^2^2`;
         `ring_matrix_map ((chi:num->E->X) i) (P:E^2^2)`;
         `ring_matrix_map ((chi:num->E->X) i) ((rT:(B->B)->E^2^2) s)`;
         `ring_1 ((R:num->X ring) i)`; `c:X`]
      RING_VECTOR_LINE_COLUMN_2_TRANSFER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_1] THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP;
        RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      ASM_MESON_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP];
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      X_GEN_TAC `z:X^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB_MUL_1]];
    DISCH_THEN(MP_TAC o SPEC `y:E^2`) THEN
    ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB_MUL_1]]);;

let GALOIS_REP_DET_CYCLOTOMIC_INERTIA_RESIDUAL_NE_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tr:E ring) mT (rT:(B->B)->E^N^N) p g a.
        ring_ideal Tr mT /\
        (!n. ring_of_num Tr n IN mT <=> p divides n) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tr) rT /\
        galois_rep_det_cyclotomic (k,l) h Tr mT rT p /\
        g IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN ring_carrier l /\ ring_pow l x p = ring_1 l
             ==> g x = ring_pow l x a) /\
        ~((a == 1) (mod p))
        ==> ~(ring_matrix_map (ring_coset Tr mT) (rT g) =
              ring_matrix_1 (quotient_ring Tr mT))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^N^N) g)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub Tr (ring_matrix_det Tr ((rT:(B->B)->E^N^N) g)) (ring_1 Tr) IN mT`
  ASSUME_TAC THENL
   [MP_TAC(AP_TERM
     `ring_matrix_det (quotient_ring Tr (mT:E->bool)):(E->bool)^N^N->E->bool`
     (ASSUME `ring_matrix_map (ring_coset Tr mT) ((rT:(B->B)->E^N^N) g) =
              ring_matrix_1 (quotient_ring Tr mT)`)) THEN
    MP_TAC(ISPECL [`Tr:E ring`; `quotient_ring Tr (mT:E->bool)`;
                   `ring_coset Tr (mT:E->bool)`; `(rT:(B->B)->E^N^N) g`]
      RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_1; QUOTIENT_RING_1] THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_MATRIX_DET; RING_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [galois_rep_det_cyclotomic] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "galois_rep_det_cyclotomic")) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPECL [`1`; `g:B->B`; `a:num`])) THEN
  ASM_REWRITE_TAC[EXP_1] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub Tr (ring_matrix_det Tr ((rT:(B->B)->E^N^N) g))
                (ring_of_num Tr a) IN mT`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!s t x:E. s SUBSET t /\ x IN s ==> x IN t`) THEN
    EXISTS_TAC `ideal_generated Tr {ring_of_num Tr p:E}` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub Tr (ring_of_num Tr a) (ring_1 Tr:E) IN mT`
  MP_TAC THENL
   [SUBGOAL_THEN
     `ring_sub Tr (ring_of_num Tr a) (ring_1 Tr:E) =
      ring_sub Tr
       (ring_sub Tr (ring_matrix_det Tr ((rT:(B->B)->E^N^N) g)) (ring_1 Tr))
       (ring_sub Tr (ring_matrix_det Tr (rT g)) (ring_of_num Tr a))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r d x y:E. ring_sub r x y =
                    ring_sub r (ring_sub r d y) (ring_sub r d x)`) THEN
      ASM_SIMP_TAC[RING_OF_NUM; RING_1; RING_MATRIX_DET];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `a = 0` THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_0] THEN
    ASM_SIMP_TAC[RING_SUB_LZERO; RING_1] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_of_num Tr 1 IN (mT:E->bool)` MP_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_1] THEN
      MP_TAC(ISPECL [`Tr:E ring`; `mT:E->bool`; `ring_neg Tr (ring_1 Tr):E`]
        IN_RING_IDEAL_NEG) THEN
      ASM_SIMP_TAC[RING_NEG_NEG; RING_1];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~((a == 1) (mod p))` THEN
    ASM_REWRITE_TAC[DIVIDES_ONE] THEN DISCH_TAC THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[CONG_MOD_1];
    SUBGOAL_THEN `?b. a = b + 1` (X_CHOOSE_THEN `b:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `a - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
    SIMP_TAC[RING_RULE `!r x y:E. ring_sub r (ring_add r x y) y = x`;
             RING_OF_NUM; RING_1] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[NUMBER_RULE `!p b. p divides b ==> (b + 1 == 1) (mod p)`]]);;

let GALOIS_REP_ORDINARY_AT_POINTS_CYCLOTOMIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tr:E ring) mT (R:num->X ring)
    (chi:num->E->X) n (rT:(B->B)->E^2^2) p.
        local_ring Tr /\ maximal_ideal Tr mT /\
        (!d. ring_of_num Tr d IN mT <=> p divides d) /\
        (!i. i < n ==> ring_homomorphism(Tr,R i) (chi i)) /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tr) rT /\
        galois_rep_det_cyclotomic (k,l) h Tr mT rT p /\
        (!v m. valuation_lies_over l (v,m) p
               ==> ?g a. g IN group_carrier
                            (inertia_group(k,l) h (subring_generated l v) m) /\
                         (!x. x IN ring_carrier l /\
                              ring_pow l x p = ring_1 l
                              ==> g x = ring_pow l x a) /\
                         ~((a == 1) (mod p))) /\
        (!i. i < n
             ==> galois_rep_ordinary_at (k,l) h (R i)
                   (\g. ring_matrix_map (chi i) (rT g)) p)
        ==> galois_rep_ordinary_at (k,l) h Tr rT p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `Tr:E ring`; `mT:E->bool`;
    `R:num->X ring`; `chi:num->E->X`; `n:num`; `rT:(B->B)->E^2^2`; `p:num`]
   GALOIS_REP_ORDINARY_AT_JOINTLY_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g:B->B` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `Tr:E ring`; `mT:E->bool`;
    `rT:(B->B)->E^2^2`; `p:num`; `g:B->B`; `a:num`]
   GALOIS_REP_DET_CYCLOTOMIC_INERTIA_RESIDUAL_NE_1) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
  UNDISCH_TAC
   `(g:B->B) IN group_carrier
      (inertia_group(k:A ring,l:B ring) h (subring_generated l v) m)` THEN
  REWRITE_TAC[inertia_group] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;
