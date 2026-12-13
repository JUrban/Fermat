(* ========================================================================= *)
(* The neighbours of the standard vertex of the Bruhat-Tits tree, the action *)
(* of GL2(K) on its darts, and type preservation: the theorems               *)
(* BRUHAT_TITS_ADJACENT_STANDARD_VERTEX, BRUHAT_TITS_DART_STANDARD and       *)
(* BRUHAT_TITS_TYPE_PRESERVING_EVEN.                                         *)
(*                                                                           *)
(* Representation: as in FLT/bruhat_tits_distance.ml. The matrix n = [1      *)
(* 0; 0 p] and the function s with s t = [t 1; 1 0] on R are a matrix n and  *)
(* a function s with these values (membership of GL2(K) follows); adjacency  *)
(* of x and y is {x,y} IN bruhat_tits_edges (R,K) h; a dart d is d IN        *)
(* graph_darts (bruhat_tits_edges (R,K) h) with ends FST d and SND d; a      *)
(* group G acting through rho : G -> PGL2(K) is a group action a of G on     *)
(* lattice_vertices (R,K) h with a g x = pgl_vertex_action K (rho g) x; the  *)
(* class of m in PGL2(K) is the right coset of m modulo the scalar matrices  *)
(* (projective_general_linear_group); type preservation is type_preserving   *)
(* of FLT/graphs.ml; even k for an integer k is &2 divides k.                *)
(*                                                                           *)
(* Method (no new constants). The R-submodules strictly between p L0 and L0  *)
(* are R x pR and the spans of (t,1) and (p,0)                               *)
(* (STANDARD_LATTICE_NEIGHBOURS), and every neighbour of the standard vertex *)
(* has such a lattice (BRUHAT_TITS_STANDARD_EDGE_LATTICE); the other parts   *)
(* of the neighbour theorem come from the distances of                       *)
(* FLT/bruhat_tits_distance.ml (an integral matrix of unit determinant       *)
(* fixes the standard vertex, one of determinant u p^2 with a unit entry     *)
(* moves it). Any invertible m is p^e times an integral matrix with a unit   *)
(* entry (DVR_MAT2_NORMAL_FORM), so the distance from the standard vertex to *)
(* its image has the parity of the valuation of det m; parities of distances *)
(* are additive in a tree (GRAPH_TREE_DISTANCE_EVEN).                        *)
(*                                                                           *)
(* Uses: FLT/bruhat_tits_distance.ml (and through it                         *)
(* FLT/bruhat_tits.ml).                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 22 theorems of this file are kept.  *)

needs "FLT/bruhat_tits_distance.ml";;

(* ------------------------------------------------------------------------- *)
(* Integral elements, vectors and 2x2 matrices.                              *)
(* ------------------------------------------------------------------------- *)

(* A 2-vector from its components.                                           *)
let VECTOR_2_LAMBDA = prove
 (`!v:A^2. (lambda i. if i = 1 then v$1 else v$2) = v`,
  REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH]);;

(* The integral elements h(R) of K form a subring, and each is a unit of     *)
(* h(R) or a multiple of h p.                                                *)
let DVR_INTEGRAL_CLAUSES = prove
 (`!(R:B ring) (K:A ring) h p.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> ring_0 K IN IMAGE h (ring_carrier R) /\
            ring_1 K IN IMAGE h (ring_carrier R) /\
            h p IN IMAGE h (ring_carrier R) /\
            (!a. a IN IMAGE h (ring_carrier R) ==> a IN ring_carrier K) /\
            (!a. a IN IMAGE h (ring_carrier R)
                 ==> ring_neg K a IN IMAGE h (ring_carrier R)) /\
            (!a b. a IN IMAGE h (ring_carrier R) /\
                   b IN IMAGE h (ring_carrier R)
                   ==> ring_add K a b IN IMAGE h (ring_carrier R) /\
                       ring_sub K a b IN IMAGE h (ring_carrier R) /\
                       ring_mul K a b IN IMAGE h (ring_carrier R)) /\
            (!a. a IN IMAGE h (ring_carrier R)
                 ==> (?b. b IN IMAGE h (ring_carrier R) /\
                          ring_mul K a b = ring_1 K) \/
                     (?b. b IN IMAGE h (ring_carrier R) /\
                          a = ring_mul K (h p) b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_IMAGE_2] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 R:B` THEN
    ASM_REWRITE_TAC[RING_0];
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_1 R:B` THEN
    ASM_REWRITE_TAC[RING_1];
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_neg R x:B` THEN ASM_SIMP_TAC[RING_NEG];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `ring_add R x y:B`; EXISTS_TAC `ring_sub R x y:B`;
      EXISTS_TAC `ring_mul R x y:B`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_CASES_TAC `ring_unit R (x:B)` THENL
     [DISJ1_TAC THEN EXISTS_TAC `(h:B->A)(ring_inv R x)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[RING_INV];
        TRANS_TAC EQ_TRANS `(h:B->A)(ring_mul R x (ring_inv R x))` THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[RING_INV]; ASM_SIMP_TAC[RING_MUL_RINV]]];
      DISJ2_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `p:B`; `x:B`] DVR_NONUNIT_MULTIPLE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(h:B->A) r` THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE]]]);;

(* A scalar 2x2 matrix (RING_MATRIX_SCALAR_MAT2 of FLT/twprimes.ml).         *)
let RING_MATRIX_SCALAR_AS_MAT2 = prove
 (`!(K:A ring) c.
        ring_matrix_scalar K c:A^2^2 = ring_mat2 c (ring_0 K) (ring_0 K) c`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
  SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH]);;

(* A 2x2 matrix with integral entries.                                       *)
let MAT2_INTEGRAL_ENTRIES = prove
 (`!(R:B ring) (h:B->A) a b c d.
        (!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
               ==> (ring_mat2 a b c d)$i$j IN IMAGE h (ring_carrier R)) <=>
        a IN IMAGE h (ring_carrier R) /\ b IN IMAGE h (ring_carrier R) /\
        c IN IMAGE h (ring_carrier R) /\ d IN IMAGE h (ring_carrier R)`,
  REPEAT GEN_TAC THEN
  MP_TAC(BETA_RULE(ISPEC `\x:A. x IN IMAGE (h:B->A) (ring_carrier R)`
    FORALL_MAT2_ENTRIES)) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* The image of the standard lattice under a 2x2 matrix, componentwise.      *)
let IN_IMAGE_MAT2_STANDARD_LATTICE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) a b c d v.
        ring_homomorphism(R,K) h /\
        a IN ring_carrier K /\ b IN ring_carrier K /\
        c IN ring_carrier K /\ d IN ring_carrier K
        ==> (v IN IMAGE (ring_matrix_vector_mul K (ring_mat2 a b c d))
                        (standard_lattice (R,K) h) <=>
             ?x y. x IN IMAGE h (ring_carrier R) /\
                   y IN IMAGE h (ring_carrier R) /\
                   v$1 = ring_add K (ring_mul K a x) (ring_mul K b y) /\
                   v$2 = ring_add K (ring_mul K c x) (ring_mul K d y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN IMAGE (h:B->A) (ring_carrier R) ==> x IN ring_carrier K`
  ASSUME_TAC THENL
   [RING_HOMOMORPHISM_CLAUSES_TAC THEN ASM_SIMP_TAC[FORALL_IN_IMAGE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:A^2` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
    REWRITE_TAC[IN_STANDARD_LATTICE] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(u:A^2)$1`; `(u:A^2)$2`] THEN
    SUBGOAL_THEN `(u:A^2)$1 IN ring_carrier K /\ u$2 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MAT2; RING_VECTOR_2;
                 LAMBDA_2_COMPONENTS; ARITH];
    STRIP_TAC THEN
    EXISTS_TAC `(lambda i. if i = 1 then x else y):A^2` THEN
    REWRITE_TAC[IN_STANDARD_LATTICE; LAMBDA_2_COMPONENTS; ARITH] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier K /\ (y:A) IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MAT2; RING_VECTOR_2;
                 LAMBDA_2_COMPONENTS; ARITH] THEN
    ASM_REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH]]);;

(* The image of the standard lattice under a scalar, componentwise.          *)
let IN_IMAGE_SCALAR_STANDARD_LATTICE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) c v.
        ring_homomorphism(R,K) h /\ c IN ring_carrier K
        ==> (v IN IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c))
                        (standard_lattice (R,K) h) <=>
             ?x y. x IN IMAGE h (ring_carrier R) /\
                   y IN IMAGE h (ring_carrier R) /\
                   v$1 = ring_mul K c x /\ v$2 = ring_mul K c y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN IMAGE (h:B->A) (ring_carrier R) ==> x IN ring_carrier K`
  ASSUME_TAC THENL
   [RING_HOMOMORPHISM_CLAUSES_TAC THEN ASM_SIMP_TAC[FORALL_IN_IMAGE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:A^2` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
    REWRITE_TAC[IN_STANDARD_LATTICE] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(u:A^2)$1`; `(u:A^2)$2`] THEN
    SUBGOAL_THEN `(u:A^2)$1 IN ring_carrier K /\ u$2 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; RING_VECTOR_2;
                 LAMBDA_2_COMPONENTS];
    STRIP_TAC THEN
    EXISTS_TAC `(lambda i. if i = 1 then x else y):A^2` THEN
    REWRITE_TAC[IN_STANDARD_LATTICE; LAMBDA_2_COMPONENTS; ARITH] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier K /\ (y:A) IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; RING_VECTOR_2;
                 LAMBDA_2_COMPONENTS; ARITH] THEN
    ASM_REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH]]);;

(* ------------------------------------------------------------------------- *)
(* The neighbours of the standard lattice.                                   *)
(* ------------------------------------------------------------------------- *)

(* The R-submodules strictly between p L0 and L0: R x pR and the lattices    *)
(* spanned by (t,1) and (p,0).                                               *)
let STANDARD_LATTICE_NEIGHBOURS = prove
 (`!(R:B ring) (K:A ring) h p L.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        submodule R (lattice_module (R,K) h) L /\
        IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p)))
              (standard_lattice (R,K) h) PSUBSET L /\
        L PSUBSET standard_lattice (R,K) h
        ==> L = IMAGE (ring_matrix_vector_mul K
                        (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)))
                      (standard_lattice (R,K) h) \/
            ?t. t IN ring_carrier R /\
                L = IMAGE (ring_matrix_vector_mul K
                            (ring_mat2 (h t) (h p) (ring_1 K) (ring_0 K)))
                          (standard_lattice (R,K) h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN (STRIP_ASSUME_TAC o REWRITE_RULE[PSUBSET])))))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_INTEGRAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "dich"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* L as a predicate on pairs *)
  ABBREV_TAC
   `P = \x y:A. (lambda i. if i = 1 then x else y):A^2 IN L` THEN
  SUBGOAL_THEN
   `!x y. (P:A->A->bool) x y
          ==> x IN IMAGE (h:B->A) (ring_carrier R) /\
              y IN IMAGE h (ring_carrier R)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `L SUBSET standard_lattice (R,K) (h:B->A)` THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `(lambda i. if i = 1 then x else y):A^2`) THEN
    ASM_REWRITE_TAC[IN_STANDARD_LATTICE; LAMBDA_2_COMPONENTS; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN IMAGE (h:B->A) (ring_carrier R) /\
          b IN IMAGE h (ring_carrier R)
          ==> (P:A->A->bool) (ring_mul K (h p) a) (ring_mul K (h p) b)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A) p)))
            (standard_lattice (R,K) h) SUBSET L` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_IMAGE_SCALAR_STANDARD_LATTICE] THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN
    ASM_REWRITE_TAC[LAMBDA_2_COMPONENTS; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v a b x y x' y'.
        a IN IMAGE (h:B->A) (ring_carrier R) /\
        b IN IMAGE h (ring_carrier R) /\
        (P:A->A->bool) x y /\ P x' y' /\
        u = ring_add K (ring_mul K a x) (ring_mul K b x') /\
        v = ring_add K (ring_mul K a y) (ring_mul K b y')
        ==> P u v`
  (LABEL_TAC "PL") THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[IN_IMAGE] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))))) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                   `r:B`; `s:B`;
                   `(lambda i. if i = 1 then x else y):A^2`;
                   `(lambda i. if i = 1 then x' else y'):A^2`]
      LATTICE_SUBMODULE_COMBINATION) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN
    ASM_REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:A^2. v IN L <=> (P:A->A->bool) (v$1) (v$2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[VECTOR_2_LAMBDA]; ALL_TAC] THEN
  ASM_CASES_TAC
   `?x1 y1. (P:A->A->bool) x1 y1 /\
            ~(?b. b IN IMAGE (h:B->A) (ring_carrier R) /\
                  y1 = ring_mul K (h p) b)`
  THENL
   [(* a vector of L with a unit second coordinate: L contains (t,1) *)
    FIRST_X_ASSUM(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(x1:A) IN IMAGE (h:B->A) (ring_carrier R) /\
      (y1:A) IN IMAGE h (ring_carrier R)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "dich" (fun th -> MP_TAC(MP (SPEC `y1:A` th)
      (ASSUME `(y1:A) IN IMAGE (h:B->A) (ring_carrier R)`))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y':A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(P:A->A->bool) (ring_mul K y' x1) (ring_1 K)`
    ASSUME_TAC THENL
     [USE_THEN "PL" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`y':A`; `ring_0 K:A`; `x1:A`; `y1:A`; `x1:A`; `y1:A`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [RING_IDENTITY_TAC;
        UNDISCH_TAC `ring_mul K y1 (y':A) = ring_1 K` THEN
        RING_IDENTITY_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `t = ring_mul K y' (x1:A)` THEN
    SUBGOAL_THEN `(t:A) IN IMAGE (h:B->A) (ring_carrier R)` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(P:A->A->bool) (ring_1 K) (ring_0 K)` THENL
     [(* then L would be the whole of L0 *)
      MATCH_MP_TAC(TAUT `F ==> p`) THEN
      UNDISCH_TAC `~(L = standard_lattice (R,K) (h:B->A))` THEN
      REWRITE_TAC[] THEN REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `v:A^2` THEN
      ASM_REWRITE_TAC[IN_STANDARD_LATTICE] THEN
      SPEC_TAC(`(v:A^2)$2`,`y0:A`) THEN SPEC_TAC(`(v:A^2)$1`,`x0:A`) THEN
      REPEAT GEN_TAC THEN EQ_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
      USE_THEN "PL" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`ring_sub K x0 (ring_mul K y0 t):A`; `y0:A`; `ring_1 K:A`;
        `ring_0 K:A`; `t:A`; `ring_1 K:A`] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THEN RING_IDENTITY_TAC;
      ALL_TAC] THEN
    (* so L is spanned by (t,1) and (p,0) *)
    DISJ2_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_IMAGE] o check (fun th ->
        concl th = `(t:A) IN IMAGE (h:B->A) (ring_carrier R)`)) THEN
    EXISTS_TAC `t0:B` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `t:A = (h:B->A) t0`)) THEN
    ASM_SIMP_TAC[EXTENSION; IN_IMAGE_MAT2_STANDARD_LATTICE; RING_0; RING_1] THEN
    X_GEN_TAC `v:A^2` THEN
    SPEC_TAC(`(v:A^2)$2`,`y0:A`) THEN SPEC_TAC(`(v:A^2)$1`,`x0:A`) THEN
    REPEAT GEN_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `(x0:A) IN IMAGE (h:B->A) (ring_carrier R) /\
        (y0:A) IN IMAGE h (ring_carrier R)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ABBREV_TAC
       `e = ring_add K (ring_mul K (ring_1 K) x0)
                       (ring_mul K (ring_neg K y0) (t:A))` THEN
      SUBGOAL_THEN
       `(e:A) IN IMAGE (h:B->A) (ring_carrier R) /\
        (P:A->A->bool) e (ring_0 K)`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "e" THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        USE_THEN "PL" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`ring_1 K:A`; `ring_neg K y0:A`; `x0:A`; `y0:A`; `t:A`;
          `ring_1 K:A`] THEN
        ASM_SIMP_TAC[] THEN RING_IDENTITY_TAC;
        ALL_TAC] THEN
      USE_THEN "dich" (fun th -> MP_TAC(MP (SPEC `e:A` th)
        (ASSUME `(e:A) IN IMAGE (h:B->A) (ring_carrier R)`))) THEN
      DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THENL
       [MATCH_MP_TAC(TAUT `F ==> p`) THEN
        UNDISCH_TAC `~(P:A->A->bool) (ring_1 K) (ring_0 K)` THEN
        REWRITE_TAC[] THEN
        USE_THEN "PL" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`b:A`; `ring_0 K:A`; `e:A`; `ring_0 K:A`; `e:A`; `ring_0 K:A`] THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [UNDISCH_TAC `ring_mul K e (b:A) = ring_1 K` THEN RING_IDENTITY_TAC;
          RING_IDENTITY_TAC];
        MAP_EVERY EXISTS_TAC [`y0:A`; `b:A`] THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(CONJ
         (ASSUME `ring_add K (ring_mul K (ring_1 K) x0)
                    (ring_mul K (ring_neg K y0) (t:A)) = e`)
         (ASSUME `e = ring_mul K ((h:B->A) p) b`)) THEN
        MATCH_MP_TAC(TAUT `(p ==> q) /\ (p ==> r) ==> p ==> q /\ r`) THEN
        CONJ_TAC THEN RING_IDENTITY_TAC];
      DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
        STRIP_ASSUME_TAC)) THEN
      USE_THEN "PL" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`a:A`; `b:A`; `t:A`; `ring_1 K:A`;
        `ring_mul K ((h:B->A) p) (ring_1 K)`;
        `ring_mul K ((h:B->A) p) (ring_0 K)`] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THEN RING_IDENTITY_TAC];
    ALL_TAC] THEN
  (* every vector of L has its second coordinate in pR *)
  POP_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
    TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
  ASM_CASES_TAC `(P:A->A->bool) (ring_1 K) (ring_0 K)` THENL
   [(* then L = R x pR *)
    DISJ1_TAC THEN
    ASM_SIMP_TAC[EXTENSION; IN_IMAGE_MAT2_STANDARD_LATTICE; RING_0; RING_1] THEN
    X_GEN_TAC `v:A^2` THEN
    SPEC_TAC(`(v:A^2)$2`,`y0:A`) THEN SPEC_TAC(`(v:A^2)$1`,`x0:A`) THEN
    REPEAT GEN_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `(x0:A) IN IMAGE (h:B->A) (ring_carrier R)` ASSUME_TAC
      THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x0:A`; `y0:A`] o check (fun th ->
        can (term_match [] `!x1 y1. (P:A->A->bool) x1 y1 ==> q`)
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`x0:A`; `b:A`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN RING_IDENTITY_TAC;
      DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
        STRIP_ASSUME_TAC)) THEN
      USE_THEN "PL" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`a:A`; `b:A`; `ring_1 K:A`; `ring_0 K:A`;
        `ring_mul K ((h:B->A) p) (ring_0 K)`;
        `ring_mul K ((h:B->A) p) (ring_1 K)`] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THEN RING_IDENTITY_TAC];
    ALL_TAC] THEN
  (* otherwise L would be p L0 *)
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  UNDISCH_TAC
   `~(IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A) p)))
            (standard_lattice (R,K) h) = L)` THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[EXTENSION; IN_IMAGE_SCALAR_STANDARD_LATTICE] THEN
  X_GEN_TAC `v:A^2` THEN
  SPEC_TAC(`(v:A^2)$2`,`y0:A`) THEN SPEC_TAC(`(v:A^2)$1`,`x0:A`) THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x0:A`; `y0:A`] o check (fun th ->
    can (term_match [] `!x1 y1. (P:A->A->bool) x1 y1 ==> q`)
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(x0:A) IN IMAGE (h:B->A) (ring_carrier R)` ASSUME_TAC
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:A->A->bool) x0 (ring_0 K)` ASSUME_TAC THENL
   [USE_THEN "PL" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_1 K:A`; `ring_neg K (ring_1 K):A`; `x0:A`; `y0:A`;
      `ring_mul K ((h:B->A) p) (ring_0 K)`; `ring_mul K ((h:B->A) p) b`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THEN RING_IDENTITY_TAC;
    ALL_TAC] THEN
  USE_THEN "dich" (fun th -> MP_TAC(MP (SPEC `x0:A` th)
    (ASSUME `(x0:A) IN IMAGE (h:B->A) (ring_carrier R)`))) THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THENL
   [MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `~(P:A->A->bool) (ring_1 K) (ring_0 K)` THEN
    REWRITE_TAC[] THEN
    USE_THEN "PL" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`c:A`; `ring_0 K:A`; `x0:A`; `ring_0 K:A`; `x0:A`; `ring_0 K:A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_mul K x0 (c:A) = ring_1 K` THEN RING_IDENTITY_TAC;
      RING_IDENTITY_TAC];
    MAP_EVERY EXISTS_TAC [`c:A`; `b:A`] THEN ASM_REWRITE_TAC[]]);;

(* A lattice is adjacent to a multiple of any lattice adjacent to it.        *)
let ADJACENT_LATTICE_SWAP = prove
 (`!(R:B ring) (K:A ring) h L L'.
        field_of_fractions (R,K) h /\
        L SUBSET group_carrier(ring_vector_group K) /\
        adjacent_lattice (R,K) h L L'
        ==> ?w. ring_irreducible R w /\
                adjacent_lattice (R,K) h L'
                  (IMAGE (ring_matrix_vector_mul K
                           (ring_matrix_scalar K (h w):A^2^2)) L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adjacent_lattice] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar K ((h:B->A) w):A^2^2) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  UNDISCH_TAC `(L':A^2->bool) PSUBSET L` THEN
  REWRITE_TAC[PSUBSET] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IMAGE_SUBSET] THEN DISCH_TAC THEN
  UNDISCH_TAC `~((L':A^2->bool) = L)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A) w))
                  (v:A^2) IN
                IMAGE (ring_matrix_vector_mul K
                        (ring_matrix_scalar K (h w):A^2^2)) L'`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `v':A^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_matrix_scalar K ((h:B->A) w):A^2^2`;
                 `v:A^2`; `v':A^2`] RING_MATRIX_VECTOR_MUL_LCANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `L SUBSET group_carrier(ring_vector_group K:(A^2)group)` THEN
    REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUBSET];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* A neighbour of the standard vertex has a lattice strictly between p L0    *)
(* and L0.                                                                   *)
let BRUHAT_TITS_STANDARD_EDGE_LATTICE = prove
 (`!(R:B ring) (K:A ring) h p y.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        {standard_lattice_vertex (R,K) h, y} IN bruhat_tits_edges (R,K) h
        ==> ?L. full_lattice (R,K) h L /\ y = lattice_vertex (R,K) h L /\
                IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p)))
                      (standard_lattice (R,K) h) PSUBSET L /\
                L PSUBSET standard_lattice (R,K) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bruhat_tits_edges; IN_RELATION_GRAPH;
              standard_lattice_vertex] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN
   `!w:B. ring_irreducible R w ==> ring_unit K ((h:B->A) w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
    ASM_MESON_TAC[ring_irreducible; RING_MONOMORPHISM_EQ_0;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  (* in both cases, a lattice of y adjacent to c L0 *)
  SUBGOAL_THEN
   `?c L'. ring_unit K c /\ full_lattice (R,K) h L' /\
           y = lattice_vertex (R,K) (h:B->A) L' /\
           adjacent_lattice (R,K) h
             (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c:A^2^2))
                    (standard_lattice (R,K) h)) L'`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN (X_CHOOSE_THEN `L:A^2->bool`
      (X_CHOOSE_THEN `L':A^2->bool` STRIP_ASSUME_TAC)) o
      check (is_disj o concl)) THENL
     [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                     `standard_lattice (R,K) (h:B->A)`; `L:A^2->bool`]
        LATTICE_VERTEX_EQ) THEN
      ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`c:A`; `L':A^2->bool`] THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                     `standard_lattice (R,K) (h:B->A)`; `L':A^2->bool`]
        LATTICE_VERTEX_EQ) THEN
      ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                     `IMAGE (ring_matrix_vector_mul K
                              (ring_matrix_scalar K c:A^2^2))
                            (standard_lattice (R,K) (h:B->A))`]
        ADJACENT_LATTICE_SWAP) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[FULL_LATTICE_IMP_SUBSET]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC
       [`c:A`; `IMAGE (ring_matrix_vector_mul K
                        (ring_matrix_scalar K ((h:B->A) w):A^2^2)) L`] THEN
      ASM_SIMP_TAC[FULL_LATTICE_IMAGE;
                   RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                     `IMAGE (ring_matrix_vector_mul K
                              (ring_matrix_scalar K ((h:B->A) w):A^2^2)) L`]
        LATTICE_VERTEX_EQ) THEN
      ASM_SIMP_TAC[FULL_LATTICE_IMAGE;
                   RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
      DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `(h:B->A) w` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* scale by the inverse of c *)
  SUBGOAL_THEN
   `(c:A) IN ring_carrier K /\ ring_unit K (ring_inv K c) /\
    ring_inv K c IN ring_carrier K /\
    ring_mul K (ring_inv K c) c = ring_1 K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_LINV; RING_UNIT_IN_CARRIER;
                 RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `full_lattice (R,K) (h:B->A)
      (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c:A^2^2))
             (standard_lattice (R,K) h)) /\
    IMAGE (ring_matrix_vector_mul K
            (ring_matrix_scalar K (ring_inv K c):A^2^2))
      (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c:A^2^2))
             (standard_lattice (R,K) h)) =
    standard_lattice (R,K) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FULL_LATTICE_IMAGE; FULL_LATTICE_STANDARD_LATTICE;
                 RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR;
                 STANDARD_LATTICE_SUBSET; RING_MATRIX_SCALAR_1;
                 IMAGE_RING_MATRIX_VECTOR_MUL_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                 `ring_matrix_scalar K (ring_inv K c):A^2^2`;
                 `IMAGE (ring_matrix_vector_mul K
                          (ring_matrix_scalar K c:A^2^2))
                        (standard_lattice (R,K) (h:B->A))`;
                 `L':A^2->bool`] ADJACENT_LATTICE_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
    ASM_SMT_TAC[FULL_LATTICE_IMP_SUBSET];
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[adjacent_lattice] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (ring_matrix_vector_mul K
                      (ring_matrix_scalar K (ring_inv K c):A^2^2)) L'` THEN
  ASM_SIMP_TAC[FULL_LATTICE_IMAGE;
               RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L':A^2->bool`;
                   `IMAGE (ring_matrix_vector_mul K
                            (ring_matrix_scalar K (ring_inv K c):A^2^2)) L'`]
      LATTICE_VERTEX_EQ) THEN
    ASM_SIMP_TAC[FULL_LATTICE_IMAGE;
                 RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `ring_inv K c:A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* replace w by p *)
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `w:B`] DVR_IRREDUCIBLE_ASSOCIATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A) w)))
          (standard_lattice (R,K) h) =
    IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p)))
          (standard_lattice (R,K) h)`
  (fun th -> ASM_SMT_TAC[th]) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ (u:B) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`K:A ring`; `(h:B->A) u`; `(h:B->A) p`;
                 `standard_lattice (R,K) (h:B->A)`]
    IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR) THEN
  ASM_SIMP_TAC[STANDARD_LATTICE_SUBSET] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC LATTICE_SCALAR_UNIT THEN EXISTS_TAC `R:B ring` THEN
  ASM_SIMP_TAC[SUBMODULE_STANDARD_LATTICE]);;

(* ------------------------------------------------------------------------- *)
(* The action on vertices and the standard vertex.                           *)
(* ------------------------------------------------------------------------- *)

(* The action on vertices is compatible with the matrix product.             *)
let LATTICE_VERTEX_ACTION_MUL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) g g' x.
        ring_homomorphism(R,K) h /\
        g IN group_carrier(general_linear_group K) /\
        g' IN group_carrier(general_linear_group K) /\
        x IN lattice_vertices (R,K) h
        ==> lattice_vertex_action K (ring_matrix_mul K g g') x =
            lattice_vertex_action K g (lattice_vertex_action K g' x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ACTION_LATTICE_VERTEX_ACTION) THEN
  REWRITE_TAC[group_action; GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[GSYM GENERAL_LINEAR_GROUP]);;

(* Any two vertices of the tree are joined.                                  *)
let BRUHAT_TITS_REACHABLE = prove
 (`!(R:B ring) (K:A ring) h x y.
        DVR R /\ field_of_fractions (R,K) h /\
        x IN lattice_vertices (R,K) h /\ y IN lattice_vertices (R,K) h
        ==> graph_reachable (bruhat_tits_edges (R,K) h) x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] BRUHAT_TITS_TREE) THEN
  ASM_REWRITE_TAC[graph_tree; connected_graph] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:(A^2->bool)->bool`; `y:(A^2->bool)->bool`] o
    CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* Vertices at distance 1 are adjacent.                                      *)
let BRUHAT_TITS_DISTANCE_1_EDGE = prove
 (`!(R:B ring) (K:A ring) h x y.
        DVR R /\ field_of_fractions (R,K) h /\
        x IN lattice_vertices (R,K) h /\ y IN lattice_vertices (R,K) h /\
        graph_distance (bruhat_tits_edges (R,K) h) x y = 1
        ==> {x,y} IN bruhat_tits_edges (R,K) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                 `x:(A^2->bool)->bool`; `y:(A^2->bool)->bool`]
    BRUHAT_TITS_REACHABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GRAPH_DISTANCE_WALK) THEN
  ASM_REWRITE_TAC[graph_walk] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->(A^2->bool)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[ARITH]);;

(* An integral matrix with determinant a unit of R fixes the standard        *)
(* vertex.                                                                   *)
let LATTICE_VERTEX_ACTION_STANDARD_INTEGRAL = prove
 (`!(R:B ring) (K:A ring) h g u.
        DVR R /\ field_of_fractions (R,K) h /\
        g IN group_carrier(general_linear_group K) /\
        (!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
               ==> (g:A^2^2)$i$j IN IMAGE h (ring_carrier R)) /\
        ring_unit R u /\ ring_matrix_det K g = h u
        ==> lattice_vertex_action K g (standard_lattice_vertex (R,K) h) =
            standard_lattice_vertex (R,K) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `p:B` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `g:A^2^2`; `0`;
                 `u:B`] BRUHAT_TITS_DISTANCE_STANDARD_ACTION_LE) THEN
  ASM_REWRITE_TAC[ring_pow; LE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(GSYM RING_MUL_RID) THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bruhat_tits_edges (R,K) (h:B->A)`;
                 `standard_lattice_vertex (R,K) (h:B->A)`;
                 `lattice_vertex_action K (g:A^2^2)
                    (standard_lattice_vertex (R,K) (h:B->A))`]
    GRAPH_DISTANCE_EQ_0) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC BRUHAT_TITS_REACHABLE THEN
    ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                 LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES];
    MESON_TAC[]]);;

(* Two matrices give the same vertex from the standard one iff a quotient,   *)
(* up to a scalar, fixes it.                                                 *)
let LATTICE_VERTEX_ACTION_STANDARD_EQ_MUL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) g g' y c.
        ring_homomorphism(R,K) h /\
        g IN group_carrier(general_linear_group K) /\
        g' IN group_carrier(general_linear_group K) /\
        y IN group_carrier(general_linear_group K) /\ ring_unit K c /\
        ring_matrix_mul K g y = ring_matrix_mul K g' (ring_matrix_scalar K c)
        ==> (lattice_vertex_action K g (standard_lattice_vertex (R,K) h) =
             lattice_vertex_action K g' (standard_lattice_vertex (R,K) h) <=>
             lattice_vertex_action K y (standard_lattice_vertex (R,K) h) =
             standard_lattice_vertex (R,K) h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES) THEN
  SUBGOAL_THEN
   `lattice_vertex_action K g' (standard_lattice_vertex (R,K) h) =
    lattice_vertex_action K g
      (lattice_vertex_action K y (standard_lattice_vertex (R,K) (h:B->A)))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `lattice_vertex_action K g'
       (lattice_vertex_action K (ring_matrix_scalar K c:A^2^2)
         (standard_lattice_vertex (R,K) (h:B->A)))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC LATTICE_VERTEX_ACTION_SCALAR THEN
      MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `g':A^2^2`;
                   `ring_matrix_scalar K c:A^2^2`;
                   `standard_lattice_vertex (R,K) (h:B->A)`]
      LATTICE_VERTEX_ACTION_MUL) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `g:A^2^2`; `y:A^2^2`;
                   `standard_lattice_vertex (R,K) (h:B->A)`]
      LATTICE_VERTEX_ACTION_MUL) THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(INST
   [`standard_lattice_vertex (R,K) (h:B->A)`,`x:(A^2->bool)->bool`;
    `lattice_vertex_action K (y:A^2^2)
       (standard_lattice_vertex (R,K) (h:B->A))`,`y:(A^2->bool)->bool`]
   (ISPECL [`general_linear_group K:(A^2^2)group`;
            `lattice_vertices (R,K) (h:B->A)`;
            `lattice_vertex_action K:A^2^2->((A^2->bool)->bool)->
                                    ((A^2->bool)->bool)`]
    GROUP_ACTION_INJECTIVE)) THEN
  ASM_SIMP_TAC[GROUP_ACTION_LATTICE_VERTEX_ACTION;
               LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES] THEN
  DISCH_THEN SUBST1_TAC THEN MESON_TAC[]);;

(* A matrix of determinant u p^2 with a unit entry moves the standard        *)
(* vertex.                                                                   *)
let LATTICE_VERTEX_ACTION_STANDARD_NE = prove
 (`!(R:B ring) (K:A ring) h p g u.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g IN group_carrier(general_linear_group K) /\
        (!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
               ==> (g:A^2^2)$i$j IN IMAGE h (ring_carrier R)) /\
        ring_unit R u /\
        ring_matrix_det K g = ring_mul K (h u) (ring_pow K (h p) 2) /\
        (?i j w. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2) /\
                 ring_unit R w /\ g$i$j = h w)
        ==> ~(lattice_vertex_action K g (standard_lattice_vertex (R,K) h) =
              standard_lattice_vertex (R,K) h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BRUHAT_TITS_DISTANCE_STANDARD_ACTION_EQ) THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o AP_TERM
    `graph_distance (bruhat_tits_edges (R,K) (h:B->A))
       (standard_lattice_vertex (R,K) h)`) THEN
    REWRITE_TAC[th; GRAPH_DISTANCE_REFL]) THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The neighbour theorem and the darts.                                      *)
(* ------------------------------------------------------------------------- *)

let BRUHAT_TITS_ADJACENT_STANDARD_VERTEX = prove
 (`!(R:B ring) (K:A ring) h p n s.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        n = ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p) /\
        (!t. t IN ring_carrier R
             ==> s t = ring_mat2 (h t) (ring_1 K) (ring_1 K) (ring_0 K))
        ==> {standard_lattice_vertex (R,K) h,
             lattice_vertex_action K n (standard_lattice_vertex (R,K) h)} IN
            bruhat_tits_edges (R,K) h /\
            (!t. t IN ring_carrier R
                 ==> lattice_vertex_action K (s t)
                       (standard_lattice_vertex (R,K) h) =
                     standard_lattice_vertex (R,K) h) /\
            (!y. {standard_lattice_vertex (R,K) h, y} IN
                 bruhat_tits_edges (R,K) h
                 ==> y = lattice_vertex_action K n
                           (standard_lattice_vertex (R,K) h) \/
                     ?t. t IN ring_carrier R /\
                         y = lattice_vertex_action K
                               (ring_matrix_mul K (s t) n)
                               (standard_lattice_vertex (R,K) h)) /\
            (!t t'. t IN ring_carrier R /\ t' IN ring_carrier R
                    ==> (lattice_vertex_action K (ring_matrix_mul K (s t) n)
                           (standard_lattice_vertex (R,K) h) =
                         lattice_vertex_action K (ring_matrix_mul K (s t') n)
                           (standard_lattice_vertex (R,K) h) <=>
                         ring_divides R p (ring_sub R t t'))) /\
            (!t. t IN ring_carrier R
                 ==> ~(lattice_vertex_action K n
                         (standard_lattice_vertex (R,K) h) =
                       lattice_vertex_action K (ring_matrix_mul K (s t) n)
                         (standard_lattice_vertex (R,K) h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN
   `n = ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p)`
   SUBST_ALL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_INTEGRAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K) /\
    ~(ring_1 K:A = ring_0 K) /\ integral_domain K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; field];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d:A. a IN ring_carrier K /\ b IN ring_carrier K /\
                c IN ring_carrier K /\ d IN ring_carrier K /\
                ~(ring_sub K (ring_mul K a d) (ring_mul K b c) = ring_0 K)
                ==> ring_mat2 a b c d IN group_carrier(general_linear_group K)`
  (LABEL_TAC "GL") THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p) IN
    group_carrier(general_linear_group K) /\
    (!t. t IN ring_carrier R
         ==> ring_mat2 (h t) (ring_1 K) (ring_1 K) (ring_0 K) IN
             group_carrier(general_linear_group K) /\
             ring_matrix_mul K
               (ring_mat2 (h t) (ring_1 K) (ring_1 K) (ring_0 K))
               (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)) =
             ring_mat2 (h t) (h p) (ring_1 K) (ring_0 K) /\
             ring_mat2 (h t) (h p) (ring_1 K) (ring_0 K) IN
             group_carrier(general_linear_group K))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "GL" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_LZERO;
                   RING_SUB_RZERO];
      ALL_TAC] THEN
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "GL" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LID;
                   RING_SUB_LZERO; RING_NEG_EQ_0];
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1] THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
      TRY RING_IDENTITY_TAC THEN
      SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO; RING_0; RING_1];
      USE_THEN "GL" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_RID;
                   RING_SUB_LZERO; RING_NEG_EQ_0]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the edge to n L0 *)
    MATCH_MP_TAC BRUHAT_TITS_DISTANCE_1_EDGE THEN
    ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                 LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES] THEN
    MATCH_MP_TAC BRUHAT_TITS_DISTANCE_STANDARD_ACTION_EQ THEN
    MAP_EVERY EXISTS_TAC [`p:B`; `ring_1 R:B`] THEN
    ASM_REWRITE_TAC[MAT2_INTEGRAL_ENTRIES; RING_UNIT_1] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_POW_1] THEN
      RING_IDENTITY_TAC;
      MAP_EVERY EXISTS_TAC [`1`; `1`; `ring_1 R:B`] THEN
      ASM_REWRITE_TAC[DIMINDEX_2; ARITH; RING_UNIT_1; RING_MAT2_COMPONENT]];
    (* s t fixes the standard vertex *)
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC LATTICE_VERTEX_ACTION_STANDARD_INTEGRAL THEN
    EXISTS_TAC `ring_neg R (ring_1 R):B` THEN
    ASM_SIMP_TAC[MAT2_INTEGRAL_ENTRIES; RING_UNIT_NEG; RING_UNIT_1;
                 FUN_IN_IMAGE] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1] THEN
    RING_IDENTITY_TAC;
    (* the neighbours *)
    X_GEN_TAC `y:(A^2->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                   `y:(A^2->bool)->bool`]
      BRUHAT_TITS_STANDARD_EDGE_LATTICE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `L:A^2->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
      STANDARD_LATTICE_NEIGHBOURS) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[full_lattice]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
     (X_CHOOSE_THEN `t:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
     [DISJ1_TAC; DISJ2_TAC THEN EXISTS_TAC `t:B`] THEN
    ASM_SIMP_TAC[standard_lattice_vertex; LATTICE_VERTEX_ACTION_VERTEX;
                 FULL_LATTICE_STANDARD_LATTICE];
    (* the neighbours (s t n) L0 *)
    MAP_EVERY X_GEN_TAC [`t:B`; `t':B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                   `ring_mat2 ((h:B->A) t) (h p) (ring_1 K) (ring_0 K)`;
                   `ring_mat2 ((h:B->A) t') (h p) (ring_1 K) (ring_0 K)`;
                   `ring_mat2 ((h:B->A) p) (ring_0 K) (h (ring_sub R t' t))
                              (h p)`;
                   `(h:B->A) p`] LATTICE_VERTEX_ACTION_STANDARD_EQ_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT] THEN CONJ_TAC THENL
       [USE_THEN "GL" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_0; RING_SUB; RING_MUL_LZERO; RING_SUB_RZERO;
                     RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0];
        ASM_SIMP_TAC[RING_MATRIX_SCALAR_AS_MAT2; RING_MATRIX_MUL_MAT2; RING_0;
                     RING_1; RING_SUB] THEN
        REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
        RING_IDENTITY_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      ASM_CASES_TAC `ring_unit R (ring_sub R t t':B)` THENL
       [MATCH_MP_TAC(TAUT `F ==> p`) THEN
        UNDISCH_TAC
         `lattice_vertex_action K
            (ring_mat2 ((h:B->A) p) (ring_0 K) (h (ring_sub R t' t)) (h p))
            (standard_lattice_vertex (R,K) h) =
          standard_lattice_vertex (R,K) h` THEN
        REWRITE_TAC[GSYM IMP_CONJ_ALT; NOT_IMP] THEN
        MATCH_MP_TAC LATTICE_VERTEX_ACTION_STANDARD_NE THEN
        MAP_EVERY EXISTS_TAC [`p:B`; `ring_1 R:B`] THEN
        ASM_REWRITE_TAC[MAT2_INTEGRAL_ENTRIES; RING_UNIT_1] THEN
        ASM_SIMP_TAC[FUN_IN_IMAGE; RING_SUB] THEN CONJ_TAC THENL
         [USE_THEN "GL" MATCH_MP_TAC THEN
          ASM_SIMP_TAC[RING_0; RING_SUB; RING_MUL_LZERO; RING_SUB_RZERO;
                       RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0];
          ALL_TAC] THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_SUB] THEN
          RING_IDENTITY_TAC;
          ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`2`; `1`; `ring_sub R t' t:B`] THEN
        REWRITE_TAC[DIMINDEX_2; ARITH; RING_MAT2_COMPONENT] THEN
        SUBGOAL_THEN `ring_sub R t' t:B = ring_neg R (ring_sub R t t')`
        SUBST1_TAC THENL [ASM_SIMP_TAC[RING_NEG_SUB]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_UNIT_NEG; RING_SUB; RING_NEG_SUB];
        MP_TAC(ISPECL [`R:B ring`; `p:B`; `ring_sub R t t':B`]
          DVR_NONUNIT_MULTIPLE) THEN
        ASM_SIMP_TAC[RING_SUB; ring_divides]];
      REWRITE_TAC[ring_divides] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))) THEN
      SUBGOAL_THEN
       `ring_mat2 ((h:B->A) p) (ring_0 K) (h (ring_sub R t' t)) (h p) =
        ring_matrix_mul K (ring_matrix_scalar K (h p))
          (ring_mat2 (ring_1 K) (ring_0 K) (ring_neg K (h x)) (ring_1 K))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MATRIX_SCALAR_AS_MAT2; RING_MATRIX_MUL_MAT2; RING_0;
                     RING_1; RING_NEG] THEN
        REWRITE_TAC[RING_MAT2_EQ] THEN
        UNDISCH_TAC `ring_sub R t t' = ring_mul R p (x:B)` THEN
        DISCH_THEN(MP_TAC o AP_TERM `h:B->A`) THEN
        ASM_SIMP_TAC[RING_SUB] THEN DISCH_TAC THEN
        REPEAT CONJ_TAC THEN TRY RING_IDENTITY_TAC THEN
        UNDISCH_TAC
         `ring_sub K ((h:B->A) t) (h t') = ring_mul K (h p) (h x)` THEN
        RING_IDENTITY_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mat2 (ring_1 K) (ring_0 K) (ring_neg K ((h:B->A) x)) (ring_1 K)
        IN group_carrier(general_linear_group K)`
      ASSUME_TAC THENL
       [USE_THEN "GL" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_MUL_LID; RING_MUL_LZERO;
                     RING_SUB_RZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                     `ring_matrix_scalar K ((h:B->A) p):A^2^2`;
                     `ring_mat2 (ring_1 K) (ring_0 K) (ring_neg K ((h:B->A) x))
                                (ring_1 K)`;
                     `standard_lattice_vertex (R,K) (h:B->A)`]
        LATTICE_VERTEX_ACTION_MUL) THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP; FIELD_UNIT;
                   STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `lattice_vertex_action K
          (ring_mat2 (ring_1 K) (ring_0 K) (ring_neg K ((h:B->A) x))
                     (ring_1 K))
          (standard_lattice_vertex (R,K) h) =
        standard_lattice_vertex (R,K) h`
      SUBST1_TAC THENL
       [MATCH_MP_TAC LATTICE_VERTEX_ACTION_STANDARD_INTEGRAL THEN
        EXISTS_TAC `ring_1 R:B` THEN
        ASM_SIMP_TAC[MAT2_INTEGRAL_ENTRIES; RING_UNIT_1; FUN_IN_IMAGE;
                     RING_NEG] THEN
        ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_NEG] THEN
        REPEAT CONJ_TAC THEN
        (RING_IDENTITY_TAC ORELSE
         (TRY(USE_THEN "GL" MATCH_MP_TAC) THEN
          ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_MUL_LID;
                       RING_MUL_LZERO; RING_SUB_RZERO]));
        MATCH_MP_TAC LATTICE_VERTEX_ACTION_SCALAR THEN
        MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
        ASM_SIMP_TAC[FIELD_UNIT; STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]]];
    (* n L0 is not (s t n) L0 *)
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                   `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p)`;
                   `ring_mat2 ((h:B->A) t) (h p) (ring_1 K) (ring_0 K)`;
                   `ring_mat2 (ring_mul K ((h:B->A) p) (h t))
                              (ring_mul K (h p) (h p)) (ring_1 K) (ring_0 K)`;
                   `(h:B->A) p`] LATTICE_VERTEX_ACTION_STANDARD_EQ_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT] THEN CONJ_TAC THENL
       [USE_THEN "GL" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_0; RING_1; RING_MUL; RING_MUL_RZERO; RING_MUL_RID;
                     RING_SUB_LZERO; RING_NEG_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0];
        ASM_SIMP_TAC[RING_MATRIX_SCALAR_AS_MAT2; RING_MATRIX_MUL_MAT2; RING_0;
                     RING_1; RING_MUL] THEN
        REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
        RING_IDENTITY_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC LATTICE_VERTEX_ACTION_STANDARD_NE THEN
    MAP_EVERY EXISTS_TAC [`p:B`; `ring_neg R (ring_1 R):B`] THEN
    ASM_SIMP_TAC[MAT2_INTEGRAL_ENTRIES; RING_UNIT_NEG; RING_UNIT_1;
                 FUN_IN_IMAGE] THEN
    CONJ_TAC THENL
     [USE_THEN "GL" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL; RING_MUL_RZERO; RING_MUL_RID;
                   RING_SUB_LZERO; RING_NEG_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL] THEN
      RING_IDENTITY_TAC;
      MAP_EVERY EXISTS_TAC [`2`; `1`; `ring_1 R:B`] THEN
      ASM_REWRITE_TAC[DIMINDEX_2; ARITH; RING_UNIT_1; RING_MAT2_COMPONENT]]]);;

let BRUHAT_TITS_DART_STANDARD = prove
 (`!(R:B ring) (K:A ring) h p n s d.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        n = ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p) /\
        (!t. t IN ring_carrier R
             ==> s t = ring_mat2 (h t) (ring_1 K) (ring_1 K) (ring_0 K)) /\
        d IN graph_darts (bruhat_tits_edges (R,K) h)
        ==> ?g t. g IN group_carrier(general_linear_group K) /\
                  t IN ring_carrier R /\
                  lattice_vertex_action K g
                    (standard_lattice_vertex (R,K) h) = FST d /\
                  lattice_vertex_action K
                    (ring_matrix_mul K (ring_matrix_mul K g (s t)) n)
                    (standard_lattice_vertex (R,K) h) = SND d`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `d:((A^2->bool)->bool)#((A^2->bool)->bool)`
    PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(A^2->bool)->bool`
   (X_CHOOSE_THEN `y:(A^2->bool)->bool` SUBST1_TAC)) THEN
  REWRITE_TAC[IN_GRAPH_DARTS; FST; SND] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `n:A^2^2`;
                 `s:B->A^2^2`] BRUHAT_TITS_ADJACENT_STANDARD_VERTEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "fix")
    (CONJUNCTS_THEN2 (LABEL_TAC "nbr") (K ALL_TAC)))) THEN
  UNDISCH_THEN
   `n = ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p)`
   SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                 `bruhat_tits_edges (R,K) (h:B->A)`;
                 `x:(A^2->bool)->bool`; `y:(A^2->bool)->bool`]
    SIMPLE_GRAPH_EDGE) THEN
  ASM_REWRITE_TAC[SIMPLE_GRAPH_BRUHAT_TITS_EDGES] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `x:(A^2->bool)->bool`]
    EXISTS_LATTICE_VERTEX_ACTION_STANDARD_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ACTION_LATTICE_VERTEX_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GRAPH_ACTION_BRUHAT_TITS_EDGES) THEN
  ABBREV_TAC
   `y' = lattice_vertex_action K (group_inv(general_linear_group K) g)
          (y:(A^2->bool)->bool)` THEN
  SUBGOAL_THEN
   `{standard_lattice_vertex (R,K) (h:B->A), y'} IN
    bruhat_tits_edges (R,K) h /\
    y' IN lattice_vertices (R,K) h /\
    lattice_vertex_action K g y' = y`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y'" THEN
    SUBGOAL_THEN
     `lattice_vertex_action K (group_inv(general_linear_group K) g)
        (x:(A^2->bool)->bool) =
      standard_lattice_vertex (R,K) (h:B->A)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `lattice_vertex_action K (g:A^2^2)
                      (standard_lattice_vertex (R,K) (h:B->A)) = x`)) THEN
      MATCH_MP_TAC GROUP_ACTION_LINV THEN
      EXISTS_TAC `lattice_vertices (R,K) (h:B->A)` THEN
      ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`general_linear_group K:(A^2^2)group`;
                     `lattice_vertices (R,K) (h:B->A)`;
                     `bruhat_tits_edges (R,K) (h:B->A)`;
                     `lattice_vertex_action K:A^2^2->((A^2->bool)->bool)->
                                             ((A^2->bool)->bool)`;
                     `group_inv(general_linear_group K) (g:A^2^2)`;
                     `x:(A^2->bool)->bool`; `y:(A^2->bool)->bool`]
        GRAPH_ACTION_EDGE) THEN
      ASM_SIMP_TAC[GROUP_INV];
      ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES; GROUP_INV];
      MATCH_MP_TAC GROUP_ACTION_RINV THEN
      EXISTS_TAC `lattice_vertices (R,K) (h:B->A)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "nbr" (MP_TAC o SPEC `y':(A^2->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix K (g:A^2^2) /\
    (!t. t IN ring_carrier R ==> ring_matrix K ((s:B->A^2^2) t)) /\
    ring_matrix K (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP; RING_MATRIX_MAT2;
                 RING_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p) IN
    group_carrier(general_linear_group K) /\
    (!t. t IN ring_carrier R
         ==> ring_mat2 (h t) (ring_1 K) (ring_1 K) (ring_0 K) IN
             group_carrier(general_linear_group K))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_SUB_RZERO; RING_SUB_LZERO; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_UNIT_NEG; RING_UNIT_1; FIELD_UNIT] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC)) THENL
   [(* the neighbour is n L0: use s 0, which is its own inverse *)
    MAP_EVERY EXISTS_TAC
     [`ring_matrix_mul K (g:A^2^2) ((s:B->A^2^2) (ring_0 R))`;
      `ring_0 R:B`] THEN
    SUBGOAL_THEN
     `(s:B->A^2^2) (ring_0 R) =
      ring_mat2 (ring_0 K) (ring_1 K) (ring_1 K) (ring_0 K)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_0 K) (ring_1 K) (ring_1 K) (ring_0 K) IN
      group_carrier(general_linear_group K) /\
      lattice_vertex_action K
        (ring_mat2 (ring_0 K) (ring_1 K) (ring_1 K) (ring_0 K))
        (standard_lattice_vertex (R,K) (h:B->A)) =
      standard_lattice_vertex (R,K) h`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
        SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_LID;
                 RING_SUB_LZERO] THEN
        MESON_TAC[RING_UNIT_NEG; RING_UNIT_1];
        USE_THEN "fix" (fun th -> MP_TAC(MP (SPEC `ring_0 R:B` th)
          (ISPEC `R:B ring` RING_0))) THEN
        MATCH_MP_TAC EQ_IMP THEN
        REPEAT(AP_THM_TAC ORELSE AP_TERM_TAC) THEN
        ASM_SIMP_TAC[RING_0]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP; RING_0] THEN
    SUBGOAL_THEN
     `ring_matrix_mul K
        (ring_matrix_mul K
          (ring_matrix_mul K (g:A^2^2)
            (ring_mat2 (ring_0 K) (ring_1 K) (ring_1 K) (ring_0 K)))
          (ring_mat2 (ring_0 K) (ring_1 K) (ring_1 K) (ring_0 K)))
        (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p)) =
      ring_matrix_mul K g
        (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_matrix K (ring_mat2 (ring_0 K) (ring_1 K) (ring_1 K) (ring_0 K)
                       :A^2^2)`
      ASSUME_TAC THENL
       [SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL] THEN
      AP_TERM_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_mul K
          (ring_mat2 (ring_0 K) (ring_1 K) (ring_1 K) (ring_0 K))
          (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p)) =
        ring_mat2 (ring_0 K) (h p) (ring_1 K) (ring_0 K)`
      SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1] THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
      TRY RING_IDENTITY_TAC THEN
      SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_RZERO;
               RING_ADD_LZERO; RING_0; RING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `g:A^2^2`;
                   `ring_mat2 (ring_0 K) (ring_1 K) (ring_1 K) (ring_0 K)
                      :A^2^2`;
                   `standard_lattice_vertex (R,K) (h:B->A)`]
      LATTICE_VERTEX_ACTION_MUL) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `g:A^2^2`;
                   `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p)`;
                   `standard_lattice_vertex (R,K) (h:B->A)`]
      LATTICE_VERTEX_ACTION_MUL) THEN
    ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
    REPEAT DISCH_TAC THEN ASM_SMT_TAC[];
    MAP_EVERY EXISTS_TAC [`g:A^2^2`; `t:B`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(s:B->A^2^2) t =
      ring_mat2 ((h:B->A) t) (ring_1 K) (ring_1 K) (ring_0 K)`
    SUBST_ALL_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `g:A^2^2`;
                   `ring_mat2 ((h:B->A) t) (ring_1 K) (ring_1 K) (ring_0 K)`;
                   `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p)`]
      RING_MATRIX_MUL_ASSOC) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `g:A^2^2`;
                   `ring_matrix_mul K
                      (ring_mat2 ((h:B->A) t) (ring_1 K) (ring_1 K) (ring_0 K))
                      (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))`;
                   `standard_lattice_vertex (R,K) (h:B->A)`]
      LATTICE_VERTEX_ACTION_MUL) THEN
    ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                 RING_MATRIX_MUL_GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `y' = lattice_vertex_action K
                     (ring_matrix_mul K
                       (ring_mat2 ((h:B->A) t) (ring_1 K) (ring_1 K)
                                  (ring_0 K))
                       (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)))
                     (standard_lattice_vertex (R,K) h)`)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Parities and type preservation.                                           *)
(* ------------------------------------------------------------------------- *)

(* In a tree the parity of distances is additive.                            *)
let GRAPH_TREE_DISTANCE_EVEN = prove
 (`!V E a b c:A.
        graph_tree V E /\ a IN V /\ b IN V /\ c IN V
        ==> (EVEN(graph_distance E a c) <=>
             (EVEN(graph_distance E a b) <=> EVEN(graph_distance E b c)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `simple_graph V (E:(A->bool)->bool) /\ graph_reachable E b c`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[graph_tree; connected_graph]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP GRAPH_DISTANCE_WALK) THEN
  ABBREV_TAC `d = graph_distance E (b:A) c` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k. k <= d
        ==> (q:num->A) k IN V /\
            (EVEN(graph_distance E a (q k)) <=>
             (EVEN(graph_distance E a b) <=> EVEN k))`
  (MP_TAC o SPEC `d:num`) THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[EVEN] THEN CONV_TAC TAUT; ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `{(q:num->A) k,q(SUC k)} IN E` ASSUME_TAC THENL
     [UNDISCH_TAC `graph_walk E (q:num->A) d` THEN
      REWRITE_TAC[graph_walk; ADD1] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[SIMPLE_GRAPH_EDGE]; ALL_TAC] THEN
    UNDISCH_TAC
     `EVEN(graph_distance E (a:A) ((q:num->A) k)) <=>
      (EVEN(graph_distance E a b) <=> EVEN k)` THEN
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `a:A`;
                   `(q:num->A) k`; `(q:num->A)(SUC k)`]
      GRAPH_TREE_DISTANCE_EDGE) THEN
    ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[EVEN_ADD; EVEN; ARITH] THEN
    CONV_TAC TAUT;
    ASM_REWRITE_TAC[LE_REFL]]);;

(* An invertible 2x2 matrix is p^e times an integral matrix with a unit      *)
(* entry.                                                                    *)
let DVR_MAT2_NORMAL_FORM = prove
 (`!(R:B ring) (K:A ring) h p (m:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        m IN group_carrier(general_linear_group K)
        ==> ?e. (!i j. 1 <= i /\ i <= dimindex(:2) /\
                       1 <= j /\ j <= dimindex(:2)
                       ==> ring_mul K (group_zpow (unit_group K) (h p) (--e))
                                      (m$i$j) IN IMAGE h (ring_carrier R)) /\
                (?i j w. 1 <= i /\ i <= dimindex(:2) /\
                         1 <= j /\ j <= dimindex(:2) /\ ring_unit R w /\
                         ring_mul K (group_zpow (unit_group K) (h p) (--e))
                                    (m$i$j) = h w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "int") (LABEL_TAC "unit"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `integral_domain(K:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  ABBREV_TAC `ip = ideal_generated R {p:B}` THEN
  ABBREV_TAC `v = dedekind_valuation (R,K) (h:B->A) ip` THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier K /\ ~(x = ring_0 K) /\
          y IN ring_carrier K /\ ~(y = ring_0 K)
          ==> ring_mul K x y IN ring_carrier K /\
              ~(ring_mul K x y = ring_0 K) /\
              (v:A->int)(ring_mul K x y) = v x + v y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    EXPAND_TAC "v" THEN MATCH_MP_TAC DEDEKIND_VALUATION_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the entries, one of them nonzero *)
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
          ==> (m:A^2^2)$i$j IN ring_carrier K`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(m:A^2^2) IN group_carrier(general_linear_group K)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2) /\
          ~((m:A^2^2)$i$j = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_2] THEN
    MATCH_MP_TAC(MESON[]
     `~(!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> (P:num->num->bool) i j)
      ==> ?i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ ~P i j`) THEN
    REWRITE_TAC[FORALL_1_2_2] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_matrix_det K (m:A^2^2) = ring_0 K)` MP_TAC THENL
     [UNDISCH_TAC `(m:A^2^2) IN group_carrier(general_linear_group K)` THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FIELD_UNIT];
      ALL_TAC] THEN
    SUBST1_TAC(ISPEC `m:A^2^2` RING_MAT2_EXPAND) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MUL_LZERO; RING_SUB_REFL;
                 RING_0];
    ALL_TAC] THEN
  (* the largest e with p^e dividing every entry *)
  ABBREV_TAC
   `B = abs((v:A->int)((m:A^2^2)$1$1)) + abs(v(m$1$2)) +
        abs(v(m$2$1)) + abs(v(m$2$2))` THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
          ==> abs((v:A->int)((m:A^2^2)$i$j)) <= B`
  (LABEL_TAC "absb") THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[DIMINDEX_2] THEN
    MP_TAC(BETA_RULE(ISPEC
     `\i j. abs((v:A->int)((m:A^2^2)$i$j)) <=
            abs(v(m$1$1)) + abs(v(m$1$2)) + abs(v(m$2$1)) + abs(v(m$2$2))`
     FORALL_1_2_2)) THEN
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(fst(EQ_IMP_RULE(BETA_RULE(INST
   [`\d:int. !i j. 1 <= i /\ i <= dimindex(:2) /\
                   1 <= j /\ j <= dimindex(:2)
                   ==> (m:A^2^2)$i$j = ring_0 K \/
                       B - d <= (v:A->int)(m$i$j)`,
    `P:int->bool`] INT_WOP)))) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `&2 * B:int` THEN CONJ_TAC THENL
     [USE_THEN "absb" (MP_TAC o SPECL [`1`; `1`]) THEN
      REWRITE_TAC[DIMINDEX_2; ARITH] THEN INT_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`i1:num`; `j1:num`] THEN STRIP_TAC THEN
      DISJ2_TAC THEN USE_THEN "absb" (MP_TAC o SPECL [`i1:num`; `j1:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; INT_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "Q") (LABEL_TAC "min")))) THEN
  EXISTS_TAC `B - d0:int` THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `--(B - d0):int`]
    DVR_ZPOW_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z = group_zpow (unit_group K) ((h:B->A) p) (--(B - d0))` THEN
  STRIP_TAC THEN
  (* an entry of value exactly B - d0 *)
  SUBGOAL_THEN
   `?i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2) /\
          ~((m:A^2^2)$i$j = ring_0 K) /\ (v:A->int)(m$i$j) = B - d0`
  (X_CHOOSE_THEN `i3:num` (X_CHOOSE_THEN `j3:num` STRIP_ASSUME_TAC)) THENL
   [ASM_CASES_TAC `d0:int = &0` THENL
     [MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "absb" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "Q" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
      INT_ARITH_TAC;
      REMOVE_THEN "min" (MP_TAC o SPEC `d0 - &1:int`) THEN
      ASM_SIMP_TAC[INT_ARITH `~(d0:int = &0) /\ &0 <= d0 ==> &0 <= d0 - &1`;
                   INT_ARITH `~(d0 <= d0 - &1:int)`] THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; DE_MORGAN_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `i1:num` (X_CHOOSE_THEN `j1:num`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`i1:num`; `j1:num`] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "Q" (MP_TAC o SPECL [`i1:num`; `j1:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
      UNDISCH_TAC `~(B - (d0 - &1) <= (v:A->int)((m:A^2^2)$i1$j1))` THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i2:num`; `j2:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(m:A^2^2)$i2$j2 = ring_0 K` THENL
     [ASM_SIMP_TAC[RING_MUL_RZERO] THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_0 R:B` THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(m:A^2^2)$i2$j2 IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "int" (fun th -> MP_TAC(MP
     (SPEC `ring_mul K z ((m:A^2^2)$i2$j2)` th)
     (MP (SPECL [`K:A ring`; `z:A`; `(m:A^2^2)$i2$j2`] RING_MUL)
         (CONJ (ASSUME `(z:A) IN ring_carrier K`)
               (ASSUME `(m:A^2^2)$i2$j2 IN ring_carrier K`))))) THEN
    DISCH_THEN SUBST1_TAC THEN DISJ2_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "Q" (MP_TAC o SPECL [`i2:num`; `j2:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    INT_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`i3:num`; `j3:num`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(m:A^2^2)$i3$j3 IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul K z ((m:A^2^2)$i3$j3) IN ring_carrier K`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul K z ((m:A^2^2)$i3$j3) IN IMAGE (h:B->A) {u | ring_unit R u}`
    MP_TAC THENL
     [USE_THEN "unit" (fun th -> REWRITE_TAC[MP
        (SPEC `ring_mul K z ((m:A^2^2)$i3$j3)` th)
        (ASSUME `ring_mul K z ((m:A^2^2)$i3$j3) IN ring_carrier K`)]) THEN
      ASM_SIMP_TAC[INT_ADD_LINV];
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]]);;

(* The distance from the standard vertex to its image under m has the parity *)
(* of the valuation of det m.                                                *)
let BRUHAT_TITS_DISTANCE_STANDARD_ACTION_EVEN = prove
 (`!(R:B ring) (K:A ring) h p m u k.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        m IN group_carrier(general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K m =
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k)
        ==> (EVEN(graph_distance (bruhat_tits_edges (R,K) h)
                    (standard_lattice_vertex (R,K) h)
                    (lattice_vertex_action K m
                       (standard_lattice_vertex (R,K) h))) <=>
             (&2:int) divides k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `m:A^2^2`]
    DVR_MAT2_NORMAL_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN2 (LABEL_TAC "nf")
    (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
      (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `--e:int`]
    DVR_ZPOW_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `k:int`]
    DVR_ZPOW_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "int") (LABEL_TAC "unit"))))))) THEN
  ABBREV_TAC `ip = ideal_generated R {p:B}` THEN
  ABBREV_TAC `v = dedekind_valuation (R,K) (h:B->A) ip` THEN
  ABBREV_TAC `q = group_zpow (unit_group K) ((h:B->A) p) k` THEN
  ABBREV_TAC `z = group_zpow (unit_group K) ((h:B->A) p) (--e)` THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `integral_domain(K:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier K /\ ~(x = ring_0 K) /\
          y IN ring_carrier K /\ ~(y = ring_0 K)
          ==> ring_mul K x y IN ring_carrier K /\
              ~(ring_mul K x y = ring_0 K) /\
              (v:A->int)(ring_mul K x y) = v x + v y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    EXPAND_TAC "v" THEN MATCH_MP_TAC DEDEKIND_VALUATION_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:B->A) u IN ring_carrier K /\ ~(h u = ring_0 K) /\
    (v:A->int)(h u) = &0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(h:B->A) u IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    USE_THEN "unit" (fun th -> MP_TAC(MP (SPEC `(h:B->A) u` th)
      (ASSUME `(h:B->A) u IN ring_carrier K`))) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the integral matrix m' = z m *)
  SUBGOAL_THEN
   `(ring_matrix_scalar K z:A^2^2) IN
    group_carrier(general_linear_group K) /\
    ring_matrix K (m:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP; FIELD_UNIT;
                 RING_MATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul K (ring_matrix_scalar K z) (m:A^2^2) IN
    group_carrier(general_linear_group K) /\
    (!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
           ==> (ring_matrix_mul K (ring_matrix_scalar K z) m)$i$j =
               ring_mul K z ((m:A^2^2)$i$j)) /\
    ring_matrix_det K (ring_matrix_mul K (ring_matrix_scalar K z) m) =
    ring_mul K (ring_pow K z 2) (ring_matrix_det K m) /\
    lattice_vertex_action K (ring_matrix_mul K (ring_matrix_scalar K z) m)
      (standard_lattice_vertex (R,K) (h:B->A)) =
    lattice_vertex_action K m (standard_lattice_vertex (R,K) h)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; LAMBDA_BETA];
      ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_SCALAR;
                   RING_MATRIX_DET_SCALAR; DIMINDEX_2];
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                     `ring_matrix_scalar K z:A^2^2`; `m:A^2^2`;
                     `standard_lattice_vertex (R,K) (h:B->A)`]
        LATTICE_VERTEX_ACTION_MUL) THEN
      ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
      DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC LATTICE_VERTEX_ACTION_SCALAR THEN
      MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
      ASM_SIMP_TAC[FIELD_UNIT; LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES;
                   STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]];
    ALL_TAC] THEN
  ABBREV_TAC
   `m' = ring_matrix_mul K (ring_matrix_scalar K z) (m:A^2^2)` THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_INTEGRAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
          ==> (m':A^2^2)$i$j IN IMAGE (h:B->A) (ring_carrier R)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(m':A^2^2)$i'$j' = ring_mul K z ((m:A^2^2)$i'$j')`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "nf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the determinant of m' *)
  SUBGOAL_THEN
   `ring_matrix_det K (m':A^2^2) IN IMAGE (h:B->A) (ring_carrier R) /\
    ~(ring_matrix_det K m' = ring_0 K) /\
    (v:A->int)(ring_matrix_det K m') = k - &2 * e`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBST1_TAC(ISPEC `m':A^2^2` RING_MAT2_EXPAND) THEN
      SUBGOAL_THEN
       `(m':A^2^2)$1$1 IN IMAGE (h:B->A) (ring_carrier R) /\
        m'$1$2 IN IMAGE h (ring_carrier R) /\
        m'$2$1 IN IMAGE h (ring_carrier R) /\
        m'$2$2 IN IMAGE h (ring_carrier R)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[DIMINDEX_2; ARITH];
        ASM_SIMP_TAC[RING_MATRIX_DET_MAT2]];
      UNDISCH_TAC `(m':A^2^2) IN group_carrier(general_linear_group K)` THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FIELD_UNIT];
      ASM_SIMP_TAC[RING_POW_2] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= k - &2 * e:int` ASSUME_TAC THENL
   [USE_THEN "int" (MP_TAC o SPEC `ring_matrix_det K (m':A^2^2)`) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `k' = num_of_int(k - &2 * e)` THEN
  SUBGOAL_THEN `&k' = k - &2 * e:int` ASSUME_TAC THENL
   [EXPAND_TAC "k'" THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  (* det m' = h u' p^k' for a unit u' *)
  UNDISCH_THEN
   `ring_matrix_det K (m':A^2^2) =
    ring_mul K (ring_pow K z 2) (ring_matrix_det K (m:A^2^2))`
   (K ALL_TAC) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `ring_matrix_det K (m':A^2^2)`; `k':num`]
    DVR_VALUATION_UNIT_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u':B` STRIP_ASSUME_TAC) THEN
  (* the distance *)
  SUBGOAL_THEN
   `graph_distance (bruhat_tits_edges (R,K) (h:B->A))
      (standard_lattice_vertex (R,K) h)
      (lattice_vertex_action K m (standard_lattice_vertex (R,K) h)) = k'`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `lattice_vertex_action K (m':A^2^2)
                    (standard_lattice_vertex (R,K) (h:B->A)) =
                  lattice_vertex_action K m (standard_lattice_vertex (R,K) h)`))
    THEN MATCH_MP_TAC BRUHAT_TITS_DISTANCE_STANDARD_ACTION_EQ THEN
    MAP_EVERY EXISTS_TAC [`p:B`; `u':B`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`i:num`; `j:num`; `w:B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EVEN_INT_DIVIDES_2] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INTEGER_RULE
   `!d k e:int. d divides (k - d * e) <=> d divides k`]);;
