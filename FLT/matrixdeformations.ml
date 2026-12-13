(* ========================================================================= *)
(* Matrix representations as the deformation lifts: a layer of the bridge    *)
(* from pro-couples to Galois representations rho: G -> GL_n(A) as usually   *)
(* stated. The lifts act on free_module a {i | i < n}, functions indexed     *)
(* from 0, and matrices act on the ring vectors A^N, indexed from 1;         *)
(* shift_vector and unshift_vector are mutually inverse module homomorphisms *)
(* between free_module a {i | i < dimindex(:N)} and ring_vector_module a     *)
(* (MODULE_HOMOMORPHISM_SHIFT_VECTOR, MODULE_HOMOMORPHISM_UNSHIFT_VECTOR).   *)
(* For a homomorphism r: G -> GL_N(a), matrix_action a r is the              *)
(* corresponding action on free_module a {i | i < dimindex(:N)}, a G-module  *)
(* structure (GROUP_MODULE_MATRIX_ACTION), and every G-module structure on   *)
(* that free module is of this form (GROUP_MODULE_IMP_MATRIX_ACTION).        *)
(* Reducing the matrices by a ring homomorphism p reduces the action         *)
(* (MATRIX_ACTION_RESIDUE), so if r reduces to rb then matrix_action a r is  *)
(* a deformation lift of matrix_action k rb                                  *)
(* (DEFORMATION_LIFT_MATRIX_ACTION); and the action makes the free module a  *)
(* discrete G-module iff r has open kernel                                   *)
(* (DISCRETE_GROUP_MODULE_MATRIX_ACTION). Hence a continuous homomorphism    *)
(* rho from a topological group to GL_N(a) with the j-adic topology          *)
(* (adicmatrixgroups.ml) gives, for each exponent n, a continuous            *)
(* deformation lift over a/j^n of the reduction rb of rho, whose class lies  *)
(* in continuous_deformations                                                *)
(* (CONTINUOUS_DEFORMATION_LIFT_GENERAL_LINEAR_ADIC,                         *)
(* CONTINUOUS_DEFORMATIONS_GENERAL_LINEAR_ADIC). Two such lifts are strictly *)
(* equivalent iff the representations are conjugate by a matrix congruent to *)
(* 1 (STRICTLY_EQUIVALENT_LIFTS_MATRIX_ACTION), so the deformation classes   *)
(* of matrix lifts are the conjugacy classes under such matrices             *)
(* (DEFORMATION_CLASS_MATRIX_ACTION_EQ), and deformations_map along a ring   *)
(* homomorphism f sends the class of matrix_action a r to that of            *)
(* matrix_action b of the matrices mapped by f                               *)
(* (DEFORMATIONS_MAP_MATRIX_ACTION).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 33 theorems of this file are kept.  *)

needs "FLT/contdeformation.ml";;
needs "FLT/adicmatrixgroups.ml";;

(* ------------------------------------------------------------------------- *)
(* Vectors indexed from 0 and from 1. shift_vector v = lambda i. v(i - 1)    *)
(* and unshift_vector x, the restriction to {i | i < dimindex(:N)} of \i.    *)
(* x$(i + 1), are inverse on EXTENSIONAL vectors                             *)
(* (UNSHIFT_VECTOR_SHIFT_VECTOR, SHIFT_VECTOR_UNSHIFT_VECTOR), map           *)
(* free_module a {i | i < dimindex(:N)} and ring_vector_module a into each   *)
(* other (SHIFT_VECTOR_IN_RING_VECTOR, UNSHIFT_VECTOR_IN_FREE_MODULE) and    *)
(* are module homomorphisms (MODULE_HOMOMORPHISM_SHIFT_VECTOR,               *)
(* MODULE_HOMOMORPHISM_UNSHIFT_VECTOR).                                      *)
(* ------------------------------------------------------------------------- *)

let shift_vector = new_definition
 `(shift_vector:(num->A)->A^N) v = lambda i. v(i - 1)`;;

let unshift_vector = new_definition
 `unshift_vector (x:A^N) =
        RESTRICTION {i:num | i < dimindex(:N)} (\i. x$(i + 1))`;;

let SHIFT_VECTOR_COMPONENT = prove
 (`!(v:num->A) i.
        1 <= i /\ i <= dimindex(:N) ==> (shift_vector v:A^N)$i = v(i - 1)`,
  SIMP_TAC[shift_vector; LAMBDA_BETA]);;

let UNSHIFT_VECTOR_SHIFT_VECTOR = prove
 (`!v:num->A.
        EXTENSIONAL {i | i < dimindex(:N)} v
        ==> unshift_vector(shift_vector v:A^N) = v`,
  REWRITE_TAC[GEN_REWRITE_RULE (BINDER_CONV o BINDER_CONV o LAND_CONV) [IN]
               IN_EXTENSIONAL; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; unshift_vector; RESTRICTION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[SHIFT_VECTOR_COMPONENT; ARITH_RULE `1 <= i + 1`;
               ARITH_RULE `i < n ==> i + 1 <= n`; ADD_SUB]);;

let SHIFT_VECTOR_UNSHIFT_VECTOR = prove
 (`!x:A^N. shift_vector(unshift_vector x) = x`,
  SIMP_TAC[CART_EQ; SHIFT_VECTOR_COMPONENT] THEN
  SIMP_TAC[unshift_vector; RESTRICTION; IN_ELIM_THM; SUB_ADD;
           ARITH_RULE `1 <= i /\ i <= n ==> i - 1 < n`]);;

let SHIFT_VECTOR_IN_RING_VECTOR = prove
 (`!(a:A ring) v.
        (!i. i < dimindex(:N) ==> v i IN ring_carrier a)
        ==> ring_vector a (shift_vector v:A^N)`,
  SIMP_TAC[ring_vector; SHIFT_VECTOR_COMPONENT;
           ARITH_RULE `1 <= i /\ i <= n ==> i - 1 < n`]);;

let UNSHIFT_VECTOR_IN_FREE_MODULE = prove
 (`!(a:A ring) (x:A^N).
        ring_vector a x
        ==> unshift_vector x IN
            group_carrier(FST(free_module a {i | i < dimindex(:N)}))`,
  REWRITE_TAC[ring_vector; CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[unshift_vector; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    ASM_SIMP_TAC[unshift_vector; RESTRICTION; IN_ELIM_THM;
                 ARITH_RULE `1 <= i + 1`; ARITH_RULE `i < n ==> i + 1 <= n`];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < dimindex(:N)}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]]);;

let UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE = prove
 (`!(a:A ring) v.
        v IN group_carrier(FST(free_module a {i | i < dimindex(:N)}))
        ==> unshift_vector(shift_vector v:A^N) = v`,
  SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; UNSHIFT_VECTOR_SHIFT_VECTOR]);;

let SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE = prove
 (`!(a:A ring) v.
        v IN group_carrier(FST(free_module a {i | i < dimindex(:N)}))
        ==> ring_vector a (shift_vector v:A^N)`,
  SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; SHIFT_VECTOR_IN_RING_VECTOR]);;

let MODULE_HOMOMORPHISM_SHIFT_VECTOR = prove
 (`!a:A ring.
        module_homomorphism a
         (free_module a {i | i < dimindex(:N)},
          ring_vector_module a:(A^N)group#(A->A^N->A^N))
         shift_vector`,
  GEN_TAC THEN
  REWRITE_TAC[FREE_MODULE; ring_vector_module; module_homomorphism;
              GROUP_HOMOMORPHISM; SUM_GROUP_CLAUSES; RING_VECTOR_GROUP;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              IN_CARTESIAN_PRODUCT] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[SHIFT_VECTOR_IN_RING_VECTOR];
    SIMP_TAC[CART_EQ; LAMBDA_BETA; SHIFT_VECTOR_COMPONENT; RESTRICTION;
             IN_ELIM_THM; ARITH_RULE `1 <= i /\ i <= n ==> i - 1 < n`];
    SIMP_TAC[CART_EQ; LAMBDA_BETA; SHIFT_VECTOR_COMPONENT; RESTRICTION;
             IN_ELIM_THM; ARITH_RULE `1 <= i /\ i <= n ==> i - 1 < n`]]);;

let MODULE_HOMOMORPHISM_UNSHIFT_VECTOR = prove
 (`!a:A ring.
        module_homomorphism a
         (ring_vector_module a:(A^N)group#(A->A^N->A^N),
          free_module a {i | i < dimindex(:N)})
         unshift_vector`,
  GEN_TAC THEN
  REWRITE_TAC[FREE_MODULE; ring_vector_module; module_homomorphism;
              GROUP_HOMOMORPHISM; SUM_GROUP_CLAUSES; RING_VECTOR_GROUP;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:A^N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `x:A^N`] UNSHIFT_VECTOR_IN_FREE_MODULE) THEN
    ASM_REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                    CONJ_ASSOC];
    ALL_TAC; ALL_TAC] THEN
  SIMP_TAC[unshift_vector; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; ARITH_RULE `1 <= i + 1`;
               ARITH_RULE `i < n ==> i + 1 <= n`]);;

(* ------------------------------------------------------------------------- *)
(* Matrix representations as group modules. matrix_action a r g v =          *)
(* unshift_vector(r g * shift_vector v). For r a homomorphism to GL_N(a)     *)
(* this is a G-module structure on the free module                           *)
(* (GROUP_MODULE_MATRIX_ACTION: RING_MATRIX_VECTOR_MUL_1 and                 *)
(* RING_MATRIX_VECTOR_MUL_ASSOC give the action laws, and each matrix_action *)
(* a r g is a composite of module homomorphisms). Conversely, for a G-module *)
(* structure rho the matrices ring_matrix_of a (shift_vector o rho g o       *)
(* unshift_vector) of the conjugated module automorphisms form a             *)
(* homomorphism r with rho g = matrix_action a r g on the free module        *)
(* (GROUP_MODULE_IMP_MATRIX_ACTION, by                                       *)
(* RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP and                                *)
(* RING_MATRIX_EQ_VECTOR_MUL_BASIS). A matrix fixes every vector of the free *)
(* module iff it is the identity (RING_MATRIX_VECTOR_MUL_FIXES_FREE_MODULE). *)
(* A scalar matrix c acts as the scalar c (MATRIX_ACTION_SCALAR).            *)
(* ------------------------------------------------------------------------- *)

let matrix_action = new_definition
 `matrix_action (a:A ring) (r:H->A^N^N) g (v:num->A) =
        unshift_vector(ring_matrix_vector_mul a (r g) (shift_vector v:A^N))`;;

let GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX = prove
 (`!(G:H group) (a:A ring) (r:H->A^N^N) g.
        group_homomorphism (G,general_linear_group a) r /\
        g IN group_carrier G
        ==> ring_matrix a (r g)`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let GROUP_MODULE_MATRIX_ACTION = prove
 (`!(a:A ring) (G:H group) (r:H->A^N^N).
        group_homomorphism (G,general_linear_group a) r
        ==> group_module a G (free_module a {i | i < dimindex(:N)})
                         (matrix_action a r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ring_matrix a ((r:H->A^N^N) g)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (r:H->A^N^N) (group_carrier G) SUBSET
      group_carrier(general_linear_group a)` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_module; MODULE_FREE_MODULE; group_action] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[matrix_action] THEN
    MATCH_MP_TAC UNSHIFT_VECTOR_IN_FREE_MODULE THEN
    REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
    X_GEN_TAC `v:num->A` THEN REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[matrix_action; GENERAL_LINEAR_GROUP] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_VECTOR_MUL_1 o
      rand o lhand o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SHIFT_VECTOR_IN_RING_VECTOR THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC UNSHIFT_VECTOR_SHIFT_VECTOR THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:H`; `h:H`; `v:num->A`] THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR;
                 GENERAL_LINEAR_GROUP] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_ASSOC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC SHIFT_VECTOR_IN_RING_VECTOR THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `matrix_action a (r:H->A^N^N) g =
      unshift_vector o ring_matrix_vector_mul a (r g) o
      (shift_vector:(num->A)->A^N)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; matrix_action]; ALL_TAC] THEN
    MATCH_MP_TAC(INST_TYPE [`:A^N`,`:C`] MODULE_HOMOMORPHISM_COMPOSE) THEN
    EXISTS_TAC `ring_vector_module a:(A^N)group#(A->A^N->A^N)` THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_UNSHIFT_VECTOR] THEN
    MATCH_MP_TAC(INST_TYPE [`:A^N`,`:C`; `:A^N`,`:D`]
      MODULE_HOMOMORPHISM_COMPOSE) THEN
    EXISTS_TAC `ring_vector_module a:(A^N)group#(A->A^N->A^N)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SHIFT_VECTOR;
                 MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL]]);;

let GROUP_MODULE_IMP_MATRIX_ACTION = prove
 (`!(a:A ring) (G:H group) rho.
        group_module a G (free_module a {i | i < dimindex(:N)}) rho
        ==> ?r:H->A^N^N.
              group_homomorphism (G,general_linear_group a) r /\
              !g v. g IN group_carrier G /\
                    v IN group_carrier
                          (FST(free_module a {i | i < dimindex(:N)}))
                    ==> rho g v = matrix_action a r g v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "hom" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module (a:A ring) {i | i < dimindex(:N)}))
        ==> unshift_vector(shift_vector v:A^N) = v`
  (LABEL_TAC "us0") THENL
   [REWRITE_TAC[UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier (G:H group) /\
          y IN group_carrier(FST(free_module (a:A ring) {i | i < dimindex(:N)}))
          ==> unshift_vector
               (shift_vector((rho:H->(num->A)->num->A) g y):A^N) = rho g y`
  (LABEL_TAC "us") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE THEN
    EXISTS_TAC `a:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier (G:H group) /\
          y IN group_carrier(FST(free_module (a:A ring) {i | i < dimindex(:N)}))
          ==> (rho:H->(num->A)->num->A) (group_inv G g) (rho g y) = y /\
              rho g (rho (group_inv G g) y) = y`
  (LABEL_TAC "inv") THENL
   [ASM_SMT_TAC[GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (G:H group)
        ==> module_homomorphism (a:A ring)
             (ring_vector_module a,ring_vector_module a)
             ((shift_vector:(num->A)->A^N) o
              (rho:H->(num->A)->num->A) g o
              (unshift_vector:A^N->num->A))`
  (LABEL_TAC "mh") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (a:A ring) {i | i < dimindex(:N)}` THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_SHIFT_VECTOR] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (a:A ring) {i | i < dimindex(:N)}` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_UNSHIFT_VECTOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (G:H group)
        ==> module_isomorphism (a:A ring)
             (ring_vector_module a,ring_vector_module a)
             ((shift_vector:(num->A)->A^N) o
              (rho:H->(num->A)->num->A) g o
              (unshift_vector:A^N->num->A))`
  (LABEL_TAC "mi") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`a:A ring`;
                   `ring_vector_module a:(A^N)group#(A->A^N->A^N)`;
                   `ring_vector_module a:(A^N)group#(A->A^N->A^N)`;
                   `(shift_vector:(num->A)->A^N) o
                    (rho:H->(num->A)->num->A) g o (unshift_vector:A^N->num->A)`;
                   `(shift_vector:(num->A)->A^N) o
                    (rho:H->(num->A)->num->A) (group_inv G g) o
                    (unshift_vector:A^N->num->A)`]
      MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP; IN_ELIM_THM; o_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `x:A^N` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP UNSHIFT_VECTOR_IN_FREE_MODULE) THEN
    ASM_SIMP_TAC[GROUP_INV; SHIFT_VECTOR_UNSHIFT_VECTOR];
    ALL_TAC] THEN
  EXISTS_TAC
   `\g. ring_matrix_of (a:A ring)
         ((shift_vector:(num->A)->A^N) o
          (rho:H->(num->A)->num->A) g o
          (unshift_vector:A^N->num->A))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP] THEN
    MAP_EVERY X_GEN_TAC [`g:H`; `h:H`] THEN STRIP_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
    EXISTS_TAC `a:A ring` THEN
    ASM_SIMP_TAC[RING_MATRIX_RING_MATRIX_OF; GROUP_MUL; RING_MATRIX_MUL] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_RING_MATRIX_OF;
                 RING_VECTOR_RING_VECTOR_BASIS;
                 RING_MATRIX_VECTOR_MUL_MATRIX_OF;
                 GROUP_MUL; RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `unshift_vector(ring_vector_basis (a:A ring) j:A^N) IN
      group_carrier(FST(free_module a {i | i < dimindex(:N)}))`
    ASSUME_TAC THENL
     [SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE; RING_VECTOR_RING_VECTOR_BASIS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:H`; `v:num->A`] THEN STRIP_TAC THEN
    REWRITE_TAC[matrix_action] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MATRIX_OF;
                 SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE] THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]]);;

let RING_MATRIX_VECTOR_MUL_FIXES_FREE_MODULE = prove
 (`!(a:A ring) (m:A^N^N).
        ring_matrix a m
        ==> ((!x. x IN
                  group_carrier(FST(free_module a {i | i < dimindex(:N)}))
                  ==> unshift_vector
                       (ring_matrix_vector_mul a m (shift_vector x)) = x) <=>
             m = ring_matrix_1 a)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
    EXISTS_TAC `a:A ring` THEN ASM_REWRITE_TAC[RING_MATRIX_1] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SIMP_TAC[RING_MATRIX_VECTOR_MUL_1; RING_VECTOR_RING_VECTOR_BASIS] THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `unshift_vector(ring_vector_basis a j:A^N)`) THEN
    SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE; RING_VECTOR_RING_VECTOR_BASIS;
             SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
    DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->A)->A^N`) THEN
    REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_VECTOR_MUL_1 o
      rand o lhand o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SHIFT_VECTOR_IN_RING_VECTOR THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC UNSHIFT_VECTOR_SHIFT_VECTOR THEN ASM_REWRITE_TAC[]]);;

let MATRIX_ACTION_SCALAR = prove
 (`!(a:A ring) (r:H->A^N^N) g c v.
        r g = ring_matrix_scalar a c /\ c IN ring_carrier a /\
        v IN group_carrier(FST(free_module a {i | i < dimindex(:N)}))
        ==> matrix_action a r g v =
            SND(free_module a {i | i < dimindex(:N)}) c v`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[matrix_action] THEN
  FIRST_ASSUM(ASSUME_TAC o
              MATCH_MP SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR] THEN
  REWRITE_TAC[FREE_MODULE; unshift_vector; FUN_EQ_THM; RESTRICTION;
              IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; SHIFT_VECTOR_COMPONENT; ARITH_RULE `1 <= i + 1`;
               ARITH_RULE `i < n ==> i + 1 <= n`; ADD_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Lifts and continuity. For a ring homomorphism p from a to k, the residue  *)
(* of matrix_action a r g v is matrix_action k applied to the reduced matrix *)
(* ring_matrix_map p (r g) and the residue of v (MATRIX_ACTION_RESIDUE, by   *)
(* RING_HOMOMORPHISM_SUM), so a homomorphism r with reductions rb g gives    *)
(* deformation_lift of matrix_action k rb (DEFORMATION_LIFT_MATRIX_ACTION).  *)
(* The action kernel is the kernel of r                                      *)
(* (RING_MATRIX_VECTOR_MUL_FIXES_FREE_MODULE): it is open if the free module *)
(* is a discrete G-module (OPEN_IN_DISCRETE_GROUP_MODULE_FREE_KERNEL), and   *)
(* if it is open every stabilizer, a subgroup containing it, is open         *)
(* (OPEN_IN_SUBGROUP_NEIGHBOURHOOD; DISCRETE_GROUP_MODULE_MATRIX_ACTION).    *)
(* For rho continuous into the j-adic GL_N(a), the reduction mod j^n of rho  *)
(* is continuous into the discrete GL_N(a/j^n)                               *)
(* (CONTINUOUS_MAP_INTO_GENERAL_LINEAR_ADIC), so its kernel, the preimage of *)
(* the identity, is open, and matrix_action over a/j^n of the reduction is a *)
(* continuous deformation lift                                               *)
(* (CONTINUOUS_DEFORMATION_LIFT_GENERAL_LINEAR_ADIC), with class in          *)
(* continuous_deformations (CONTINUOUS_DEFORMATIONS_GENERAL_LINEAR_ADIC).    *)
(* ------------------------------------------------------------------------- *)

let MATRIX_ACTION_RESIDUE = prove
 (`!(a:A ring) (k:K ring) p (r:H->A^N^N) g v.
        ring_homomorphism(a,k) p /\ ring_matrix a (r g) /\
        v IN group_carrier(FST(free_module a {i | i < dimindex(:N)}))
        ==> residue_vector (dimindex(:N)) p (matrix_action a r g v) =
            matrix_action k (\g. ring_matrix_map p (r g)) g
              (residue_vector (dimindex(:N)) p v)`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; ring_matrix] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[residue_vector; matrix_action; unshift_vector; FUN_EQ_THM;
              RESTRICTION; IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; ARITH_RULE `1 <= i + 1`;
               ARITH_RULE `i < n ==> i + 1 <= n`] THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `p:A->K`]
    (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
    lhand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[SHIFT_VECTOR_COMPONENT; ARITH_RULE `1 <= i + 1`;
                 ARITH_RULE `i < n ==> i + 1 <= n`;
                 ARITH_RULE `1 <= j /\ j <= n ==> j - 1 < n`];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG; o_THM] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; SHIFT_VECTOR_COMPONENT; RESTRICTION;
               IN_ELIM_THM; o_THM; ARITH_RULE `1 <= i + 1`;
               ARITH_RULE `i < n ==> i + 1 <= n`;
               ARITH_RULE `1 <= j /\ j <= n ==> j - 1 < n`] THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `p:A->K`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= i + 1`; ARITH_RULE `i < n ==> i + 1 <= n`;
               ARITH_RULE `1 <= j /\ j <= n ==> j - 1 < n`]);;

let DEFORMATION_LIFT_MATRIX_ACTION = prove
 (`!(G:H group) (k:K ring) (rb:H->K^N^N) (a:A ring) p (r:H->A^N^N).
        group_homomorphism (G,general_linear_group a) r /\
        ring_homomorphism (a,k) p /\
        (!g. g IN group_carrier G ==> ring_matrix_map p (r g) = rb g)
        ==> deformation_lift G (dimindex(:N)) k (matrix_action k rb) a p
                             (matrix_action a r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[deformation_lift] THEN
  ASM_SIMP_TAC[GROUP_MODULE_MATRIX_ACTION] THEN
  MAP_EVERY X_GEN_TAC [`g:H`; `v:num->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `p:A->K`; `r:H->A^N^N`; `g:H`;
                 `v:num->A`] MATRIX_ACTION_RESIDUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[matrix_action]]);;

let DISCRETE_GROUP_MODULE_MATRIX_ACTION = prove
 (`!(G:H group) (top:H topology) (a:A ring) (r:H->A^N^N).
        topological_group G top /\
        group_homomorphism (G,general_linear_group a) r
        ==> (discrete_group_module a G top
              (free_module a {i | i < dimindex(:N)}) (matrix_action a r) <=>
             open_in top {g | g IN group_carrier G /\ r g = ring_matrix_1 a})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{g | g IN group_carrier G /\ (r:H->A^N^N) g = ring_matrix_1 a} =
    {g | g IN group_carrier G /\
         !x. x IN group_carrier(FST(free_module a {i | i < dimindex(:N)}))
             ==> matrix_action a r g x = x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; matrix_action] THEN
    X_GEN_TAC `g:H` THEN ASM_CASES_TAC `(g:H) IN group_carrier G` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_FIXES_FREE_MODULE THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_MATRIX_ACTION) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC OPEN_IN_DISCRETE_GROUP_MODULE_FREE_KERNEL THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    DISCH_TAC THEN ASM_REWRITE_TAC[discrete_group_module]] THEN
  X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
  MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  EXISTS_TAC `G:H group` THEN
  EXISTS_TAC
   `{g | g IN group_carrier G /\
         !x. x IN group_carrier(FST(free_module a {i | i < dimindex(:N)}))
             ==> matrix_action a (r:H->A^N^N) g x = x}` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
    EXISTS_TAC
     `group_carrier(FST(free_module (a:A ring) {i | i < dimindex(:N)}))` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_module a G (free_module a {i | i < dimindex(:N)})
                   (matrix_action a (r:H->A^N^N))` THEN
    SIMP_TAC[group_module];
    REWRITE_TAC[IN_ELIM_THM; GROUP_ID] THEN
    UNDISCH_TAC
     `group_module a G (free_module a {i | i < dimindex(:N)})
                   (matrix_action a (r:H->A^N^N))` THEN
    SIMP_TAC[group_module; group_action];
    REWRITE_TAC[SUBSET; group_stabilizer; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Strict equivalence as conjugation. shift_vector and unshift_vector are    *)
(* mutually inverse module isomorphisms (MODULE_ISOMORPHISM_SHIFT_VECTOR),   *)
(* so a matrix c in GL_N(a) acts on the free module as the module            *)
(* isomorphism unshift_vector o c o shift_vector                             *)
(* (MODULE_HOMOMORPHISM_MATRIX_SHIFT, MODULE_ISOMORPHISM_MATRIX_SHIFT), and  *)
(* every module automorphism of the free module is of this form              *)
(* (MODULE_ISOMORPHISM_FREE_MODULE_MATRIX, by                                *)
(* RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP). For homomorphisms r, r' to       *)
(* GL_N(a) and a ring homomorphism p from a to k, the lifts matrix_action a  *)
(* r and matrix_action a r' are strictly equivalent iff c r(g) = r'(g) c on  *)
(* G for some c in GL_N(a) with ring_matrix_map p c = 1                      *)
(* (STRICTLY_EQUIVALENT_LIFTS_MATRIX_ACTION): the residue condition on the   *)
(* basis vectors (whose residues are the basis vectors over k,               *)
(* RESIDUE_VECTOR_UNSHIFT_BASIS) gives p(c) = 1, the intertwining on them    *)
(* gives the commutation, and conversely c gives the strict equivalence.     *)
(* With DEFORMATION_LIFT_MATRIX_ACTION and DEFORMATION_CLASS_EQ, two matrix  *)
(* lifts reducing to the same rb have the same deformation class iff they    *)
(* are conjugate by such a c (DEFORMATION_CLASS_MATRIX_ACTION_EQ), so lifts  *)
(* in one deformation class have the same traces                             *)
(* (DEFORMATION_CLASS_MATRIX_ACTION_TRACE). When r g is a matrix over a,     *)
(* matrix_action a r g is a-linear (MODULE_HOMOMORPHISM_MATRIX_ACTION), and  *)
(* its values are in the free module (MATRIX_ACTION_IN_FREE_MODULE).         *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_SHIFT_VECTOR = prove
 (`!a:A ring.
        module_isomorphism a
         (free_module a {i | i < dimindex(:N)},
          ring_vector_module a:(A^N)group#(A->A^N->A^N))
         shift_vector /\
        module_isomorphism a
         (ring_vector_module a:(A^N)group#(A->A^N->A^N),
          free_module a {i | i < dimindex(:N)})
         unshift_vector`,
  GEN_TAC THEN MATCH_MP_TAC MODULE_ISOMORPHISM_FROM_INVERSES_GEN THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_SHIFT_VECTOR;
              MODULE_HOMOMORPHISM_UNSHIFT_VECTOR] THEN
  SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; UNSHIFT_VECTOR_SHIFT_VECTOR;
           SHIFT_VECTOR_UNSHIFT_VECTOR]);;

let MODULE_HOMOMORPHISM_MATRIX_SHIFT = prove
 (`!(a:A ring) (c:A^N^N).
        ring_matrix a c
        ==> module_homomorphism a
             (free_module a {i | i < dimindex(:N)},
              free_module a {i | i < dimindex(:N)})
             (unshift_vector o ring_matrix_vector_mul a c o shift_vector)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `ring_vector_module a:(A^N)group#(A->A^N->A^N)` THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_UNSHIFT_VECTOR] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `ring_vector_module a:(A^N)group#(A->A^N->A^N)` THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SHIFT_VECTOR;
               MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL]);;

let MODULE_HOMOMORPHISM_MATRIX_ACTION = prove
 (`!(a:A ring) (r:H->A^N^N) g.
        ring_matrix a (r g)
        ==> module_homomorphism a
             (free_module a {i | i < dimindex(:N)},
              free_module a {i | i < dimindex(:N)})
             (matrix_action a r g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `matrix_action (a:A ring) (r:H->A^N^N) g =
    unshift_vector o ring_matrix_vector_mul a (r g) o shift_vector`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; matrix_action; o_THM];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_SHIFT THEN ASM_REWRITE_TAC[]]);;

let MATRIX_ACTION_IN_FREE_MODULE = prove
 (`!(a:A ring) (r:H->A^N^N) g v.
        matrix_action a r g v IN
        group_carrier(FST(free_module a {i | i < dimindex(:N)}))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[matrix_action] THEN
  MATCH_MP_TAC UNSHIFT_VECTOR_IN_FREE_MODULE THEN
  REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL]);;

let MODULE_ISOMORPHISM_MATRIX_SHIFT = prove
 (`!(a:A ring) (c:A^N^N).
        c IN group_carrier(general_linear_group a)
        ==> module_isomorphism a
             (free_module a {i | i < dimindex(:N)},
              free_module a {i | i < dimindex(:N)})
             (unshift_vector o ring_matrix_vector_mul a c o shift_vector)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix a (c:A^N^N) /\
    ring_matrix a (ring_matrix_inv a c) /\
    ring_matrix_mul a (ring_matrix_inv a c) c = ring_matrix_1 a /\
    ring_matrix_mul a c (ring_matrix_inv a c) = ring_matrix_1 a`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group a:(A^N^N)group`; `c:A^N^N`]
      GROUP_MUL_LINV) THEN
    MP_TAC(ISPECL [`general_linear_group a:(A^N^N)group`; `c:A^N^N`]
      GROUP_MUL_RINV) THEN
    MP_TAC(ISPECL [`general_linear_group a:(A^N^N)group`; `c:A^N^N`]
      GROUP_INV) THEN
    UNDISCH_TAC `(c:A^N^N) IN group_carrier(general_linear_group a)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:A ring`; `free_module (a:A ring) {i | i < dimindex(:N)}`;
    `free_module (a:A ring) {i | i < dimindex(:N)}`;
    `unshift_vector o ring_matrix_vector_mul a (c:A^N^N) o shift_vector`;
    `unshift_vector o ring_matrix_vector_mul a (ring_matrix_inv a c:A^N^N) o
     shift_vector`] MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_MATRIX_SHIFT; o_THM] THEN
  SIMP_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR] THEN CONJ_TAC THEN
  X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE) THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_VECTOR_MUL_1] THEN
  MATCH_MP_TAC UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE THEN
  EXISTS_TAC `a:A ring` THEN ASM_REWRITE_TAC[]);;

let MODULE_ISOMORPHISM_FREE_MODULE_MATRIX = prove
 (`!(a:A ring) f.
        module_isomorphism a
         (free_module a {i | i < dimindex(:N)},
          free_module a {i | i < dimindex(:N)}) f
        ==> ?c:A^N^N.
              c IN group_carrier(general_linear_group a) /\
              !v. v IN group_carrier(FST(free_module a {i | i < dimindex(:N)}))
                  ==> f v = unshift_vector
                             (ring_matrix_vector_mul a c (shift_vector v))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "f") THEN
  SUBGOAL_THEN
   `module_isomorphism (a:A ring)
     (ring_vector_module a:(A^N)group#(A->A^N->A^N),ring_vector_module a)
     ((shift_vector:(num->A)->A^N) o (f:(num->A)->num->A) o
      (unshift_vector:A^N->num->A))`
  (LABEL_TAC "F") THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (a:A ring) {i | i < dimindex(:N)}` THEN
    REWRITE_TAC[MODULE_ISOMORPHISM_SHIFT_VECTOR] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (a:A ring) {i | i < dimindex(:N)}` THEN
    ASM_REWRITE_TAC[MODULE_ISOMORPHISM_SHIFT_VECTOR];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_matrix_of (a:A ring)
     ((shift_vector:(num->A)->A^N) o (f:(num->A)->num->A) o
      (unshift_vector:A^N->num->A))` THEN
  USE_THEN "F" (fun th ->
    REWRITE_TAC[MATCH_MP RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP th]) THEN
  X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE) THEN
  USE_THEN "F" (fun th -> ASM_SIMP_TAC[o_THM; MATCH_MP
    RING_MATRIX_VECTOR_MUL_MATRIX_OF
    (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th)]) THEN
  SUBGOAL_THEN `unshift_vector(shift_vector v:A^N) = v` SUBST1_TAC THENL
   [MATCH_MP_TAC UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE THEN
    EXISTS_TAC `a:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE THEN
  EXISTS_TAC `a:A ring` THEN
  USE_THEN "f" (MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[]);;

let RESIDUE_VECTOR_UNSHIFT_BASIS = prove
 (`!(a:A ring) (k:K ring) p j.
        ring_homomorphism(a,k) p
        ==> residue_vector (dimindex(:N)) p
              (unshift_vector(ring_vector_basis a j:A^N)) =
            unshift_vector(ring_vector_basis k j:K^N)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[residue_vector; unshift_vector; FUN_EQ_THM; RESTRICTION;
              IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA; ARITH_RULE `1 <= i + 1`;
               ARITH_RULE `i < n ==> i + 1 <= n`] THEN
  COND_CASES_TAC THEN FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                MATCH_MP RING_HOMOMORPHISM_1 th]));;

let STRICTLY_EQUIVALENT_LIFTS_MATRIX_ACTION = prove
 (`!(G:H group) (a:A ring) (k:K ring) p (r:H->A^N^N) r'.
        group_homomorphism (G,general_linear_group a) r /\
        group_homomorphism (G,general_linear_group a) r' /\
        ring_homomorphism(a,k) p
        ==> (strictly_equivalent_lifts G (dimindex(:N)) a p
              (matrix_action a r) (matrix_action a r') <=>
             ?c. c IN group_carrier(general_linear_group a) /\
                 ring_matrix_map p c = ring_matrix_1 k /\
                 !g. g IN group_carrier G
                     ==> ring_matrix_mul a c (r g) =
                         ring_matrix_mul a (r' g) c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix a ((r:H->A^N^N) g) /\ ring_matrix a ((r':H->A^N^N) g)`
  (LABEL_TAC "rm") THENL
   [ASM_MESON_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  REWRITE_TAC[strictly_equivalent_lifts] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:(num->A)->num->A`
      (CONJUNCTS_THEN2 (LABEL_TAC "iso")
        (CONJUNCTS_THEN2 (LABEL_TAC "res") (LABEL_TAC "int")))) THEN
    USE_THEN "iso" (X_CHOOSE_THEN `c:A^N^N`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fc")) o
      MATCH_MP MODULE_ISOMORPHISM_FREE_MODULE_MATRIX) THEN
    EXISTS_TAC `c:A^N^N` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix a (c:A^N^N)` ASSUME_TAC THENL
     [UNDISCH_TAC `(c:A^N^N) IN group_carrier(general_linear_group a)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
      EXISTS_TAC `k:K ring` THEN REWRITE_TAC[RING_MATRIX_1] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `a:A ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      SIMP_TAC[RING_MATRIX_VECTOR_MUL_1; RING_VECTOR_RING_VECTOR_BASIS] THEN
      MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `p:A->K`; `\g:H. (c:A^N^N)`;
                     `ARB:H`; `unshift_vector(ring_vector_basis a j:A^N)`]
        MATRIX_ACTION_RESIDUE) THEN
      USE_THEN "res"
       (MP_TAC o SPEC `unshift_vector(ring_vector_basis a j:A^N)`) THEN
      SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE;
               RING_VECTOR_RING_VECTOR_BASIS] THEN
      USE_THEN "fc" (fun th -> SIMP_TAC[th; UNSHIFT_VECTOR_IN_FREE_MODULE;
                                        RING_VECTOR_RING_VECTOR_BASIS]) THEN
      ASM_SIMP_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR;
        MATCH_MP RESIDUE_VECTOR_UNSHIFT_BASIS
         (ASSUME `ring_homomorphism(a:A ring,k:K ring) p`)] THEN
      DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->K)->K^N`) THEN
      REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_matrix a ((r:H->A^N^N) g) /\ ring_matrix a ((r':H->A^N^N) g)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
      EXISTS_TAC `a:A ring` THEN REWRITE_TAC[RING_MATRIX_MUL] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC;
                   RING_VECTOR_RING_VECTOR_BASIS] THEN
      REMOVE_THEN "int" (MP_TAC o
        SPECL [`g:H`; `unshift_vector(ring_vector_basis a j:A^N)`]) THEN
      USE_THEN "fc" (fun th -> ASM_SIMP_TAC[th; matrix_action;
        UNSHIFT_VECTOR_IN_FREE_MODULE; RING_VECTOR_RING_VECTOR_BASIS;
        RING_VECTOR_MATRIX_VECTOR_MUL; SHIFT_VECTOR_UNSHIFT_VECTOR]) THEN
      DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->A)->A^N`) THEN
      REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR]];
    DISCH_THEN(X_CHOOSE_THEN `c:A^N^N`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comm")))) THEN
    SUBGOAL_THEN `ring_matrix a (c:A^N^N)` ASSUME_TAC THENL
     [UNDISCH_TAC `(c:A^N^N) IN group_carrier(general_linear_group a)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    EXISTS_TAC
     `unshift_vector o ring_matrix_vector_mul a (c:A^N^N) o shift_vector` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_MATRIX_SHIFT] THEN CONJ_TAC THENL
     [X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `p:A->K`; `\g:H. (c:A^N^N)`;
                     `ARB:H`; `v:num->A`] MATRIX_ACTION_RESIDUE) THEN
      ASM_REWRITE_TAC[matrix_action; o_THM] THEN DISCH_THEN SUBST1_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_VECTOR_MUL_1 o
        rand o lhand o snd) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC SHIFT_VECTOR_IN_RING_VECTOR THEN
        UNDISCH_TAC
         `(v:num->A) IN
          group_carrier(FST(free_module a {i | i < dimindex(:N)}))` THEN
        REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; residue_vector;
                    RESTRICTION; o_THM] THEN
        UNDISCH_TAC `ring_homomorphism(a:A ring,k:K ring) p` THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        MESON_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC UNSHIFT_VECTOR_SHIFT_VECTOR THEN
      REWRITE_TAC[residue_vector; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      MAP_EVERY X_GEN_TAC [`g:H`; `v:num->A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_matrix a ((r:H->A^N^N) g) /\ ring_matrix a ((r':H->A^N^N) g)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o
        MATCH_MP SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE) THEN
      ASM_SIMP_TAC[matrix_action; o_THM; SHIFT_VECTOR_UNSHIFT_VECTOR;
                   GSYM RING_MATRIX_VECTOR_MUL_ASSOC;
                   RING_VECTOR_MATRIX_VECTOR_MUL]]]);;

let DEFORMATION_CLASS_MATRIX_ACTION_EQ = prove
 (`!(G:H group) (k:K ring) (rb:H->K^N^N) (a:A ring) p (r:H->A^N^N) r'.
        group_homomorphism (G,general_linear_group a) r /\
        group_homomorphism (G,general_linear_group a) r' /\
        ring_homomorphism(a,k) p /\
        (!g. g IN group_carrier G ==> ring_matrix_map p (r g) = rb g) /\
        (!g. g IN group_carrier G ==> ring_matrix_map p (r' g) = rb g)
        ==> (deformation_class G (dimindex(:N)) k (matrix_action k rb) a p
              (matrix_action a r) =
             deformation_class G (dimindex(:N)) k (matrix_action k rb) a p
              (matrix_action a r') <=>
             ?c. c IN group_carrier(general_linear_group a) /\
                 ring_matrix_map p c = ring_matrix_1 k /\
                 !g. g IN group_carrier G
                     ==> ring_matrix_mul a c (r g) =
                         ring_matrix_mul a (r' g) c)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) DEFORMATION_CLASS_EQ o lhand o snd) THEN
  ASM_SIMP_TAC[DEFORMATION_LIFT_MATRIX_ACTION] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC STRICTLY_EQUIVALENT_LIFTS_MATRIX_ACTION THEN
  ASM_REWRITE_TAC[]);;

let DEFORMATION_CLASS_MATRIX_ACTION_TRACE = prove
 (`!(G:H group) (k:K ring) (rb:H->K^N^N) (a:A ring) p (r:H->A^N^N) r'.
        group_homomorphism (G,general_linear_group a) r /\
        group_homomorphism (G,general_linear_group a) r' /\
        ring_homomorphism(a,k) p /\
        (!g. g IN group_carrier G ==> ring_matrix_map p (r g) = rb g) /\
        (!g. g IN group_carrier G ==> ring_matrix_map p (r' g) = rb g) /\
        deformation_class G (dimindex(:N)) k (matrix_action k rb) a p
          (matrix_action a r) =
        deformation_class G (dimindex(:N)) k (matrix_action k rb) a p
          (matrix_action a r')
        ==> !g. g IN group_carrier G
                ==> ring_matrix_trace a (r' g) = ring_matrix_trace a (r g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:H group`; `k:K ring`; `rb:H->K^N^N`; `a:A ring`;
                 `p:A->K`; `r:H->A^N^N`; `r':H->A^N^N`]
    DEFORMATION_CLASS_MATRIX_ACTION_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A^N^N` STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `g:H` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM] o
    check (fun th -> concl th = `(c:A^N^N) IN
                                  group_carrier(general_linear_group a)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix a ((r:H->A^N^N) g) /\ ring_matrix a ((r':H->A^N^N) g)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r':H->A^N^N) g =
    ring_matrix_mul a (c:A^N^N)
      (ring_matrix_mul a ((r:H->A^N^N) g) (ring_matrix_inv a c))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_mul a (ring_matrix_mul a (c:A^N^N) ((r:H->A^N^N) g))
        (ring_matrix_inv a c)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
      ASM_REWRITE_TAC[RING_MATRIX_INV];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (check (fun t ->
      is_forall(concl t) && can (find_term ((=) `c:A^N^N`)) (concl t)) th)
      (ASSUME `(g:H) IN group_carrier G`)]) THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
                 RING_MATRIX_MUL_RINV; RING_MATRIX_MUL_RID];
    MATCH_MP_TAC RING_MATRIX_TRACE_CONJUGATE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Pushforward of matrix lifts. Composing with the map induced by a ring     *)
(* homomorphism f from a to b keeps a homomorphism to GL_N                   *)
(* (GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE). matrix_action a r is a lift      *)
(* along f of matrix_action b of the mapped matrices                         *)
(* (MATRIX_ACTION_RESIDUE), so pushforward_lift of it along f is that action *)
(* on the free module over b (PUSHFORWARD_LIFT_MATRIX_ACTION, by             *)
(* PUSHFORWARD_LIFT_ALONG). Hence, for residue maps compatible with f,       *)
(* deformations_map sends the class of matrix_action a r to the class of     *)
(* matrix_action b (\g. ring_matrix_map f (r g))                             *)
(* (DEFORMATIONS_MAP_MATRIX_ACTION, by DEFORMATIONS_MAP_CLASS and            *)
(* RING_MATRIX_MAP_MAP_COMPATIBLE). A ring map f: a -> b with f(I) SUBSET J  *)
(* induces a/I -> b/J (ring_quotient_lift), and the residue map of level     *)
(* modules carries the action of r mod I to that of the image of r mod J     *)
(* (MATRIX_ACTION_QUOTIENT_MAP).                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE = prove
 (`!(G:H group) (a:A ring) (b:B ring) f (r:H->A^N^N).
        group_homomorphism (G,general_linear_group a) r /\
        ring_homomorphism(a,b) f
        ==> group_homomorphism (G,general_linear_group b)
              (\g. ring_matrix_map f (r g))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `general_linear_group a:(A^N^N)group` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]);;

let PUSHFORWARD_LIFT_MATRIX_ACTION = prove
 (`!(G:H group) (a:A ring) (b:B ring) f (r:H->A^N^N).
        group_homomorphism (G,general_linear_group a) r /\
        ring_homomorphism(a,b) f
        ==> !g v. g IN group_carrier G /\
                  v IN group_carrier
                         (FST(free_module b {i | i < dimindex(:N)}))
                  ==> pushforward_lift (dimindex(:N)) a b f
                        (matrix_action a r) g v =
                      matrix_action b (\g. ring_matrix_map f (r g)) g v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC PUSHFORWARD_LIFT_ALONG THEN REWRITE_TAC[ETA_AX] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_MATRIX_ACTION THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:A ring` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC DEFORMATION_LIFT_MATRIX_ACTION THEN ASM_REWRITE_TAC[]]);;

let MATRIX_ACTION_QUOTIENT_MAP = prove
 (`!(a:A ring) (b:B ring) (f:A->B) ia jb (r:H->A^N^N).
        ring_homomorphism(a,b) f /\ ring_ideal a ia /\ ring_ideal b jb /\
        (!x. x IN ia ==> f x IN jb)
        ==> ring_homomorphism(quotient_ring a ia,quotient_ring b jb)
              (ring_quotient_lift a ia (ring_coset b jb o f)) /\
            (!x. x IN ring_carrier a
                 ==> ring_quotient_lift a ia (ring_coset b jb o f)
                       (ring_coset a ia x) = ring_coset b jb (f x)) /\
            (!g v. ring_matrix a (r g) /\
                   v IN group_carrier
                         (FST(free_module (quotient_ring a ia)
                                          {i | i < dimindex(:N)}))
                   ==> residue_vector (dimindex(:N))
                         (ring_quotient_lift a ia (ring_coset b jb o f))
                         (matrix_action (quotient_ring a ia)
                           (\g. ring_matrix_map (ring_coset a ia) (r g)) g v) =
                       matrix_action (quotient_ring b jb)
                         (\g. ring_matrix_map (ring_coset b jb)
                                (ring_matrix_map f (r g))) g
                         (residue_vector (dimindex(:N))
                           (ring_quotient_lift a ia (ring_coset b jb o f)) v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `quotient_ring (b:B ring) jb`; `ia:A->bool`;
                 `ring_coset (b:B ring) jb o (f:A->B)`] RING_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `b:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(f:A->B) x IN ring_carrier b` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `a:A ring` THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
        ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]]];
    REWRITE_TAC[o_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`quotient_ring (a:A ring) ia`; `quotient_ring (b:B ring) jb`;
    `ring_quotient_lift (a:A ring) ia (ring_coset (b:B ring) jb o (f:A->B))`;
    `\g. ring_matrix_map (ring_coset (a:A ring) ia) ((r:H->A^N^N) g)`;
    `g:H`; `v:num->A->bool`] MATRIX_ACTION_RESIDUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
    EXISTS_TAC `a:A ring` THEN ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
    SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[matrix_action] THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_map (ring_coset (b:B ring) jb o (f:A->B)) ((r:H->A^N^N) g)` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN EXISTS_TAC `a:A ring` THEN
  ASM_SIMP_TAC[o_THM]);;
