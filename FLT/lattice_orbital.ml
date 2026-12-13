(* ========================================================================= *)
(* The second part of the lattice tree: integral automorphisms of (R,K) and  *)
(* their action on vertices, the twisted actions, fixed vertex sets and      *)
(* orbital counts, the depth relation lattice_vertex_within and orbital      *)
(* balls, with their basic theory.                                           *)
(*                                                                           *)
(* Representation: as in FLT/lattice_tree.ml. An integral automorphism       *)
(* of (R,K) is a pair (f,g) of ring automorphisms of K and R with            *)
(* lattice_integral_aut ((R,K),h) (f,g); the vertex actions take only f. A   *)
(* unit c of K is an element c with ring_unit K c where needed, and the      *)
(* cardinality of a set s is if FINITE s then CARD s else 0.                 *)
(*                                                                           *)
(* Constants: lattice_integral_aut, lattice_vertex_gal_action,               *)
(* lattice_vertex_twisted_action, fixed_vertex_set, unit_orbital_count,      *)
(* twisted_fixed_vertex_set, twisted_unit_orbital_count, lattice_within,     *)
(* lattice_vertex_within, orbital_ball and twisted_orbital_ball.             *)
(*                                                                           *)
(* Main results: integral automorphisms keep lattices full and act on the    *)
(* vertices, fixing the standard vertex and commuting with matrices as       *)
(* ring_matrix_map (FULL_LATTICE_GAL, LATTICE_VERTEX_GAL_ACTION_VERTEX,      *)
(* LATTICE_VERTEX_GAL_ACTION_STANDARD, LATTICE_VERTEX_GAL_ACTION_ACTION);    *)
(* the twisted actions on vertices and their composition                     *)
(* (LATTICE_VERTEX_TWISTED_ACTION_VERTEX,                                    *)
(* LATTICE_VERTEX_TWISTED_ACTION_COMPOSE); the fixed vertices of g are the   *)
(* classes of the lattices homothetic to their images                        *)
(* (LATTICE_VERTEX_IN_FIXED_VERTEX_SET); lattice_vertex_within at depth 0 is *)
(* equality and is symmetric (LATTICE_VERTEX_WITHIN_0,                       *)
(* LATTICE_VERTEX_WITHIN_SYM), so the orbital balls of radius 0 are the      *)
(* fixed vertex sets (ORBITAL_BALL_0, TWISTED_ORBITAL_BALL_0); and the       *)
(* identity automorphism reduces the twisted notions to the plain ones.      *)
(*                                                                           *)
(* Uses: FLT/lattice_tree.ml.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 31 theorems of this file are kept.  *)

needs "FLT/lattice_tree.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas: a ring map on the coordinates of sets of vectors.         *)
(* ------------------------------------------------------------------------- *)

(* A ring map on the coordinates commutes with matrices on sets of vectors.  *)
let IMAGE_RING_VECTOR_MAP_MATRIX_VECTOR_MUL = prove
 (`!(K:A ring) (f:A->A) (m:A^2^2) L.
        ring_homomorphism(K,K) f /\ ring_matrix K m /\
        L SUBSET group_carrier(ring_vector_group K)
        ==> IMAGE (\v:A^2. (lambda i. f(v$i)):A^2)
                  (IMAGE (ring_matrix_vector_mul K m) L) =
            IMAGE (ring_matrix_vector_mul K (ring_matrix_map f m))
                  (IMAGE (\v:A^2. (lambda i. f(v$i)):A^2) L)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC IMAGE_EQ THEN REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_VECTOR_MAP_MATRIX_VECTOR_MUL THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[]);;

(* and with scalar matrices.                                                 *)
let IMAGE_RING_VECTOR_MAP_SCALAR = prove
 (`!(K:A ring) (f:A->A) c L.
        ring_homomorphism(K,K) f /\ c IN ring_carrier K /\
        L SUBSET group_carrier(ring_vector_group K)
        ==> IMAGE (\v:A^2. (lambda i. f(v$i)):A^2)
                  (IMAGE (ring_matrix_vector_mul K
                           (ring_matrix_scalar K c:A^2^2)) L) =
            IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (f c)))
                  (IMAGE (\v:A^2. (lambda i. f(v$i)):A^2) L)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IMAGE_RING_VECTOR_MAP_MATRIX_VECTOR_MUL; RING_MATRIX_SCALAR] THEN
  REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR
   (ASSUME `ring_homomorphism (K,K) (f:A->A)`)]);;

(* It maps sets of vectors to sets of vectors.                               *)
let IMAGE_RING_VECTOR_MAP_SUBSET = prove
 (`!(K:A ring) (f:A->A) L.
        ring_homomorphism(K,K) f /\
        L SUBSET group_carrier(ring_vector_group K)
        ==> IMAGE (\v:A^2. (lambda i. f(v$i)):A^2) L SUBSET
            group_carrier(ring_vector_group K)`,
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[ring_vector; LAMBDA_BETA] THEN
  MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The constants.                                                            *)
(* ------------------------------------------------------------------------- *)

(* Ring automorphisms f of K and g of R that commute with h.                 *)
let lattice_integral_aut = new_definition
 `lattice_integral_aut ((R:B ring,K:A ring),(h:B->A)) (f:A->A,g:B->B) <=>
        ring_automorphism K f /\ ring_automorphism R g /\
        !r. r IN ring_carrier R ==> f(h r) = h(g r)`;;

(* f applied to the coordinates of the vectors of each lattice of the *)
(* vertex. *)
let lattice_vertex_gal_action = new_definition
 `lattice_vertex_gal_action (f:A->A) (x:(A^2->bool)->bool) =
        IMAGE (IMAGE (\v:A^2. (lambda i. f(v$i)):A^2)) x`;;

(* The action of the matrix d after that of f.                               *)
let lattice_vertex_twisted_action = new_definition
 `lattice_vertex_twisted_action (K:A ring) (d:A^2^2) (f:A->A) x =
        lattice_vertex_action K d (lattice_vertex_gal_action f x)`;;

let fixed_vertex_set = new_definition
 `fixed_vertex_set (R:B ring,K:A ring) (h:B->A) (g:A^2^2) =
        {x | x IN lattice_vertices (R,K) h /\
             lattice_vertex_action K g x = x}`;;

let unit_orbital_count = new_definition
 `unit_orbital_count (R:B ring,K:A ring) (h:B->A) (g:A^2^2) =
        if FINITE(fixed_vertex_set (R,K) h g)
        then CARD(fixed_vertex_set (R,K) h g) else 0`;;

let twisted_fixed_vertex_set = new_definition
 `twisted_fixed_vertex_set (R:B ring,K:A ring) (h:B->A) (d:A^2^2) (f:A->A) =
        {x | x IN lattice_vertices (R,K) h /\
             lattice_vertex_twisted_action K d f x = x}`;;

let twisted_unit_orbital_count = new_definition
 `twisted_unit_orbital_count (R:B ring,K:A ring) (h:B->A) (d:A^2^2)
                             (f:A->A) =
        if FINITE(twisted_fixed_vertex_set (R,K) h d f)
        then CARD(twisted_fixed_vertex_set (R,K) h d f) else 0`;;

let lattice_within = new_definition
 `lattice_within (K:A ring) c n (L:A^2->bool) M <=>
        IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K (ring_pow K c n):A^2^2)) L SUBSET M /\
        M SUBSET L`;;

(* x and y are the vertices of full lattices L and M with c^n L <= M <= L.   *)
let lattice_vertex_within = new_definition
 `lattice_vertex_within (R:B ring,K:A ring) (h:B->A) c n x y <=>
        ?L M. full_lattice (R,K) h L /\ full_lattice (R,K) h M /\
              x = lattice_vertex (R,K) h L /\ y = lattice_vertex (R,K) h M /\
              lattice_within K c n L M`;;

(* The vertices x within n of g x.                                           *)
let orbital_ball = new_definition
 `orbital_ball (R:B ring,K:A ring) (h:B->A) c n (g:A^2^2) =
        {x | x IN lattice_vertices (R,K) h /\
             lattice_vertex_within (R,K) h c n x
               (lattice_vertex_action K g x)}`;;

let twisted_orbital_ball = new_definition
 `twisted_orbital_ball (R:B ring,K:A ring) (h:B->A) c n (d:A^2^2) (f:A->A) =
        {x | x IN lattice_vertices (R,K) h /\
             lattice_vertex_within (R,K) h c n x
               (lattice_vertex_twisted_action K d f x)}`;;

(* ------------------------------------------------------------------------- *)
(* Integral automorphisms.                                                   *)
(* ------------------------------------------------------------------------- *)

(* An integral automorphism is an integral homomorphism.                     *)
let LATTICE_INTEGRAL_AUT_IMP_HOM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) f g.
        lattice_integral_aut ((R,K),h) (f,g)
        ==> lattice_integral_hom ((R,K),h) ((R,K),h) (f,g)`,
  SIMP_TAC[lattice_integral_aut; lattice_integral_hom; ring_automorphism;
           RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let LATTICE_INTEGRAL_AUT_I = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        lattice_integral_aut ((R,K),h) (I,I)`,
  REWRITE_TAC[lattice_integral_aut; RING_AUTOMORPHISM_I; I_THM]);;

let LATTICE_INTEGRAL_AUT_INVERSE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) f g.
        lattice_integral_aut ((R,K),h) (f,g) /\ ring_homomorphism(R,K) h
        ==> ?f' g'. lattice_integral_aut ((R,K),h) (f',g') /\
                    (!x. x IN ring_carrier K ==> f'(f x) = x /\ f(f' x) = x) /\
                    (!r. r IN ring_carrier R ==> g'(g r) = r /\ g(g' r) = r)`,
  REWRITE_TAC[lattice_integral_aut; ring_automorphism; ring_isomorphism;
              ring_isomorphisms] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `f':A->A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g':B->B` STRIP_ASSUME_TAC)
                    ASSUME_TAC)) ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`f':A->A`; `g':B->B`] THEN ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `f:A->A` THEN ASM_SIMP_TAC[];
    EXISTS_TAC `g:B->B` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `r:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g':B->B) r IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(f':A->A) ((f:A->A) ((h:B->A) ((g':B->B) r)))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN ASM_SIMP_TAC[];
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois action on lattices and vertices.                               *)
(* ------------------------------------------------------------------------- *)

let FULL_LATTICE_GAL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) f g L.
        lattice_integral_aut ((R,K),h) (f,g) /\ ring_homomorphism(R,K) h /\
        full_lattice (R,K) h L
        ==> full_lattice (R,K) h
             (IMAGE (\v:A^2. (lambda i. f(v$i)):A^2) L)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LATTICE_INTEGRAL_AUT_IMP_HOM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R:B ring`; `K:A ring`;
                 `h:B->A`; `f:A->A`; `g:B->B`; `L:A^2->bool`]
    FULL_LATTICE_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[lattice_base_change] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `lattice_module (R,K) (h:B->A)`;
                 `IMAGE (\v:A^2. (lambda i. f(v$i)):A^2) L`]
    MODULE_SPAN_EQ_SELF) THEN
  ASM_SIMP_TAC[MODULE_LATTICE_MODULE] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R:B ring`; `K:A ring`;
                 `h:B->A`; `f:A->A`; `g:B->B`]
    LATTICE_INTEGRAL_HOM_VECTOR_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> rator(concl th) =
    `full_lattice (R:B ring,K:A ring) (h:B->A)`)) THEN
  REWRITE_TAC[full_lattice] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[SUBMODULE_GEN; LATTICE_MODULE_FST_SND] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_vector_group K:(A^2)group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `r:B` THEN DISCH_TAC THEN X_GEN_TAC `w:A^2` THEN DISCH_TAC THEN
  MP_TAC(ASSUME `lattice_integral_aut ((R:B ring,K:A ring),(h:B->A))
                                      (f:A->A,g:B->B)`) THEN
  REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP
    RING_ISOMORPHISM_IMP_HOMOMORPHISM) (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  REWRITE_TAC[ring_epimorphism; EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `r:B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  EXISTS_TAC `(lambda i. ring_mul K ((h:B->A) s) ((w:A^2)$i)):A^2` THEN
  CONJ_TAC THENL
   [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_vector K (w:A^2) /\ (h:B->A) s IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(L:A^2->bool) SUBSET group_carrier(ring_vector_group K)` THEN
      REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
   (ASSUME `ring_homomorphism (K,K) (f:A->A)`)]);;

let LATTICE_VERTEX_GAL_ACTION_VERTEX = prove
 (`!(R:B ring) (K:A ring) (h:B->A) f g L.
        lattice_integral_aut ((R,K),h) (f,g) /\ ring_homomorphism(R,K) h /\
        full_lattice (R,K) h L
        ==> lattice_vertex_gal_action f (lattice_vertex (R,K) h L) =
            lattice_vertex (R,K) h
              (IMAGE (\v:A^2. (lambda i. f(v$i)):A^2) L)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `lattice_integral_aut ((R:B ring,K:A ring),(h:B->A))
                                      (f:A->A,g:B->B)`) THEN
  REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET) THEN
  REWRITE_TAC[lattice_vertex_gal_action] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `M:A^2->bool` THEN REWRITE_TAC[IN_IMAGE; IN_LATTICE_VERTEX] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `N:A^2->bool` (CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FULL_LATTICE_GAL THEN EXISTS_TAC `g:B->B` THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `(f:A->A) c` THEN
      ASM_SIMP_TAC[IMAGE_RING_VECTOR_MAP_SCALAR; RING_UNIT_IN_CARRIER] THEN
      ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    FIRST_ASSUM(MP_TAC o SPEC `c:A` o CONJUNCT2 o
      REWRITE_RULE[ring_epimorphism; EXTENSION; IN_IMAGE] o
      MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC
      ASSUME_TAC)) THEN
    EXISTS_TAC
     `IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K d:A^2^2)) L` THEN
    ASM_SIMP_TAC[IMAGE_RING_VECTOR_MAP_SCALAR] THEN
    SUBGOAL_THEN `ring_unit K (d:A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_ISOMORPHIC_IMAGE_EQ]; ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC FULL_LATTICE_IMAGE; EXISTS_TAC `d:A`] THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP]]);;

(* Integral automorphisms map vertices to vertices.                          *)
let LATTICE_VERTEX_GAL_ACTION_IN_LATTICE_VERTICES = prove
 (`!(R:B ring) (K:A ring) (h:B->A) f g x.
        lattice_integral_aut ((R,K),h) (f,g) /\ ring_homomorphism(R,K) h /\
        x IN lattice_vertices (R,K) h
        ==> lattice_vertex_gal_action f x IN lattice_vertices (R,K) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_LATTICE_VERTICES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `L:A^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  EXISTS_TAC `IMAGE (\v:A^2. (lambda i. (f:A->A)(v$i)):A^2) L` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FULL_LATTICE_GAL;
    MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_VERTEX] THEN
  EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[]);;

let LATTICE_VERTEX_GAL_ACTION_I = prove
 (`!x:(A^2->bool)->bool. lattice_vertex_gal_action I x = x`,
  REWRITE_TAC[lattice_vertex_gal_action; I_THM; LAMBDA_ETA] THEN
  SUBGOAL_THEN `IMAGE (\v:A^2. v) = (\s. s)` SUBST1_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; IMAGE_ID]);;

let LATTICE_VERTEX_GAL_ACTION_ACTION = prove
 (`!(R:B ring) (K:A ring) (h:B->A) f (m:A^2^2) x.
        ring_homomorphism(K,K) f /\ ring_matrix K m /\
        x IN lattice_vertices (R,K) h
        ==> lattice_vertex_gal_action f (lattice_vertex_action K m x) =
            lattice_vertex_action K (ring_matrix_map f m)
              (lattice_vertex_gal_action f x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[lattice_vertex_gal_action; lattice_vertex_action] THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
  REWRITE_TAC[o_THM] THEN X_GEN_TAC `L:A^2->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC IMAGE_RING_VECTOR_MAP_MATRIX_VECTOR_MUL THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `x:(A^2->bool)->bool`]
    LATTICE_VERTICES_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `L:A^2->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET]);;

let LATTICE_VERTEX_GAL_ACTION_STANDARD = prove
 (`!(R:B ring) (K:A ring) (h:B->A) f g.
        lattice_integral_aut ((R,K),h) (f,g) /\ ring_homomorphism(R,K) h
        ==> lattice_vertex_gal_action f (standard_lattice_vertex (R,K) h) =
            standard_lattice_vertex (R,K) h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[standard_lattice_vertex] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `g:B->B`;
                 `standard_lattice (R:B ring,K:A ring) (h:B->A)`]
    LATTICE_VERTEX_GAL_ACTION_VERTEX) THEN
  ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  MP_TAC(ASSUME `lattice_integral_aut ((R:B ring,K:A ring),(h:B->A))
                                      (f:A->A,g:B->B)`) THEN
  REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) ASSUME_TAC)) THEN
  REWRITE_TAC[ring_epimorphism; EXTENSION; IN_IMAGE] THEN STRIP_TAC THEN
  REWRITE_TAC[standard_lattice; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `v:A^2` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:A^2` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
    SIMP_TAC[LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(g:B->B) r` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; ring_epimorphism];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. ?r. 1 <= i /\ i <= dimindex(:2)
              ==> (v:A^2)$i = (h:B->A)((g:B->B) r) /\ r IN ring_carrier R`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `1 <= i /\ i <= dimindex(:2)` THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:B`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `r:num->B`)] THEN
    EXISTS_TAC `(lambda i. (h:B->A)((r:num->B) i)):A^2` THEN
    SIMP_TAC[LAMBDA_BETA; CART_EQ] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN EXISTS_TAC `(r:num->B) i` THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The twisted actions.                                                      *)
(* ------------------------------------------------------------------------- *)

let LATTICE_VERTEX_TWISTED_ACTION_I = prove
 (`!(K:A ring) (d:A^2^2) x.
        lattice_vertex_twisted_action K d I x = lattice_vertex_action K d x`,
  REWRITE_TAC[lattice_vertex_twisted_action; LATTICE_VERTEX_GAL_ACTION_I]);;

(* The twisted actions map vertices to vertices.                             *)
let LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (d:A^2^2) f g x.
        lattice_integral_aut ((R,K),h) (f,g) /\ ring_homomorphism(R,K) h /\
        d IN group_carrier(general_linear_group K) /\
        x IN lattice_vertices (R,K) h
        ==> lattice_vertex_twisted_action K d f x IN lattice_vertices (R,K) h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lattice_vertex_twisted_action] THEN
  MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_IN_LATTICE_VERTICES THEN
  EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[]);;

let LATTICE_VERTEX_TWISTED_ACTION_COMPOSE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (d:A^2^2) (d':A^2^2) f f' x.
        ring_homomorphism(K,K) f /\ ring_homomorphism(K,K) f' /\
        ring_matrix K d /\ ring_matrix K d' /\
        x IN lattice_vertices (R,K) h
        ==> lattice_vertex_twisted_action K d f
              (lattice_vertex_twisted_action K d' f' x) =
            lattice_vertex_twisted_action K
              (ring_matrix_mul K d (ring_matrix_map f d')) (f o f') x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lattice_vertex_twisted_action] THEN
  REWRITE_TAC[lattice_vertex_action; lattice_vertex_gal_action] THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
  REWRITE_TAC[o_THM] THEN X_GEN_TAC `L:A^2->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(L:A^2->bool) SUBSET group_carrier(ring_vector_group K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      FULL_LATTICE_IMP_SUBSET) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `x:(A^2->bool)->bool`]
      LATTICE_VERTICES_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\v:A^2. (lambda i. (f:A->A)(v$i)):A^2)
     (IMAGE (\v:A^2. (lambda i. (f':A->A)(v$i)):A^2) L) =
    IMAGE (\v:A^2. (lambda i. f(f'(v$i))):A^2) L`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN SIMP_TAC[LAMBDA_BETA; CART_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix K (ring_matrix_map (f:A->A) (d':A^2^2))`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_MATRIX_MAP]; ALL_TAC] THEN
  ASM_SIMP_TAC[IMAGE_RING_VECTOR_MAP_MATRIX_VECTOR_MUL;
               IMAGE_RING_VECTOR_MAP_SUBSET] THEN
  ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_MUL;
               IMAGE_RING_VECTOR_MAP_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Fixed vertex sets and orbital counts.                                     *)
(* ------------------------------------------------------------------------- *)

let IN_FIXED_VERTEX_SET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (g:A^2^2) x.
        x IN fixed_vertex_set (R,K) h g <=>
        x IN lattice_vertices (R,K) h /\ lattice_vertex_action K g x = x`,
  REWRITE_TAC[fixed_vertex_set; IN_ELIM_THM]);;

let FIXED_VERTEX_SET_SUBSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (g:A^2^2).
        fixed_vertex_set (R,K) h g SUBSET lattice_vertices (R,K) h`,
  SIMP_TAC[SUBSET; IN_FIXED_VERTEX_SET]);;

let LATTICE_VERTEX_IN_FIXED_VERTEX_SET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (g:A^2^2) L.
        ring_homomorphism(R,K) h /\
        g IN group_carrier(general_linear_group K) /\ full_lattice (R,K) h L
        ==> (lattice_vertex (R,K) h L IN fixed_vertex_set (R,K) h g <=>
             ?c. ring_unit K c /\
                 L = IMAGE (ring_matrix_vector_mul K
                             (ring_matrix_scalar K c:A^2^2))
                           (IMAGE (ring_matrix_vector_mul K g) L))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IN_FIXED_VERTEX_SET; LATTICE_VERTEX_IN_LATTICE_VERTICES;
               LATTICE_VERTEX_ACTION_VERTEX] THEN
  MATCH_MP_TAC LATTICE_VERTEX_EQ THEN ASM_SIMP_TAC[FULL_LATTICE_IMAGE]);;

let IN_TWISTED_FIXED_VERTEX_SET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (d:A^2^2) f x.
        x IN twisted_fixed_vertex_set (R,K) h d f <=>
        x IN lattice_vertices (R,K) h /\
        lattice_vertex_twisted_action K d f x = x`,
  REWRITE_TAC[twisted_fixed_vertex_set; IN_ELIM_THM]);;

let TWISTED_FIXED_VERTEX_SET_I = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (d:A^2^2).
        twisted_fixed_vertex_set (R,K) h d I = fixed_vertex_set (R,K) h d`,
  REWRITE_TAC[twisted_fixed_vertex_set; fixed_vertex_set;
              LATTICE_VERTEX_TWISTED_ACTION_I]);;

let TWISTED_UNIT_ORBITAL_COUNT_I = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (d:A^2^2).
        twisted_unit_orbital_count (R,K) h d I =
        unit_orbital_count (R,K) h d`,
  REWRITE_TAC[twisted_unit_orbital_count; unit_orbital_count;
              TWISTED_FIXED_VERTEX_SET_I]);;

(* ------------------------------------------------------------------------- *)
(* The depth relation and orbital balls.                                     *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WITHIN_0 = prove
 (`!(K:A ring) c (L:A^2->bool) M.
        L SUBSET group_carrier(ring_vector_group K)
        ==> (lattice_within K c 0 L M <=> M = L)`,
  SIMP_TAC[lattice_within; ring_pow; RING_MATRIX_SCALAR_1;
           IMAGE_RING_MATRIX_VECTOR_MUL_1] THEN
  SET_TAC[]);;

let LATTICE_VERTEX_WITHIN_0 = prove
 (`!(R:B ring) (K:A ring) (h:B->A) c x y.
        x IN lattice_vertices (R,K) h
        ==> (lattice_vertex_within (R,K) h c 0 x y <=> y = x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lattice_vertex_within] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `L:A^2->bool` (X_CHOOSE_THEN `M:A^2->bool`
      STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET o
      check (fun th -> rand(concl th) = `L:A^2->bool`)) THEN
    UNDISCH_TAC `lattice_within (K:A ring) c 0 L M` THEN
    ASM_SIMP_TAC[LATTICE_WITHIN_0];
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `x:(A^2->bool)->bool`]
      LATTICE_VERTICES_REPRESENTATIVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`@L:A^2->bool. L IN x`; `@L:A^2->bool. L IN x`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `@L:A^2->bool. L IN x`]
      FULL_LATTICE_IMP_SUBSET) THEN
    ASM_SIMP_TAC[LATTICE_WITHIN_0]]);;

let LATTICE_VERTEX_WITHIN_SYM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) c n x y.
        ring_homomorphism(R,K) h /\ ring_unit K c
        ==> (lattice_vertex_within (R,K) h c n x y <=>
             lattice_vertex_within (R,K) h c n y x)`,
  SUBGOAL_THEN
   `!(R:B ring) (K:A ring) (h:B->A) c n x y.
        ring_homomorphism(R,K) h /\ ring_unit K c /\
        lattice_vertex_within (R,K) h c n x y
        ==> lattice_vertex_within (R,K) h c n y x`
   (fun th -> MESON_TAC[th]) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[lattice_vertex_within; lattice_within] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `L:A^2->bool` (X_CHOOSE_THEN `M:A^2->bool`
     STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC `s = ring_matrix_scalar K (ring_pow K c n):A^2^2` THEN
  SUBGOAL_THEN `(s:A^2^2) IN group_carrier(general_linear_group (K:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
    ASM_SIMP_TAC[RING_UNIT_POW];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`M:A^2->bool`; `IMAGE (ring_matrix_vector_mul K (s:A^2^2)) L`] THEN
  ASM_SIMP_TAC[FULL_LATTICE_IMAGE] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                   `IMAGE (ring_matrix_vector_mul K (s:A^2^2)) L`]
      LATTICE_VERTEX_EQ) THEN
    ASM_SIMP_TAC[FULL_LATTICE_IMAGE] THEN DISCH_THEN(K ALL_TAC) THEN
    EXISTS_TAC `ring_pow K c n:A` THEN EXPAND_TAC "s" THEN
    ASM_SIMP_TAC[RING_UNIT_POW];
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]]);;

let IN_ORBITAL_BALL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) c n (g:A^2^2) x.
        x IN orbital_ball (R,K) h c n g <=>
        x IN lattice_vertices (R,K) h /\
        lattice_vertex_within (R,K) h c n x (lattice_vertex_action K g x)`,
  REWRITE_TAC[orbital_ball; IN_ELIM_THM]);;

let IN_TWISTED_ORBITAL_BALL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) c n (d:A^2^2) f x.
        x IN twisted_orbital_ball (R,K) h c n d f <=>
        x IN lattice_vertices (R,K) h /\
        lattice_vertex_within (R,K) h c n x
          (lattice_vertex_twisted_action K d f x)`,
  REWRITE_TAC[twisted_orbital_ball; IN_ELIM_THM]);;
