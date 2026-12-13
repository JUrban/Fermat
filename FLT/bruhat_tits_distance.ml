(* ========================================================================= *)
(* Distances in the Bruhat-Tits tree of a discrete valuation ring R with     *)
(* field of fractions K: the theorems LATTICE_VERTEX_WITHIN_ADD,             *)
(* LATTICE_VERTEX_WITHIN_EQ_DISTANCE, LATTICE_VERTEX_WITHIN_STANDARD_ACTION, *)
(* BRUHAT_TITS_DISTANCE_STANDARD_ACTION_LE and                               *)
(* BRUHAT_TITS_DISTANCE_STANDARD_ACTION_EQ.                                  *)
(*                                                                           *)
(* Representation: as in FLT/bruhat_tits.ml, with lattice_vertex_within      *)
(* (R,K) h (h p) n of FLT/lattice_orbital.ml for a uniformizer p; the        *)
(* distance in the tree is graph_distance (bruhat_tits_edges (R,K) h) of     *)
(* FLT/graphs.ml; an integral x is x IN IMAGE h (ring_carrier R); a          *)
(* unit u of R is u with ring_unit R u; the action of g on a vertex v is     *)
(* lattice_vertex_action K g v.                                              *)
(*                                                                           *)
(* Method (no new constants). lattice_vertex_within n x y says that x and y  *)
(* have lattices L and M with p^n L SUBSET M SUBSET L. It is additive, with  *)
(* the sum M + p^n N of lattices (LATTICE_VERTEX_WITHIN_ADD_GEN); an edge is *)
(* lattice_vertex_within 1 (BRUHAT_TITS_EDGE_WITHIN), so a distance at most  *)
(* n gives lattice_vertex_within n; conversely the chain M + p^k L, k = 0,   *)
(* ..., n, of full lattices from L to M moves by at most one edge at each    *)
(* step (LATTICE_VERTEX_WITHIN_IMP_DISTANCE). For an integral g of           *)
(* determinant u p^k, the adjugate gives p^k L0 SUBSET g L0 SUBSET L0 for    *)
(* the standard lattice L0 (LATTICE_VERTEX_WITHIN_STANDARD_ACTION); if g     *)
(* also has a unit entry, any lattices c1 L0 and c2 g L0 for                 *)
(* lattice_vertex_within m give k <= m by counting valuations                *)
(* (DVR_UNIT_ENTRY_BOUND, LATTICE_VERTEX_WITHIN_STANDARD_ACTION_LOWER).      *)
(*                                                                           *)
(* Uses: FLT/bruhat_tits.ml (the tree, the valuation and 2x2 matrix          *)
(* lemmas, the local tactics RING_HOMOMORPHISM_CLAUSES_TAC and               *)
(* RING_IDENTITY_TAC), FLT/lattice_orbital.ml (lattice_vertex_within).       *)
(* ========================================================================= *)

needs "FLT/bruhat_tits.ml";;
needs "FLT/lattice_orbital.ml";;

(* ------------------------------------------------------------------------- *)
(* Submodules of K^2 between full lattices.                                  *)
(* ------------------------------------------------------------------------- *)

(* An R-submodule of K^2 with values bounded below, a vector off the x-axis  *)
(* and a nonzero vector on it has x-axis part R s and second projection R t  *)
(* with s, t nonzero.                                                        *)
let SUBMODULE_LATTICE_MULTIPLES = prove
 (`!(R:B ring) (K:A ring) h p L.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        submodule R (lattice_module (R,K) h) L /\
        (?m. !v. v IN L
                 ==> (v$1 = ring_0 K \/
                      m <= dedekind_valuation (R,K) h (ideal_generated R {p})
                             (v$1)) /\
                     (v$2 = ring_0 K \/
                      m <= dedekind_valuation (R,K) h (ideal_generated R {p})
                             (v$2))) /\
        (?v:A^2. v IN L /\ ~(v$2 = ring_0 K)) /\
        (?v:A^2. v IN L /\ v$2 = ring_0 K /\ ~(v$1 = ring_0 K))
        ==> ?s t. s IN ring_carrier K /\ ~(s = ring_0 K) /\
                  t IN ring_carrier K /\ ~(t = ring_0 K) /\
                  {v$1 | v IN L /\ v$2 = ring_0 K} =
                  IMAGE (\r. ring_mul K (h r) s) (ring_carrier R) /\
                  IMAGE (\v:A^2. v$2) L =
                  IMAGE (\r. ring_mul K (h r) t) (ring_carrier R)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:int`) (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `u:A^2` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]) THEN
  SUBGOAL_THEN
   `!v:A^2. v IN L ==> v$1 IN ring_carrier K /\ v$2 IN ring_carrier K`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_VECTOR_2]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `IMAGE (\v:A^2. v$2) L`]
    DVR_BALL_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `r:B` THEN DISCH_TAC THEN X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(lambda i. ring_mul K ((h:B->A) r) ((v:A^2)$i)):A^2` THEN
      ASM_SIMP_TAC[LAMBDA_2_COMPONENTS];
      REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP;
                  EXISTS_IN_IMAGE] THEN
      EXISTS_TAC `u:A^2` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `m:int` THEN REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `{(v:A^2)$1 | v IN L /\ v$2 = ring_0 K}`]
    DVR_BALL_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `r:B` THEN DISCH_TAC THEN X_GEN_TAC `v:A^2` THEN
      REPEAT DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(lambda i. ring_mul K ((h:B->A) r) ((v:A^2)$i)):A^2` THEN
      ASM_SIMP_TAC[LAMBDA_2_COMPONENTS; RING_MUL_RZERO];
      REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP;
                  EXISTS_IN_GSPEC] THEN
      EXISTS_TAC `w:A^2` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `m:int` THEN REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
      ASM_SMT_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC [`s:A`; `t:A`] THEN
  SUBGOAL_THEN `(s:A) IN ring_carrier K /\ (t:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THEN MATCH_MP_TAC DVR_BALL_MULTIPLES THEN ASM_REWRITE_TAC[]);;

(* A submodule whose x-axis part and second projection are R s and R t, s    *)
(* and t nonzero, is a full lattice.                                         *)
let FULL_LATTICE_PARTS = prove
 (`!(R:B ring) (K:A ring) h L s t.
        field_of_fractions (R,K) h /\
        submodule R (lattice_module (R,K) h) L /\
        s IN ring_carrier K /\ ~(s = ring_0 K) /\
        t IN ring_carrier K /\ ~(t = ring_0 K) /\
        {v$1 | v IN L /\ v$2 = ring_0 K} =
        IMAGE (\r. ring_mul K (h r) s) (ring_carrier R) /\
        IMAGE (\v:A^2. v$2) L = IMAGE (\r. ring_mul K (h r) t) (ring_carrier R)
        ==> full_lattice (R,K) h L`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN
   `(s:A) IN {(v:A^2)$1 | v IN L /\ v$2 = ring_0 K}`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_1 R:B` THEN ASM_SIMP_TAC[RING_1; RING_MUL_LID];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (ASSUME_TAC o SYM)))] THEN
  SUBGOAL_THEN `(t:A) IN IMAGE (\v:A^2. v$2) L` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_1 R:B` THEN ASM_SIMP_TAC[RING_1; RING_MUL_LID];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A^2` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
      ASSUME_TAC))] THEN
  ASM_SIMP_TAC[FULL_LATTICE_ALT] THEN CONJ_TAC THENL
   [EXISTS_TAC `{q:A^2,w}` THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LATTICE_SUBMODULE_TWO_GENERATORS THEN
    MAP_EVERY EXISTS_TAC [`s:A`; `t:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_vector_module] THEN MATCH_MP_TAC MODULE_SPAN_SUBSET THEN
    REWRITE_TAC[GSYM ring_vector_module; MODULE_RING_VECTOR_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_vector_module K:(A^2)group#(A->A^2->A^2)`;
                 `L:A^2->bool`] SUBMODULE_MODULE_SPAN) THEN
  REWRITE_TAC[MODULE_RING_VECTOR_MODULE; SUBMODULE_RING_VECTOR_MODULE_2] THEN
  ABBREV_TAC `S = module_span K (ring_vector_module K) (L:A^2->bool)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(L:A^2->bool) SUBSET S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[ring_vector_module] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]) THEN
    REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT] o
    check (fun th -> rand(concl th) = `L:A^2->bool`)) THEN
  SUBGOAL_THEN `(w:A^2)$1 IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_VECTOR_2]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
  X_GEN_TAC `u:A^2` THEN REWRITE_TAC[RING_VECTOR_2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div K ((u:A^2)$2) t IN ring_carrier K /\
    ring_div K (ring_sub K ((u:A^2)$1)
                 (ring_mul K (ring_div K (u$2) t) ((w:A^2)$1))) s
    IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ABBREV_TAC `c2 = ring_div K ((u:A^2)$2) t` THEN
  ABBREV_TAC
   `c1 = ring_div K (ring_sub K ((u:A^2)$1) (ring_mul K c2 ((w:A^2)$1))) s` THEN
  SUBGOAL_THEN
   `(lambda i. ring_add K (((lambda i. ring_mul K c1 ((q:A^2)$i)):A^2)$i)
       (((lambda i. ring_mul K c2 ((w:A^2)$i)):A^2)$i)):A^2 IN S`
  MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
      `!v w. v IN S /\ w IN S
             ==> (lambda i. ring_add K ((v:A^2)$i) (w$i)):A^2 IN S`)
      (concl th))) THEN
    CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
      `!c v. c IN ring_carrier K /\ v IN S
             ==> (lambda i. ring_mul K c ((v:A^2)$i)):A^2 IN S`)
      (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(L:A^2->bool) SUBSET S` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul K (s:A) (ring_inv K s) = ring_1 K /\
                ring_mul K (t:A) (ring_inv K t) = ring_1 K /\
                ring_inv K s IN ring_carrier K /\
                ring_inv K t IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV]; ALL_TAC] THEN
  EXPAND_TAC "c1" THEN EXPAND_TAC "c2" THEN REWRITE_TAC[ring_div] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ring_mul K (s:A) (ring_inv K s) = ring_1 K` THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) s is = ring_1 K
      ==> ring_add K
           (ring_mul K (ring_mul K (ring_sub K u1 (ring_mul K c w1)) is) s)
           (ring_mul K c w1) = u1`) THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    UNDISCH_TAC `ring_mul K (t:A) (ring_inv K t) = ring_1 K` THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) t it = ring_1 K
      ==> ring_add K (ring_mul K c1 (ring_0 K))
           (ring_mul K (ring_mul K u2 it) t) = u2`) THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC]);;

(* A submodule between two full lattices is a full lattice.                  *)
let FULL_LATTICE_BETWEEN = prove
 (`!(R:B ring) (K:A ring) h p L M N.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h L /\ full_lattice (R,K) h M /\
        submodule R (lattice_module (R,K) h) N /\ M SUBSET N /\ N SUBSET L
        ==> full_lattice (R,K) h N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `N:A^2->bool`]
    SUBMODULE_LATTICE_MULTIPLES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
        FULL_LATTICE_VALUATION_BOUND) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`]
        FULL_LATTICE_NONDEGENERATE) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`]
        FULL_LATTICE_NONDEGENERATE) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC))] THEN
  MATCH_MP_TAC FULL_LATTICE_PARTS THEN
  MAP_EVERY EXISTS_TAC [`s:A`; `t:A`] THEN ASM_REWRITE_TAC[]);;

(* The sum M + P of two R-submodules of K^2.                                 *)
let LATTICE_SUBMODULE_SUM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) M P.
        ring_homomorphism(R,K) h /\
        submodule R (lattice_module (R,K) h) M /\
        submodule R (lattice_module (R,K) h) P
        ==> submodule R (lattice_module (R,K) h)
              {(lambda i. ring_add K (u$i) (v$i)):A^2 | u IN M /\ v IN P} /\
            M SUBSET
              {(lambda i. ring_add K (u$i) (v$i)):A^2 | u IN M /\ v IN P} /\
            P SUBSET
              {(lambda i. ring_add K (u$i) (v$i)):A^2 | u IN M /\ v IN P}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT])
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT])))
  THEN RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN
   `(!v:A^2. v IN M ==> v$1 IN ring_carrier K /\ v$2 IN ring_carrier K) /\
    (!v:A^2. v IN P ==> v$1 IN ring_carrier K /\ v$2 IN ring_carrier K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_VECTOR_2]; ALL_TAC] THEN
  REWRITE_TAC[SUBMODULE_LATTICE_MODULE_ALT; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:A^2` THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A^2` (X_CHOOSE_THEN `v:A^2`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
    ASM_SIMP_TAC[RING_VECTOR_2; LAMBDA_2_COMPONENTS; RING_ADD];
    MAP_EVERY EXISTS_TAC
     [`(lambda i. ring_0 K):A^2`; `(lambda i. ring_0 K):A^2`] THEN
    ASM_REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS] THEN
    SIMP_TAC[RING_ADD_LZERO; RING_0];
    X_GEN_TAC `a:A^2` THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A^2` (X_CHOOSE_THEN `v:A^2`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`(lambda i. ring_neg K ((u:A^2)$i)):A^2`;
                          `(lambda i. ring_neg K ((v:A^2)$i)):A^2`] THEN
    ASM_SIMP_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; RING_NEG_ADD];
    MAP_EVERY X_GEN_TAC [`a:A^2`; `b:A^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:A^2` (X_CHOOSE_THEN `v:A^2`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))
     (X_CHOOSE_THEN `u':A^2` (X_CHOOSE_THEN `v':A^2`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`(lambda i. ring_add K ((u:A^2)$i) ((u':A^2)$i)):A^2`;
      `(lambda i. ring_add K ((v:A^2)$i) ((v':A^2)$i)):A^2`] THEN
    ASM_SIMP_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS] THEN
    SUBGOAL_THEN
     `(u:A^2)$1 IN ring_carrier K /\ u$2 IN ring_carrier K /\
      (v:A^2)$1 IN ring_carrier K /\ v$2 IN ring_carrier K /\
      (u':A^2)$1 IN ring_carrier K /\ u'$2 IN ring_carrier K /\
      (v':A^2)$1 IN ring_carrier K /\ v'$2 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THEN RING_IDENTITY_TAC;
    MAP_EVERY X_GEN_TAC [`r:B`; `a:A^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:A^2` (X_CHOOSE_THEN `v:A^2`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`(lambda i. ring_mul K ((h:B->A) r) ((u:A^2)$i)):A^2`;
      `(lambda i. ring_mul K ((h:B->A) r) ((v:A^2)$i)):A^2`] THEN
    ASM_SIMP_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; RING_ADD_LDISTRIB];
    X_GEN_TAC `u:A^2` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`u:A^2`; `(lambda i. ring_0 K):A^2`] THEN
    ASM_SIMP_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; RING_ADD_RZERO];
    X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`(lambda i. ring_0 K):A^2`; `v:A^2`] THEN
    ASM_SIMP_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; RING_ADD_LZERO]]);;

(* Powers of a scalar from R map an R-submodule into itself.                 *)
let LATTICE_SCALAR_POW_SUBSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L p k.
        ring_homomorphism(R,K) h /\ p IN ring_carrier R /\
        submodule R (lattice_module (R,K) h) L
        ==> IMAGE (ring_matrix_vector_mul K
                    (ring_matrix_scalar K (ring_pow K (h p) k):A^2^2)) L
            SUBSET L`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT])))
  THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `v:A^2` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; RING_POW] THEN
  SUBGOAL_THEN `ring_pow K ((h:B->A) p) k = h (ring_pow R p k)`
  SUBST1_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_POW]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* lattice_vertex_within is reflexive and additive.                          *)
(* ------------------------------------------------------------------------- *)

(* lattice_vertex_within n x x.                                              *)
let LATTICE_VERTEX_WITHIN_REFL = prove
 (`!(R:B ring) (K:A ring) h p n x.
        field_of_fractions (R,K) h /\ p IN ring_carrier R /\
        x IN lattice_vertices (R,K) h
        ==> lattice_vertex_within (R,K) h (h p) n x x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o GEN_REWRITE_RULE I [IN_LATTICE_VERTICES]))) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:A^2->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[lattice_vertex_within; lattice_within] THEN
  MAP_EVERY EXISTS_TAC [`L:A^2->bool`; `L:A^2->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  MATCH_MP_TAC LATTICE_SCALAR_POW_SUBSET THEN EXISTS_TAC `R:B ring` THEN
  ASM_MESON_TAC[full_lattice]);;

(* lattice_vertex_within is additive, for any unit c of K (the sum M + c^n   *)
(* N).                                                                       *)
let LATTICE_VERTEX_WITHIN_ADD_GEN = prove
 (`!(R:B ring) (K:A ring) h c n m x y z.
        ring_homomorphism(R,K) h /\ ring_unit K c /\
        lattice_vertex_within (R,K) h c n x y /\
        lattice_vertex_within (R,K) h c m y z
        ==> lattice_vertex_within (R,K) h c (n + m) x z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lattice_vertex_within; lattice_within] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `L:A^2->bool` (X_CHOOSE_THEN `M:A^2->bool`
        STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `M':A^2->bool` (X_CHOOSE_THEN `N:A^2->bool`
        STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `?d. ring_unit K d /\
        M' = IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K d:A^2^2)) M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
                   `M':A^2->bool`] LATTICE_VERTEX_EQ) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_INV o
    check (fun th -> concl th = `ring_unit K (d:A)`)) THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier K /\ (d:A) IN ring_carrier K /\
    ring_inv K d IN ring_carrier K /\
    ring_mul K (ring_inv K d) d = ring_1 K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MUL_LINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X:A^2->bool. full_lattice (R,K) (h:B->A) X
                  ==> X SUBSET group_carrier(ring_vector_group K)`
  ASSUME_TAC THENL
   [MESON_TAC[FULL_LATTICE_IMP_SUBSET]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`L:A^2->bool`;
    `IMAGE (ring_matrix_vector_mul K
             (ring_matrix_scalar K (ring_inv K d):A^2^2)) N`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `full_lattice (R,K) (h:B->A)
     (IMAGE (ring_matrix_vector_mul K
              (ring_matrix_scalar K (ring_inv K d):A^2^2)) N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FULL_LATTICE_IMAGE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  (* the same vertex as N *)
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      lhs(concl th) = `z:(A^2->bool)->bool`)) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `N:A^2->bool`;
     `IMAGE (ring_matrix_vector_mul K
              (ring_matrix_scalar K (ring_inv K d):A^2^2)) N`]
      LATTICE_VERTEX_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `ring_inv K d:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* d^-1 M' = M *)
  SUBGOAL_THEN
   `IMAGE (ring_matrix_vector_mul K
            (ring_matrix_scalar K (ring_inv K d):A^2^2)) M' = M`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR; RING_INV] THEN
    REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN
    MATCH_MP_TAC IMAGE_RING_MATRIX_VECTOR_MUL_1 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    TRANS_TAC SUBSET_TRANS `M:A^2->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> rand(concl th) = `M:A^2->bool`)) THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[RING_POW_ADD; GSYM IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR;
               RING_POW] THEN
  TRANS_TAC SUBSET_TRANS
   `IMAGE (ring_matrix_vector_mul K
            (ring_matrix_scalar K (ring_pow K c m):A^2^2)) M` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul K
              (ring_matrix_scalar K (ring_pow K c n):A^2^2))
       (IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K (ring_pow K c m):A^2^2)) L) =
      IMAGE (ring_matrix_vector_mul K
              (ring_matrix_scalar K (ring_pow K c m):A^2^2))
       (IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K (ring_pow K c n):A^2^2)) L)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_COMM THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_POW];
      MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]];
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> rand(concl th) = `M:A^2->bool`)) THEN
    SUBGOAL_THEN `(M':A^2->bool) SUBSET group_carrier(ring_vector_group K)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`;
      `ring_matrix_scalar K (ring_pow K c m):A^2^2`; `ring_inv K d:A`;
      `M':A^2->bool`] IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_COMM) THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_POW] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN
    UNDISCH_TAC
     `IMAGE (ring_matrix_vector_mul K
              (ring_matrix_scalar K (ring_pow K c m):A^2^2)) M' SUBSET N` THEN
    ASM_REWRITE_TAC[]]);;

let LATTICE_VERTEX_WITHIN_ADD = prove
 (`!(R:B ring) (K:A ring) h p x y z n m.
        field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_vertex_within (R,K) h (h p) n x y /\
        lattice_vertex_within (R,K) h (h p) m y z
        ==> lattice_vertex_within (R,K) h (h p) (n + m) x z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LATTICE_VERTEX_WITHIN_ADD_GEN THEN
  EXISTS_TAC `y:(A^2->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN
  ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* lattice_vertex_within and the distance in the tree.                       *)
(* ------------------------------------------------------------------------- *)

(* A sequence of vertices in which each step stays or follows an edge joins  *)
(* its ends within its length.                                               *)
let GRAPH_DISTANCE_STUTTER = prove
 (`!E (q:num->A) n.
        (!k. k < n ==> q(k + 1) = q k \/ {q k,q(k + 1)} IN E)
        ==> graph_reachable E (q 0) (q n) /\
            graph_distance E (q 0) (q n) <= n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[GRAPH_REACHABLE_REFL; GRAPH_DISTANCE_REFL; LE_REFL] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[ARITH_RULE `n < SUC n`; ADD1] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    CONJ_TAC THENL
     [MATCH_MP_TAC GRAPH_REACHABLE_TRANS THEN
      EXISTS_TAC `(q:num->A) n` THEN
      ASM_SIMP_TAC[GRAPH_EDGE_IMP_REACHABLE];
      TRANS_TAC LE_TRANS `graph_distance E ((q:num->A) 0) (q n) + 1` THEN
      ASM_SIMP_TAC[GRAPH_DISTANCE_EDGE; LE_ADD_RCANCEL]]]);;

(* The ends of an edge are lattice_vertex_within 1.                          *)
let BRUHAT_TITS_EDGE_WITHIN = prove
 (`!(R:B ring) (K:A ring) h p x y.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        {x,y} IN bruhat_tits_edges (R,K) h
        ==> lattice_vertex_within (R,K) h (h p) 1 x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  SUBGOAL_THEN `ring_unit K ((h:B->A) p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L L'. full_lattice (R,K) (h:B->A) L /\ full_lattice (R,K) h L' /\
           adjacent_lattice (R,K) h L L'
           ==> lattice_vertex_within (R,K) h (h p) 1
                 (lattice_vertex (R,K) h L) (lattice_vertex (R,K) h L')`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`L:A^2->bool`; `L':A^2->bool`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [adjacent_lattice]) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[lattice_vertex_within; lattice_within] THEN
    MAP_EVERY EXISTS_TAC [`L:A^2->bool`; `L':A^2->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_POW_1; RING_UNIT_IN_CARRIER] THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[PSUBSET] o
      check (can (term_match [] `(a:A^2->bool) PSUBSET b`) o concl))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`; `w:B`] DVR_IRREDUCIBLE_ASSOCIATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    UNDISCH_TAC
     `IMAGE (ring_matrix_vector_mul K
              (ring_matrix_scalar K ((h:B->A) (ring_mul R p u)):A^2^2)) L
      SUBSET L'` THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`; `u:B`]
      LATTICE_SCALAR_UNIT) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[full_lattice]; ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `(h:B->A) u`; `(h:B->A) p`; `L:A^2->bool`]
      IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FULL_LATTICE_IMP_SUBSET; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:B->A) (ring_mul R p u) = ring_mul K (h p) (h u)`
    SUBST1_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `{x,y} IN bruhat_tits_edges (R,K) (h:B->A)` THEN
  REWRITE_TAC[bruhat_tits_edges; IN_RELATION_GRAPH] THEN
  STRIP_TAC THENL
   [ASM_MESON_TAC[];
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `(h:B->A) p`; `1`;
                   `x:(A^2->bool)->bool`; `y:(A^2->bool)->bool`]
      LATTICE_VERTEX_WITHIN_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]]);;

(* lattice_vertex_within n bounds the distance by n: the chain M + p^k L.    *)
let LATTICE_VERTEX_WITHIN_IMP_DISTANCE = prove
 (`!(R:B ring) (K:A ring) h p n x y.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_vertex_within (R,K) h (h p) n x y
        ==> graph_distance (bruhat_tits_edges (R,K) h) x y <= n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[lattice_vertex_within; lattice_within] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `L:A^2->bool` (X_CHOOSE_THEN `M:A^2->bool`
      STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ring_unit K (h p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule R (lattice_module (R,K) (h:B->A)) L /\
    submodule R (lattice_module (R,K) h) M /\
    L SUBSET group_carrier(ring_vector_group K) /\
    M SUBSET group_carrier(ring_vector_group K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[full_lattice; FULL_LATTICE_IMP_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `P = \k. IMAGE (ring_matrix_vector_mul K
                    (ring_matrix_scalar K (ring_pow K ((h:B->A) p) k):A^2^2))
                  (L:A^2->bool)` THEN
  ABBREV_TAC
   `S = \k. {(lambda i. ring_add K ((u:A^2)$i) ((v:A^2)$i)):A^2 |
             u IN (M:A^2->bool) /\ v IN (P:num->A^2->bool) k}` THEN
  (* the multiples of L *)
  SUBGOAL_THEN
   `!k. full_lattice (R,K) (h:B->A) ((P:num->A^2->bool) k) /\
        P k SUBSET L /\ P(k + 1) SUBSET P k /\
        IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K ((h:B->A) p):A^2^2)) (P k) =
        P(k + 1)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "P" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `full_lattice (R,K) (h:B->A)
       (IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K (ring_pow K (h p) k):A^2^2)) L)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FULL_LATTICE_IMAGE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
      ASM_SIMP_TAC[RING_UNIT_POW];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul K
              (ring_matrix_scalar K ((h:B->A) p):A^2^2))
       (IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K (ring_pow K (h p) k):A^2^2)) L) =
      IMAGE (ring_matrix_vector_mul K
              (ring_matrix_scalar K (ring_pow K (h p) (k + 1)):A^2^2)) L`
    (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
     [ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR; RING_POW] THEN
      REWRITE_TAC[GSYM ADD1; ring_pow];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LATTICE_SCALAR_POW_SUBSET THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
     `IMAGE (ring_matrix_vector_mul K
              (ring_matrix_scalar K (ring_pow K ((h:B->A) p) k):A^2^2)) L`;
     `p:B`; `1`] LATTICE_SCALAR_POW_SUBSET) THEN
    ASM_SIMP_TAC[RING_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[full_lattice];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. full_lattice (R,K) (h:B->A) ((S:num->A^2->bool) k) /\
        M SUBSET S k /\ (P:num->A^2->bool) k SUBSET S k /\
        S k SUBSET L /\ S(k + 1) SUBSET S k /\
        IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K ((h:B->A) p):A^2^2)) (S k)
        SUBSET S(k + 1)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `k:num`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `k + 1` o check (is_forall o concl)) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
                   `(P:num->A^2->bool) k`] LATTICE_SUBMODULE_SUM) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[full_lattice]; ALL_TAC] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT] o
      check (fun th -> rand(concl th) = `L:A^2->bool`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT] o
      check (fun th -> rand(concl th) = `M:A^2->bool`)) THEN
    SUBGOAL_THEN
     `{(lambda i. ring_add K ((u:A^2)$i) ((v:A^2)$i)):A^2 |
       u IN M /\ v IN (P:num->A^2->bool) k} SUBSET L`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:A^2` THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A^2` (X_CHOOSE_THEN `v:A^2`
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (term_match [] `!v w. v IN L /\ w IN L
          ==> (lambda i. ring_add K ((v:A^2)$i) (w$i)):A^2 IN L`)
        (concl th))) THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `(M:A^2->bool) SUBSET L`;
        UNDISCH_TAC `(P:num->A^2->bool) k SUBSET L`] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FULL_LATTICE_BETWEEN THEN
      MAP_EVERY EXISTS_TAC [`p:B`; `L:A^2->bool`; `M:A^2->bool`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:A^2` THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A^2` (X_CHOOSE_THEN `v:A^2`
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`u:A^2`; `v:A^2`] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(P:num->A^2->bool)(k + 1) SUBSET P k` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `z:A^2` THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A^2` (X_CHOOSE_THEN `v:A^2`
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
      SUBGOAL_THEN `ring_vector K (u:A^2) /\ ring_vector K (v:A^2)`
      MP_TAC THENL
       [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
          `!v:A^2. v IN L ==> ring_vector (K:A ring) v`)) THEN
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          concl th = `(P:num->A^2->bool) k SUBSET L`)) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_VECTOR_2] THEN STRIP_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`(lambda i. ring_mul K ((h:B->A) p) ((u:A^2)$i)):A^2`;
        `ring_matrix_vector_mul K
          (ring_matrix_scalar K ((h:B->A) p):A^2^2) (v:A^2)`] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
          `IMAGE (ring_matrix_vector_mul K
                   (ring_matrix_scalar K ((h:B->A) p):A^2^2))
                 ((P:num->A^2->bool) k) = P(k + 1)`)) THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; RING_VECTOR_2;
                   LAMBDA_2_COMPONENTS; RING_ADD] THEN
      REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS] THEN
      ASM_SIMP_TAC[RING_ADD_LDISTRIB]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:num->A^2->bool) 0 = L` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[ring_pow; RING_MATRIX_SCALAR_1] THEN
    MATCH_MP_TAC IMAGE_RING_MATRIX_VECTOR_MUL_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `0` o check (fun th ->
    can (term_match []
      `!k. full_lattice (x:B ring#A ring) (y:B->A)
             ((S:num->A^2->bool) k) /\ q`) (concl th))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
    can (term_match []
      `!k. full_lattice (x:B ring#A ring) (y:B->A)
             ((S:num->A^2->bool) k) /\ q`) (concl th))) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(S:num->A^2->bool) 0 = L /\ S n = M` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THENL
     [UNDISCH_TAC `(P:num->A^2->bool) 0 = L` THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `z:A^2` THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A^2` (X_CHOOSE_THEN `v:A^2`
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT] o
        check (fun th -> rand(concl th) = `M:A^2->bool`)) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
        `!v w. v IN M /\ w IN M
               ==> (lambda i. ring_add K ((v:A^2)$i) (w$i)):A^2 IN M`)
        (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(v:A^2) IN (P:num->A^2->bool) n` THEN EXPAND_TAC "P" THEN
      REWRITE_TAC[] THEN
      UNDISCH_TAC
       `IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K (ring_pow K ((h:B->A) p) n):A^2^2)) L
        SUBSET M` THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bruhat_tits_edges (R,K) (h:B->A)`;
                 `\k. lattice_vertex (R,K) (h:B->A) ((S:num->A^2->bool) k)`;
                 `n:num`] GRAPH_DISTANCE_STUTTER) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `k + 1` o check (fun th -> can (term_match []
    `!k. full_lattice (x:B ring#A ring) (y:B->A) ((S:num->A^2->bool) k) /\
         q`) (concl th))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:num` o check (fun th -> can (term_match []
    `!k. full_lattice (x:B ring#A ring) (y:B->A) ((S:num->A^2->bool) k) /\
         q`) (concl th))) THEN
  ABBREV_TAC `A = (S:num->A^2->bool) k` THEN
  ABBREV_TAC `B = (S:num->A^2->bool) (k + 1)` THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `B:A^2->bool = A` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `B = IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K ((h:B->A) p):A^2^2)) A`
  THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `A:A^2->bool`;
     `IMAGE (ring_matrix_vector_mul K
              (ring_matrix_scalar K ((h:B->A) p):A^2^2)) A`]
      LATTICE_VERTEX_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FULL_LATTICE_IMAGE THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `(h:B->A) p` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `lattice_vertex (R,K) (h:B->A) B = lattice_vertex (R,K) h A`
  THENL [DISJ1_TAC THEN ASM_REWRITE_TAC[]; DISJ2_TAC] THEN
  REWRITE_TAC[bruhat_tits_edges; IN_RELATION_GRAPH] THEN
  ASM_SIMP_TAC[LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
  DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`A:A^2->bool`; `B:A^2->bool`] THEN
  ASM_REWRITE_TAC[adjacent_lattice; PSUBSET] THEN
  EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* A distance at most n gives lattice_vertex_within n, along a shortest      *)
(* walk.                                                                     *)
let LATTICE_VERTEX_DISTANCE_IMP_WITHIN = prove
 (`!(R:B ring) (K:A ring) h p n x y.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        x IN lattice_vertices (R,K) h /\ y IN lattice_vertices (R,K) h /\
        graph_distance (bruhat_tits_edges (R,K) h) x y <= n
        ==> lattice_vertex_within (R,K) h (h p) n x y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] BRUHAT_TITS_TREE) THEN
  ASM_REWRITE_TAC[graph_tree; connected_graph] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:(A^2->bool)->bool`; `y:(A^2->bool)->bool`] o
    CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GRAPH_DISTANCE_WALK) THEN
  ABBREV_TAC `d = graph_distance (bruhat_tits_edges (R,K) (h:B->A)) x y` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->(A^2->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k. k <= d ==> lattice_vertex_within (R,K) (h:B->A) (h p) k x (q k)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LATTICE_VERTEX_WITHIN_REFL THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    REWRITE_TAC[ADD1] THEN MATCH_MP_TAC LATTICE_VERTEX_WITHIN_ADD THEN
    EXISTS_TAC `(q:num->(A^2->bool)->bool) k` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC BRUHAT_TITS_EDGE_WITHIN THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `graph_walk (bruhat_tits_edges (R,K) (h:B->A))
                   (q:num->(A^2->bool)->bool) d` THEN
      REWRITE_TAC[graph_walk] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `n:num = d + (n - d)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LATTICE_VERTEX_WITHIN_ADD THEN
  EXISTS_TAC `y:(A^2->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_THEN `(q:num->(A^2->bool)->bool) d = y` (SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    MATCH_MP_TAC LATTICE_VERTEX_WITHIN_REFL THEN ASM_REWRITE_TAC[]]);;

let LATTICE_VERTEX_WITHIN_EQ_DISTANCE = prove
 (`!(R:B ring) (K:A ring) h p n x y.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        x IN lattice_vertices (R,K) h /\ y IN lattice_vertices (R,K) h
        ==> (lattice_vertex_within (R,K) h (h p) n x y <=>
             graph_distance (bruhat_tits_edges (R,K) h) x y <= n)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC LATTICE_VERTEX_WITHIN_IMP_DISTANCE THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LATTICE_VERTEX_DISTANCE_IMP_WITHIN THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integral matrices and the standard vertex.                                *)
(* ------------------------------------------------------------------------- *)

(* The columns of a 2x2 matrix.                                              *)
let RING_MATRIX_VECTOR_MUL_MAT2_BASIS = prove
 (`!(K:A ring) a b c d.
        a IN ring_carrier K /\ b IN ring_carrier K /\
        c IN ring_carrier K /\ d IN ring_carrier K
        ==> ring_matrix_vector_mul K (ring_mat2 a b c d)
              (ring_vector_basis K 1) =
            (lambda i. if i = 1 then a else c):A^2 /\
            ring_matrix_vector_mul K (ring_mat2 a b c d)
              (ring_vector_basis K 2) =
            (lambda i. if i = 1 then b else d):A^2`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MAT2; RING_VECTOR_RING_VECTOR_BASIS] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ring_vector_basis;
              ARITH] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO;
               RING_MUL]);;

(* p^k L0 SUBSET g L0 SUBSET L0, by the adjugate of g.                       *)
let LATTICE_VERTEX_WITHIN_STANDARD_ACTION = prove
 (`!(R:B ring) (K:A ring) h p g k u.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g IN group_carrier(general_linear_group K) /\
        (!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
               ==> (g:A^2^2)$i$j IN IMAGE h (ring_carrier R)) /\
        ring_unit R u /\
        ring_matrix_det K g = ring_mul K (h u) (ring_pow K (h p) k)
        ==> lattice_vertex_within (R,K) h (h p) k
              (standard_lattice_vertex (R,K) h)
              (lattice_vertex_action K g (standard_lattice_vertex (R,K) h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (fun th ->
        MAP_EVERY (fun (i,j) -> MP_TAC(SPECL [i;j] th))
         [`2`,`2`; `2`,`1`; `1`,`2`; `1`,`1`]) STRIP_ASSUME_TAC))))) THEN
  REWRITE_TAC[DIMINDEX_2; ARITH] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPEC `g:A^2^2` RING_MAT2_EXPAND) THEN
  ABBREV_TAC `a = (g:A^2^2)$1$1` THEN ABBREV_TAC `b = (g:A^2^2)$1$2` THEN
  ABBREV_TAC `c = (g:A^2^2)$2$1` THEN ABBREV_TAC `d = (g:A^2^2)$2$2` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY (fun (t,t') ->
    FIRST_ASSUM(X_CHOOSE_THEN t' (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
      ASSUME_TAC) o GEN_REWRITE_RULE I [IN_IMAGE] o
      check (fun th -> concl th = t)))
   [`(a:A) IN IMAGE (h:B->A) (ring_carrier R)`,`a':B`;
    `(b:A) IN IMAGE (h:B->A) (ring_carrier R)`,`b':B`;
    `(c:A) IN IMAGE (h:B->A) (ring_carrier R)`,`c':B`;
    `(d:A) IN IMAGE (h:B->A) (ring_carrier R)`,`d':B`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier K /\ (b:A) IN ring_carrier K /\
                (c:A) IN ring_carrier K /\ (d:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mat2 (a:A) b c d IN group_carrier(general_linear_group K)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2];
    ALL_TAC] THEN
  (* the determinant, and the inverse of u *)
  SUBGOAL_THEN
   `ring_sub K (ring_mul K a d) (ring_mul K b c) =
    ring_mul K ((h:B->A) u) (ring_pow K (h p) k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_matrix_det K (ring_mat2 (a:A) b c d) =
      ring_mul K ((h:B->A) u) (ring_pow K (h p) k)` THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:B->A)(ring_inv R u) IN ring_carrier K /\
    ring_mul K (h(ring_inv R u)) (h u) = ring_1 K /\
    ring_pow K (h p) k IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_POW] THEN
    TRANS_TAC EQ_TRANS `(h:B->A)(ring_mul R (ring_inv R u) u)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_INV]; ASM_SIMP_TAC[RING_MUL_LINV]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[standard_lattice_vertex; LATTICE_VERTEX_ACTION_VERTEX;
               FULL_LATTICE_STANDARD_LATTICE] THEN
  REWRITE_TAC[lattice_vertex_within; lattice_within] THEN
  MAP_EVERY EXISTS_TAC
   [`standard_lattice (R,K) (h:B->A)`;
    `IMAGE (ring_matrix_vector_mul K (ring_mat2 a b c d))
           (standard_lattice (R,K) (h:B->A))`] THEN
  ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE; FULL_LATTICE_IMAGE] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `a:A`; `b:A`; `c:A`;
                   `d:A`] IMAGE_MAT2_STANDARD_LATTICE_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  (* p^k v is the image of (1/u) adj(g) v *)
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `v:A^2` THEN
  GEN_REWRITE_TAC LAND_CONV [IN_STANDARD_LATTICE] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(h:B->A) x IN ring_carrier K /\ h y IN ring_carrier K /\
                ring_inv R (u:B) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  EXISTS_TAC
   `(lambda j. if j = 1
               then ring_mul K ((h:B->A)(ring_inv R u))
                      (ring_sub K (ring_mul K d ((v:A^2)$1))
                                  (ring_mul K b (v$2)))
               else ring_mul K (h(ring_inv R u))
                      (ring_sub K (ring_mul K a (v$2))
                                  (ring_mul K c (v$1)))):A^2` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[IN_STANDARD_LATTICE; LAMBDA_2_COMPONENTS; IN_IMAGE; ARITH]
    THEN CONJ_TAC THENL
     [EXISTS_TAC `ring_mul R (ring_inv R u)
                   (ring_sub R (ring_mul R d' x) (ring_mul R (b':B) y))`;
      EXISTS_TAC `ring_mul R (ring_inv R u)
                   (ring_sub R (ring_mul R a' y) (ring_mul R (c':B) x))`] THEN
    (CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUB]; RING_CARRIER_TAC])]
  THEN
  SUBGOAL_THEN `ring_vector K (v:A^2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_VECTOR_2]; ALL_TAC] THEN
  W(fun (_,w) ->
    MP_TAC(ISPECL [`K:A ring`; `a:A`; `b:A`; `c:A`; `d:A`;
                   rand(rand w)] RING_MATRIX_VECTOR_MUL_MAT2)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_VECTOR_2; LAMBDA_2_COMPONENTS; ARITH] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH] THEN
  UNDISCH_THEN `(v:A^2)$1 = (h:B->A) x` SUBST1_TAC THEN
  UNDISCH_THEN `(v:A^2)$2 = (h:B->A) y` SUBST1_TAC THEN
  MP_TAC(CONJ
   (ASSUME `ring_sub K (ring_mul K a d) (ring_mul K b c) =
            ring_mul K ((h:B->A) u) (ring_pow K (h p) k)`)
   (ASSUME `ring_mul K ((h:B->A)(ring_inv R u)) (h u) = ring_1 K`)) THEN
  MATCH_MP_TAC(TAUT `(p ==> q) /\ (p ==> r) ==> p ==> q /\ r`) THEN
  CONJ_TAC THEN RING_IDENTITY_TAC);;

(* The valuation count behind the exact distance: if c2 z = c1 s and c2 (u   *)
(* p^k) t = z p^m c1, with z = h w and u for units w, u of R, units c1, c2   *)
(* of K and integral s, t, then k <= m.                                      *)
let DVR_UNIT_ENTRY_BOUND = prove
 (`!(R:B ring) (K:A ring) h p k m u w c1 c2 s t.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_unit R u /\ ring_unit R w /\ ring_unit K c1 /\ ring_unit K c2 /\
        s IN IMAGE h (ring_carrier R) /\ t IN IMAGE h (ring_carrier R) /\
        ring_mul K c2 (h w) = ring_mul K c1 s /\
        ring_mul K c2 (ring_mul K (ring_mul K (h u) (ring_pow K (h p) k)) t) =
        ring_mul K (h w) (ring_mul K (ring_pow K (h p) m) c1)
        ==> k <= m`,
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
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  SUBGOAL_THEN `integral_domain(K:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  ABBREV_TAC `ip = ideal_generated R {p:B}` THEN
  ABBREV_TAC `v = dedekind_valuation (R,K) (h:B->A) ip` THEN
  (* products of nonzero elements *)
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
  (* the uniformizer, its powers and the units *)
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_pow K ((h:B->A) p) n IN ring_carrier K /\
        ~(ring_pow K (h p) n = ring_0 K) /\
        (v:A->int)(ring_pow K (h p) n) = &n`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `ip:B->bool`;
                   `(h:B->A) p`; `n:num`] DEDEKIND_VALUATION_POW) THEN
    ASM_REWRITE_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. ring_unit R x
          ==> (h:B->A) x IN ring_carrier K /\ ~(h x = ring_0 K) /\
              (v:A->int)(h x) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:B->A) x IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "unit" (fun th -> REWRITE_TAC[GSYM(MP (SPEC `(h:B->A) x` th)
      (ASSUME `(h:B->A) x IN ring_carrier K`))]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:B`) THEN FIRST_ASSUM(MP_TAC o SPEC `w:B`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    STRIP_ASSUME_TAC(SPEC `k:num` th) THEN
    STRIP_ASSUME_TAC(SPEC `m:num` th)) THEN
  SUBGOAL_THEN
   `(c1:A) IN ring_carrier K /\ ~(c1 = ring_0 K) /\
    (c2:A) IN ring_carrier K /\ ~(c2 = ring_0 K)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A) IN ring_carrier K /\ (t:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul K ((h:B->A) u) (ring_pow K (h p) k) IN ring_carrier K /\
    ~(ring_mul K (h u) (ring_pow K (h p) k) = ring_0 K) /\
    (v:A->int)(ring_mul K (h u) (ring_pow K (h p) k)) = &k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[INT_ADD_LID]; ALL_TAC] THEN
  (* s and t are nonzero, with nonnegative valuations *)
  SUBGOAL_THEN `~(s:A = ring_0 K)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul K c2 ((h:B->A) w) = ring_mul K c1 (ring_0 K)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t:A = ring_0 K)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_mul K c2
       (ring_mul K (ring_mul K ((h:B->A) u) (ring_pow K (h p) k))
                   (ring_0 K)) =
      ring_mul K (h w) (ring_mul K (ring_pow K (h p) m) c1)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "int" (fun th ->
    MP_TAC(MP (SPEC `s:A` th) (ASSUME `(s:A) IN ring_carrier K`)) THEN
    MP_TAC(MP (SPEC `t:A` th) (ASSUME `(t:A) IN ring_carrier K`))) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_mul K c2 ((h:B->A) w) = ring_mul K c1 s` THEN
  UNDISCH_TAC
   `ring_mul K c2
     (ring_mul K (ring_mul K ((h:B->A) u) (ring_pow K (h p) k)) t) =
    ring_mul K (h w) (ring_mul K (ring_pow K (h p) m) c1)` THEN
  DISCH_THEN(MP_TAC o AP_TERM `v:A->int`) THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o AP_TERM `v:A->int`) THEN
    MP_TAC th) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC);;

(* A matrix of determinant u p^k with a unit entry does not move the         *)
(* standard vertex lattice_vertex_within m for any m < k.                    *)
let LATTICE_VERTEX_WITHIN_STANDARD_ACTION_LOWER = prove
 (`!(R:B ring) (K:A ring) h p g k u m.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g IN group_carrier(general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K g = ring_mul K (h u) (ring_pow K (h p) k) /\
        (?i j w. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2) /\
                 ring_unit R w /\ (g:A^2^2)$i$j = h w) /\
        lattice_vertex_within (R,K) h (h p) m
          (standard_lattice_vertex (R,K) h)
          (lattice_vertex_action K g (standard_lattice_vertex (R,K) h))
        ==> k <= m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  (* the unit entry *)
  SUBGOAL_THEN
   `(h:B->A) w = (g:A^2^2)$1$1 \/ h w = g$1$2 \/ h w = g$2$1 \/
    h w = g$2$2`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A^2^2)$i$j = (h:B->A) w` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `g:A^2^2` RING_MAT2_EXPAND) THEN
  ABBREV_TAC `a = (g:A^2^2)$1$1` THEN ABBREV_TAC `b = (g:A^2^2)$1$2` THEN
  ABBREV_TAC `c = (g:A^2^2)$2$1` THEN ABBREV_TAC `d = (g:A^2^2)$2$2` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier K /\ (b:A) IN ring_carrier K /\
                (c:A) IN ring_carrier K /\ (d:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mat2 (a:A) b c d IN group_carrier(general_linear_group K)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub K (ring_mul K a d) (ring_mul K b c) =
    ring_mul K ((h:B->A) u) (ring_pow K (h p) k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_matrix_det K (ring_mat2 (a:A) b c d) =
      ring_mul K ((h:B->A) u) (ring_pow K (h p) k)` THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2];
    ALL_TAC] THEN
  (* the two lattices are c1 L0 and c2 g L0 *)
  UNDISCH_TAC
   `lattice_vertex_within (R,K) (h:B->A) (h p) m
      (standard_lattice_vertex (R,K) h)
      (lattice_vertex_action K (ring_mat2 a b c d)
        (standard_lattice_vertex (R,K) h))` THEN
  ASM_SIMP_TAC[standard_lattice_vertex; LATTICE_VERTEX_ACTION_VERTEX;
               FULL_LATTICE_STANDARD_LATTICE] THEN
  REWRITE_TAC[lattice_vertex_within; lattice_within] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:A^2->bool` (X_CHOOSE_THEN `M:A^2->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                 `standard_lattice (R,K) (h:B->A)`; `L:A^2->bool`]
    LATTICE_VERTEX_EQ) THEN
  ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                 `IMAGE (ring_matrix_vector_mul K (ring_mat2 a b c d))
                        (standard_lattice (R,K) (h:B->A))`; `M:A^2->bool`]
    LATTICE_VERTEX_EQ) THEN
  ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE; FULL_LATTICE_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `(c1:A) IN ring_carrier K /\ (c2:A) IN ring_carrier K /\
    ring_pow K ((h:B->A) p) m IN ring_carrier K /\
    (h:B->A) u IN ring_carrier K /\ ring_pow K (h p) k IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_POW] THEN
    ASM_MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A^2. v IN standard_lattice (R,K) (h:B->A) ==> ring_vector K v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
       STANDARD_LATTICE_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  (* c2 g L0 SUBSET c1 L0, on the basis *)
  SUBGOAL_THEN
   `?s1 s2:A^2.
      s1 IN standard_lattice (R,K) (h:B->A) /\
      s2 IN standard_lattice (R,K) h /\
      ring_mul K c2 a = ring_mul K c1 (s1$1) /\
      ring_mul K c2 c = ring_mul K c1 (s1$2) /\
      ring_mul K c2 b = ring_mul K c1 (s2$1) /\
      ring_mul K c2 d = ring_mul K c1 (s2$2)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      check (fun th -> concl th =
       `IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c2))
          (IMAGE (ring_matrix_vector_mul K (ring_mat2 a b c d))
                 (standard_lattice (R,K) (h:B->A))) SUBSET
        IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c1))
              (standard_lattice (R,K) h)`)) THEN
    DISCH_THEN(fun th -> MP_TAC(CONJ
      (SPEC `ring_vector_basis K 1:A^2` th)
      (SPEC `ring_vector_basis K 2:A^2` th))) THEN
    ASM_SIMP_TAC[RING_VECTOR_BASIS_IN_STANDARD_LATTICE;
                 RING_MATRIX_VECTOR_MUL_MAT2_BASIS] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s1:A^2` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `s2:A^2` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_vector K (s1:A^2) /\ ring_vector K (s2:A^2) /\
      (s1:A^2)$1 IN ring_carrier K /\ s1$2 IN ring_carrier K /\
      (s2:A^2)$1 IN ring_carrier K /\ s2$2 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_VECTOR_2]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`s1:A^2`; `s2:A^2`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhand(concl th)) = `:A^2`))) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; RING_VECTOR_2;
                 LAMBDA_2_COMPONENTS; ARITH] THEN
    REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* p^m c1 L0 SUBSET c2 g L0, on the basis *)
  SUBGOAL_THEN
   `?x y:A^2.
      x IN standard_lattice (R,K) (h:B->A) /\
      y IN standard_lattice (R,K) h /\
      ring_mul K c2 (ring_add K (ring_mul K a (x$1)) (ring_mul K b (x$2))) =
      ring_mul K (ring_pow K (h p) m) c1 /\
      ring_mul K c2 (ring_add K (ring_mul K c (x$1)) (ring_mul K d (x$2))) =
      ring_0 K /\
      ring_mul K c2 (ring_add K (ring_mul K a (y$1)) (ring_mul K b (y$2))) =
      ring_0 K /\
      ring_mul K c2 (ring_add K (ring_mul K c (y$1)) (ring_mul K d (y$2))) =
      ring_mul K (ring_pow K (h p) m) c1`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o
      REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; GSYM IMAGE_o; o_THM] o
      check (fun th -> concl th =
       `IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K (ring_pow K ((h:B->A) p) m)))
          (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c1))
                 (standard_lattice (R,K) h)) SUBSET
        IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c2))
          (IMAGE (ring_matrix_vector_mul K (ring_mat2 a b c d))
                 (standard_lattice (R,K) h))`)) THEN
    DISCH_THEN(fun th -> MP_TAC(CONJ
      (SPEC `ring_vector_basis K 1:A^2` th)
      (SPEC `ring_vector_basis K 2:A^2` th))) THEN
    ASM_SIMP_TAC[RING_VECTOR_BASIS_IN_STANDARD_LATTICE;
                 RING_MATRIX_VECTOR_MUL_SCALAR_BASIS] THEN
    REWRITE_TAC[IN_IMAGE; o_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x:A^2` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `y:A^2` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_vector K (x:A^2) /\ ring_vector K (y:A^2) /\
      (x:A^2)$1 IN ring_carrier K /\ x$2 IN ring_carrier K /\
      (y:A^2)$1 IN ring_carrier K /\ y$2 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_VECTOR_2]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`x:A^2`; `y:A^2`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul K (ring_pow K ((h:B->A) p) m) (ring_0 K) = ring_0 K`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhand(concl th)) = `:A^2`))) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; RING_MATRIX_VECTOR_MUL_MAT2;
                 RING_VECTOR_2; LAMBDA_2_COMPONENTS; ARITH;
                 RING_0; RING_ADD; RING_MUL] THEN
    REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_ASSUM(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  (* the bound, entry by entry *)
  SUBGOAL_THEN
   `!z s t. (h:B->A) w = z /\
            s IN IMAGE h (ring_carrier R) /\ t IN IMAGE h (ring_carrier R) /\
            ring_mul K c2 z = ring_mul K c1 s /\
            ring_mul K c2
              (ring_mul K (ring_mul K (h u) (ring_pow K (h p) k)) t) =
            ring_mul K z (ring_mul K (ring_pow K (h p) m) c1)
            ==> k <= m`
  (LABEL_TAC "bound") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      concl th = `(h:B->A) w = z`)) THEN
    MATCH_MP_TAC DVR_UNIT_ENTRY_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u:B`; `w:B`; `c1:A`;
      `c2:A`; `s:A`; `t:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN IMAGE (h:B->A) (ring_carrier R)
        ==> ring_neg K x IN IMAGE h (ring_carrier R)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `r:B` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_neg R (r:B)` THEN
    ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_STANDARD_LATTICE]) THEN
  SUBGOAL_THEN
   `(x:A^2)$1 IN ring_carrier K /\ x$2 IN ring_carrier K /\
    (y:A^2)$1 IN ring_carrier K /\ y$2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; SUBSET]; ALL_TAC] THEN
  MP_TAC(end_itlist CONJ (map ASSUME
   [`ring_sub K (ring_mul K a d) (ring_mul K b c) =
     ring_mul K ((h:B->A) u) (ring_pow K (h p) k)`;
    `ring_mul K c2 (ring_add K (ring_mul K a ((x:A^2)$1))
                               (ring_mul K b (x$2))) =
     ring_mul K (ring_pow K ((h:B->A) p) m) c1`;
    `ring_mul K c2 (ring_add K (ring_mul K c ((x:A^2)$1))
                               (ring_mul K d (x$2))) = ring_0 K`;
    `ring_mul K c2 (ring_add K (ring_mul K a ((y:A^2)$1))
                               (ring_mul K b (y$2))) = ring_0 K`;
    `ring_mul K c2 (ring_add K (ring_mul K c ((y:A^2)$1))
                               (ring_mul K d (y$2))) =
     ring_mul K (ring_pow K ((h:B->A) p) m) c1`])) THEN
  DISCH_THEN(LABEL_TAC "eqs") THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC o check (fun th ->
    concl th = `(h:B->A) w = a \/ h w = b \/ h w = c \/ h w = d`)) THEN
  REMOVE_THEN "bound" MATCH_MP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:A`; `(s1:A^2)$1`; `(y:A^2)$2`];
    MAP_EVERY EXISTS_TAC [`b:A`; `(s2:A^2)$1`; `ring_neg K ((y:A^2)$1)`];
    MAP_EVERY EXISTS_TAC [`c:A`; `(s1:A^2)$2`; `ring_neg K ((x:A^2)$2)`];
    MAP_EVERY EXISTS_TAC [`d:A`; `(s2:A^2)$2`; `(x:A^2)$1`]] THEN
  ASM_SIMP_TAC[] THEN REMOVE_THEN "eqs" MP_TAC THEN RING_IDENTITY_TAC);;

let BRUHAT_TITS_DISTANCE_STANDARD_ACTION_LE = prove
 (`!(R:B ring) (K:A ring) h p g k u.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g IN group_carrier(general_linear_group K) /\
        (!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
               ==> (g:A^2^2)$i$j IN IMAGE h (ring_carrier R)) /\
        ring_unit R u /\
        ring_matrix_det K g = ring_mul K (h u) (ring_pow K (h p) k)
        ==> graph_distance (bruhat_tits_edges (R,K) h)
              (standard_lattice_vertex (R,K) h)
              (lattice_vertex_action K g (standard_lattice_vertex (R,K) h))
            <= k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LATTICE_VERTEX_WITHIN_IMP_DISTANCE THEN
  EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LATTICE_VERTEX_WITHIN_STANDARD_ACTION THEN
  EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[]);;

let BRUHAT_TITS_DISTANCE_STANDARD_ACTION_EQ = prove
 (`!(R:B ring) (K:A ring) h p g k u.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g IN group_carrier(general_linear_group K) /\
        (!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
               ==> (g:A^2^2)$i$j IN IMAGE h (ring_carrier R)) /\
        ring_unit R u /\
        ring_matrix_det K g = ring_mul K (h u) (ring_pow K (h p) k) /\
        (?i j w. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2) /\
                 ring_unit R w /\ g$i$j = h w)
        ==> graph_distance (bruhat_tits_edges (R,K) h)
              (standard_lattice_vertex (R,K) h)
              (lattice_vertex_action K g (standard_lattice_vertex (R,K) h)) =
            k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BRUHAT_TITS_DISTANCE_STANDARD_ACTION_LE THEN
    MAP_EVERY EXISTS_TAC [`p:B`; `u:B`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LATTICE_VERTEX_WITHIN_STANDARD_ACTION_LOWER THEN
    MAP_EVERY EXISTS_TAC
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `g:A^2^2`; `u:B`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`i:num`; `j:num`; `w:B`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
      `graph_distance (bruhat_tits_edges (R,K) (h:B->A))
         (standard_lattice_vertex (R,K) h)
         (lattice_vertex_action K (g:A^2^2)
           (standard_lattice_vertex (R,K) h))`;
      `standard_lattice_vertex (R,K) (h:B->A)`;
      `lattice_vertex_action K (g:A^2^2)
         (standard_lattice_vertex (R,K) (h:B->A))`]
     LATTICE_VERTEX_WITHIN_EQ_DISTANCE) THEN
    ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                 LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES; LE_REFL]]);;
