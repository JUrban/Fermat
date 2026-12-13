(* ========================================================================= *)
(* Lattice trees: the fixed vertices of 1 + p^(j+1) Y and of 1 + p Y and the *)
(* unit orbital counts.                                                      *)
(*                                                                           *)
(* R a DVR with fraction field K (via h), p irreducible, Y an integral 2 x 2 *)
(* matrix and Y' its image over K. If g = 1 + p^j Y' with j >= 1             *)
(* (LATTICE_VERTEX_FIXED_ONE_ADD_POW_SUC) or g = b + Y' with det(b + Y) a    *)
(* unit of R (LATTICE_VERTEX_FIXED_ONE_ADD_UNIT_DET), and g' = 1 + p^(j+1)   *)
(* Y', resp. g' = 1 + p Y', then the vertices fixed by g' are the vertices x *)
(* with lattice_vertex_within (R,K) h (h p) 1 y x for a vertex y fixed by g. *)
(*                                                                           *)
(* The proof: a matrix of GL2(K) whose determinant is a unit of R and whose  *)
(* trace lies in R fixes the vertex of a full lattice L iff it maps L into L *)
(* (LATTICE_VERTEX_FIXED_EQ_STABLE, via the covolume of L); for a in R,      *)
(* a + Z maps L into L iff Z does; and for Z with integral trace and         *)
(* determinant, a full M with p Z M <= M has a Z-stable full N with          *)
(* p N <= M <= N (N = M + Z M, by Cayley-Hamilton), and conversely. The      *)
(* common core is LATTICE_VERTEX_FIXED_SCALAR_ADD_TUBE.                      *)
(*                                                                           *)
(* The unit orbital counts: let k = R/(p) be finite with q elements; call Y  *)
(* anisotropic if it has no eigenvector mod p, and Eisenstein if det Y = p w *)
(* with w a unit and p divides the trace of Y. For c = u + p^d Y in GL2(R)   *)
(* (u a unit) with Y anisotropic or Eisenstein, unit_orbital_count (R,K) h c *)
(* is nonzero; for g = b + Y' with det(b + Y) a unit, the count is 1, resp.  *)
(* 2 (UNIT_ORBITAL_COUNT_DEPTH_ZERO); for g = a + p^m Y' with det(a + p^m Y) *)
(* a unit, (q - 1) count + 2 = (q + 1) q^m, resp. 2 q^(m+1)                  *)
(* (UNIT_ORBITAL_COUNT_DEPTH). The file needs FLT/bruhat_tits_fixed.ml       *)
(* only; the twisted counts follow in FLT/lattice_twisted_count.ml.          *)
(* ========================================================================= *)
(* Pruned for this repository: 87 of the 90 theorems of this file are kept.  *)

needs "FLT/bruhat_tits_fixed.ml";;

(* ------------------------------------------------------------------------- *)
(* Index and ring identities.                                                *)
(* ------------------------------------------------------------------------- *)

let LATTICE_UNIT_DET_SCALAR_ALG = prove
 (`!(k:A ring) c hu d r e.
        c IN ring_carrier k /\ hu IN ring_carrier k /\ d IN ring_carrier k /\
        r IN ring_carrier k /\ e IN ring_carrier k /\
        ring_mul k e d = ring_1 k /\
        ring_mul k (ring_mul k c c) (ring_mul k hu (ring_mul k d r)) = d
        ==> ring_mul k (ring_mul k c c) (ring_mul k hu r) = ring_1 k`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let LATTICE_UNIT_DET_IRREDUCIBLE_ALG = prove
 (`!(k:A ring) b c hu r hs hp.
        b IN ring_carrier k /\ c IN ring_carrier k /\ hu IN ring_carrier k /\
        r IN ring_carrier k /\ hs IN ring_carrier k /\ hp IN ring_carrier k /\
        ring_mul k b (ring_mul k c (ring_mul k hu r)) = hs /\
        c = ring_mul k hp b /\
        ring_mul k (ring_mul k c c) (ring_mul k hu r) = ring_1 k
        ==> ring_mul k hs hp = ring_1 k`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_MATRIX_ADJUGATE_ALG_2 = prove
 (`!(k:A ring) a b c d x1 x2 e ht hu.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        d IN ring_carrier k /\ x1 IN ring_carrier k /\ x2 IN ring_carrier k /\
        e IN ring_carrier k /\ ht IN ring_carrier k /\ hu IN ring_carrier k /\
        ring_add k a d = ht /\
        ring_sub k (ring_mul k a d) (ring_mul k b c) = hu /\
        ring_mul k e hu = ring_1 k
        ==> x1 = ring_add k
                   (ring_mul k a
                     (ring_mul k e
                       (ring_sub k (ring_mul k ht x1)
                          (ring_add k (ring_mul k a x1) (ring_mul k b x2)))))
                   (ring_mul k b
                     (ring_mul k e
                       (ring_sub k (ring_mul k ht x2)
                          (ring_add k (ring_mul k c x1) (ring_mul k d x2))))) /\
            x2 = ring_add k
                   (ring_mul k c
                     (ring_mul k e
                       (ring_sub k (ring_mul k ht x1)
                          (ring_add k (ring_mul k a x1) (ring_mul k b x2)))))
                   (ring_mul k d
                     (ring_mul k e
                       (ring_sub k (ring_mul k ht x2)
                          (ring_add k (ring_mul k c x1) (ring_mul k d x2)))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_MUL_DET2_1_0_ALG = prove
 (`!(k:A ring) d.
        d IN ring_carrier k
        ==> ring_mul k d
              (ring_sub k (ring_mul k (ring_1 k) (ring_1 k))
                          (ring_mul k (ring_0 k) (ring_0 k))) = d`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_SQ_SUB_0_ALG = prove
 (`!(k:A ring) c.
        c IN ring_carrier k
        ==> ring_sub k (ring_mul k c c) (ring_mul k (ring_0 k) (ring_0 k)) =
            ring_mul k c c`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_MATRIX_VECTOR_VADD_ALG_2 = prove
 (`!(k:A ring) a b x1 x2 y1 y2.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        x1 IN ring_carrier k /\ x2 IN ring_carrier k /\
        y1 IN ring_carrier k /\ y2 IN ring_carrier k
        ==> ring_add k (ring_mul k a (ring_add k x1 y1))
                       (ring_mul k b (ring_add k x2 y2)) =
            ring_add k (ring_add k (ring_mul k a x1) (ring_mul k b x2))
                       (ring_add k (ring_mul k a y1) (ring_mul k b y2))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_ADD_SUB_LCANCEL_ALG = prove
 (`!(k:A ring) b c.
        b IN ring_carrier k /\ c IN ring_carrier k
        ==> ring_sub k (ring_add k b c) b = c`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_DET_ONE_ADD_SCALAR_MUL_ALG = prove
 (`!(k:A ring) c t d.
        c IN ring_carrier k /\ t IN ring_carrier k /\ d IN ring_carrier k
        ==> ring_add k (ring_mul k (ring_1 k) (ring_1 k))
              (ring_add k (ring_mul k (ring_mul k (ring_1 k) c) t)
                 (ring_mul k (ring_mul k c c) d)) =
            ring_add k (ring_1 k)
              (ring_mul k c (ring_add k t (ring_mul k c d)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_POW_NONUNIT = prove
 (`!(r:A ring) (x:A) (n:num).
        x IN ring_carrier r /\ ~ring_unit r x /\ 1 <= n
        ==> ~ring_unit r (ring_pow r x n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(n:num) = SUC(n - 1)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_pow; RING_UNIT_MUL_EQ; RING_POW]);;

let RING_MATRIX_SCALAR_ADD_ALG_2 = prove
 (`!(k:A ring) a x y z w.
        a IN ring_carrier k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        z IN ring_carrier k /\ w IN ring_carrier k
        ==> ring_add k (ring_mul k (ring_add k a x) z)
                       (ring_mul k (ring_add k (ring_0 k) y) w) =
            ring_add k (ring_mul k a z)
                       (ring_add k (ring_mul k x z) (ring_mul k y w)) /\
            ring_add k (ring_mul k (ring_add k (ring_0 k) x) z)
                       (ring_mul k (ring_add k a y) w) =
            ring_add k (ring_mul k a w)
                       (ring_add k (ring_mul k x z) (ring_mul k y w))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_MATRIX_CAYLEY_HAMILTON_ALG_2 = prove
 (`!(k:A ring) a b c d w1 w2.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        d IN ring_carrier k /\ w1 IN ring_carrier k /\ w2 IN ring_carrier k
        ==> ring_add k
              (ring_mul k a (ring_add k (ring_mul k a w1) (ring_mul k b w2)))
              (ring_mul k b (ring_add k (ring_mul k c w1) (ring_mul k d w2))) =
            ring_add k
              (ring_mul k (ring_add k a d)
                 (ring_add k (ring_mul k a w1) (ring_mul k b w2)))
              (ring_mul k
                 (ring_neg k (ring_sub k (ring_mul k a d) (ring_mul k b c)))
                 w1) /\
            ring_add k
              (ring_mul k c (ring_add k (ring_mul k a w1) (ring_mul k b w2)))
              (ring_mul k d (ring_add k (ring_mul k c w1) (ring_mul k d w2))) =
            ring_add k
              (ring_mul k (ring_add k a d)
                 (ring_add k (ring_mul k c w1) (ring_mul k d w2)))
              (ring_mul k
                 (ring_neg k (ring_sub k (ring_mul k a d) (ring_mul k b c)))
                 w2)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two by two matrices, vectors and the matrix map.                          *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_DET_SCALAR_ADD_SCALAR_MUL_2 = prove
 (`!(k:A ring) (a:A) (c:A) (m:A^2^2).
        a IN ring_carrier k /\ c IN ring_carrier k /\ ring_matrix k m
        ==> ring_matrix_det k
              (ring_matrix_add k (ring_matrix_scalar k a)
                 (ring_matrix_mul k (ring_matrix_scalar k c) m)) =
            ring_add k (ring_mul k a a)
              (ring_add k (ring_mul k (ring_mul k a c) (ring_matrix_trace k m))
                 (ring_mul k (ring_mul k c c) (ring_matrix_det k m)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(m:A^2^2)$1$1 IN ring_carrier k /\ m$1$2 IN ring_carrier k /\
    m$2$1 IN ring_carrier k /\ m$2$2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
    REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix k (ring_matrix_scalar k (c:A):A^2^2) /\
    ring_matrix k (ring_matrix_scalar k (a:A):A^2^2)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MATRIX_ADD; RING_MATRIX_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_MUL_2;
               RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
  RING_TAC);;

let RING_MATRIX_VECTOR_MUL_DET2_2 = prove
 (`!(k:A ring) (m:A^2^2) (v:A^2) (w:A^2).
        ring_matrix k m /\ ring_vector k v /\ ring_vector k w
        ==> ring_sub k
              (ring_mul k ((ring_matrix_vector_mul k m v)$1)
                          ((ring_matrix_vector_mul k m w)$2))
              (ring_mul k ((ring_matrix_vector_mul k m v)$2)
                          ((ring_matrix_vector_mul k m w)$1)) =
            ring_mul k (ring_matrix_det k m)
              (ring_sub k (ring_mul k (v$1) (w$2))
                          (ring_mul k (v$2) (w$1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(m:A^2^2)$1$1 IN ring_carrier k /\ m$1$2 IN ring_carrier k /\
    m$2$1 IN ring_carrier k /\ m$2$2 IN ring_carrier k /\
    (v:A^2)$1 IN ring_carrier k /\ v$2 IN ring_carrier k /\
    (w:A^2)$1 IN ring_carrier k /\ w$2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; ring_vector; DIMINDEX_2]) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_2; RING_MATRIX_TRACE_DET_2] THEN
  RING_TAC);;

let RING_VECTOR_2_LAMBDA_COND = prove
 (`!(k:A ring) a b.
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> ring_vector k ((lambda i. if i = 1 then a else b):A^2) /\
            ((lambda i. if i = 1 then a else b):A^2)$1 = a /\
            ((lambda i. if i = 1 then a else b):A^2)$2 = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ring_vector; DIMINDEX_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let RING_MATRIX_2_COMPONENTS = prove
 (`!(k:A ring) (m:A^2^2).
        ring_matrix k m <=>
        m$1$1 IN ring_carrier k /\ m$1$2 IN ring_carrier k /\
        m$2$1 IN ring_carrier k /\ m$2$2 IN ring_carrier k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[IMP_IMP; FORALL_1_2; GSYM CONJ_ASSOC]);;

let RING_MATRIX_TRACE_CARRIER = prove
 (`!(k:A ring) (m:A^N^N). ring_matrix_trace k m IN ring_carrier k`,
  REWRITE_TAC[ring_matrix_trace; RING_SUM]);;

let RING_VECTOR_LAMBDA_ADD_2 = prove
 (`!(k:A ring) (u:A^2) (v:A^2).
        ring_vector k u /\ ring_vector k v
        ==> ring_vector k ((lambda i. ring_add k (u$i) (v$i)):A^2)`,
  SIMP_TAC[RING_VECTOR_2; LAMBDA_BETA; DIMINDEX_2; ARITH; RING_ADD]);;

let RING_MATRIX_DET_ONE_ADD_NONUNIT_2 = prove
 (`!(R:B ring) (c:B) (Y:B^2^2).
        local_ring R /\ c IN ring_carrier R /\ ~ring_unit R c /\
        ring_matrix R Y
        ==> ring_unit R
              (ring_matrix_det R
                (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
                   (ring_matrix_mul R (ring_matrix_scalar R c) Y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_trace R (Y:B^2^2) IN ring_carrier R /\
    ring_matrix_det R Y IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_TRACE_CARRIER; RING_MATRIX_DET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add R (ring_matrix_trace R (Y:B^2^2))
      (ring_mul R c (ring_matrix_det R Y)) IN ring_carrier R`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_ADD_SCALAR_MUL_2; RING_1] THEN
  ASM_SIMP_TAC[RING_DET_ONE_ADD_SCALAR_MUL_ALG] THEN
  MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
  ASM_SIMP_TAC[RING_UNIT_MUL_EQ; RING_MUL]);;

let RING_MATRIX_VECTOR_MUL_SCALAR_ADD_2 = prove
 (`!(k:A ring) (a:A) (m:A^2^2) (v:A^2).
        a IN ring_carrier k /\ ring_matrix k m /\ ring_vector k v
        ==> ring_matrix_vector_mul k
              (ring_matrix_add k (ring_matrix_scalar k a) m) v =
            (lambda i. ring_add k (ring_mul k a (v$i))
                         ((ring_matrix_vector_mul k m v)$i)):A^2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix k (ring_matrix_add k (ring_matrix_scalar k a) m:A^2^2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR]; ALL_TAC] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_2; RING_MATRIX_ADD_COMPONENT;
               RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MATRIX_2_COMPONENTS; RING_VECTOR_2]) THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_ADD_ALG_2]);;

let RING_MATRIX_VECTOR_MUL_LAMBDA_ADD_2 = prove
 (`!(k:A ring) (m:A^2^2) (u:A^2) (v:A^2).
        ring_matrix k m /\ ring_vector k u /\ ring_vector k v
        ==> ring_matrix_vector_mul k m
              ((lambda i. ring_add k (u$i) (v$i)):A^2) =
            (lambda i. ring_add k ((ring_matrix_vector_mul k m u)$i)
                                  ((ring_matrix_vector_mul k m v)$i)):A^2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_vector k ((lambda i. ring_add k ((u:A^2)$i) ((v:A^2)$i)):A^2)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_VECTOR_LAMBDA_ADD_2]; ALL_TAC] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MATRIX_2_COMPONENTS; RING_VECTOR_2]) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_VADD_ALG_2]);;

let RING_MATRIX_VECTOR_MUL_CAYLEY_HAMILTON_2 = prove
 (`!(k:A ring) (m:A^2^2) (w:A^2).
        ring_matrix k m /\ ring_vector k w
        ==> ring_matrix_vector_mul k m (ring_matrix_vector_mul k m w) =
            (lambda i. ring_add k
               (ring_mul k (ring_matrix_trace k m)
                  ((ring_matrix_vector_mul k m w)$i))
               (ring_mul k (ring_neg k (ring_matrix_det k m)) (w$i))):A^2`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_VECTOR_2_EQ] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_2; RING_VECTOR_MATRIX_VECTOR_MUL;
               LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MATRIX_TRACE_DET_2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MATRIX_2_COMPONENTS; RING_VECTOR_2]) THEN
  ASM_SIMP_TAC[RING_MATRIX_CAYLEY_HAMILTON_ALG_2]);;

let RING_MATRIX_MAP_HOMOMORPHISM_RULES_2 = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        ring_homomorphism(R,K) h
        ==> (!c. ring_matrix_map h (ring_matrix_scalar R c:B^2^2) =
                 ring_matrix_scalar K (h c)) /\
            (!(m1:B^2^2) (m2:B^2^2).
                ring_matrix R m1 /\ ring_matrix R m2
                ==> ring_matrix_map h (ring_matrix_mul R m1 m2) =
                    ring_matrix_mul K (ring_matrix_map h m1)
                                      (ring_matrix_map h m2)) /\
            (!(m1:B^2^2) (m2:B^2^2).
                ring_matrix R m1 /\ ring_matrix R m2
                ==> ring_matrix_map h (ring_matrix_add R m1 m2) =
                    ring_matrix_add K (ring_matrix_map h m1)
                                      (ring_matrix_map h m2)) /\
            (!m:B^2^2. ring_matrix R m
                       ==> ring_matrix K (ring_matrix_map h m)) /\
            (!m:B^2^2.
                ring_matrix R m
                ==> ring_matrix_det K (ring_matrix_map h m) =
                    h(ring_matrix_det R m) /\
                    ring_matrix_trace K (ring_matrix_map h m) =
                    h(ring_matrix_trace R m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN TRY DISCH_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; ring_matrix_add] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD
      (ASSUME `ring_homomorphism(R:B ring,K:A ring) h`)) THEN
    ASM_SMT_TAC[ring_matrix];
    MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
    EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_DET_MAP; MATCH_MP_TAC RING_MATRIX_TRACE_MAP] THEN
    ASM_REWRITE_TAC[]]);;

let RING_MATRIX_MAP_SCALAR_ADD = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (b:B) (Y:B^2^2).
        ring_homomorphism(R,K) h /\ b IN ring_carrier R /\ ring_matrix R Y
        ==> ring_matrix_map h (ring_matrix_add R (ring_matrix_scalar R b) Y) =
            ring_matrix_add K (ring_matrix_scalar K (h b))
              (ring_matrix_map h Y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2) THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR]);;

(* ------------------------------------------------------------------------- *)
(* Lattices: closure, sums and the covolume.                                 *)
(* ------------------------------------------------------------------------- *)

let LATTICE_SUBMODULE_RING_VECTOR = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (L:A^2->bool) (x:A^2).
        submodule R (lattice_module (R,K) h) L /\ x IN L ==> ring_vector K x`,
  REWRITE_TAC[SUBMODULE_LATTICE_MODULE_ALT] THEN MESON_TAC[]);;

let LATTICE_SUBMODULE_LAMBDA_ADD = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (L:A^2->bool) (x:A^2) (y:A^2).
        submodule R (lattice_module (R,K) h) L /\ x IN L /\ y IN L
        ==> (lambda i. ring_add K (x$i) (y$i)):A^2 IN L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBMODULE_LATTICE_MODULE_ALT] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let LATTICE_SUBMODULE_LAMBDA_LINCOMB = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (L:A^2->bool) (a:A) (b:A) (x:A^2) (y:A^2).
        submodule R (lattice_module (R,K) h) L /\
        a IN IMAGE h (ring_carrier R) /\ b IN IMAGE h (ring_carrier R) /\
        x IN L /\ y IN L
        ==> (lambda i. ring_add K (ring_mul K a (x$i))
                                  (ring_mul K b (y$i))):A^2 IN L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBMODULE_LATTICE_MODULE_ALT; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC)
      STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(lambda i. ring_add K (ring_mul K ((h:B->A) r) ((x:A^2)$i))
                          (ring_mul K (h s) ((y:A^2)$i))):A^2 =
    (lambda i. ring_add K
       (((lambda i. ring_mul K (h r) (x$i)):A^2)$i)
       (((lambda i. ring_mul K (h s) (y$i)):A^2)$i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_VECTOR_2_EQ] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ASM_SIMP_TAC[]]);;

let LATTICE_SUBMODULE_LAMBDA_SCALAR_ADD = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (L:A^2->bool) (a:A) (x:A^2) (w:A^2).
        ring_homomorphism(R,K) h /\ submodule R (lattice_module (R,K) h) L /\
        a IN IMAGE h (ring_carrier R) /\ x IN L /\ ring_vector K w
        ==> ((lambda i. ring_add K (ring_mul K a (x$i)) (w$i)):A^2 IN L <=>
             w IN L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `r:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
      STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(h:B->A) r IN ring_carrier K /\ ring_vector K (x:A^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; LATTICE_SUBMODULE_RING_VECTOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `(lambda i. ring_mul K ((h:B->A) r) ((x:A^2)$i)):A^2 IN L`
  ASSUME_TAC THENL
   [UNDISCH_TAC `submodule R (lattice_module (R,K) (h:B->A)) L` THEN
    REWRITE_TAC[SUBMODULE_LATTICE_MODULE_ALT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
      `(lambda i. ring_add K (ring_mul K ((h:B->A) r) ((x:A^2)$i))
                             ((w:A^2)$i)):A^2`;
      `(lambda i. ring_mul K ((h:B->A) r) ((x:A^2)$i)):A^2`]
      LATTICE_SUBMODULE_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[] `!a b:A^2 s. a = b ==> a IN s ==> b IN s`) THEN
    REWRITE_TAC[RING_VECTOR_2_EQ] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_VECTOR_2]) THEN
    ASM_SIMP_TAC[RING_ADD_SUB_LCANCEL_ALG; RING_MUL];
    SUBGOAL_THEN
     `(lambda i. ring_add K (ring_mul K ((h:B->A) r) ((x:A^2)$i))
                            ((w:A^2)$i)):A^2 =
      (lambda i. ring_add K
         (((lambda i. ring_mul K (h r) (x$i)):A^2)$i) (w$i))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_VECTOR_2_EQ] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
      MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
        LATTICE_SUBMODULE_LAMBDA_ADD) THEN
      ASM_REWRITE_TAC[]]]);;

let LATTICE_SUBMODULE_SCALAR_LAMBDA_ADD = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (M:A^2->bool) (c:A) (u:A^2) (v:A^2).
        submodule R (lattice_module (R,K) h) M /\ c IN ring_carrier K /\
        ring_vector K u /\ ring_vector K v /\
        ring_matrix_vector_mul K (ring_matrix_scalar K c) u IN M /\
        ring_matrix_vector_mul K (ring_matrix_scalar K c) v IN M
        ==> ring_matrix_vector_mul K (ring_matrix_scalar K c)
              ((lambda i. ring_add K (u$i) (v$i)):A^2) IN M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
     `ring_matrix_vector_mul K (ring_matrix_scalar K c) (u:A^2)`;
     `ring_matrix_vector_mul K (ring_matrix_scalar K c) (v:A^2)`]
     LATTICE_SUBMODULE_LAMBDA_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[] `!a b:A^2 s. a = b ==> a IN s ==> b IN s`) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; RING_VECTOR_LAMBDA_ADD_2] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_VECTOR_2]) THEN
  ASM_SIMP_TAC[RING_ADD_LDISTRIB]);;

let LATTICE_SUBMODULE_SUM_EXISTS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) M P.
        ring_homomorphism(R,K) h /\
        submodule R (lattice_module (R,K) h) M /\
        submodule R (lattice_module (R,K) h) P
        ==> ?N. submodule R (lattice_module (R,K) h) N /\
                M SUBSET N /\ P SUBSET N /\
                !x. x IN N
                    ==> ?u v. u IN M /\ v IN P /\
                              x = (lambda i. ring_add K (u$i) (v$i)):A^2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
                 `P:A^2->bool`] LATTICE_SUBMODULE_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  W(fun (asl,w) -> EXISTS_TAC (rand(lhand(concl(snd(hd asl)))))) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let FULL_LATTICE_COVOLUME = prove
 (`!(R:B ring) (K:A ring) (h:B->A) p L.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h L
        ==> ?v0 w0 d.
              v0 IN L /\ w0 IN L /\ ring_unit K d /\
              ring_sub K (ring_mul K (v0$1) (w0$2))
                         (ring_mul K (v0$2) (w0$1)) = d /\
              !v w. v IN L /\ w IN L
                    ==> ?r. r IN IMAGE h (ring_carrier R) /\
                            ring_sub K (ring_mul K (v$1) (w$2))
                                       (ring_mul K (v$2) (w$1)) =
                            ring_mul K d r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_INTEGRAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_TRIANGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` (X_CHOOSE_THEN `n:int`
   (X_CHOOSE_THEN `beta:A` (X_CHOOSE_THEN `t:A^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    SUBST1_TAC)))))))) THEN
  ABBREV_TAC
   `q = ring_matrix_mul K (ring_matrix_scalar K c0) (t:A^2^2)` THEN
  SUBGOAL_THEN `(q:A^2^2) IN group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix K (q:A^2^2) /\ ring_unit K (ring_matrix_det K q)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(q:A^2^2) IN group_carrier(general_linear_group K)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_det K (q:A^2^2) IN ring_carrier K`
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A^2. x IN standard_lattice (R:B ring,K:A ring) (h:B->A)
            ==> ring_vector K x /\ x$1 IN IMAGE h (ring_carrier R) /\
                x$2 IN IMAGE h (ring_carrier R)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      STANDARD_LATTICE_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[IN_STANDARD_LATTICE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_vector_mul K (q:A^2^2)
       ((lambda i. if i = 1 then ring_1 K else ring_0 K):A^2)`;
    `ring_matrix_vector_mul K (q:A^2^2)
       ((lambda i. if i = 1 then ring_0 K else ring_1 K):A^2)`;
    `ring_matrix_det K (q:A^2^2)`] THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_1 K:A`; `ring_0 K:A`]
    RING_VECTOR_2_LAMBDA_COND) THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_0 K:A`; `ring_1 K:A`]
    RING_VECTOR_2_LAMBDA_COND) THEN
  REWRITE_TAC[RING_0; RING_1] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(lambda i. if i = 1 then ring_1 K else ring_0 K):A^2` THEN
    ASM_REWRITE_TAC[IN_STANDARD_LATTICE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(lambda i. if i = 1 then ring_0 K else ring_1 K):A^2` THEN
    ASM_REWRITE_TAC[IN_STANDARD_LATTICE];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `q:A^2^2`;
      `(lambda i. if i = 1 then ring_1 K else ring_0 K):A^2`;
      `(lambda i. if i = 1 then ring_0 K else ring_1 K):A^2`]
      RING_MATRIX_VECTOR_MUL_DET2_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_DET2_1_0_ALG];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:A^2` THEN DISCH_TAC THEN X_GEN_TAC `y:A^2` THEN DISCH_TAC THEN
  EXISTS_TAC
   `ring_sub K (ring_mul K ((x:A^2)$1) ((y:A^2)$2))
               (ring_mul K (x$2) (y$1))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_DET2_2 THEN ASM_SMT_TAC[]]);;

let LATTICE_IMAGE_SCALAR_ADD_SUBSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (L:A^2->bool) (a:A) (m:A^2^2).
        ring_homomorphism(R,K) h /\ submodule R (lattice_module (R,K) h) L /\
        a IN IMAGE h (ring_carrier R) /\ ring_matrix K m
        ==> (IMAGE (ring_matrix_vector_mul K
                     (ring_matrix_add K (ring_matrix_scalar K a) m)) L
             SUBSET L <=>
             IMAGE (ring_matrix_vector_mul K m) L SUBSET L)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier K` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:A) IN IMAGE (h:B->A) (ring_carrier R)` THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A^2. x IN L
            ==> (ring_matrix_vector_mul K
                   (ring_matrix_add K (ring_matrix_scalar K a) m) x IN L <=>
                 ring_matrix_vector_mul K (m:A^2^2) x IN L)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_vector K (x:A^2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LATTICE_SUBMODULE_RING_VECTOR]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR_ADD_2] THEN
    MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      LATTICE_SUBMODULE_LAMBDA_SCALAR_ADD) THEN
    ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fixed vertices of a matrix with unit determinant and integral trace.      *)
(* ------------------------------------------------------------------------- *)

let LATTICE_VERTEX_STABLE_IMP_FIXED = prove
 (`!(R:B ring) (K:A ring) (h:B->A) p (g:A^2^2) u t L.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g IN group_carrier(general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K g = h u /\ t IN ring_carrier R /\
        ring_matrix_trace K g = h t /\ full_lattice (R,K) h L /\
        IMAGE (ring_matrix_vector_mul K g) L SUBSET L
        ==> lattice_vertex (R,K) h L IN fixed_vertex_set (R,K) h g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_INTEGRAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MATRIX_GENERAL_LINEAR_GROUP) THEN
  ASM_SIMP_TAC[IN_FIXED_VERTEX_SET; LATTICE_VERTEX_IN_LATTICE_VERTICES;
               LATTICE_VERTEX_ACTION_VERTEX] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `submodule (R:B ring) (lattice_module (R,K:A ring) (h:B->A))
                (L:A^2->bool)`
  MP_TAC THENL [ASM_SMT_TAC[full_lattice]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (LABEL_TAC "smul"))))) THEN
  SUBGOAL_THEN `!v:A^2. v IN L ==> ring_vector K v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier R /\ ring_inv R u IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_INV; ring_unit]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:A^2` THEN DISCH_TAC THEN
  ABBREV_TAC
   `y = (lambda i. ring_mul K ((h:B->A) (ring_inv R u))
          (((lambda i. ring_sub K
               (((lambda i. ring_mul K (h t) ((x:A^2)$i)):A^2)$i)
               ((ring_matrix_vector_mul K (g:A^2^2) x)$i)):A^2)$i)):A^2` THEN
  SUBGOAL_THEN `(y:A^2) IN L` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN USE_THEN "smul" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      LATTICE_SUBMODULE_SUB) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      USE_THEN "smul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `IMAGE (ring_matrix_vector_mul K (g:A^2^2)) L SUBSET L` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `y:A^2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_vector K (x:A^2) /\ ring_vector K (y:A^2)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A^2^2)$1$1 IN ring_carrier K /\ g$1$2 IN ring_carrier K /\
    g$2$1 IN ring_carrier K /\ g$2$2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix K (g:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A^2)$1 IN ring_carrier K /\ x$2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_vector K (x:A^2)` THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:B->A) (ring_inv R u) IN ring_carrier K /\
    (h:B->A) t IN ring_carrier K /\ (h:B->A) u IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul K ((h:B->A) (ring_inv R u)) (h u) = ring_1 K`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_inv R (u:B)`; `u:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_LINV] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add K ((g:A^2^2)$1$1) (g$2$2) = (h:B->A) t /\
    ring_sub K (ring_mul K (g$1$1) (g$2$2)) (ring_mul K (g$1$2) (g$2$1)) =
    h u`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_TRACE_DET_2]; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_2] THEN
  EXPAND_TAC "y" THEN REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_2] THEN
  MATCH_MP_TAC RING_MATRIX_ADJUGATE_ALG_2 THEN EXISTS_TAC `(h:B->A) u` THEN
  ASM_REWRITE_TAC[]);;

let LATTICE_VERTEX_FIXED_UNIT_DET_STABLE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) p (g:A^2^2) u L.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g IN group_carrier(general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K g = h u /\ full_lattice (R,K) h L /\
        lattice_vertex (R,K) h L IN fixed_vertex_set (R,K) h g
        ==> IMAGE (ring_matrix_vector_mul K g) L SUBSET L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(R:B ring,K:A ring) h /\ field (K:A ring) /\
    ring_monomorphism(R,K) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_INTEGRAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MATRIX_GENERAL_LINEAR_GROUP) THEN
  SUBGOAL_THEN
   `!x:A^2. x IN L
            ==> ring_vector K x /\
                ring_vector K (ring_matrix_vector_mul K (g:A^2^2) x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `g:A^2^2`;
                   `L:A^2->bool`] FULL_LATTICE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_COVOLUME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:A^2` (X_CHOOSE_THEN `w0:A^2`
    (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `g:A^2^2`;
                 `L:A^2->bool`] LATTICE_VERTEX_IN_FIXED_VERTEX_SET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `(!x:A^2. x IN L
               ==> ring_matrix_vector_mul K (ring_matrix_scalar K c)
                     (ring_matrix_vector_mul K (g:A^2^2) x) IN L) /\
      (!y:A^2. y IN L
               ==> ?x. x IN L /\
                       y = ring_matrix_vector_mul K (ring_matrix_scalar K c)
                             (ring_matrix_vector_mul K g x))`
    STRIP_ASSUME_TAC THENL [MP_TAC th THEN SET_TAC[]; ALL_TAC]) THEN
  SUBGOAL_THEN
   `?v1 w1. v1 IN L /\ w1 IN L /\
            v0 = ring_matrix_vector_mul K (ring_matrix_scalar K c)
                   (ring_matrix_vector_mul K (g:A^2^2) v1) /\
            w0 = ring_matrix_vector_mul K (ring_matrix_scalar K c)
                   (ring_matrix_vector_mul K g w1)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`v1:A^2`; `w1:A^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier K /\ (d:A) IN ring_carrier K /\
    (r:A) IN ring_carrier K /\ (h:B->A) u IN ring_carrier K /\
    ring_inv K d IN ring_carrier K /\ ring_inv K c IN ring_carrier K /\
    (u:B) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit; RING_UNIT_INV; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det K (ring_matrix_scalar K c:A^2^2) = ring_mul K c c`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MATRIX_SCALAR;
                 RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_SQ_SUB_0_ALG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul K (ring_mul K c c)
      (ring_mul K ((h:B->A) u) (ring_mul K d r)) = d`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if rhs(concl th) = `d:A` then GEN_REWRITE_TAC RAND_CONV [SYM th]
      else failwith "not d") THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_DET2_2; RING_MATRIX_SCALAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul K (ring_mul K c c) (ring_mul K ((h:B->A) u) r) = ring_1 K`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LATTICE_UNIT_DET_SCALAR_ALG THEN
    MAP_EVERY EXISTS_TAC [`d:A`; `ring_inv K d:A`] THEN
    ASM_SIMP_TAC[RING_MUL_LINV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `c:A`]
    DVR_FIELD_DICHOTOMY) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THENL
   [SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul K (g:A^2^2)) L SUBSET
      group_carrier(ring_vector_group K:(A^2)group)`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul K (g:A^2^2)) L =
      IMAGE (ring_matrix_vector_mul K
              (ring_matrix_scalar K (ring_inv K c):A^2^2))
        (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c:A^2^2))
          (IMAGE (ring_matrix_vector_mul K g) L))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR; RING_MUL_LINV;
                   RING_MATRIX_SCALAR_1; IMAGE_RING_MATRIX_VECTOR_MUL_1];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `IMAGE (ring_matrix_vector_mul K
              (ring_matrix_scalar K (ring_inv K c):A^2^2)) L` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_SUBSET THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
        LATTICE_SCALAR_INTEGRAL_SUBSET) THEN
      ASM_SMT_TAC[full_lattice]];
    SUBGOAL_THEN
     `ring_mul K b (ring_mul K c (ring_mul K ((h:B->A) u) r)) IN
      IMAGE h (ring_carrier R)`
    MP_TAC THENL [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `s:B`]
      RING_MONOMORPHISM_NOT_UNIT) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC LATTICE_UNIT_DET_IRREDUCIBLE_ALG THEN
    MAP_EVERY EXISTS_TAC [`b:A`; `c:A`; `(h:B->A) u`; `r:A`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SMT_TAC[FUN_IN_IMAGE; ring_irreducible]]);;

let LATTICE_VERTEX_FIXED_EQ_STABLE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) p (g:A^2^2) u t L.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g IN group_carrier(general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K g = h u /\ t IN ring_carrier R /\
        ring_matrix_trace K g = h t /\ full_lattice (R,K) h L
        ==> (lattice_vertex (R,K) h L IN fixed_vertex_set (R,K) h g <=>
             IMAGE (ring_matrix_vector_mul K g) L SUBSET L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `g:A^2^2`;
                         `u:B`; `L:A^2->bool`]
                   LATTICE_VERTEX_FIXED_UNIT_DET_STABLE);
    MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `g:A^2^2`;
                         `u:B`; `t:B`; `L:A^2->bool`]
                   LATTICE_VERTEX_STABLE_IMP_FIXED)] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tube: stable lattices of c m within distance one.                     *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WITHIN_STABLE_SCALAR_MUL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (c:A) (m:A^2^2) (L:A^2->bool) M.
        ring_homomorphism(R,K) h /\ c IN ring_carrier K /\ ring_matrix K m /\
        full_lattice (R,K) h L /\ full_lattice (R,K) h M /\
        IMAGE (ring_matrix_vector_mul K m) L SUBSET L /\
        lattice_within K c 1 L M
        ==> IMAGE (ring_matrix_vector_mul K
                    (ring_matrix_mul K (ring_matrix_scalar K c) m)) M
            SUBSET M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lattice_within] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow K (c:A) 1 = c`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[RING_POW_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L:A^2->bool) SUBSET group_carrier(ring_vector_group K) /\
    (M:A^2->bool) SUBSET group_carrier(ring_vector_group K)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FULL_LATTICE_IMP_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM IMAGE_RING_MATRIX_VECTOR_MUL_MUL; RING_MATRIX_SCALAR] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c:A^2^2)) L` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `IMAGE (ring_matrix_vector_mul K (m:A^2^2)) L` THEN
  ASM_SIMP_TAC[IMAGE_SUBSET]);;

let LATTICE_STABLE_SCALAR_MUL_WITHIN = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (m:A^2^2) (M:A^2->bool).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_matrix K m /\
        ring_matrix_trace K m IN IMAGE h (ring_carrier R) /\
        ring_matrix_det K m IN IMAGE h (ring_carrier R) /\
        full_lattice (R,K) h M /\
        IMAGE (ring_matrix_vector_mul K
                (ring_matrix_mul K (ring_matrix_scalar K (h p)) m)) M SUBSET M
        ==> ?N. full_lattice (R,K) h N /\
                IMAGE (ring_matrix_vector_mul K m) N SUBSET N /\
                lattice_within K (h p) 1 N M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(R:B ring,K:A ring) h /\ field (K:A ring) /\
    ring_monomorphism(R,K) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_INTEGRAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ring_unit K (h p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule R (lattice_module (R,K) (h:B->A)) (M:A^2->bool) /\
    submodule R (lattice_module (R,K) h)
      (IMAGE (ring_matrix_vector_mul K (m:A^2^2)) M)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[full_lattice]; ALL_TAC] THEN
    MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `lattice_module (R,K) (h:B->A)` THEN
    ASM_SIMP_TAC[MODULE_LATTICE_MODULE; MODULE_HOMOMORPHISM_LATTICE_MODULE] THEN
    ASM_SMT_TAC[full_lattice];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A^2. x IN M
             ==> ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A) p)) x
                 IN M) /\
    (!x:A^2. x IN M
             ==> ring_matrix_vector_mul K
                   (ring_matrix_mul K (ring_matrix_scalar K (h p)) m) x IN M)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
                     `(h:B->A) p`] LATTICE_SCALAR_INTEGRAL_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      UNDISCH_TAC
       `IMAGE (ring_matrix_vector_mul K
                (ring_matrix_mul K (ring_matrix_scalar K ((h:B->A) p))
                   (m:A^2^2))) M SUBSET M` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
                 `IMAGE (ring_matrix_vector_mul K (m:A^2^2)) M`]
    LATTICE_SUBMODULE_SUM_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:A^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nchar"))))) THEN
  EXISTS_TAC `N:A^2->bool` THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_vector_mul K
            (ring_matrix_scalar K ((h:B->A) p):A^2^2)) N SUBSET M`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A^2` THEN
    DISCH_TAC THEN USE_THEN "nchar" (MP_TAC o SPEC `x:A^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A^2` (X_CHOOSE_THEN `v:A^2`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A^2`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `ring_vector K (u:A^2) /\ ring_vector K (w:A^2)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[LATTICE_SUBMODULE_RING_VECTOR]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      LATTICE_SUBMODULE_SCALAR_LAMBDA_ADD) THEN
    ASM_SIMP_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_SCALAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (ring_matrix_vector_mul K (m:A^2^2)) N SUBSET N`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A^2` THEN
    DISCH_TAC THEN USE_THEN "nchar" (MP_TAC o SPEC `x:A^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A^2` (X_CHOOSE_THEN `v:A^2`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A^2`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `ring_vector K (u:A^2) /\ ring_vector K (w:A^2)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[LATTICE_SUBMODULE_RING_VECTOR]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_vector_mul K (m:A^2^2) u IN N /\
      ring_matrix_vector_mul K m w IN N /\ (w:A^2) IN N`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_vector_mul K m (ring_matrix_vector_mul K (m:A^2^2) w) IN N`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_CAYLEY_HAMILTON_2] THEN
      MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
        LATTICE_SUBMODULE_LAMBDA_LINCOMB) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_LAMBDA_ADD_2;
                 RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      LATTICE_SUBMODULE_LAMBDA_ADD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:A^2->bool) SUBSET group_carrier(ring_vector_group K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[LATTICE_SUBMODULE_RING_VECTOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv K ((h:B->A) p) IN ring_carrier K /\
    ring_unit K (ring_inv K (h p))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit; RING_UNIT_INV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[lattice_within] THEN ASM_SIMP_TAC[RING_POW_1] THEN
  MATCH_MP_TAC FULL_LATTICE_BETWEEN THEN
  MAP_EVERY EXISTS_TAC
   [`p:B`;
    `IMAGE (ring_matrix_vector_mul K
             (ring_matrix_scalar K (ring_inv K ((h:B->A) p)):A^2^2)) M`;
    `M:A^2->bool`] THEN
  ASM_SIMP_TAC[FULL_LATTICE_IMAGE; RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
  SUBGOAL_THEN
   `N = IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K (ring_inv K ((h:B->A) p)):A^2^2))
          (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p))) N)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR; RING_MUL_LINV;
                 RING_MATRIX_SCALAR_1; IMAGE_RING_MATRIX_VECTOR_MUL_1];
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]]);;

let LATTICE_VERTEX_FIXED_SCALAR_ADD_TUBE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (m:B^2^2) (m':B^2^2) (a:B) (a':B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_matrix R m /\ a IN ring_carrier R /\ a' IN ring_carrier R /\
        ring_unit R
          (ring_matrix_det R (ring_matrix_add R (ring_matrix_scalar R a) m)) /\
        ring_unit R
          (ring_matrix_det R
             (ring_matrix_add R (ring_matrix_scalar R a') m')) /\
        ring_matrix_map h (ring_matrix_add R (ring_matrix_scalar R a) m)
          IN group_carrier(general_linear_group K) /\
        ring_matrix_map h (ring_matrix_add R (ring_matrix_scalar R a') m')
          IN group_carrier(general_linear_group K) /\
        ring_matrix_mul R (ring_matrix_scalar R p) m = m'
        ==> fixed_vertex_set (R,K) h
              (ring_matrix_map h
                 (ring_matrix_add R (ring_matrix_scalar R a') m')) =
            {x | ?y. y IN fixed_vertex_set (R,K) h
                            (ring_matrix_map h
                              (ring_matrix_add R (ring_matrix_scalar R a) m)) /\
                     lattice_vertex_within (R,K) h (h p) 1 y x}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                       SUBST_ALL_TAC(SYM(last(CONJUNCTS th)))) THEN
  SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_INTEGRAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2) THEN
  SUBGOAL_THEN
   `ring_matrix R (ring_matrix_add R (ring_matrix_scalar R a) (m:B^2^2)) /\
    ring_matrix R (ring_matrix_add R (ring_matrix_scalar R a')
                     (ring_matrix_mul R (ring_matrix_scalar R p) m))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_MATRIX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det K (ring_matrix_map (h:B->A)
      (ring_matrix_add R (ring_matrix_scalar R a) (m:B^2^2))) =
    h(ring_matrix_det R (ring_matrix_add R (ring_matrix_scalar R a) m)) /\
    ring_matrix_trace K (ring_matrix_map h
      (ring_matrix_add R (ring_matrix_scalar R a) m)) =
    h(ring_matrix_trace R (ring_matrix_add R (ring_matrix_scalar R a) m)) /\
    ring_matrix_det K (ring_matrix_map h
      (ring_matrix_add R (ring_matrix_scalar R a')
        (ring_matrix_mul R (ring_matrix_scalar R p) m))) =
    h(ring_matrix_det R (ring_matrix_add R (ring_matrix_scalar R a')
        (ring_matrix_mul R (ring_matrix_scalar R p) m))) /\
    ring_matrix_trace K (ring_matrix_map h
      (ring_matrix_add R (ring_matrix_scalar R a')
        (ring_matrix_mul R (ring_matrix_scalar R p) m))) =
    h(ring_matrix_trace R (ring_matrix_add R (ring_matrix_scalar R a')
        (ring_matrix_mul R (ring_matrix_scalar R p) m)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A)
      (ring_matrix_add R (ring_matrix_scalar R a) (m:B^2^2)) =
    ring_matrix_add K (ring_matrix_scalar K (h a)) (ring_matrix_map h m) /\
    ring_matrix_map h (ring_matrix_add R (ring_matrix_scalar R a')
                         (ring_matrix_mul R (ring_matrix_scalar R p) m)) =
    ring_matrix_add K (ring_matrix_scalar K (h a'))
      (ring_matrix_mul K (ring_matrix_scalar K (h p)) (ring_matrix_map h m))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_MATRIX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L. full_lattice (R,K) h L
        ==> (lattice_vertex (R,K) h L IN
             fixed_vertex_set (R,K) h
               (ring_matrix_add K (ring_matrix_scalar K ((h:B->A) a))
                  (ring_matrix_map h (m:B^2^2))) <=>
             IMAGE (ring_matrix_vector_mul K (ring_matrix_map h m)) L SUBSET L)`
  ASSUME_TAC THENL
   [X_GEN_TAC `L:A^2->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
      `ring_matrix_add K (ring_matrix_scalar K ((h:B->A) a))
         (ring_matrix_map h (m:B^2^2))`;
      `ring_matrix_det R
         (ring_matrix_add R (ring_matrix_scalar R a) (m:B^2^2))`;
      `ring_matrix_trace R
         (ring_matrix_add R (ring_matrix_scalar R a) (m:B^2^2))`;
      `L:A^2->bool`] LATTICE_VERTEX_FIXED_EQ_STABLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_MATRIX_TRACE_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      LATTICE_IMAGE_SCALAR_ADD_SUBSET) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN ASM_SMT_TAC[full_lattice];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L. full_lattice (R,K) h L
        ==> (lattice_vertex (R,K) h L IN
             fixed_vertex_set (R,K) h
               (ring_matrix_add K (ring_matrix_scalar K ((h:B->A) a'))
                  (ring_matrix_mul K (ring_matrix_scalar K (h p))
                     (ring_matrix_map h (m:B^2^2)))) <=>
             IMAGE (ring_matrix_vector_mul K
                     (ring_matrix_mul K (ring_matrix_scalar K (h p))
                        (ring_matrix_map h m))) L SUBSET L)`
  ASSUME_TAC THENL
   [X_GEN_TAC `L:A^2->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
      `ring_matrix_add K (ring_matrix_scalar K ((h:B->A) a'))
         (ring_matrix_mul K (ring_matrix_scalar K (h p))
            (ring_matrix_map h (m:B^2^2)))`;
      `ring_matrix_det R (ring_matrix_add R (ring_matrix_scalar R a')
         (ring_matrix_mul R (ring_matrix_scalar R p) (m:B^2^2)))`;
      `ring_matrix_trace R (ring_matrix_add R (ring_matrix_scalar R a')
         (ring_matrix_mul R (ring_matrix_scalar R p) (m:B^2^2)))`;
      `L:A^2->bool`] LATTICE_VERTEX_FIXED_EQ_STABLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_MATRIX_TRACE_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      LATTICE_IMAGE_SCALAR_ADD_SUBSET) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; RING_MATRIX_MUL] THEN
    ASM_SMT_TAC[full_lattice];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:(A^2->bool)->bool` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      REWRITE_RULE[fixed_vertex_set; IN_ELIM_THM]) THEN
    REWRITE_TAC[lattice_vertices; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:A^2->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul K
              (ring_matrix_mul K (ring_matrix_scalar K ((h:B->A) p))
                 (ring_matrix_map h (m:B^2^2)))) M SUBSET M`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                   `ring_matrix_map (h:B->A) (m:B^2^2)`; `M:A^2->bool`]
      LATTICE_STABLE_SCALAR_MUL_WITHIN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FUN_IN_IMAGE; RING_MATRIX_TRACE_CARRIER;
                   RING_MATRIX_DET];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:A^2->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `lattice_vertex (R,K) (h:B->A) N` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[lattice_vertex_within] THEN
      MAP_EVERY EXISTS_TAC [`N:A^2->bool`; `M:A^2->bool`] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `y:(A^2->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[lattice_vertex_within] THEN
    DISCH_THEN(X_CHOOSE_THEN `L:A^2->bool` (X_CHOOSE_THEN `M:A^2->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 SUBST_ALL_TAC
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))))) THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul K (ring_matrix_map (h:B->A) (m:B^2^2))) L
      SUBSET L`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul K
              (ring_matrix_mul K (ring_matrix_scalar K ((h:B->A) p))
                 (ring_matrix_map h (m:B^2^2)))) M SUBSET M`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
        LATTICE_WITHIN_STABLE_SCALAR_MUL) THEN
      EXISTS_TAC `L:A^2->bool` THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Unit orbital counts at depth zero.                                        *)
(* ------------------------------------------------------------------------- *)

let UOC_EIGEN_SQ_ALG = prove
 (`!(k:A ring) a b c d t.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        d IN ring_carrier k /\ t IN ring_carrier k
        ==> ring_mul k (ring_add k (ring_mul k c t) d)
                       (ring_add k (ring_mul k c t) d) =
            ring_sub k
             (ring_sub k
               (ring_mul k (ring_add k a d) (ring_add k (ring_mul k c t) d))
               (ring_sub k (ring_mul k a d) (ring_mul k b c)))
             (ring_mul k c
               (ring_sub k (ring_add k (ring_mul k a t) b)
                  (ring_mul k t (ring_add k (ring_mul k c t) d))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let UOC_EIS_EIGEN_DIVIDES = prove
 (`!(R:B ring) (p:B) (Y:B^2^2) (t:B).
        DVR R /\ ring_irreducible R p /\ ring_matrix R Y /\
        t IN ring_carrier R /\
        ring_divides R p (ring_add R (Y$1$1) (Y$2$2)) /\
        ring_divides R p
          (ring_sub R (ring_mul R (Y$1$1) (Y$2$2))
                      (ring_mul R (Y$1$2) (Y$2$1))) /\
        ring_divides R p
          (ring_sub R (ring_add R (ring_mul R (Y$1$1) t) (Y$1$2))
             (ring_mul R t (ring_add R (ring_mul R (Y$2$1) t) (Y$2$2))))
        ==> ring_divides R p (ring_add R (ring_mul R (Y$2$1) t) (Y$2$2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_MATRIX_2_COMPONENTS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_prime R (p:B)` MP_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IRREDUCIBLE_EQ_PRIME]; ALL_TAC] THEN
  REWRITE_TAC[ring_prime] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_add R (ring_mul R ((Y:B^2^2)$2$1) t) (Y$2$2)`;
    `ring_add R (ring_mul R ((Y:B^2^2)$2$1) t) (Y$2$2)`] o
    last o CONJUNCTS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  MP_TAC(ISPECL [`R:B ring`; `(Y:B^2^2)$1$1`; `(Y:B^2^2)$1$2`;
                 `(Y:B^2^2)$2$1`; `(Y:B^2^2)$2$2`; `t:B`]
    UOC_EIGEN_SQ_ALG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_DIVIDES_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_SIMP_TAC[RING_ADD; RING_MUL];
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[]]);;

let UOC_RESIDUE_EIGEN = prove
 (`!(R:B ring) (p:B) (Y:B^2^2) (x1:B) (x2:B) (lam:B).
        ring_matrix R Y /\ p IN ring_carrier R /\ x1 IN ring_carrier R /\
        x2 IN ring_carrier R /\ lam IN ring_carrier R /\
        ring_divides R p
         (ring_sub R
           (ring_add R (ring_mul R (Y$1$1) x1) (ring_mul R (Y$1$2) x2))
           (ring_mul R x1 lam)) /\
        ring_divides R p
         (ring_sub R
           (ring_add R (ring_mul R (Y$2$1) x1) (ring_mul R (Y$2$2) x2))
           (ring_mul R x2 lam))
        ==> ring_coset R (ideal_generated R {p}) lam IN
            ring_carrier(quotient_ring R (ideal_generated R {p})) /\
            ring_vector (quotient_ring R (ideal_generated R {p}))
             ((lambda i. if i = 1 then ring_coset R (ideal_generated R {p}) x1
                         else ring_coset R (ideal_generated R {p}) x2)
              :(B->bool)^2) /\
            ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
             (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y)
             ((lambda i. if i = 1 then ring_coset R (ideal_generated R {p}) x1
                         else ring_coset R (ideal_generated R {p}) x2)
              :(B->bool)^2) =
            (lambda i. ring_mul (quotient_ring R (ideal_generated R {p}))
              (ring_coset R (ideal_generated R {p}) lam)
              (((lambda i. if i = 1
                           then ring_coset R (ideal_generated R {p}) x1
                           else ring_coset R (ideal_generated R {p}) x2)
                :(B->bool)^2)$i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_MATRIX_2_COMPONENTS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_coset R (ideal_generated R {p:B})
      (ring_add R (ring_mul R ((Y:B^2^2)$1$1) x1) (ring_mul R (Y$1$2) x2)) =
    ring_coset R (ideal_generated R {p}) (ring_mul R x1 lam) /\
    ring_coset R (ideal_generated R {p:B})
      (ring_add R (ring_mul R ((Y:B^2^2)$2$1) x1) (ring_mul R (Y$2$2) x2)) =
    ring_coset R (ideal_generated R {p}) (ring_mul R x2 lam)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_COSET_IDEAL_GENERATED_SING_EQ; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `ideal_generated R {p:B}`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; ring_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_VECTOR_2_LAMBDA_COND] THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_coset R (ideal_generated R {p:B})) (Y:B^2^2) =
    ring_mat2 (ring_coset R (ideal_generated R {p}) (Y$1$1))
              (ring_coset R (ideal_generated R {p}) (Y$1$2))
              (ring_coset R (ideal_generated R {p}) (Y$2$1))
              (ring_coset R (ideal_generated R {p}) (Y$2$2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_matrix_map] THEN
    GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[LAMBDA_2_COMPONENTS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MAT2; RING_VECTOR_2_LAMBDA_COND] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_SIMP_TAC[]);;

let UOC_ANISO_NO_EIGENLINE = prove
 (`!(R:B ring) (p:B) (Y:B^2^2).
        ring_matrix R Y /\ p IN ring_carrier R /\ ~ring_unit R p /\
        (!(t:B->bool) (v:(B->bool)^2).
            t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
            ring_vector (quotient_ring R (ideal_generated R {p})) v /\
            ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
              (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y) v =
            (lambda i. ring_mul (quotient_ring R (ideal_generated R {p})) t
                         (v$i))
            ==> v = lambda i.
                      ring_0 (quotient_ring R (ideal_generated R {p})))
        ==> ~ring_divides R p (Y$2$1) /\
            !t. t IN ring_carrier R
                ==> ~ring_divides R p
                      (ring_sub R (ring_add R (ring_mul R (Y$1$1) t) (Y$1$2))
                         (ring_mul R t
                            (ring_add R (ring_mul R (Y$2$1) t) (Y$2$2))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "an")))) THEN
  SUBGOAL_THEN
   `!x1 x2 lam:B.
      x1 IN ring_carrier R /\ x2 IN ring_carrier R /\ lam IN ring_carrier R /\
      ring_divides R p
       (ring_sub R
         (ring_add R (ring_mul R ((Y:B^2^2)$1$1) x1) (ring_mul R (Y$1$2) x2))
         (ring_mul R x1 lam)) /\
      ring_divides R p
       (ring_sub R
         (ring_add R (ring_mul R ((Y:B^2^2)$2$1) x1) (ring_mul R (Y$2$2) x2))
         (ring_mul R x2 lam))
      ==> ring_divides R p x1 /\ ring_divides R p x2`
  (LABEL_TAC "ev") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`; `Y:B^2^2`; `x1:B`; `x2:B`; `lam:B`]
      UOC_RESIDUE_EIGEN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "an" (MP_TAC o SPECL
     [`ring_coset R (ideal_generated R {p:B}) lam`;
      `(lambda i. if i = 1 then ring_coset R (ideal_generated R {p:B}) x1
                  else ring_coset R (ideal_generated R {p}) x2)
       :(B->bool)^2`]) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH] THEN
    MP_TAC(ISPECL [`R:B ring`; `quotient_ring R (ideal_generated R {p:B})`;
                   `ring_coset R (ideal_generated R {p:B})`]
      RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_COSET_IDEAL_GENERATED_SING_EQ; RING_0; RING_SUB_RZERO];
    ALL_TAC] THEN
  REMOVE_THEN "an" (K ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "ev" (MP_TAC o SPECL
     [`ring_1 R:B`; `ring_0 R:B`; `(Y:B^2^2)$1$1`]) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RID; RING_MUL_LID; RING_MUL_RZERO;
                 RING_MUL_LZERO; RING_ADD_RZERO; RING_SUB_RZERO; RING_SUB_REFL;
                 RING_DIVIDES_0; RING_DIVIDES_ONE];
    X_GEN_TAC `t:B` THEN REPEAT DISCH_TAC THEN
    USE_THEN "ev" (MP_TAC o SPECL
     [`t:B`; `ring_1 R:B`;
      `ring_add R (ring_mul R ((Y:B^2^2)$2$1) t) (Y$2$2)`]) THEN
    ASM_SIMP_TAC[RING_1; RING_ADD; RING_MUL; RING_MUL_RID; RING_MUL_LID;
                 RING_SUB_REFL; RING_DIVIDES_0; RING_DIVIDES_ONE]]);;

let UOC_DET_P2_ALG = prove
 (`!(k:A ring) p x y z u.
        p IN ring_carrier k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        z IN ring_carrier k /\ u IN ring_carrier k
        ==> ring_sub k (ring_mul k (ring_mul k p x) (ring_mul k p u))
                       (ring_mul k (ring_mul k p y) (ring_mul k p z)) =
            ring_mul k p
             (ring_mul k p (ring_sub k (ring_mul k x u) (ring_mul k y z)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let UOC_EIS_NOT_ALL_DIVIDES = prove
 (`!(R:B ring) (p:B) (Y:B^2^2) (w:B).
        DVR R /\ ring_irreducible R p /\ ring_matrix R Y /\ ring_unit R w /\
        ring_sub R (ring_mul R (Y$1$1) (Y$2$2)) (ring_mul R (Y$1$2) (Y$2$1)) =
        ring_mul R p w
        ==> ~(ring_divides R p (Y$1$1) /\ ring_divides R p (Y$1$2) /\
              ring_divides R p (Y$2$1) /\ ring_divides R p (Y$2$2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_MATRIX_2_COMPONENTS] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  SUBGOAL_THEN `integral_domain(R:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_sub R (ring_mul R ((Y:B^2^2)$1$1) (Y$2$2))
               (ring_mul R (Y$1$2) (Y$2$1)) = ring_mul R p w` THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[UOC_DET_P2_ALG] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul R p (ring_sub R (ring_mul R x x''') (ring_mul R x' x'')) =
    (w:B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`R:B ring`; `p:B`] THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides R p (w:B)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    EXISTS_TAC `ring_sub R (ring_mul R x x''') (ring_mul R x' x'':B)` THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides R p (ring_1 R:B)` MP_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_TRANS THEN EXISTS_TAC `w:B` THEN
    ASM_REWRITE_TAC[RING_DIVIDES_ONE];
    ASM_REWRITE_TAC[RING_DIVIDES_ONE]]);;

let UOC_EIS_TWO_EIGEN = prove
 (`!(R:B ring) (p:B) (Y:B^2^2) (w:B) (t:B) (t':B).
        DVR R /\ ring_irreducible R p /\ ring_matrix R Y /\ ring_unit R w /\
        ring_sub R (ring_mul R (Y$1$1) (Y$2$2)) (ring_mul R (Y$1$2) (Y$2$1)) =
        ring_mul R p w /\
        ring_divides R p (ring_add R (Y$1$1) (Y$2$2)) /\
        t IN ring_carrier R /\ t' IN ring_carrier R /\
        ring_divides R p
          (ring_sub R (ring_add R (ring_mul R (Y$1$1) t) (Y$1$2))
             (ring_mul R t (ring_add R (ring_mul R (Y$2$1) t) (Y$2$2)))) /\
        (ring_divides R p (Y$2$1) \/
         ring_divides R p
          (ring_sub R (ring_add R (ring_mul R (Y$1$1) t') (Y$1$2))
             (ring_mul R t' (ring_add R (ring_mul R (Y$2$1) t') (Y$2$2)))) /\
         ~ring_divides R p (ring_sub R t t'))
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "dj" (last(CONJUNCTS th)) THEN
    STRIP_ASSUME_TAC(end_itlist CONJ (butlast(CONJUNCTS th)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_prime R (p:B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IRREDUCIBLE_EQ_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides R p
      (ring_sub R (ring_mul R ((Y:B^2^2)$1$1) (Y$2$2))
                  (ring_mul R (Y$1$2) (Y$2$1)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `Y:B^2^2`; `t:B`]
    UOC_EIS_EIGEN_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_divides R p ((Y:B^2^2)$2$1)` ASSUME_TAC THENL
   [REMOVE_THEN "dj" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`; `Y:B^2^2`; `t':B`]
      UOC_EIS_EIGEN_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_divides R p (ring_mul R ((Y:B^2^2)$2$1) (ring_sub R t t'))`
    MP_TAC THENL
     [SUBGOAL_THEN
       `ring_mul R ((Y:B^2^2)$2$1) (ring_sub R t t') =
        ring_sub R (ring_add R (ring_mul R (Y$2$1) t) (Y$2$2))
                   (ring_add R (ring_mul R (Y$2$1) t') (Y$2$2))`
      SUBST1_TAC THENL
       [RING_TAC; MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`R:B ring`; `p:B`] ring_prime) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
        [`(Y:B^2^2)$2$1`; `ring_sub (R:B ring) (t:B) (t':B)`]) THEN
      ASM_SIMP_TAC[RING_SUB] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides R p ((Y:B^2^2)$2$2)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(Y:B^2^2)$2$2 =
      ring_sub R (ring_add R (ring_mul R (Y$2$1) t) (Y$2$2))
                 (ring_mul R (Y$2$1) t)`
    SUBST1_TAC THENL
     [RING_TAC;
      MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_SIMP_TAC[RING_DIVIDES_RMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides R p ((Y:B^2^2)$1$1)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(Y:B^2^2)$1$1 = ring_sub R (ring_add R (Y$1$1) (Y$2$2)) (Y$2$2)`
    SUBST1_TAC THENL
     [RING_TAC; MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides R p ((Y:B^2^2)$1$2)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(Y:B^2^2)$1$2 =
      ring_add R
       (ring_sub R
         (ring_sub R (ring_add R (ring_mul R (Y$1$1) t) (Y$1$2))
            (ring_mul R t (ring_add R (ring_mul R (Y$2$1) t) (Y$2$2))))
         (ring_mul R (Y$1$1) t))
       (ring_mul R t (ring_add R (ring_mul R (Y$2$1) t) (Y$2$2)))`
    SUBST1_TAC THENL
     [RING_TAC;
      MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_SIMP_TAC[RING_DIVIDES_RMUL];
        MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `Y:B^2^2`; `w:B`]
    UOC_EIS_NOT_ALL_DIVIDES) THEN
  ASM_REWRITE_TAC[]);;

let UOC_RING_VECTOR_2 = prove
 (`!(K:A ring) (x:A) (y:A).
        x IN ring_carrier K /\ y IN ring_carrier K
        ==> ring_vector K ((lambda i. if i = 1 then x else y):A^2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_vector; DIMINDEX_2] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let UOC_NBR_ALG = prove
 (`!(k:A ring) (a:A) (b:A) (c:A) (d:A) (t:A) (x:A) (y:A) (q:A).
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        d IN ring_carrier k /\ t IN ring_carrier k /\ x IN ring_carrier k /\
        y IN ring_carrier k /\ q IN ring_carrier k /\
        ring_add k (ring_mul k a t) b =
        ring_add k (ring_mul k t x) (ring_mul k q y) /\
        ring_add k (ring_mul k c t) d = x
        ==> ring_sub k (ring_add k (ring_mul k a t) b)
                       (ring_mul k t (ring_add k (ring_mul k c t) d)) =
            ring_mul k q y`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let UOC_FIXED_MAT2_COLUMN = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (u:B) (tr:B)
    (g11:A) (g12:A) (g21:A) (g22:A) (m11:A) (m12:A) (m21:A) (m22:A).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_mat2 g11 g12 g21 g22 IN group_carrier(general_linear_group K) /\
        ring_unit R u /\
        ring_matrix_det K (ring_mat2 g11 g12 g21 g22) = h u /\
        tr IN ring_carrier R /\
        ring_matrix_trace K (ring_mat2 g11 g12 g21 g22) = h tr /\
        ring_mat2 m11 m12 m21 m22 IN group_carrier(general_linear_group K) /\
        lattice_vertex_action K (ring_mat2 m11 m12 m21 m22)
          (standard_lattice_vertex (R,K) h) IN
        fixed_vertex_set (R,K) h (ring_mat2 g11 g12 g21 g22)
        ==> ?x y. x IN ring_carrier R /\ y IN ring_carrier R /\
                  ring_add K (ring_mul K g11 m11) (ring_mul K g12 m21) =
                  ring_add K (ring_mul K m11 (h x)) (ring_mul K m12 (h y)) /\
                  ring_add K (ring_mul K g21 m11) (ring_mul K g22 m21) =
                  ring_add K (ring_mul K m21 (h x)) (ring_mul K m22 (h y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_matrix K (ring_mat2 g11 g12 g21 (g22:A)) /\
    ring_matrix K (ring_mat2 m11 m12 m21 (m22:A))`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
    `ring_mat2 g11 g12 g21 (g22:A)`; `u:B`; `tr:B`;
    `IMAGE (ring_matrix_vector_mul K (ring_mat2 m11 m12 m21 (m22:A)))
           (standard_lattice (R,K) (h:B->A))`]
    LATTICE_VERTEX_FIXED_EQ_STABLE) THEN
  ASM_SIMP_TAC[FULL_LATTICE_IMAGE; FULL_LATTICE_STANDARD_LATTICE] THEN
  UNDISCH_TAC
   `lattice_vertex_action K (ring_mat2 m11 m12 m21 (m22:A))
      (standard_lattice_vertex (R,K) (h:B->A)) IN
    fixed_vertex_set (R,K) h (ring_mat2 g11 g12 g21 g22)` THEN
  ASM_SIMP_TAC[standard_lattice_vertex; LATTICE_VERTEX_ACTION_VERTEX;
               FULL_LATTICE_STANDARD_LATTICE] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
    `(lambda i. if i = 1 then ring_1 K else ring_0 K):A^2`) THEN
  SUBGOAL_THEN
   `ring_1 K IN IMAGE (h:B->A) (ring_carrier R) /\
    ring_0 K IN IMAGE (h:B->A) (ring_carrier R)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
     [EXISTS_TAC `ring_1 R:B`; EXISTS_TAC `ring_0 R:B`] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0; RING_1; RING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_STANDARD_LATTICE; LAMBDA_2_COMPONENTS; ARITH;
    RING_MATRIX_VECTOR_MUL_MAT2; UOC_RING_VECTOR_2; RING_0; RING_1;
    RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
    IN_IMAGE_MAT2_STANDARD_LATTICE; RING_ADD; RING_MUL] THEN
  REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]);;

let UOC_NBR_FIXED = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (u:B) (tr:B)
    (g11:B) (g12:B) (g21:B) (g22:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g11 IN ring_carrier R /\ g12 IN ring_carrier R /\
        g21 IN ring_carrier R /\ g22 IN ring_carrier R /\
        ring_mat2 (h g11) (h g12) (h g21) (h g22) IN
        group_carrier(general_linear_group K) /\
        ring_unit R u /\
        ring_matrix_det K (ring_mat2 (h g11) (h g12) (h g21) (h g22)) =
        h u /\
        tr IN ring_carrier R /\
        ring_matrix_trace K (ring_mat2 (h g11) (h g12) (h g21) (h g22)) =
        h tr
        ==> (lattice_vertex_action K
               (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))
               (standard_lattice_vertex (R,K) h) IN
             fixed_vertex_set (R,K) h
               (ring_mat2 (h g11) (h g12) (h g21) (h g22))
             ==> ring_divides R p g21) /\
            (!t. t IN ring_carrier R /\
                 lattice_vertex_action K
                   (ring_matrix_mul K
                      (ring_mat2 (h t) (ring_1 K) (ring_1 K) (ring_0 K))
                      (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)))
                   (standard_lattice_vertex (R,K) h) IN
                 fixed_vertex_set (R,K) h
                   (ring_mat2 (h g11) (h g12) (h g21) (h g22))
                 ==> ring_divides R p
                       (ring_sub R (ring_add R (ring_mul R g11 t) g12)
                          (ring_mul R t
                             (ring_add R (ring_mul R g21 t) g22))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~(p = ring_0 R)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier R ==> (h:B->A) x IN ring_carrier K`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~((h:B->A) p = ring_0 K)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    DISCH_THEN(MP_TAC o SPECL [`p:B`; `ring_0 R:B`]) THEN
    ASM_SIMP_TAC[RING_0;
      ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d:A.
        a IN ring_carrier K /\ b IN ring_carrier K /\
        c IN ring_carrier K /\ d IN ring_carrier K /\
        ~(ring_sub K (ring_mul K a d) (ring_mul K b c) = ring_0 K)
        ==> ring_mat2 a b c d IN group_carrier(general_linear_group K)`
  (LABEL_TAC "GL") THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [USE_THEN "GL" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_LZERO;
                 RING_SUB_RZERO];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u:B`; `tr:B`;
      `(h:B->A) g11`; `(h:B->A) g12`; `(h:B->A) g21`; `(h:B->A) g22`;
      `ring_1 K:A`; `ring_0 K:A`; `ring_0 K:A`; `(h:B->A) p`]
      UOC_FIXED_MAT2_COLUMN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    SUBGOAL_THEN `ring_mul K ((h:B->A) p) (h y) IN ring_carrier K`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
      RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL_LID; RING_0; RING_1] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[GSYM(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      RING_HOMOMORPHISM_MUL)] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `g21 = ring_mul R p (y:B)` SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
      REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `t:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul K
      (ring_mat2 ((h:B->A) t) (ring_1 K) (ring_1 K) (ring_0 K))
      (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)) =
    ring_mat2 (h t) (h p) (ring_1 K) (ring_0 K)`
  SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_RID;
      RING_MUL_LID; RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_RZERO;
      RING_ADD_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 ((h:B->A) t) (h p) (ring_1 K) (ring_0 K) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [USE_THEN "GL" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_RID;
                 RING_SUB_LZERO; RING_NEG_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u:B`; `tr:B`;
    `(h:B->A) g11`; `(h:B->A) g12`; `(h:B->A) g21`; `(h:B->A) g22`;
    `(h:B->A) t`; `(h:B->A) p`; `ring_1 K:A`; `ring_0 K:A`]
    UOC_FIXED_MAT2_COLUMN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
    RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL_LID; RING_0; RING_1] THEN
  ASM_SIMP_TAC[GSYM(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      RING_HOMOMORPHISM_MUL);
    GSYM(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_ADD);
    RING_MUL; RING_ADD] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add R (ring_mul R g11 t) g12 =
    ring_add R (ring_mul R t x) (ring_mul R p y) /\
    ring_add R (ring_mul R g21 t) g22 = (x:B)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub R (ring_add R (ring_mul R g11 t) g12)
      (ring_mul R t (ring_add R (ring_mul R g21 t) g22)) =
    ring_mul R p (y:B)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC UOC_NBR_ALG THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
    EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]]);;

let UOC_SCALAR_ADD_MAT2 = prove
 (`!(R:B ring) (Y:B^2^2) (b:B).
        ring_matrix R Y /\ b IN ring_carrier R
        ==> ring_matrix_add R (ring_matrix_scalar R b) Y =
            ring_mat2 (ring_add R b (Y$1$1)) (Y$1$2) (Y$2$1)
                      (ring_add R b (Y$2$2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_MATRIX_2_COMPONENTS] THEN
  STRIP_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_SCALAR_COMPONENT;
           RING_MAT2_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_ADD_LZERO]);;

let UOC_SCALAR_ADD_MAP_MAT2 = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (Y:B^2^2) (b:B).
        ring_homomorphism(R,K) h /\ ring_matrix R Y /\ b IN ring_carrier R
        ==> ring_matrix_add K (ring_matrix_scalar K (h b))
              (ring_matrix_map h Y) =
            ring_mat2 (h(ring_add R b (Y$1$1))) (h(Y$1$2)) (h(Y$2$1))
                      (h(ring_add R b (Y$2$2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `b:B`; `Y:B^2^2`]
    RING_MATRIX_MAP_SCALAR_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[UOC_SCALAR_ADD_MAT2; RING_MATRIX_MAP_MAT2]);;

let UOC_SHIFT_ALG = prove
 (`!(k:A ring) (b:A) (y11:A) (y12:A) (y21:A) (y22:A) (t:A).
        b IN ring_carrier k /\ y11 IN ring_carrier k /\
        y12 IN ring_carrier k /\ y21 IN ring_carrier k /\
        y22 IN ring_carrier k /\ t IN ring_carrier k
        ==> ring_sub k (ring_add k (ring_mul k (ring_add k b y11) t) y12)
              (ring_mul k t (ring_add k (ring_mul k y21 t)
                                        (ring_add k b y22))) =
            ring_sub k (ring_add k (ring_mul k y11 t) y12)
              (ring_mul k t (ring_add k (ring_mul k y21 t) y22))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let UOC_MAT2_IMAGE = prove
 (`!(h:B->A) (R:B ring) (a:B) (b:B) (c:B) (d:B).
        a IN ring_carrier R /\ b IN ring_carrier R /\
        c IN ring_carrier R /\ d IN ring_carrier R
        ==> !i j. 1 <= i /\ i <= dimindex(:2) /\
                  1 <= j /\ j <= dimindex(:2)
                  ==> (ring_mat2 (h a) (h b) (h c) (h d):A^2^2)$i$j IN
                      IMAGE h (ring_carrier R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `((i:num) = 1 \/ i = 2) /\ ((j:num) = 1 \/ j = 2)` MP_TAC
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT; IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

let UOC_TREE_FIXED_SING = prove
 (`!(V:A->bool) (E:(A->bool)->bool) (f:A->A) (x0:A).
        graph_tree V E /\ (!u. u IN V ==> f u IN V) /\
        (!u v. u IN V /\ v IN V
               ==> graph_distance E (f u) (f v) = graph_distance E u v) /\
        x0 IN V /\ f x0 = x0 /\
        (!y. y IN V /\ {x0,y} IN E ==> ~(f y = y))
        ==> {x | x IN V /\ f x = x} = {x0}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  EQ_TAC THENL [STRIP_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `graph_reachable (E:(A->bool)->bool) x0 x` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [graph_tree]) THEN
    REWRITE_TAC[connected_graph] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GRAPH_DISTANCE_PATH) THEN
  ABBREV_TAC `d = graph_distance (E:(A->bool)->bool) x0 x` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `f:A->A`]
    GRAPH_TREE_ISOMETRY_FIXED_CONVEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`q:num->A`; `d:num`]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "fix") THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [simple_graph_path]) THEN
  REWRITE_TAC[graph_walk] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "walk") (LABEL_TAC "inj")) THEN
  ASM_CASES_TAC `d = 0` THENL
   [UNDISCH_TAC `(q:num->A) d = x` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < d /\ 1 <= d` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `!y:A. y IN (V:A->bool) /\ {x0,y} IN (E:(A->bool)->bool)
                     ==> ~((f:A->A) y = y)` THEN
  DISCH_THEN(MP_TAC o SPEC `(q:num->A) 1`) THEN
  REMOVE_THEN "fix" (MP_TAC o SPEC `1`) THEN
  REMOVE_THEN "walk" (MP_TAC o SPEC `0`) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN MESON_TAC[]);;

let UOC_TREE_FIXED_PAIR = prove
 (`!(V:A->bool) (E:(A->bool)->bool) (f:A->A) (x0:A) (x1:A).
        graph_tree V E /\ (!u. u IN V ==> f u IN V) /\
        (!u v. u IN V /\ v IN V
               ==> graph_distance E (f u) (f v) = graph_distance E u v) /\
        x0 IN V /\ f x0 = x0 /\ x1 IN V /\ f x1 = x1 /\
        (!y. y IN V /\ {x0,y} IN E /\ f y = y ==> y = x1) /\
        (!y. y IN V /\ {x1,y} IN E /\ f y = y ==> y = x0)
        ==> {x | x IN V /\ f x = x} = {x0,x1}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  EQ_TAC THENL [STRIP_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `graph_reachable (E:(A->bool)->bool) x0 x` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [graph_tree]) THEN
    REWRITE_TAC[connected_graph] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GRAPH_DISTANCE_PATH) THEN
  ABBREV_TAC `d = graph_distance (E:(A->bool)->bool) x0 x` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `f:A->A`]
    GRAPH_TREE_ISOMETRY_FIXED_CONVEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`q:num->A`; `d:num`]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "fix") THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [simple_graph_path]) THEN
  REWRITE_TAC[graph_walk] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "walk") (LABEL_TAC "inj")) THEN
  ASM_CASES_TAC `d = 0` THENL
   [UNDISCH_TAC `(q:num->A) d = x` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:num->A) 1 = x1` ASSUME_TAC THENL
   [UNDISCH_TAC
     `!y:A. y IN (V:A->bool) /\ {x0,y} IN (E:(A->bool)->bool) /\
            (f:A->A) y = y ==> y = x1` THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `0 < d /\ 1 <= d` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "fix" (MP_TAC o SPEC `1`) THEN
    REMOVE_THEN "walk" (MP_TAC o SPEC `0`) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `d = 1` THENL
   [UNDISCH_TAC `(q:num->A) d = x` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < d /\ 2 <= d` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(q:num->A) 2 = x0` ASSUME_TAC THENL
   [UNDISCH_TAC
     `!y:A. y IN (V:A->bool) /\ {x1,y} IN (E:(A->bool)->bool) /\
            (f:A->A) y = y ==> y = x0` THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "fix" (MP_TAC o SPEC `2`) THEN
    REMOVE_THEN "walk" (MP_TAC o SPEC `1`) THEN
    ASM_REWRITE_TAC[ARITH] THEN MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "inj" (MP_TAC o SPECL [`2`; `0`]) THEN
  ASM_REWRITE_TAC[LE_0; ARITH_EQ]);;

let UOC_NOEIGEN_FIXED_SING = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (u:B) (tr:B)
    (g11:B) (g12:B) (g21:B) (g22:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g11 IN ring_carrier R /\ g12 IN ring_carrier R /\
        g21 IN ring_carrier R /\ g22 IN ring_carrier R /\
        ring_mat2 (h g11) (h g12) (h g21) (h g22) IN
        group_carrier(general_linear_group K) /\
        ring_unit R u /\
        ring_matrix_det K (ring_mat2 (h g11) (h g12) (h g21) (h g22)) =
        h u /\
        tr IN ring_carrier R /\
        ring_matrix_trace K (ring_mat2 (h g11) (h g12) (h g21) (h g22)) =
        h tr /\
        ~ring_divides R p g21 /\
        (!t. t IN ring_carrier R
             ==> ~ring_divides R p
                   (ring_sub R (ring_add R (ring_mul R g11 t) g12)
                      (ring_mul R t (ring_add R (ring_mul R g21 t) g22))))
        ==> fixed_vertex_set (R,K) h
              (ring_mat2 (h g11) (h g12) (h g21) (h g22)) =
            {standard_lattice_vertex (R,K) h}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u:B`; `tr:B`;
    `g11:B`; `g12:B`; `g21:B`; `g22:B`] UOC_NBR_FIXED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "n2")) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
    `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p)`;
    `\t:B. ring_mat2 ((h:B->A) t) (ring_1 K) (ring_1 K) (ring_0 K)`]
    BRUHAT_TITS_ADJACENT_STANDARD_VERTEX) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "adj" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[fixed_vertex_set] THEN
  MATCH_MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
    `bruhat_tits_edges (R,K) (h:B->A)`;
    `lattice_vertex_action K
       (ring_mat2 ((h:B->A) g11) (h g12) (h g21) (h g22))`;
    `standard_lattice_vertex (R,K) (h:B->A)`] UOC_TREE_FIXED_SING) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BRUHAT_TITS_TREE];
    ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `general_linear_group K:(A^2^2)group`
      GRAPH_ACTION_DISTANCE) THEN
    EXISTS_TAC `lattice_vertices (R,K) (h:B->A)` THEN
    ASM_SIMP_TAC[GRAPH_ACTION_BRUHAT_TITS_EDGES];
    ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES];
    MATCH_MP_TAC LATTICE_VERTEX_ACTION_STANDARD_INTEGRAL THEN
    EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC UOC_MAT2_IMAGE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:(A^2->bool)->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "adj" (MP_TAC o SPEC `y:(A^2->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `t:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    DISCH_TAC THENL
     [REMOVE_THEN "n1" MP_TAC THEN ASM_REWRITE_TAC[IN_FIXED_VERTEX_SET];
      REMOVE_THEN "n2" (MP_TAC o SPEC `t:B`) THEN
      ASM_REWRITE_TAC[IN_FIXED_VERTEX_SET] THEN ASM_MESON_TAC[]]]);;

let UOC_MAP_MAT2_DET_TRACE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (a:B) (b:B) (c:B) (d:B).
        ring_homomorphism(R,K) h /\
        a IN ring_carrier R /\ b IN ring_carrier R /\
        c IN ring_carrier R /\ d IN ring_carrier R
        ==> ring_matrix_det K (ring_mat2 (h a) (h b) (h c) (h d)) =
            h(ring_matrix_det R (ring_mat2 a b c d)) /\
            ring_matrix_trace K (ring_mat2 (h a) (h b) (h c) (h d)) =
            h(ring_matrix_trace R (ring_mat2 a b c d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier R ==> (h:B->A) x IN ring_carrier K`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2; RING_SUB;
    RING_MUL; RING_ADD;
    ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_SUB;
    ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_MUL;
    ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_ADD]);;

let UOC_DEPTH_ZERO_ANISO = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (Y:B^2^2) (b:B) (g:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_matrix R Y /\ b IN ring_carrier R /\
        (!(t:B->bool) (v:(B->bool)^2).
           t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
           ring_vector (quotient_ring R (ideal_generated R {p})) v /\
           ring_matrix_vector_mul
             (quotient_ring R (ideal_generated R {p}))
             (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y)
             v =
           (lambda i. ring_mul (quotient_ring R (ideal_generated R {p}))
                        t (v$i))
           ==> v = lambda i.
                     ring_0 (quotient_ring R (ideal_generated R {p}))) /\
        ring_unit R
          (ring_matrix_det R
             (ring_matrix_add R (ring_matrix_scalar R b) Y)) /\
        g IN group_carrier(general_linear_group K) /\
        g = ring_matrix_add K (ring_matrix_scalar K (h b))
              (ring_matrix_map h Y)
        ==> unit_orbital_count (R,K) h g = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~ring_unit R p`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `Y:B^2^2`] UOC_ANISO_NO_EIGENLINE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try type_of(fst(dest_forall(concl th))) = `:B->bool`
    with Failure _ -> false)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `Y:B^2^2`; `b:B`]
    UOC_SCALAR_ADD_MAP_MAT2) THEN
  MP_TAC(ISPECL [`R:B ring`; `Y:B^2^2`; `b:B`] UOC_SCALAR_ADD_MAT2) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])) THEN
  REWRITE_TAC[unit_orbital_count] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
    `ring_matrix_det R (ring_mat2 (ring_add R (b:B) ((Y:B^2^2)$1$1))
       (Y$1$2) (Y$2$1) (ring_add R b (Y$2$2)))`;
    `ring_matrix_trace R (ring_mat2 (ring_add R (b:B) ((Y:B^2^2)$1$1))
       (Y$1$2) (Y$2$1) (ring_add R b (Y$2$2)))`;
    `ring_add R (b:B) ((Y:B^2^2)$1$1)`; `(Y:B^2^2)$1$2`; `(Y:B^2^2)$2$1`;
    `ring_add R (b:B) ((Y:B^2^2)$2$2)`] UOC_NOEIGEN_FIXED_SING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MATRIX_TRACE_CARRIER; UOC_SHIFT_ALG;
      ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] UOC_MAP_MAT2_DET_TRACE];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FINITE_SING; CARD_SING]]);;

let UOC_FIXED_PAIR_SWAP = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (g:A^2^2) (m:A^2^2)
    (x0:(A^2->bool)->bool).
        DVR R /\ field_of_fractions (R,K) h /\
        g IN group_carrier(general_linear_group K) /\
        m IN group_carrier(general_linear_group K) /\
        ring_matrix_mul K g m = ring_matrix_mul K m g /\
        x0 IN lattice_vertices (R,K) h /\
        lattice_vertex_action K g x0 = x0 /\
        {x0,lattice_vertex_action K m x0} IN bruhat_tits_edges (R,K) h /\
        lattice_vertex_action K m (lattice_vertex_action K m x0) = x0 /\
        (!y z. y IN fixed_vertex_set (R,K) h g /\
               {x0,y} IN bruhat_tits_edges (R,K) h /\
               z IN fixed_vertex_set (R,K) h g /\
               {x0,z} IN bruhat_tits_edges (R,K) h
               ==> y = z)
        ==> fixed_vertex_set (R,K) h g =
            {x0,lattice_vertex_action K m x0} /\
            ~(lattice_vertex_action K m x0 = x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "uniq" o check (is_forall o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ABBREV_TAC `x1 = lattice_vertex_action K (m:A^2^2) x0` THEN
  SUBGOAL_THEN
   `graph_action (general_linear_group K:(A^2^2)group)
      (lattice_vertices (R,K) (h:B->A)) (bruhat_tits_edges (R,K) h)
      (lattice_vertex_action K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GRAPH_ACTION_BRUHAT_TITS_EDGES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (general_linear_group K:(A^2^2)group)
      (lattice_vertices (R,K) (h:B->A)) (lattice_vertex_action K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_LATTICE_VERTEX_ACTION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `graph_tree (lattice_vertices (R,K) (h:B->A))
      (bruhat_tits_edges (R,K) h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BRUHAT_TITS_TREE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN lattice_vertices (R,K) (h:B->A)
        ==> lattice_vertex_action K (m:A^2^2) y IN
            lattice_vertices (R,K) h /\
            (lattice_vertex_action K (g:A^2^2) y = y
             ==> lattice_vertex_action K g (lattice_vertex_action K m y) =
                 lattice_vertex_action K m y)`
  (LABEL_TAC "mfix") THENL
   [X_GEN_TAC `y:(A^2->bool)->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `g:A^2^2`; `m:A^2^2`;
      `y:(A^2->bool)->bool`] LATTICE_VERTEX_ACTION_MUL) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `m:A^2^2`; `g:A^2^2`;
      `y:(A^2->bool)->bool`] LATTICE_VERTEX_ACTION_MUL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x1:(A^2->bool)->bool) IN lattice_vertices (R,K) (h:B->A) /\
    lattice_vertex_action K (g:A^2^2) x1 = x1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "mfix" (MP_TAC o C MATCH_MP (ASSUME
      `(x0:(A^2->bool)->bool) IN lattice_vertices (R,K) (h:B->A)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
      `bruhat_tits_edges (R,K) (h:B->A)`; `x0:(A^2->bool)->bool`;
      `x1:(A^2->bool)->bool`] SIMPLE_GRAPH_EDGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [graph_tree]) THEN
      REWRITE_TAC[];
      MESON_TAC[]]] THEN
  REWRITE_TAC[fixed_vertex_set] THEN
  MATCH_MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
    `bruhat_tits_edges (R,K) (h:B->A)`;
    `lattice_vertex_action K (g:A^2^2)`;
    `x0:(A^2->bool)->bool`; `x1:(A^2->bool)->bool`] UOC_TREE_FIXED_PAIR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `general_linear_group K:(A^2^2)group`
      GRAPH_ACTION_DISTANCE) THEN
    EXISTS_TAC `lattice_vertices (R,K) (h:B->A)` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:(A^2->bool)->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "uniq" (MP_TAC o SPECL
      [`y:(A^2->bool)->bool`; `x1:(A^2->bool)->bool`]) THEN
    ASM_REWRITE_TAC[IN_FIXED_VERTEX_SET];
    X_GEN_TAC `y:(A^2->bool)->bool` THEN STRIP_TAC THEN
    USE_THEN "mfix" (MP_TAC o C MATCH_MP (ASSUME
      `(y:(A^2->bool)->bool) IN lattice_vertices (R,K) (h:B->A)`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`general_linear_group K:(A^2^2)group`;
      `lattice_vertices (R,K) (h:B->A)`; `bruhat_tits_edges (R,K) (h:B->A)`;
      `lattice_vertex_action K:A^2^2->((A^2->bool)->bool)->
                                    ((A^2->bool)->bool)`;
      `m:A^2^2`; `x1:(A^2->bool)->bool`; `y:(A^2->bool)->bool`]
      GRAPH_ACTION_EDGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "uniq" (MP_TAC o SPECL
      [`lattice_vertex_action K (m:A^2^2) y`; `x1:(A^2->bool)->bool`]) THEN
    ASM_REWRITE_TAC[IN_FIXED_VERTEX_SET] THEN DISCH_TAC THEN
    MP_TAC(INST [`m:A^2^2`,`g:A^2^2`; `y:(A^2->bool)->bool`,
                 `x:(A^2->bool)->bool`;
                 `x0:(A^2->bool)->bool`,`y:(A^2->bool)->bool`]
      (ISPECL [`general_linear_group K:(A^2^2)group`;
        `lattice_vertices (R,K) (h:B->A)`;
        `lattice_vertex_action K:A^2^2->((A^2->bool)->bool)->
                                      ((A^2->bool)->bool)`]
       GROUP_ACTION_INJECTIVE)) THEN
    ASM_REWRITE_TAC[]]);;

let UOC_NBR_FIXED_UNIQUE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (u:B) (tr:B)
    (g11:B) (g12:B) (g21:B) (g22:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g11 IN ring_carrier R /\ g12 IN ring_carrier R /\
        g21 IN ring_carrier R /\ g22 IN ring_carrier R /\
        ring_mat2 (h g11) (h g12) (h g21) (h g22) IN
        group_carrier(general_linear_group K) /\
        ring_unit R u /\
        ring_matrix_det K (ring_mat2 (h g11) (h g12) (h g21) (h g22)) =
        h u /\
        tr IN ring_carrier R /\
        ring_matrix_trace K (ring_mat2 (h g11) (h g12) (h g21) (h g22)) =
        h tr /\
        (!t. t IN ring_carrier R /\ ring_divides R p g21
             ==> ~ring_divides R p
                   (ring_sub R (ring_add R (ring_mul R g11 t) g12)
                      (ring_mul R t (ring_add R (ring_mul R g21 t) g22)))) /\
        (!t t'. t IN ring_carrier R /\ t' IN ring_carrier R /\
                ring_divides R p
                  (ring_sub R (ring_add R (ring_mul R g11 t) g12)
                     (ring_mul R t (ring_add R (ring_mul R g21 t) g22))) /\
                ring_divides R p
                  (ring_sub R (ring_add R (ring_mul R g11 t') g12)
                     (ring_mul R t' (ring_add R (ring_mul R g21 t') g22)))
                ==> ring_divides R p (ring_sub R t t'))
        ==> !y z. y IN fixed_vertex_set (R,K) h
                     (ring_mat2 (h g11) (h g12) (h g21) (h g22)) /\
                  {standard_lattice_vertex (R,K) h,y} IN
                  bruhat_tits_edges (R,K) h /\
                  z IN fixed_vertex_set (R,K) h
                     (ring_mat2 (h g11) (h g12) (h g21) (h g22)) /\
                  {standard_lattice_vertex (R,K) h,z} IN
                  bruhat_tits_edges (R,K) h
                  ==> y = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "e2" o check (fun th ->
    length(fst(strip_forall(concl th))) = 2)) THEN
  FIRST_X_ASSUM(LABEL_TAC "e1" o check (fun th ->
    length(fst(strip_forall(concl th))) = 1)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u:B`; `tr:B`;
    `g11:B`; `g12:B`; `g21:B`; `g22:B`] UOC_NBR_FIXED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "n2")) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
    `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p)`;
    `\t:B. ring_mat2 ((h:B->A) t) (ring_1 K) (ring_1 K) (ring_0 K)`]
    BRUHAT_TITS_ADJACENT_STANDARD_VERTEX) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "adj")
      (CONJUNCTS_THEN2 (LABEL_TAC "eq") (K ALL_TAC))))) THEN
  X_GEN_TAC `y:(A^2->bool)->bool` THEN X_GEN_TAC `z:(A^2->bool)->bool` THEN
  STRIP_TAC THEN
  REMOVE_THEN "adj" (fun th ->
    MP_TAC(SPEC `z:(A^2->bool)->bool` th) THEN
    MP_TAC(SPEC `y:(A^2->bool)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `t:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `t':B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
   [REWRITE_TAC[];
    REMOVE_THEN "e1" (MP_TAC o SPEC `t':B`) THEN
    REMOVE_THEN "n1" MP_TAC THEN
    REMOVE_THEN "n2" (MP_TAC o SPEC `t':B`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REMOVE_THEN "e1" (MP_TAC o SPEC `t:B`) THEN
    REMOVE_THEN "n1" MP_TAC THEN
    REMOVE_THEN "n2" (MP_TAC o SPEC `t:B`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REMOVE_THEN "eq" (MP_TAC o SPECL [`t:B`; `t':B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "e2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "n2" (fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN
      ASM_REWRITE_TAC[])]);;

let UOC_COMMUTE_ALG = prove
 (`!(k:A ring) (b:A) (y11:A) (y12:A) (y21:A) (y22:A).
        b IN ring_carrier k /\ y11 IN ring_carrier k /\
        y12 IN ring_carrier k /\ y21 IN ring_carrier k /\
        y22 IN ring_carrier k
        ==> ring_matrix_mul k
              (ring_mat2 (ring_add k b y11) y12 y21 (ring_add k b y22))
              (ring_mat2 y11 y12 y21 y22) =
            ring_matrix_mul k (ring_mat2 y11 y12 y21 y22)
              (ring_mat2 (ring_add k b y11) y12 y21 (ring_add k b y22))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let UOC_EIS_SQ_ALG = prove
 (`!(k:A ring) (a:A) (b:A) (c:A) (d:A) (q:A) (s:A) (w:A).
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        q IN ring_carrier k /\ s IN ring_carrier k /\ w IN ring_carrier k /\
        ring_add k a d = ring_mul k q s /\
        ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_mul k q w
        ==> ring_matrix_mul k (ring_mat2 a b c d) (ring_mat2 a b c d) =
            ring_matrix_mul k (ring_mat2 q (ring_0 k) (ring_0 k) q)
              (ring_mat2 (ring_sub k (ring_mul k s a) w) (ring_mul k s b)
                         (ring_mul k s c) (ring_sub k (ring_mul k s d) w))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_SUB; RING_MUL;
    RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let UOC_EIS_DETN_ALG = prove
 (`!(k:A ring) (a:A) (b:A) (c:A) (d:A) (q:A) (s:A) (w:A).
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        q IN ring_carrier k /\ s IN ring_carrier k /\ w IN ring_carrier k /\
        ring_add k a d = ring_mul k q s /\
        ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_mul k q w
        ==> ring_sub k
              (ring_mul k (ring_sub k (ring_mul k s a) w)
                          (ring_sub k (ring_mul k s d) w))
              (ring_mul k (ring_mul k s b) (ring_mul k s c)) =
            ring_mul k w w`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let UOC_EIS_NBR_UNIQUE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (Y:B^2^2) (w:B) (b:B) (u:B) (tr:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_matrix R Y /\ ring_unit R w /\ b IN ring_carrier R /\
        ring_sub R (ring_mul R (Y$1$1) (Y$2$2)) (ring_mul R (Y$1$2) (Y$2$1)) =
        ring_mul R p w /\
        ring_divides R p (ring_add R (Y$1$1) (Y$2$2)) /\
        ring_mat2 (h(ring_add R b (Y$1$1))) (h(Y$1$2)) (h(Y$2$1))
                  (h(ring_add R b (Y$2$2))) IN
        group_carrier(general_linear_group K) /\
        ring_unit R u /\
        ring_matrix_det K
          (ring_mat2 (h(ring_add R b (Y$1$1))) (h(Y$1$2)) (h(Y$2$1))
                     (h(ring_add R b (Y$2$2)))) = h u /\
        tr IN ring_carrier R /\
        ring_matrix_trace K
          (ring_mat2 (h(ring_add R b (Y$1$1))) (h(Y$1$2)) (h(Y$2$1))
                     (h(ring_add R b (Y$2$2)))) = h tr
        ==> !y z. y IN fixed_vertex_set (R,K) h
                     (ring_mat2 (h(ring_add R b (Y$1$1))) (h(Y$1$2))
                                (h(Y$2$1)) (h(ring_add R b (Y$2$2)))) /\
                  {standard_lattice_vertex (R,K) h,y} IN
                  bruhat_tits_edges (R,K) h /\
                  z IN fixed_vertex_set (R,K) h
                     (ring_mat2 (h(ring_add R b (Y$1$1))) (h(Y$1$2))
                                (h(Y$2$1)) (h(ring_add R b (Y$2$2)))) /\
                  {standard_lattice_vertex (R,K) h,z} IN
                  bruhat_tits_edges (R,K) h
                  ==> y = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  SUBGOAL_THEN
   `ring_add R (b:B) ((Y:B^2^2)$1$1) IN ring_carrier R /\
    ring_add R (b:B) ((Y:B^2^2)$2$2) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:B. t IN ring_carrier R
          ==> ring_sub R
                (ring_add R
                   (ring_mul R (ring_add R b ((Y:B^2^2)$1$1)) t) (Y$1$2))
                (ring_mul R t
                   (ring_add R (ring_mul R (Y$2$1) t)
                      (ring_add R b (Y$2$2)))) =
              ring_sub R (ring_add R (ring_mul R (Y$1$1) t) (Y$1$2))
                (ring_mul R t (ring_add R (ring_mul R (Y$2$1) t) (Y$2$2)))`
  (LABEL_TAC "sh") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC UOC_SHIFT_ALG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u:B`; `tr:B`;
    `ring_add R (b:B) ((Y:B^2^2)$1$1)`; `(Y:B^2^2)$1$2`; `(Y:B^2^2)$2$1`;
    `ring_add R (b:B) ((Y:B^2^2)$2$2)`] UOC_NBR_FIXED_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:B` THEN STRIP_TAC THEN
    USE_THEN "sh" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(t:B) IN ring_carrier R`)]) THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`; `Y:B^2^2`; `w:B`; `t:B`; `t:B`]
      UOC_EIS_TWO_EIGEN) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:B`; `t':B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`; `Y:B^2^2`; `w:B`; `t:B`; `t':B`]
      UOC_EIS_TWO_EIGEN) THEN
    USE_THEN "sh" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(t:B) IN ring_carrier R`)); GSYM(MATCH_MP th
      (ASSUME `(t':B) IN ring_carrier R`))]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let UOC_EIS_EDGE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (Y:B^2^2) (w:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_matrix R Y /\ ring_unit R w /\
        ring_sub R (ring_mul R (Y$1$1) (Y$2$2)) (ring_mul R (Y$1$2) (Y$2$1)) =
        ring_mul R p w
        ==> ring_mat2 (h(Y$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2)) IN
            group_carrier(general_linear_group K) /\
            {standard_lattice_vertex (R,K) h,
             lattice_vertex_action K
               (ring_mat2 (h(Y$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2)))
               (standard_lattice_vertex (R,K) h)} IN
            bruhat_tits_edges (R,K) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~(p = ring_0 R) /\ ~ring_unit R p`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier R ==> (h:B->A) x IN ring_carrier K`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K ((h:B->A) p) /\ ring_unit K ((h:B->A) w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
        RING_MONOMORPHISM_EQ_0];
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det K
      (ring_mat2 ((h:B->A)((Y:B^2^2)$1$1)) (h(Y$1$2)) (h(Y$2$1))
                 (h(Y$2$2))) =
    ring_mul K (h w) (ring_pow K (h p) 1)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_POW_1; RING_MUL;
      GSYM(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
        RING_HOMOMORPHISM_MUL);
      GSYM(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
        RING_HOMOMORPHISM_SUB)] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 ((h:B->A)((Y:B^2^2)$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2)) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
    `ring_mat2 ((h:B->A)((Y:B^2^2)$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2))`;
    `1`; `w:B`] BRUHAT_TITS_DISTANCE_STANDARD_ACTION_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC UOC_MAT2_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:B. y IN ring_carrier R /\ ~ring_divides R p y ==> ring_unit R y`
    (LABEL_TAC "nu") THENL
     [X_GEN_TAC `y:B` THEN STRIP_TAC THEN
      ASM_CASES_TAC `ring_unit R (y:B)` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`R:B ring`; `p:B`; `y:B`] DVR_NONUNIT_MULTIPLE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `~ring_divides R p (y:B)` THEN
      REWRITE_TAC[ring_divides] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`; `Y:B^2^2`; `w:B`]
      UOC_EIS_NOT_ALL_DIVIDES) THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`1`; `1`; `(Y:B^2^2)$1$1`];
      MAP_EVERY EXISTS_TAC [`1`; `2`; `(Y:B^2^2)$1$2`];
      MAP_EVERY EXISTS_TAC [`2`; `1`; `(Y:B^2^2)$2$1`];
      MAP_EVERY EXISTS_TAC [`2`; `2`; `(Y:B^2^2)$2$2`]] THEN
    REWRITE_TAC[DIMINDEX_2; ARITH; RING_MAT2_COMPONENT] THEN
    USE_THEN "nu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `graph_reachable (bruhat_tits_edges (R,K) (h:B->A))
      (standard_lattice_vertex (R,K) h)
      (lattice_vertex_action K
        (ring_mat2 (h((Y:B^2^2)$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2)))
        (standard_lattice_vertex (R,K) h))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] BRUHAT_TITS_TREE) THEN
    ASM_REWRITE_TAC[graph_tree; connected_graph] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
      LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GRAPH_DISTANCE_PATH) THEN
  ASM_REWRITE_TAC[simple_graph_path; graph_walk] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->(A^2->bool)->bool`
    (CONJUNCTS_THEN2 (MP_TAC o SPEC `0` o CONJUNCT1) STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ARITH]);;

let UOC_EIS_YK_SQ = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (Y:B^2^2) (w:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_matrix R Y /\ ring_unit R w /\
        ring_sub R (ring_mul R (Y$1$1) (Y$2$2)) (ring_mul R (Y$1$2) (Y$2$1)) =
        ring_mul R p w /\
        ring_divides R p (ring_add R (Y$1$1) (Y$2$2))
        ==> lattice_vertex_action K
              (ring_mat2 (h(Y$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2)))
              (lattice_vertex_action K
                 (ring_mat2 (h(Y$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2)))
                 (standard_lattice_vertex (R,K) h)) =
            standard_lattice_vertex (R,K) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`; `w:B`]
    UOC_EIS_EDGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~(p = ring_0 R) /\ ~ring_unit R p`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier R ==> (h:B->A) x IN ring_carrier K`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K ((h:B->A) p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit R (ring_mul R (w:B) w)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
  UNDISCH_TAC
   `ring_divides R (p:B) (ring_add R ((Y:B^2^2)$1$1) (Y$2$2))` THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_add K ((h:B->A)((Y:B^2^2)$1$1)) (h(Y$2$2)) =
    ring_mul K (h p) (h s) /\
    ring_sub K (ring_mul K (h(Y$1$1)) (h(Y$2$2)))
      (ring_mul K (h(Y$1$2)) (h(Y$2$1))) = ring_mul K (h p) (h w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL;
      GSYM(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_ADD);
      GSYM(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_SUB);
      GSYM(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_MUL)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub R (ring_mul R s ((Y:B^2^2)$1$1)) w IN ring_carrier R /\
    ring_mul R s ((Y:B^2^2)$1$2) IN ring_carrier R /\
    ring_mul R s ((Y:B^2^2)$2$1) IN ring_carrier R /\
    ring_sub R (ring_mul R s ((Y:B^2^2)$2$2)) w IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det K
      (ring_mat2 ((h:B->A)(ring_sub R (ring_mul R s ((Y:B^2^2)$1$1)) w))
                 (h(ring_mul R s (Y$1$2))) (h(ring_mul R s (Y$2$1)))
                 (h(ring_sub R (ring_mul R s (Y$2$2)) w))) =
    h(ring_mul R w w)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
      `ring_sub R (ring_mul R s ((Y:B^2^2)$1$1)) w`;
      `ring_mul R s ((Y:B^2^2)$1$2)`; `ring_mul R s ((Y:B^2^2)$2$1)`;
      `ring_sub R (ring_mul R s ((Y:B^2^2)$2$2)) w`]
      UOC_MAP_MAT2_DET_TRACE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
    MATCH_MP_TAC UOC_EIS_DETN_ALG THEN EXISTS_TAC `p:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 ((h:B->A)(ring_sub R (ring_mul R s ((Y:B^2^2)$1$1)) w))
              (h(ring_mul R s (Y$1$2))) (h(ring_mul R s (Y$2$1)))
              (h(ring_sub R (ring_mul R s (Y$2$2)) w)) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lattice_vertex_action K
     (ring_mat2 ((h:B->A)(ring_sub R (ring_mul R s ((Y:B^2^2)$1$1)) w))
                (h(ring_mul R s (Y$1$2))) (h(ring_mul R s (Y$2$1)))
                (h(ring_sub R (ring_mul R s (Y$2$2)) w)))
     (standard_lattice_vertex (R,K) h) =
    standard_lattice_vertex (R,K) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LATTICE_VERTEX_ACTION_STANDARD_INTEGRAL THEN
    EXISTS_TAC `ring_mul R (w:B) w` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC UOC_MAT2_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul K
     (ring_mat2 ((h:B->A)((Y:B^2^2)$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2)))
     (ring_mat2 (h(Y$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2))) =
    ring_matrix_mul K (ring_matrix_scalar K (h p))
     (ring_mat2 (h(ring_sub R (ring_mul R s (Y$1$1)) w))
                (h(ring_mul R s (Y$1$2))) (h(ring_mul R s (Y$2$1)))
                (h(ring_sub R (ring_mul R s (Y$2$2)) w)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_SCALAR_AS_MAT2] THEN
    ASM_SIMP_TAC[RING_MUL;
      ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_SUB;
      ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_MUL] THEN
    MATCH_MP_TAC UOC_EIS_SQ_ALG THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
    `ring_mat2 ((h:B->A)((Y:B^2^2)$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2))`;
    `ring_mat2 ((h:B->A)((Y:B^2^2)$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2))`;
    `standard_lattice_vertex (R,K) (h:B->A)`] LATTICE_VERTEX_ACTION_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
    `ring_matrix_scalar K ((h:B->A) p):A^2^2`;
    `ring_mat2 ((h:B->A)(ring_sub R (ring_mul R s ((Y:B^2^2)$1$1)) w))
               (h(ring_mul R s (Y$1$2))) (h(ring_mul R s (Y$2$1)))
               (h(ring_sub R (ring_mul R s (Y$2$2)) w))`;
    `standard_lattice_vertex (R,K) (h:B->A)`] LATTICE_VERTEX_ACTION_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
      RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    LATTICE_VERTEX_ACTION_SCALAR) THEN
  ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]);;

let UOC_EIS_FIXED_PAIR = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (Y:B^2^2) (w:B) (b:B) (u:B) (tr:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_matrix R Y /\ ring_unit R w /\ b IN ring_carrier R /\
        ring_sub R (ring_mul R (Y$1$1) (Y$2$2)) (ring_mul R (Y$1$2) (Y$2$1)) =
        ring_mul R p w /\
        ring_divides R p (ring_add R (Y$1$1) (Y$2$2)) /\
        ring_mat2 (h(ring_add R b (Y$1$1))) (h(Y$1$2)) (h(Y$2$1))
                  (h(ring_add R b (Y$2$2))) IN
        group_carrier(general_linear_group K) /\
        ring_unit R u /\
        ring_matrix_det K
          (ring_mat2 (h(ring_add R b (Y$1$1))) (h(Y$1$2)) (h(Y$2$1))
                     (h(ring_add R b (Y$2$2)))) = h u /\
        tr IN ring_carrier R /\
        ring_matrix_trace K
          (ring_mat2 (h(ring_add R b (Y$1$1))) (h(Y$1$2)) (h(Y$2$1))
                     (h(ring_add R b (Y$2$2)))) = h tr
        ==> fixed_vertex_set (R,K) h
              (ring_mat2 (h(ring_add R b (Y$1$1))) (h(Y$1$2)) (h(Y$2$1))
                         (h(ring_add R b (Y$2$2)))) =
            {standard_lattice_vertex (R,K) h,
             lattice_vertex_action K
               (ring_mat2 (h(Y$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2)))
               (standard_lattice_vertex (R,K) h)} /\
            ~(lattice_vertex_action K
                (ring_mat2 (h(Y$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2)))
                (standard_lattice_vertex (R,K) h) =
              standard_lattice_vertex (R,K) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier R ==> (h:B->A) x IN ring_carrier K`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`; `w:B`]
    UOC_EIS_EDGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`; `w:B`]
    UOC_EIS_YK_SQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul K
     (ring_mat2 ((h:B->A)(ring_add R b ((Y:B^2^2)$1$1))) (h(Y$1$2))
                (h(Y$2$1)) (h(ring_add R b (Y$2$2))))
     (ring_mat2 (h(Y$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2))) =
    ring_matrix_mul K
     (ring_mat2 (h(Y$1$1)) (h(Y$1$2)) (h(Y$2$1)) (h(Y$2$2)))
     (ring_mat2 (h(ring_add R b (Y$1$1))) (h(Y$1$2))
                (h(Y$2$1)) (h(ring_add R b (Y$2$2))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      RING_HOMOMORPHISM_ADD] THEN
    MATCH_MP_TAC UOC_COMMUTE_ALG THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `standard_lattice_vertex (R,K) (h:B->A) IN lattice_vertices (R,K) h`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `lattice_vertex_action K
     (ring_mat2 ((h:B->A)(ring_add R b ((Y:B^2^2)$1$1))) (h(Y$1$2))
                (h(Y$2$1)) (h(ring_add R b (Y$2$2))))
     (standard_lattice_vertex (R,K) h) =
    standard_lattice_vertex (R,K) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LATTICE_VERTEX_ACTION_STANDARD_INTEGRAL THEN
    EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC UOC_MAT2_IMAGE THEN ASM_SIMP_TAC[RING_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`; `w:B`;
    `b:B`; `u:B`; `tr:B`] UOC_EIS_NBR_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC UOC_FIXED_PAIR_SWAP THEN ASM_REWRITE_TAC[]);;

let UOC_DEPTH_ZERO_EIS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (Y:B^2^2) (w:B) (b:B) (g:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_matrix R Y /\ ring_unit R w /\ b IN ring_carrier R /\
        ring_matrix_det R Y = ring_mul R p w /\
        ring_divides R p (ring_matrix_trace R Y) /\
        ring_unit R
          (ring_matrix_det R
             (ring_matrix_add R (ring_matrix_scalar R b) Y)) /\
        g IN group_carrier(general_linear_group K) /\
        g = ring_matrix_add K (ring_matrix_scalar K (h b))
              (ring_matrix_map h Y)
        ==> unit_orbital_count (R,K) h g = 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  SUBGOAL_THEN
   `ring_sub R (ring_mul R ((Y:B^2^2)$1$1) (Y$2$2))
      (ring_mul R (Y$1$2) (Y$2$1)) = ring_mul R p w /\
    ring_divides R p (ring_add R ((Y:B^2^2)$1$1) (Y$2$2))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_matrix_det R (Y:B^2^2) =
      ring_sub R (ring_mul R (Y$1$1) (Y$2$2)) (ring_mul R (Y$1$2) (Y$2$1)) /\
      ring_matrix_trace R (Y:B^2^2) = ring_add R (Y$1$1) (Y$2$2)`
    (fun th -> REWRITE_TAC[GSYM th]) THENL
     [CONJ_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `Y:B^2^2`; `b:B`]
    UOC_SCALAR_ADD_MAP_MAT2) THEN
  MP_TAC(ISPECL [`R:B ring`; `Y:B^2^2`; `b:B`] UOC_SCALAR_ADD_MAT2) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])) THEN
  REWRITE_TAC[unit_orbital_count] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`; `w:B`;
    `b:B`;
    `ring_matrix_det R (ring_mat2 (ring_add R (b:B) ((Y:B^2^2)$1$1))
       (Y$1$2) (Y$2$1) (ring_add R b (Y$2$2)))`;
    `ring_matrix_trace R (ring_mat2 (ring_add R (b:B) ((Y:B^2^2)$1$1))
       (Y$1$2) (Y$2$1) (ring_add R b (Y$2$2)))`] UOC_EIS_FIXED_PAIR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MATRIX_TRACE_CARRIER;
      ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] UOC_MAP_MAT2_DET_TRACE];
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_SING; CARD_CLAUSES; IN_SING;
      CARD_SING] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let UNIT_ORBITAL_COUNT_DEPTH_ZERO = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p})))
        ==> (!(Y:B^2^2) (b:B) (g:A^2^2).
               ring_matrix R Y /\ b IN ring_carrier R /\
               (!(t:B->bool) (v:(B->bool)^2).
                  t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
                  ring_vector (quotient_ring R (ideal_generated R {p})) v /\
                  ring_matrix_vector_mul
                    (quotient_ring R (ideal_generated R {p}))
                    (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y)
                    v =
                  (lambda i. ring_mul (quotient_ring R (ideal_generated R {p}))
                               t (v$i))
                  ==> v = lambda i.
                            ring_0 (quotient_ring R (ideal_generated R {p}))) /\
               ring_unit R
                 (ring_matrix_det R
                    (ring_matrix_add R (ring_matrix_scalar R b) Y)) /\
               g IN group_carrier(general_linear_group K) /\
               g = ring_matrix_add K (ring_matrix_scalar K (h b))
                     (ring_matrix_map h Y)
               ==> unit_orbital_count (R,K) h g = 1) /\
            (!(Y:B^2^2) (w:B) (b:B) (g:A^2^2).
               ring_matrix R Y /\ ring_unit R w /\ b IN ring_carrier R /\
               ring_matrix_det R Y = ring_mul R p w /\
               ring_divides R p (ring_matrix_trace R Y) /\
               ring_unit R
                 (ring_matrix_det R
                    (ring_matrix_add R (ring_matrix_scalar R b) Y)) /\
               g IN group_carrier(general_linear_group K) /\
               g = ring_matrix_add K (ring_matrix_scalar K (h b))
                     (ring_matrix_map h Y)
               ==> unit_orbital_count (R,K) h g = 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`;
      `b:B`; `g:A^2^2`] UOC_DEPTH_ZERO_ANISO);
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`;
      `w:B`; `b:B`; `g:A^2^2`] UOC_DEPTH_ZERO_EIS)] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unit orbital counts at positive depth: the tubes.                         *)
(* ------------------------------------------------------------------------- *)

let UOC_WITHIN_IMP_VERTICES = prove
 (`!(R:B ring) (K:A ring) (h:B->A) c n x y.
        lattice_vertex_within (R,K) h c n x y
        ==> x IN lattice_vertices (R,K) h /\ y IN lattice_vertices (R,K) h`,
  REWRITE_TAC[lattice_vertex_within; lattice_vertices; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let UOC_CARD_DIFF_ADD = prove
 (`!(s:X->bool) (t:X->bool).
        t SUBSET s /\ FINITE t /\ ~(t = {}) /\ FINITE(s DIFF t)
        ==> FINITE s /\ ~(s = {}) /\ CARD s = CARD t + CARD(s DIFF t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(s:X->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `t UNION (s DIFF t):X->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_DIFF] THEN
  MP_TAC(ISPECL [`t:X->bool`; `s:X->bool`] CARD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let UOC_TUBE_ARITH = prove
 (`!(q:num) (f:num) (c:num) (n:num).
        1 <= q /\ (q - 1) * f + 2 = c * q EXP n
        ==> (q - 1) * (f + f * (q - 1) + 2) + 2 = c * q EXP (n + 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB2]) THEN REWRITE_TAC[ADD_SUB2] THEN
  REWRITE_TAC[EXP_ADD; EXP_1; MULT_ASSOC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ARITH_TAC);;

let UOC_MAP_GENERAL_LINEAR = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (M:B^2^2).
        ring_homomorphism(R,K) h /\ ring_matrix R M /\
        ring_unit R (ring_matrix_det R M)
        ==> ring_matrix_map h M IN group_carrier(general_linear_group K)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    RING_MATRIX_MAP_HOMOMORPHISM_RULES_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    RING_UNIT_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[]);;

let UOC_TUBE1_CARD = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (d:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        d IN group_carrier(general_linear_group K) /\
        FINITE(fixed_vertex_set (R,K) h d) /\
        ~(fixed_vertex_set (R,K) h d = {})
        ==> FINITE {x | ?y. y IN fixed_vertex_set (R,K) h d /\
                            lattice_vertex_within (R,K) h (h p) 1 y x} /\
            ~({x | ?y. y IN fixed_vertex_set (R,K) h d /\
                       lattice_vertex_within (R,K) h (h p) 1 y x} = {}) /\
            CARD {x | ?y. y IN fixed_vertex_set (R,K) h d /\
                          lattice_vertex_within (R,K) h (h p) 1 y x} =
            CARD(fixed_vertex_set (R,K) h d) +
            CARD(fixed_vertex_set (R,K) h d) *
            (CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) -
             1) + 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN fixed_vertex_set (R,K) h (d:A^2^2)
        ==> x IN lattice_vertices (R:B ring,K:A ring) h`
  ASSUME_TAC THENL
   [REWRITE_TAC[fixed_vertex_set; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `I:A->A`;
                 `I:B->B`; `d:A^2^2`; `0`]
    LATTICE_VERTEX_TWISTED_FIXED_SPHERE_CARD) THEN
  ASM_REWRITE_TAC[LATTICE_INTEGRAL_AUT_I; TWISTED_FIXED_VERTEX_SET_I] THEN
  REWRITE_TAC[ADD_CLAUSES; EXP; MULT_CLAUSES] THEN
  SUBGOAL_THEN
   `{x | x IN lattice_vertices (R,K) h /\
         ?c. c IN fixed_vertex_set (R,K) h (d:A^2^2) /\
             lattice_vertex_within (R:B ring,K:A ring) h (h(p:B)) 0 c x} =
    fixed_vertex_set (R,K) h d`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[LATTICE_VERTEX_WITHIN_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN lattice_vertices (R,K) h /\
         ?c. c IN fixed_vertex_set (R,K) h (d:A^2^2) /\
             lattice_vertex_within (R:B ring,K:A ring) h (h(p:B)) 1 c x} =
    {x | ?y. y IN fixed_vertex_set (R,K) h d /\
             lattice_vertex_within (R,K) h (h p) 1 y x}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[UOC_WITHIN_IMP_VERTICES];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{x | ?y. y IN fixed_vertex_set (R,K) h (d:A^2^2) /\
              lattice_vertex_within (R:B ring,K:A ring) h (h(p:B)) 1 y x}`;
    `fixed_vertex_set (R:B ring,K:A ring) h (d:A^2^2)`] UOC_CARD_DIFF_ADD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[LATTICE_VERTEX_WITHIN_REFL];
    SIMP_TAC[]]);;

let UOC_DVR_NDIVIDES_UNIT = prove
 (`!(R:B ring) (p:B) (r:B).
        DVR R /\ ring_irreducible R p /\ r IN ring_carrier R /\
        ~ring_divides R p r
        ==> ring_unit R r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REFUTE_THEN ASSUME_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `r:B`] DVR_NONUNIT_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~ring_divides R (p:B) r` THEN
  REWRITE_TAC[ring_divides] THEN ASM_MESON_TAC[ring_irreducible]);;

let UOC_COUNT_POS = prove
 (`!(s:X->bool) (k:num).
        (if FINITE s then CARD s else 0) = k /\ 1 <= k
        ==> FINITE s /\ ~(s = {}) /\ CARD s = k`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `CARD(s:X->bool) = k` THEN
    ASM_REWRITE_TAC[CARD_CLAUSES] THEN ASM_ARITH_TAC;
    ARITH_TAC]);;

let UOC_TUBE_STEP = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (m0:B^2^2) (a0:B) (a:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        ring_matrix R m0 /\ a0 IN ring_carrier R /\ a IN ring_carrier R /\
        ring_unit R
          (ring_matrix_det R
             (ring_matrix_add R (ring_matrix_scalar R a0) m0)) /\
        ring_unit R
          (ring_matrix_det R
             (ring_matrix_add R (ring_matrix_scalar R a)
                (ring_matrix_mul R (ring_matrix_scalar R p) m0))) /\
        FINITE(fixed_vertex_set (R,K) h
                 (ring_matrix_map h
                    (ring_matrix_add R (ring_matrix_scalar R a0) m0))) /\
        ~(fixed_vertex_set (R,K) h
            (ring_matrix_map h
               (ring_matrix_add R (ring_matrix_scalar R a0) m0)) = {})
        ==> FINITE(fixed_vertex_set (R,K) h
                     (ring_matrix_map h
                        (ring_matrix_add R (ring_matrix_scalar R a)
                           (ring_matrix_mul R (ring_matrix_scalar R p)
                              m0)))) /\
            ~(fixed_vertex_set (R,K) h
                (ring_matrix_map h
                   (ring_matrix_add R (ring_matrix_scalar R a)
                      (ring_matrix_mul R (ring_matrix_scalar R p) m0))) =
              {}) /\
            CARD(fixed_vertex_set (R,K) h
                   (ring_matrix_map h
                      (ring_matrix_add R (ring_matrix_scalar R a)
                         (ring_matrix_mul R (ring_matrix_scalar R p)
                            m0)))) =
            CARD(fixed_vertex_set (R,K) h
                   (ring_matrix_map h
                      (ring_matrix_add R (ring_matrix_scalar R a0) m0))) +
            CARD(fixed_vertex_set (R,K) h
                   (ring_matrix_map h
                      (ring_matrix_add R (ring_matrix_scalar R a0) m0))) *
            (CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) -
             1) + 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix R (ring_matrix_add R (ring_matrix_scalar R a0) (m0:B^2^2)) /\
    ring_matrix R
      (ring_matrix_add R (ring_matrix_scalar R a)
         (ring_matrix_mul R (ring_matrix_scalar R p) (m0:B^2^2)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_MATRIX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A)
      (ring_matrix_add R (ring_matrix_scalar R a0) (m0:B^2^2)) IN
    group_carrier(general_linear_group K) /\
    ring_matrix_map h
      (ring_matrix_add R (ring_matrix_scalar R a)
         (ring_matrix_mul R (ring_matrix_scalar R p) m0)) IN
    group_carrier(general_linear_group K)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
                   UOC_MAP_GENERAL_LINEAR) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fixed_vertex_set (R,K) h
      (ring_matrix_map h
         (ring_matrix_add R (ring_matrix_scalar R a)
            (ring_matrix_mul R (ring_matrix_scalar R p) (m0:B^2^2)))) =
    {x | ?y. y IN fixed_vertex_set (R:B ring,K:A ring) h
                    (ring_matrix_map (h:B->A)
                       (ring_matrix_add R (ring_matrix_scalar R a0) m0)) /\
             lattice_vertex_within (R,K) h (h p) 1 y x}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LATTICE_VERTEX_FIXED_SCALAR_ADD_TUBE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC UOC_TUBE1_CARD THEN ASM_REWRITE_TAC[]]);;

let UOC_POW_TUBE_COUNT = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (Y:B^2^2) (b:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        ring_matrix R Y /\ b IN ring_carrier R /\
        ring_unit R
          (ring_matrix_det R (ring_matrix_add R (ring_matrix_scalar R b) Y)) /\
        FINITE(fixed_vertex_set (R,K) h
                 (ring_matrix_map h
                    (ring_matrix_add R (ring_matrix_scalar R b) Y))) /\
        ~(fixed_vertex_set (R,K) h
            (ring_matrix_map h
               (ring_matrix_add R (ring_matrix_scalar R b) Y)) = {})
        ==> !j a.
              a IN ring_carrier R /\
              ring_unit R
                (ring_matrix_det R
                   (ring_matrix_add R (ring_matrix_scalar R a)
                      (ring_matrix_mul R
                         (ring_matrix_scalar R (ring_pow R p (j + 1))) Y)))
              ==> FINITE(fixed_vertex_set (R,K) h
                           (ring_matrix_map h
                              (ring_matrix_add R (ring_matrix_scalar R a)
                                 (ring_matrix_mul R
                                    (ring_matrix_scalar R
                                       (ring_pow R p (j + 1))) Y)))) /\
                  ~(fixed_vertex_set (R,K) h
                      (ring_matrix_map h
                         (ring_matrix_add R (ring_matrix_scalar R a)
                            (ring_matrix_mul R
                               (ring_matrix_scalar R
                                  (ring_pow R p (j + 1))) Y))) = {}) /\
                  (CARD(ring_carrier
                          (quotient_ring R (ideal_generated R {p}))) - 1) *
                  CARD(fixed_vertex_set (R,K) h
                         (ring_matrix_map h
                            (ring_matrix_add R (ring_matrix_scalar R a)
                               (ring_matrix_mul R
                                  (ring_matrix_scalar R
                                     (ring_pow R p (j + 1))) Y)))) + 2 =
                  (CARD(fixed_vertex_set (R,K) h
                          (ring_matrix_map h
                             (ring_matrix_add R (ring_matrix_scalar R b)
                                Y))) *
                   (CARD(ring_carrier
                           (quotient_ring R (ideal_generated R {p}))) - 1) +
                   2) *
                  CARD(ring_carrier
                         (quotient_ring R (ideal_generated R {p}))) EXP
                  (j + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~ring_unit R p /\ local_ring R`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible; DVR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `1 <= CARD(ring_carrier(quotient_ring R (ideal_generated R {p:B})))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; CARD_EQ_0] THEN
    MESON_TAC[RING_0; MEMBER_NOT_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~ring_unit R (ring_pow R (p:B) (n + 1))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_POW_NONUNIT THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `a:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul R (ring_matrix_scalar R p) (Y:B^2^2) =
      ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p (0 + 1))) Y`
    ASSUME_TAC THENL [ASM_SIMP_TAC[ADD_CLAUSES; RING_POW_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`;
                   `b:B`; `a:B`] UOC_TUBE_STEP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC UOC_TUBE_ARITH THEN
    ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN ARITH_TAC;
    REWRITE_TAC[ADD1] THEN X_GEN_TAC `a:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 R:B`) THEN
    ASM_SIMP_TAC[RING_1; RING_POW; RING_MATRIX_DET_ONE_ADD_NONUNIT_2] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul R (ring_matrix_scalar R p)
        (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p (j + 1)))
           (Y:B^2^2)) =
      ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p ((j + 1) + 1)))
        Y`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR; RING_POW;
                   RING_MATRIX_SCALAR_MUL] THEN
      REWRITE_TAC[GSYM ADD1; ring_pow];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
      `ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p (j + 1)))
         (Y:B^2^2)`; `ring_1 R:B`; `a:B`] UOC_TUBE_STEP) THEN
    ASM_SIMP_TAC[RING_1; RING_POW; RING_MATRIX_MUL;
                 RING_MATRIX_DET_ONE_ADD_NONUNIT_2] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC UOC_TUBE_ARITH THEN ASM_REWRITE_TAC[]]);;

let UOC_DEPTH_COUNT_GEN = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (Y:B^2^2) (b:B) (k:num).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        ring_matrix R Y /\ b IN ring_carrier R /\
        ring_unit R
          (ring_matrix_det R (ring_matrix_add R (ring_matrix_scalar R b) Y)) /\
        1 <= k /\
        (!a. a IN ring_carrier R /\
             ring_unit R
               (ring_matrix_det R
                  (ring_matrix_add R (ring_matrix_scalar R a) Y))
             ==> unit_orbital_count (R,K) h
                   (ring_matrix_map h
                      (ring_matrix_add R (ring_matrix_scalar R a) Y)) = k)
        ==> !m a.
              a IN ring_carrier R /\
              ring_unit R
                (ring_matrix_det R
                   (ring_matrix_add R (ring_matrix_scalar R a)
                      (ring_matrix_mul R
                         (ring_matrix_scalar R (ring_pow R p m)) Y)))
              ==> (CARD(ring_carrier
                          (quotient_ring R (ideal_generated R {p}))) - 1) *
                  unit_orbital_count (R,K) h
                    (ring_matrix_map h
                       (ring_matrix_add R (ring_matrix_scalar R a)
                          (ring_matrix_mul R
                             (ring_matrix_scalar R (ring_pow R p m)) Y))) +
                  2 =
                  (k * (CARD(ring_carrier
                               (quotient_ring R (ideal_generated R {p}))) -
                        1) + 2) *
                  CARD(ring_carrier
                         (quotient_ring R (ideal_generated R {p}))) EXP m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[unit_orbital_count] o SPEC `b:B`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`fixed_vertex_set (R,K) h
       (ring_matrix_map (h:B->A)
          (ring_matrix_add R (ring_matrix_scalar R b) (Y:B^2^2)))`;
    `k:num`] UOC_COUNT_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `a:B` THEN
    SUBGOAL_THEN
     `ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p 0)) (Y:B^2^2) = Y`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ring_pow; RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_LID];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[EXP; MULT_CLAUSES] THEN ARITH_TAC;
    REWRITE_TAC[ADD1] THEN X_GEN_TAC `a:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`;
                   `b:B`] UOC_POW_TUBE_COUNT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:num`; `a:B`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[unit_orbital_count]]);;

let UOC_ANISO_DET_UNIT = prove
 (`!(R:B ring) (p:B) (Y:B^2^2).
        DVR R /\ ring_irreducible R p /\ ring_matrix R Y /\
        (!(t:B->bool) (v:(B->bool)^2).
            t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
            ring_vector (quotient_ring R (ideal_generated R {p})) v /\
            ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
              (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y) v =
            (lambda i. ring_mul (quotient_ring R (ideal_generated R {p})) t
                         (v$i))
            ==> v = lambda i.
                      ring_0 (quotient_ring R (ideal_generated R {p})))
        ==> ring_unit R
              (ring_matrix_det R
                 (ring_matrix_add R
                    (ring_matrix_scalar R (ring_neg R (Y$2$2))) Y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "an")))) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~ring_unit R p`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `Y:B^2^2`] UOC_ANISO_NO_EIGENLINE) THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "an" (K ALL_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `ring_0 R:B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_LZERO;
               RING_SUB_RZERO] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit R ((Y:B^2^2)$1$2) /\ ring_unit R (Y$2$1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC UOC_DVR_NDIVIDES_UNIT THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg R ((Y:B^2^2)$2$2) IN ring_carrier R /\
    ring_add R (ring_neg R ((Y:B^2^2)$2$2)) (Y$1$1) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_ADD]; ALL_TAC] THEN
  ASM_SIMP_TAC[UOC_SCALAR_ADD_MAT2; RING_ADD_LNEG] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_MUL_RZERO;
               RING_SUB_LZERO; RING_MUL] THEN
  MATCH_MP_TAC RING_UNIT_NEG THEN ASM_SIMP_TAC[RING_UNIT_MUL_EQ]);;

let UOC_EIS_DET_UNIT = prove
 (`!(R:B ring) (p:B) (Y:B^2^2) (w:B).
        local_ring R /\ p IN ring_carrier R /\ ~ring_unit R p /\
        ring_matrix R Y /\ w IN ring_carrier R /\
        ring_matrix_det R Y = ring_mul R p w /\
        ring_divides R p (ring_matrix_trace R Y)
        ==> ring_unit R
              (ring_matrix_det R
                 (ring_matrix_add R (ring_matrix_scalar R (ring_1 R)) Y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) (Y:B^2^2) = Y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det R
      (ring_matrix_add R (ring_matrix_scalar R (ring_1 R)) (Y:B^2^2)) =
    ring_add R (ring_1 R) (ring_mul R p (ring_add R s w))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `ring_1 R:B`; `ring_1 R:B`; `Y:B^2^2`]
      RING_MATRIX_DET_SCALAR_ADD_SCALAR_MUL_2) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1; RING_MUL; RING_ADD_LDISTRIB];
    ALL_TAC] THEN
  MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_UNIT_MUL_EQ]);;

let UOC_DEPTH_ARITH = prove
 (`(!(q:num) (u:num) (m:num).
        1 <= q /\ (q - 1) * u + 2 = (1 * (q - 1) + 2) * q EXP m
        ==> (q - 1) * u + 2 = (q + 1) * q EXP m) /\
   (!(q:num) (u:num) (m:num).
        1 <= q /\ (q - 1) * u + 2 = (2 * (q - 1) + 2) * q EXP m
        ==> (q - 1) * u + 2 = 2 * q EXP (m + 1))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `1 * ((q:num) - 1) + 2 = q + 1 /\ 2 * (q - 1) + 2 = 2 * q`
   (fun th -> REWRITE_TAC[th] THEN REWRITE_TAC[EXP_ADD; EXP_1; MULT_AC]) THEN
  ASM_ARITH_TAC);;

let UOC_MAP_DEPTH_FORM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (Y:B^2^2) (a:B) (m:num).
        ring_homomorphism(R,K) h /\ ring_matrix R Y /\
        a IN ring_carrier R /\ p IN ring_carrier R
        ==> ring_matrix_map h
              (ring_matrix_add R (ring_matrix_scalar R a)
                 (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p m))
                    Y)) =
            ring_matrix_add K (ring_matrix_scalar K (h a))
              (ring_matrix_mul K (ring_matrix_scalar K (ring_pow K (h p) m))
                 (ring_matrix_map h Y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow R (p:B) m IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_SCALAR]);;

let UNIT_ORBITAL_COUNT_DEPTH = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p})))
        ==> (!(Y:B^2^2) (m:num) (a:B) (g:A^2^2).
               ring_matrix R Y /\
               (!(t:B->bool) (v:(B->bool)^2).
                  t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
                  ring_vector (quotient_ring R (ideal_generated R {p})) v /\
                  ring_matrix_vector_mul
                    (quotient_ring R (ideal_generated R {p}))
                    (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y)
                    v =
                  (lambda i. ring_mul (quotient_ring R (ideal_generated R {p}))
                               t (v$i))
                  ==> v = lambda i.
                            ring_0 (quotient_ring R (ideal_generated R {p}))) /\
               a IN ring_carrier R /\
               g IN group_carrier(general_linear_group K) /\
               g = ring_matrix_add K (ring_matrix_scalar K (h a))
                     (ring_matrix_mul K
                        (ring_matrix_scalar K (ring_pow K (h p) m))
                        (ring_matrix_map h Y)) /\
               ring_unit R
                 (ring_matrix_det R
                    (ring_matrix_add R (ring_matrix_scalar R a)
                       (ring_matrix_mul R
                          (ring_matrix_scalar R (ring_pow R p m)) Y)))
               ==> (CARD(ring_carrier
                          (quotient_ring R (ideal_generated R {p}))) - 1) *
                   unit_orbital_count (R,K) h g + 2 =
                   (CARD(ring_carrier
                          (quotient_ring R (ideal_generated R {p}))) + 1) *
                   CARD(ring_carrier
                          (quotient_ring R (ideal_generated R {p}))) EXP m) /\
            (!(Y:B^2^2) (w:B) (m:num) (a:B) (g:A^2^2).
               ring_matrix R Y /\ ring_unit R w /\
               ring_matrix_det R Y = ring_mul R p w /\
               ring_divides R p (ring_matrix_trace R Y) /\
               a IN ring_carrier R /\
               g IN group_carrier(general_linear_group K) /\
               g = ring_matrix_add K (ring_matrix_scalar K (h a))
                     (ring_matrix_mul K
                        (ring_matrix_scalar K (ring_pow K (h p) m))
                        (ring_matrix_map h Y)) /\
               ring_unit R
                 (ring_matrix_det R
                    (ring_matrix_add R (ring_matrix_scalar R a)
                       (ring_matrix_mul R
                          (ring_matrix_scalar R (ring_pow R p m)) Y)))
               ==> (CARD(ring_carrier
                          (quotient_ring R (ideal_generated R {p}))) - 1) *
                   unit_orbital_count (R,K) h g + 2 =
                   2 * CARD(ring_carrier
                              (quotient_ring R (ideal_generated R {p}))) EXP
                       (m + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~ring_unit R p /\ local_ring R`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible; DVR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `1 <= CARD(ring_carrier(quotient_ring R (ideal_generated R {p:B})))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`; CARD_EQ_0] THEN
    MESON_TAC[RING_0; MEMBER_NOT_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    UNIT_ORBITAL_COUNT_DEPTH_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c3a") (LABEL_TAC "c3b")) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "c3b" (K ALL_TAC) THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "aniso") STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`; `Y:B^2^2`] UOC_ANISO_DET_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!b:B. b IN ring_carrier R /\
            ring_unit R
              (ring_matrix_det R
                 (ring_matrix_add R (ring_matrix_scalar R b) (Y:B^2^2)))
            ==> unit_orbital_count (R,K:A ring) (h:B->A)
                  (ring_matrix_map h
                     (ring_matrix_add R (ring_matrix_scalar R b) Y)) = 1`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:B` THEN STRIP_TAC THEN
      REMOVE_THEN "c3a" (MP_TAC o SPECL
       [`Y:B^2^2`; `b:B`;
        `ring_matrix_map (h:B->A)
           (ring_matrix_add R (ring_matrix_scalar R b) (Y:B^2^2))`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REMOVE_THEN "aniso" (K ALL_TAC) THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
          UOC_MAP_GENERAL_LINEAR) THEN
        ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR];
        ASM_SIMP_TAC[RING_MATRIX_MAP_SCALAR_ADD]];
      ALL_TAC] THEN
    REMOVE_THEN "aniso" (K ALL_TAC) THEN REMOVE_THEN "c3a" (K ALL_TAC) THEN
    SUBGOAL_THEN `ring_neg R ((Y:B^2^2)$2$2) IN ring_carrier R`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_NEG THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
      REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`;
                   `a:B`; `m:num`] UOC_MAP_DEPTH_FORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`;
                   `ring_neg R ((Y:B^2^2)$2$2)`; `1:num`]
      UOC_DEPTH_COUNT_GEN) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:num`; `a:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(CONJUNCT1 UOC_DEPTH_ARITH) THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "c3a" (K ALL_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN `(w:B) IN ring_carrier R` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_UNIT_IN_CARRIER); ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`; `Y:B^2^2`; `w:B`] UOC_EIS_DET_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!b:B. b IN ring_carrier R /\
            ring_unit R
              (ring_matrix_det R
                 (ring_matrix_add R (ring_matrix_scalar R b) (Y:B^2^2)))
            ==> unit_orbital_count (R,K:A ring) (h:B->A)
                  (ring_matrix_map h
                     (ring_matrix_add R (ring_matrix_scalar R b) Y)) = 2`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:B` THEN STRIP_TAC THEN
      REMOVE_THEN "c3b" (MP_TAC o SPECL
       [`Y:B^2^2`; `w:B`; `b:B`;
        `ring_matrix_map (h:B->A)
           (ring_matrix_add R (ring_matrix_scalar R b) (Y:B^2^2))`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
          UOC_MAP_GENERAL_LINEAR) THEN
        ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR];
        ASM_SIMP_TAC[RING_MATRIX_MAP_SCALAR_ADD]];
      ALL_TAC] THEN
    REMOVE_THEN "c3b" (K ALL_TAC) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`;
                   `a:B`; `m:num`] UOC_MAP_DEPTH_FORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`;
                   `ring_1 R:B`; `2:num`] UOC_DEPTH_COUNT_GEN) THEN
    ASM_REWRITE_TAC[RING_1; ARITH_RULE `1 <= (2:num)`] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:num`; `a:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(CONJUNCT2 UOC_DEPTH_ARITH) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Unit orbital counts are nonzero.                                          *)
(* ------------------------------------------------------------------------- *)

let UOC_RESIDUE_CARD_GE2 = prove
 (`!(R:B ring) (p:B).
        p IN ring_carrier R /\ ~ring_unit R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p})))
        ==> 2 <= CARD(ring_carrier(quotient_ring R (ideal_generated R {p})))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_1(quotient_ring R (ideal_generated R {p:B})) =
      ring_0(quotient_ring R (ideal_generated R {p})))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM TRIVIAL_RING_10] THEN
    SIMP_TAC[TRIVIAL_QUOTIENT_RING; RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_SIMP_TAC[proper_ideal; PSUBSET; RING_IDEAL_IDEAL_GENERATED;
                 IDEAL_GENERATED_SING_EQ_CARRIER] THEN
    MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD {ring_0(quotient_ring R (ideal_generated R {p:B})),
          ring_1(quotient_ring R (ideal_generated R {p}))}` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
    ARITH_TAC;
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1]]);;

let UOC_NONZERO_ARITH = prove
 (`(!(q:num) (d:num). 2 <= q ==> ~((q - 1) * 0 + 2 = (q + 1) * q EXP d)) /\
   (!(q:num) (d:num). 2 <= q ==> ~((q - 1) * 0 + 2 = 2 * q EXP (d + 1)))`,
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`3:num`; `(q:num) + 1`; `1:num`; `(q:num) EXP d`]
      LE_MULT2) THEN
    REWRITE_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`; EXP_EQ_0] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[ARITH_RULE `2 = 2 * (x:num) <=> x = 1`; EXP_EQ_1] THEN
    ASM_ARITH_TAC]);;

let UNIT_ORBITAL_COUNT_NONZERO_ANISOTROPIC = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (d:num) (c:B^2^2) (u:B)
   (Y:B^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        c IN group_carrier(general_linear_group R) /\ ring_unit R u /\
        ring_matrix R Y /\
        c = ring_matrix_add R (ring_matrix_scalar R u)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Y) /\
        (!(t:B->bool) (v:(B->bool)^2).
            t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
            ring_vector (quotient_ring R (ideal_generated R {p})) v /\
            ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
              (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y) v =
            (lambda i. ring_mul (quotient_ring R (ideal_generated R {p})) t
                         (v$i))
            ==> v = lambda i.
                      ring_0 (quotient_ring R (ideal_generated R {p})))
        ==> ~(unit_orbital_count (R,K) h (ring_matrix_map h c) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~ring_unit R p` STRIP_ASSUME_TAC
  THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier R` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_UNIT_IN_CARRIER); ALL_TAC] THEN
  SUBGOAL_THEN
   `2 <= CARD(ring_carrier(quotient_ring R (ideal_generated R {p:B})))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC UOC_RESIDUE_CARD_GE2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A) (c:B^2^2) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      UOC_MAP_GENERAL_LINEAR) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A) (c:B^2^2) =
    ring_matrix_add K (ring_matrix_scalar K (h u))
      (ring_matrix_mul K (ring_matrix_scalar K (ring_pow K (h p) d))
         (ring_matrix_map h Y))`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC UOC_MAP_DEPTH_FORM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    UNIT_ORBITAL_COUNT_DEPTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`Y:B^2^2`; `d:num`; `u:B`;
    `ring_matrix_map (h:B->A) (c:B^2^2)`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[TAUT `(a ==> ~b) <=> (b ==> ~a)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(CONJUNCT1 UOC_NONZERO_ARITH) THEN ASM_REWRITE_TAC[]);;

let UNIT_ORBITAL_COUNT_NONZERO_EISENSTEIN = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (d:num) (c:B^2^2) (u:B)
   (Y:B^2^2) (w:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        c IN group_carrier(general_linear_group R) /\ ring_unit R u /\
        ring_matrix R Y /\
        c = ring_matrix_add R (ring_matrix_scalar R u)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Y) /\
        ring_unit R w /\ ring_matrix_det R Y = ring_mul R p w /\
        ring_divides R p (ring_matrix_trace R Y)
        ==> ~(unit_orbital_count (R,K) h (ring_matrix_map h c) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~ring_unit R p` STRIP_ASSUME_TAC
  THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier R` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_UNIT_IN_CARRIER); ALL_TAC] THEN
  SUBGOAL_THEN
   `2 <= CARD(ring_carrier(quotient_ring R (ideal_generated R {p:B})))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC UOC_RESIDUE_CARD_GE2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A) (c:B^2^2) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      UOC_MAP_GENERAL_LINEAR) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A) (c:B^2^2) =
    ring_matrix_add K (ring_matrix_scalar K (h u))
      (ring_matrix_mul K (ring_matrix_scalar K (ring_pow K (h p) d))
         (ring_matrix_map h Y))`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC UOC_MAP_DEPTH_FORM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    UNIT_ORBITAL_COUNT_DEPTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`Y:B^2^2`; `w:B`; `d:num`; `u:B`;
    `ring_matrix_map (h:B->A) (c:B^2^2)`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[TAUT `(a ==> ~b) <=> (b ==> ~a)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(CONJUNCT2 UOC_NONZERO_ARITH) THEN ASM_REWRITE_TAC[]);;
