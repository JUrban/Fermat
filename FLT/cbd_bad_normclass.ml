(* ========================================================================= *)
(* cbd_bad_normclass.ml -- norms and sigma-conjugacy classes of GL2 for a    *)
(* cyclic pair of local fields (the matching functions at the non-split bad  *)
(* places of GL2; Langlands-Tunnell).                                        *)
(*                                                                           *)
(* Setting: local_cyclic_pair (rk,fk) (rl,fl) j s n (FLT/cbd_bad_defs.ml):   *)
(* rl/rk cyclic of prime degree n with generator s; N d = d s(d) ...         *)
(* s^(n-1)(d) is sigma_norm_pow (general_linear_group rl)                    *)
(* (ring_matrix_map s) n d; tc(d) is twisted_centralizer of the same data.   *)
(*                                                                           *)
(*   TWISTED_NORM_SIGMA_CONJ    N d lies in GL2(rl); N(x^-1 d s(x)) =        *)
(*       x^-1 N(d) x; s(N d) = d^-1 N(d) d. (SIGMA_NORM_POW_SIGMA_CONJ and   *)
(*       SIGMA_NORM_POW_COMMUTE of FLT/lattice_twisted_count.ml with the     *)
(*       period n of s.)                                                     *)
(*   TWISTED_NORM_TRACE_DET     trace and determinant of N d lie in j(rk)    *)
(*       (they are fixed by s), the determinant in j(units of rk).           *)
(*   TWISTED_NORM_CONTINUOUS    d |-> N d is continuous (induction on the    *)
(*       length of the norm).                                                *)
(*   TWISTED_CENTRALIZER_REGULAR_ABELIAN   tc(d) commutes with N d, and is   *)
(*       commutative when N d is regular (the centralizer of a regular       *)
(*       element of GL2 is commutative: GENERAL_LINEAR_GROUP_2_CENTRALIZER_  *)
(*       ABELIAN of FLT/twistedorbital.ml).                                  *)
(*   TWISTED_NORM_EQ_SIGMA_CONJ  N d1 = N d2 implies d2 = x^-1 d1 s(x)       *)
(*       (GENERAL_LINEAR_GROUP_2_SIGMA_NORM_POW_EQ_TWISTED_CONJ of           *)
(*       FLT/twistednorm.ml, any degree).                                    *)
(*   TWISTED_NORM_REGULAR_SIGMA_CONJ   N d1 regular, N d2 with the same      *)
(*       trace and determinant: d2 = x^-1 d1 s(x). (Regular elements of GL2  *)
(*       of a field with equal trace and determinant are conjugate, both     *)
(*       being conjugate to the companion matrix; then the first and the     *)
(*       previous statement. The tree has this for degree 2:                 *)
(*       GENERAL_LINEAR_GROUP_2_NORM_FIBRE_TWISTED_CONJ.)                    *)
(*   TWISTED_NORM_SINGULAR_SCALAR   N d not regular: its characteristic      *)
(*       polynomial is (X - j z)^2 with z = trace/2 a unit of rk; d lies in  *)
(*       twisted_norm_tube (rl,fl) s n (j z) e for every e >= 0.             *)
(*   TWISTED_NORM_TUBE_CUBIC_NORM   n = 3: for some r > 0 a nonempty         *)
(*       twisted_norm_tube (rl,fl) s 3 (j z) r forces z to be a norm from    *)
(*       rl. (det(z^-1 N d) = z^-2 Nm(det d) is close to 1; the cube root    *)
(*       in the tube of the scalar matrix of that element (statements of     *)
(*       cbd_bad_root.ml) is central and fixed by s, so z^-2 Nm(det d) = c^3 *)
(*       with s(c) = c, and z = Nm(j(z) c / det d).)                         *)
(*   TWISTED_CONJ_COMPACT_PREIMAGE_REGULAR   compactness modulo tc(d) for    *)
(*       regular N d in every degree: for c compact there is a compact w     *)
(*       with x in tc(d) w whenever x^-1 d s(x) lies in c. (The proof of     *)
(*       GENERAL_LINEAR_GROUP_2_TWISTED_CONJ_COMPACT_PREIMAGE of             *)
(*       FLT/twistedtopology.ml, degree 2 there: the sigma-conjugacy class   *)
(*       of d is the fibre of (trace N, det N), hence closed, and the orbit  *)
(*       map is open: OPEN_MAP_TRANSITIVE_GROUP_ACTION.)                     *)
(*                                                                           *)
(* The theorems of cbd_bad_localpair.ml (the pair and its topology) and of   *)
(* cbd_bad_root.ml (the tube and the n-th root) are used. The general lemmas *)
(* form the first section.                                                   *)
(* No new definitions.                                                       *)
(* ========================================================================= *)

let cbd_bad_normclass_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_bad_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_localpair.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_root.ml";;
type_invention_error := true;;
let cbd_bad_normclass_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* Trace and determinant are invariant under conjugation in GL_N.            *)
let CBDALG_GL_CONJUGATE_TRACE_DET = prove
 (`!(r:A ring) (y:A^N^N) (z:A^N^N).
        y IN group_carrier(general_linear_group r) /\
        z IN group_carrier(general_linear_group r)
        ==> ring_matrix_trace r
              (group_mul (general_linear_group r)
                (group_inv (general_linear_group r) z)
                (group_mul (general_linear_group r) y z)) =
            ring_matrix_trace r y /\
            ring_matrix_det r
              (group_mul (general_linear_group r)
                (group_inv (general_linear_group r) z)
                (group_mul (general_linear_group r) y z)) =
            ring_matrix_det r y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?w:A^N^N. w IN group_carrier(general_linear_group r) /\
              z = group_inv (general_linear_group r) w`
  (X_CHOOSE_THEN `w:A^N^N` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THENL
   [EXISTS_TAC `group_inv (general_linear_group r) (z:A^N^N)` THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_INV] THEN
  UNDISCH_TAC `(y:A^N^N) IN group_carrier(general_linear_group r)` THEN
  UNDISCH_TAC `(w:A^N^N) IN group_carrier(general_linear_group r)` THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE; RING_MATRIX_DET_CONJUGATE]);;

(* Two elements of GL_2 of a field with the same trace and determinant, one  *)
(* of them regular (nonzero discriminant), are conjugate: both are conjugate *)
(* to the companion matrix of the characteristic polynomial. (The steps are  *)
(* the local lemmas of GENERAL_LINEAR_GROUP_2_NORM_FIBRE_TWISTED_CONJ in     *)
(* FLT/twistednorm.ml, which are not exported there.)                        *)
let CBDALG_GL2_REGULAR_CONJUGATE_TRACE_DET =
  let nf_comp = prove
   (`!(l:B ring) a b c d.
          field l /\ a IN ring_carrier l /\ b IN ring_carrier l /\
          c IN ring_carrier l /\ d IN ring_carrier l /\
          ~(ring_sub l (ring_pow l (ring_add l a d) 2)
              (ring_mul l (ring_of_num l 4)
                 (ring_sub l (ring_mul l a d) (ring_mul l b c))) = ring_0 l)
          ==> ?p. p IN group_carrier(general_linear_group l) /\
                  ring_matrix_mul l (ring_mat2 a b c d) p =
                  ring_matrix_mul l p
                   (ring_mat2 (ring_0 l)
                     (ring_neg l
                        (ring_sub l (ring_mul l a d) (ring_mul l b c)))
                     (ring_1 l) (ring_add l a d))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_mul l a d) (ring_mul l b c) IN ring_carrier (l:B ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    ASM_CASES_TAC `c:B = ring_0 l` THENL
     [ASM_CASES_TAC `b:B = ring_0 l` THENL
       [EXISTS_TAC `ring_mat2 (ring_1 l) (a:B) (ring_1 l) d`;
        EXISTS_TAC `ring_mat2 (ring_0 l) (b:B) (ring_1 l) d`];
      EXISTS_TAC `ring_mat2 (ring_1 l) (a:B) (ring_0 l) c`] THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2; FIELD_UNIT;
      RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; RING_0; RING_1; RING_NEG; RING_SUB;
      RING_MUL; RING_ADD; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
      RING_MUL_RID; RING_SUB_RZERO; RING_SUB_LZERO; RING_NEG_EQ_0;
      RING_SUB_EQ_0] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [RING_TAC;
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        free_in `ring_of_num (l:B ring) 4` (concl th))) THEN
      REWRITE_TAC[] THEN RING_TAC]) in
  let nf_grp = prove
   (`!(G:A group) m n p q.
       m IN group_carrier G /\ n IN group_carrier G /\
       p IN group_carrier G /\ q IN group_carrier G /\
       group_mul G (group_inv G p) (group_mul G m p) =
       group_mul G (group_inv G q) (group_mul G n q)
       ==> n = group_mul G
                (group_inv G (group_mul G p (group_inv G q)))
                (group_mul G m (group_mul G p (group_inv G q)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `n:A = group_mul G q
             (group_mul G (group_mul G (group_inv G p) (group_mul G m p))
                          (group_inv G q))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN GROUP_TAC; GROUP_TAC]) in
  let nf_conj = prove
   (`!(l:B ring) a b c d.
          field l /\ a IN ring_carrier l /\ b IN ring_carrier l /\
          c IN ring_carrier l /\ d IN ring_carrier l /\
          ~(ring_sub l (ring_pow l (ring_add l a d) 2)
              (ring_mul l (ring_of_num l 4)
                 (ring_sub l (ring_mul l a d) (ring_mul l b c))) = ring_0 l)
          ==> ?p. p IN group_carrier(general_linear_group l) /\
                  ring_matrix_mul l (ring_matrix_inv l p)
                    (ring_matrix_mul l (ring_mat2 a b c d) p) =
                  ring_mat2 (ring_0 l)
                     (ring_neg l
                        (ring_sub l (ring_mul l a d) (ring_mul l b c)))
                     (ring_1 l) (ring_add l a d)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `a:B`; `b:B`; `c:B`; `d:B`] nf_comp) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:B^2^2` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_mul l a d) (ring_mul l b c) IN ring_carrier (l:B ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix l (ring_mat2 (ring_0 l)
        (ring_neg l (ring_sub l (ring_mul l a d) (ring_mul l b c)))
        (ring_1 l) (ring_add l a d):B^2^2)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1; RING_NEG; RING_ADD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV; RING_MATRIX_MUL_LINV;
                 RING_MATRIX_MUL_LID]) in
  prove
   (`!(l:B ring) (m:B^2^2) (n:B^2^2).
        field l /\ m IN group_carrier(general_linear_group l) /\
        n IN group_carrier(general_linear_group l) /\
        ring_matrix_trace l n = ring_matrix_trace l m /\
        ring_matrix_det l n = ring_matrix_det l m /\
        gl2_regular_semisimple l m
        ==> ?x. x IN group_carrier(general_linear_group l) /\
                n = group_mul (general_linear_group l)
                      (group_inv (general_linear_group l) x)
                      (group_mul (general_linear_group l) m x)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[gl2_regular_semisimple] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `~(ring_sub l (ring_pow l (ring_matrix_trace l (m:B^2^2)) 2)
          (ring_mul l (ring_of_num l 4) (ring_matrix_det l m)) = ring_0 l)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:B^2^2.
        ring_matrix l z /\
        ~(ring_sub l (ring_pow l (ring_matrix_trace l z) 2)
            (ring_mul l (ring_of_num l 4) (ring_matrix_det l z)) = ring_0 l)
        ==> ?p. p IN group_carrier(general_linear_group l) /\
                ring_matrix_mul l (ring_matrix_inv l p)
                  (ring_matrix_mul l z p) =
                ring_mat2 (ring_0 l) (ring_neg l (ring_matrix_det l z))
                          (ring_1 l) (ring_matrix_trace l z)`
    (LABEL_TAC "c") THENL
     [X_GEN_TAC `z:B^2^2` THEN
      SUBST1_TAC(ISPEC `z:B^2^2` RING_MAT2_EXPAND) THEN
      SPEC_TAC(`(z:B^2^2)$2$2`,`d:B`) THEN SPEC_TAC(`(z:B^2^2)$2$1`,`c:B`) THEN
      SPEC_TAC(`(z:B^2^2)$1$2`,`b:B`) THEN SPEC_TAC(`(z:B^2^2)$1$1`,`a:B`) THEN
      REPEAT GEN_TAC THEN REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2] THEN
      DISCH_TAC THEN MATCH_MP_TAC nf_conj THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix l (m:B^2^2) /\ ring_matrix l (n:B^2^2)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(m:B^2^2) IN group_carrier(general_linear_group l)` THEN
      UNDISCH_TAC `(n:B^2^2) IN group_carrier(general_linear_group l)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "c" (fun th -> MP_TAC(SPEC `m:B^2^2` th) THEN
                               MP_TAC(SPEC `n:B^2^2` th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:B^2^2` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `p:B^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `group_mul (general_linear_group l) p
                 (group_inv (general_linear_group l) q):B^2^2` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    MATCH_MP_TAC nf_grp THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_REWRITE_TAC[]);;

(* Ring homomorphisms through ring expressions.                              *)
let CBDALG_HOM_CLAUSES = prove
 (`!(r:A ring) (r':B ring) (f:A->B).
        ring_homomorphism (r,r') f
        ==> f(ring_0 r) = ring_0 r' /\ f(ring_1 r) = ring_1 r' /\
            (!n. f(ring_of_num r n) = ring_of_num r' n) /\
            (!x. x IN ring_carrier r
                 ==> f(ring_neg r x) = ring_neg r' (f x)) /\
            (!x n. x IN ring_carrier r
                   ==> f(ring_pow r x n) = ring_pow r' (f x) n) /\
            (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> f(ring_add r x y) = ring_add r' (f x) (f y)) /\
            (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> f(ring_sub r x y) = ring_sub r' (f x) (f y)) /\
            (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> f(ring_mul r x y) = ring_mul r' (f x) (f y)) /\
            (!x. x IN ring_carrier r ==> f x IN ring_carrier r')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    ASM_MESON_TAC[RING_HOMOMORPHISM_1];
    ASM_MESON_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ASM_MESON_TAC[RING_HOMOMORPHISM_NEG];
    ASM_MESON_TAC[RING_HOMOMORPHISM_POW];
    ASM_MESON_TAC[RING_HOMOMORPHISM_ADD];
    ASM_MESON_TAC[RING_HOMOMORPHISM_SUB];
    ASM_MESON_TAC[RING_HOMOMORPHISM_MUL];
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[]]);;

(* The cube of a conjugate.                                                  *)
let CBDALG_GROUP_POW_3_CONJUGATE = prove
 (`!(G:A group) x a.
        x IN group_carrier G /\ a IN group_carrier G
        ==> group_pow G (group_mul G (group_inv G x) (group_mul G a x)) 3 =
            group_mul G (group_inv G x) (group_mul G (group_pow G a 3) x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `3 = SUC(SUC(SUC 0))`; group_pow] THEN
  GROUP_TAC);;

(* ========================================================================= *)
(* Norms and sigma-conjugacy classes of a cyclic pair.                       *)
(* ========================================================================= *)

(* The clauses for the homomorphism named by the assumption tm.              *)
let CBDALG_HOM_TAC (tm:term) : tactic =
  FIRST_ASSUM(fun th ->
    if aconv (concl th) tm
    then STRIP_ASSUME_TAC(MATCH_MP CBDALG_HOM_CLAUSES th)
    else failwith "CBDALG_HOM_TAC");;

(* ------------------------------------------------------------------------- *)
(* The facts about a cyclic pair that the proofs use, collected from the     *)
(* statements of cbd_bad_localpair.ml.                                       *)
(* ------------------------------------------------------------------------- *)

let CBDALG_PAIR_ALGEBRA = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num).
     local_cyclic_pair (rk,fk) (rl,fl) j s n
     ==> field rk /\ field rl /\ ring_char rk = 0 /\ ring_char rl = 0 /\
         ring_monomorphism (rk,rl) j /\ ring_homomorphism (rk,rl) j /\
         ring_homomorphism (rl,rl) s /\
         (!a. a IN ring_carrier rk ==> j a IN ring_carrier rl) /\
         (!x. x IN ring_carrier rl ==> s x IN ring_carrier rl) /\
         (!a. a IN ring_carrier rk ==> s(j a) = j a) /\
         (!x. x IN ring_carrier rl ==> ITER n s x = x) /\
         (!x. x IN ring_carrier rl /\ s x = x
              ==> ?a. a IN ring_carrier rk /\ x = j a) /\
         ~(!x. x IN ring_carrier rl ==> s x = x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_FIELDS) THEN
  SUBGOAL_THEN `ring_homomorphism (rk,rl) (j:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (rl,rl) (s:B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism rl (s:B->B)` THEN
    REWRITE_TAC[ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (rk,rl) (j:A->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    UNDISCH_TAC `ring_homomorphism (rl,rl) (s:B->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_iff(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[]]);;

let CBDALG_PAIR_GALOIS = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num).
     local_cyclic_pair (rk,fk) (rl,fl) j s n
     ==> finite_extension (rk,rl) j /\ galois_extension (rk,rl) j /\
         extension_degree (rk,rl) j = n /\
         s IN group_carrier(galois_group (rk,rl) j) /\
         subgroup_generated (galois_group (rk,rl) j) {s} =
         galois_group (rk,rl) j /\
         ~(s = I)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(!x:B. x IN ring_carrier rl ==> I x = x)` THEN
  REWRITE_TAC[I_THM]);;

let CBDALG_PAIR_GL = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num).
     local_cyclic_pair (rk,fk) (rl,fl) j s n
     ==> group_homomorphism
           (general_linear_group rl:(B^2^2)group,general_linear_group rl)
           (ring_matrix_map s) /\
         (!g:B^2^2. g IN group_carrier(general_linear_group rl)
                    ==> ring_matrix_map s g IN
                        group_carrier(general_linear_group rl)) /\
         (!g:B^2^2. g IN group_carrier(general_linear_group rl)
                    ==> ITER n (ring_matrix_map s) g = g) /\
         (!m (g:B^2^2).
                g IN group_carrier(general_linear_group rl)
                ==> sigma_norm_pow (general_linear_group rl)
                      (ring_matrix_map s) m g IN
                    group_carrier(general_linear_group rl))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_GL2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_REWRITE_TAC[]]);;

let CBDALG_PAIR_TOPOLOGY = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num).
     local_cyclic_pair (rk,fk) (rl,fl) j s n
     ==> local_field_absolute_value rl fl /\
         local_field rl /\ ring_automorphism rl s /\
         nonarchimedean_absolute_value rl fl /\
         absolute_value rl fl /\
         topological_ring rl (mtopology(absolute_value_metric rl fl)) /\
         hausdorff_space (mtopology(absolute_value_metric rl fl)) /\
         topological_group (general_linear_group rl:(B^2^2)group)
           (general_linear_topology rl
              (mtopology(absolute_value_metric rl fl))) /\
         hausdorff_space
           (general_linear_topology rl
              (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) /\
         locally_compact_space
           (general_linear_topology rl
              (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) /\
         second_countable
           (general_linear_topology rl
              (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) /\
         continuous_map
           (general_linear_topology rl
              (mtopology(absolute_value_metric rl fl)):(B^2^2)topology,
            general_linear_topology rl
              (mtopology(absolute_value_metric rl fl)))
           (ring_matrix_map s) /\
         (!x. x IN ring_carrier rl ==> fl(s x) = fl x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_FIELDS) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN ASSUME_TAC(el 13 (CONJUNCTS th))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_GL2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_ABSOLUTE_VALUES) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

(* ------------------------------------------------------------------------- *)
(* N1: the norm and sigma-conjugation.                                       *)
(* ------------------------------------------------------------------------- *)

let TWISTED_NORM_SIGMA_CONJ = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
       (d:B^2^2) (x:B^2^2). local_cyclic_pair (rk,fk) (rl,fl) j s n /\ d IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\ x IN
       group_carrier(general_linear_group rl:(B^2^2)group)
   ==> sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d) IN group_carrier(general_linear_group
       rl:(B^2^2)group) /\ sigma_norm_pow (general_linear_group
       rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n (group_mul
       (general_linear_group rl:(B^2^2)group) (group_inv (general_linear_group
       rl:(B^2^2)group) (x)) (group_mul (general_linear_group rl:(B^2^2)group)
       (d) ((ring_matrix_map s:B^2^2->B^2^2) (x)))) = group_mul
       (general_linear_group rl:(B^2^2)group) (group_inv (general_linear_group
       rl:(B^2^2)group) (x)) (group_mul (general_linear_group rl:(B^2^2)group)
       (sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d)) (x)) /\ (ring_matrix_map s:B^2^2->B^2^2)
       (sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d)) = group_mul (general_linear_group
       rl:(B^2^2)group) (group_inv (general_linear_group rl:(B^2^2)group) (d))
       (group_mul (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       n (d)) (d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_GL) THEN
  ASM_SIMP_TAC[SIGMA_NORM_POW_SIGMA_CONJ] THEN
  MP_TAC(ISPECL [`general_linear_group rl:(B^2^2)group`;
                 `ring_matrix_map (s:B->B):B^2^2->B^2^2`; `n:num`;
                 `d:B^2^2`] SIGMA_NORM_POW_COMMUTE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Trace and determinant of the norm lie in the small field.                 *)
(* ------------------------------------------------------------------------- *)

let TWISTED_NORM_TRACE_DET = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
       (d:B^2^2). local_cyclic_pair (rk,fk) (rl,fl) j s n /\ d IN
       group_carrier(general_linear_group rl:(B^2^2)group)
   ==> ?a b. a IN ring_carrier rk /\ ring_unit rk b /\ ring_matrix_trace rl
       (sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d)) = j a /\ ring_matrix_det rl (sigma_norm_pow
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       n (d)) = j b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `n:num`; `d:B^2^2`; `d:B^2^2`]
    TWISTED_NORM_SIGMA_CONJ) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `g:B^2^2 = sigma_norm_pow (general_linear_group rl)
                (ring_matrix_map (s:B->B)) n d` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `ring_matrix rl (g:B^2^2) /\ ring_unit rl (ring_matrix_det rl g)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(g:B^2^2) IN group_carrier(general_linear_group rl)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:B->B)(ring_matrix_trace rl (g:B^2^2)) = ring_matrix_trace rl g /\
    s(ring_matrix_det rl g) = ring_matrix_det rl g`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`; `g:B^2^2`]
      RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`; `g:B^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[CBDALG_GL_CONJUGATE_TRACE_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(?a. a IN ring_carrier rk /\
         ring_matrix_trace rl (g:B^2^2) = (j:A->B) a) /\
    (?b. b IN ring_carrier rk /\ ring_matrix_det rl (g:B^2^2) = (j:A->B) b)`
  MP_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ring_unit rl (ring_matrix_det rl (g:B^2^2))` THEN
  CBDALG_HOM_TAC `ring_homomorphism (rk,rl) (j:A->B)` THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* The norm is continuous.                                                   *)
(* ------------------------------------------------------------------------- *)

let TWISTED_NORM_CONTINUOUS = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
       (n:num). local_cyclic_pair (rk,fk) (rl,fl) j s n
   ==> continuous_map ((general_linear_topology rl
       (mtopology(absolute_value_metric rl
       fl)):(B^2^2)topology),(general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)) (\d.
       sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_TOPOLOGY) THEN
  SPEC_TAC(`n:num`,`m:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[sigma_norm_pow] THENL
   [REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                GROUP_ID];
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID] THEN
    SUBGOAL_THEN
     `(\d:B^2^2. ring_matrix_map (s:B->B)
                  (sigma_norm_pow (general_linear_group rl)
                     (ring_matrix_map s) m d):B^2^2) =
      ring_matrix_map s o
      (\d. sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) m d)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `general_linear_topology rl
                 (mtopology(absolute_value_metric rl fl)):(B^2^2)topology` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* N2: the twisted centralizer at a regular norm is commutative.             *)
(* ------------------------------------------------------------------------- *)

(* An element of the twisted centralizer of d commutes with the norm of d    *)
(* (any group, any s of period n).                                           *)
let CBDALG_TWISTED_CENTRALIZER_NORM_COMMUTE = prove
 (`!(G:A group) (s:A->A) (n:num) (d:A) (x:A).
        group_homomorphism (G,G) s /\
        (!g. g IN group_carrier G ==> ITER n s g = g) /\
        d IN group_carrier G /\ x IN twisted_centralizer G s d
        ==> group_mul G x (sigma_norm_pow G s n d) =
            group_mul G (sigma_norm_pow G s n d) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[twisted_centralizer; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!y:A. y IN group_carrier G ==> s y IN group_carrier G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sigma_norm_pow G s n (d:A) IN group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `n:num`; `group_inv G (x:A)`;
                 `d:A`] SIGMA_NORM_POW_SIGMA_CONJ) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN
  SUBGOAL_THEN
   `group_mul G x (group_mul G d ((s:A->A) (group_inv G x))) = d`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th]) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV];
    ALL_TAC] THEN
  ABBREV_TAC `m:A = sigma_norm_pow G s n d` THEN GROUP_TAC);;

let TWISTED_CENTRALIZER_REGULAR_ABELIAN = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
       (d:B^2^2) (x:B^2^2) (y:B^2^2). local_cyclic_pair (rk,fk) (rl,fl) j s n
       /\ d IN group_carrier(general_linear_group rl:(B^2^2)group) /\
       gl2_regular_semisimple rl (sigma_norm_pow (general_linear_group
       rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n (d)) /\ x IN
       twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (d) /\ y IN twisted_centralizer
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       (d)
   ==> group_mul (general_linear_group rl:(B^2^2)group) x y = group_mul
       (general_linear_group rl:(B^2^2)group) y x /\ group_mul
       (general_linear_group rl:(B^2^2)group) x (sigma_norm_pow
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       n (d)) = group_mul (general_linear_group rl:(B^2^2)group)
       (sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_GL) THEN
  SUBGOAL_THEN
   `!t:B^2^2.
        t IN twisted_centralizer (general_linear_group rl)
               (ring_matrix_map (s:B->B)) d
        ==> t IN group_carrier(general_linear_group rl) /\
            group_mul (general_linear_group rl) t
              (sigma_norm_pow (general_linear_group rl)
                 (ring_matrix_map s) n d) =
            group_mul (general_linear_group rl)
              (sigma_norm_pow (general_linear_group rl)
                 (ring_matrix_map s) n d) t`
  (fun th -> MP_TAC(SPEC `y:B^2^2` th) THEN MP_TAC(SPEC `x:B^2^2` th)) THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [POP_ASSUM MP_TAC THEN SIMP_TAC[twisted_centralizer; IN_ELIM_THM];
      MATCH_MP_TAC CBDALG_TWISTED_CENTRALIZER_NORM_COMMUTE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
  EXISTS_TAC `sigma_norm_pow (general_linear_group rl)
                (ring_matrix_map (s:B->B)) n (d:B^2^2)` THEN
  ASM_SIMP_TAC[GSYM gl2_regular_semisimple] THEN
  ASM_REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
  CONJ_TAC THEN X_GEN_TAC `w:B^2^2` THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* N4 and N3: the norm is injective on sigma-conjugacy classes.              *)
(* ------------------------------------------------------------------------- *)

let TWISTED_NORM_EQ_SIGMA_CONJ = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
       (d1:B^2^2) (d2:B^2^2). local_cyclic_pair (rk,fk) (rl,fl) j s n /\ d1 IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\ d2 IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\ sigma_norm_pow
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       n (d1) = sigma_norm_pow (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) n (d2)
   ==> is_sigma_conj rl s d1 d2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_GALOIS) THEN
  REWRITE_TAC[is_sigma_conj;
              CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  MP_TAC(ISPECL [`j:A->B`; `rk:A ring`; `rl:B ring`; `s:B->B`; `d1:B^2^2`;
                 `d2:B^2^2`]
    GENERAL_LINEAR_GROUP_2_SIGMA_NORM_POW_EQ_TWISTED_CONJ) THEN
  ASM_REWRITE_TAC[]);;

(* Sigma-conjugacy in the form of the norm theorems: d2 = x^-1 d1 s(x).      *)
let CBDALG_IS_SIGMA_CONJ = prove
 (`!(l:B ring) (sg:B->B) (d1:B^2^2) (d2:B^2^2).
        ring_homomorphism (l,l) sg /\
        d1 IN group_carrier(general_linear_group l)
        ==> (is_sigma_conj l sg d1 d2 <=>
             ?x. x IN group_carrier(general_linear_group l) /\
                 d2 = group_mul (general_linear_group l)
                        (group_inv (general_linear_group l) x)
                        (group_mul (general_linear_group l) d1
                           (ring_matrix_map sg x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[is_sigma_conj] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group l:(B^2^2)group,general_linear_group l)
     (ring_matrix_map (sg:B->B))`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC(GSYM GROUP_MUL_ASSOC) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

let TWISTED_NORM_REGULAR_SIGMA_CONJ = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
       (d1:B^2^2) (d2:B^2^2). local_cyclic_pair (rk,fk) (rl,fl) j s n /\ d1 IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\ d2 IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\
       gl2_regular_semisimple rl (sigma_norm_pow (general_linear_group
       rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n (d1)) /\
       ring_matrix_trace rl (sigma_norm_pow (general_linear_group
       rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n (d2)) =
       ring_matrix_trace rl (sigma_norm_pow (general_linear_group
       rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n (d1)) /\
       ring_matrix_det rl (sigma_norm_pow (general_linear_group
       rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n (d2)) =
       ring_matrix_det rl (sigma_norm_pow (general_linear_group
       rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n (d1))
   ==> is_sigma_conj rl s d1 d2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_GL) THEN
  MP_TAC(ISPECL
   [`rl:B ring`;
    `sigma_norm_pow (general_linear_group rl) (ring_matrix_map (s:B->B)) n
       (d1:B^2^2)`;
    `sigma_norm_pow (general_linear_group rl) (ring_matrix_map (s:B->B)) n
       (d2:B^2^2)`] CBDALG_GL2_REGULAR_CONJUGATE_TRACE_DET) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:B^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_map (s:B->B) (p:B^2^2) IN
    group_carrier(general_linear_group rl)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group rl)
      (group_inv (general_linear_group rl) (p:B^2^2))
      (group_mul (general_linear_group rl) (d1:B^2^2)
         (ring_matrix_map (s:B->B) p)) IN
    group_carrier(general_linear_group rl)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `n:num`;
                 `group_mul (general_linear_group rl)
                    (group_inv (general_linear_group rl) (p:B^2^2))
                    (group_mul (general_linear_group rl) (d1:B^2^2)
                       (ring_matrix_map (s:B->B) p))`;
                 `d2:B^2^2`] TWISTED_NORM_EQ_SIGMA_CONJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `n:num`; `d1:B^2^2`; `p:B^2^2`]
      TWISTED_NORM_SIGMA_CONJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CBDALG_IS_SIGMA_CONJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  EXISTS_TAC `group_mul (general_linear_group rl) (p:B^2^2) m` THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  SUBGOAL_THEN
   `ring_matrix_map (s:B->B) (m:B^2^2) IN
    group_carrier(general_linear_group rl) /\
    ring_matrix_map s (group_mul (general_linear_group rl) p m) =
    group_mul (general_linear_group rl)
      (ring_matrix_map s p) (ring_matrix_map s m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `group_homomorphism
       (general_linear_group rl:(B^2^2)group,general_linear_group rl)
       (ring_matrix_map (s:B->B))` THEN
    REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* N5: a singular norm has characteristic polynomial (X - z)^2, z in rk.     *)
(* ------------------------------------------------------------------------- *)

(* The numerals 2 and 4 of a ring: FIELD_TAC divides by integers only under  *)
(* hypotheses ~(ring_char f divides n); so the field lemmas with numerals    *)
(* are stated with a variable for 2 or with these hypotheses for 2 and 4.    *)
let CBDALG_RING_OF_NUM_4 = prove
 (`!r:A ring. ring_of_num r 4 =
              ring_mul r (ring_of_num r 2) (ring_of_num r 2)`,
  GEN_TAC THEN REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CBDALG_RING_CHAR0_NOT_DIVIDES = prove
 (`!r:A ring. ring_char r = 0
              ==> ~(ring_char r divides 2) /\ ~(ring_char r divides 4)`,
  SIMP_TAC[DIVIDES_ZERO] THEN CONV_TAC NUM_REDUCE_CONV);;

let CBDALG_FIELD_HALF = prove
 (`!f a b two:A.
        field f /\ two IN ring_carrier f /\ ~(two = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ring_sub f (ring_pow f a 2) (ring_mul f (ring_mul f two two) b) =
        ring_0 f
        ==> ring_mul f two (ring_mul f a (ring_inv f two)) = a /\
            ring_pow f (ring_mul f a (ring_inv f two)) 2 = b`,
  FIELD_TAC);;

let CBDALG_FIELD_SCALAR_NORMALIZE = prove
 (`!f w two:A.
        field f /\ w IN ring_carrier f /\ two IN ring_carrier f /\
        ~(w = ring_0 f)
        ==> ring_mul f (ring_inv f w) (ring_mul f two w) = two /\
            ring_mul f (ring_pow f (ring_inv f w) 2) (ring_pow f w 2) =
            ring_1 f`,
  FIELD_TAC);;

let CBDALG_RING_ONE_SUB_TWO_ADD_ONE = prove
 (`!r:A ring.
        ring_add r (ring_sub r (ring_1 r) (ring_of_num r 2)) (ring_1 r) =
        ring_0 r`,
  GEN_TAC THEN RING_TAC);;

(* If g in GL_2 of a field with an absolute value has characteristic         *)
(* polynomial (X - w)^2, then w^-1 g lies in every tube around 1.            *)
let CBDALG_UNIPOTENT_TUBE_SCALAR_NORMALIZED = prove
 (`!(l:B ring) (f:B->real) (g:B^2^2) w e.
        field l /\ absolute_value l f /\
        g IN group_carrier(general_linear_group l) /\
        w IN ring_carrier l /\ ~(w = ring_0 l) /\
        ring_matrix_trace l g = ring_mul l (ring_of_num l 2) w /\
        ring_matrix_det l g = ring_pow l w 2 /\
        &0 <= e
        ==> ring_matrix_mul l (ring_matrix_scalar l (ring_inv l w)) g IN
            gl2_unipotent_tube (l,f) e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[gl2_unipotent_tube; IN_ELIM_THM] THEN
  SUBGOAL_THEN `ring_matrix l (g:B^2^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l (w:B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (w:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_SCALAR_MUL;
               DIMINDEX_2] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B`; `ring_of_num l 2:B`]
    CBDALG_FIELD_SCALAR_NORMALIZE) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[RING_SUB_REFL; RING_OF_NUM; CBDALG_RING_ONE_SUB_TWO_ADD_ONE] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_POW_LE] THEN
  MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP; RING_UNIT_INV]);;

let TWISTED_NORM_SINGULAR_SCALAR = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
       (d:B^2^2). local_cyclic_pair (rk,fk) (rl,fl) j s n /\ d IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\
       ~(gl2_regular_semisimple rl (sigma_norm_pow (general_linear_group
       rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n (d)))
   ==> ?z. ring_unit rk z /\ ring_matrix_trace rl (sigma_norm_pow
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       n (d)) = j(ring_mul rk (ring_of_num rk 2) z) /\ ring_matrix_det rl
       (sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d)) = j(ring_pow rk z 2) /\ !e. &0 <= e
   ==> d IN twisted_norm_tube (rl,fl) s n (j z) (e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_GL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_TOPOLOGY) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `n:num`; `d:B^2^2`]
    TWISTED_NORM_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group rl) (ring_matrix_map (s:B->B)) n
      (d:B^2^2) IN group_carrier(general_linear_group rl)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `g:B^2^2 = sigma_norm_pow (general_linear_group rl)
                (ring_matrix_map (s:B->B)) n d` THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier rk /\ ~(b = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rk (b:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num rk 2:A = ring_0 rk)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char (rk:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `e:A = ring_sub rk (ring_pow rk a 2)
            (ring_mul rk (ring_of_num rk 4) b)` THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier rk` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `e:A = ring_0 rk` ASSUME_TAC THENL
   [UNDISCH_TAC `~gl2_regular_semisimple rl (g:B^2^2)` THEN
    ASM_REWRITE_TAC[gl2_regular_semisimple] THEN
    CBDALG_HOM_TAC `ring_homomorphism (rk,rl) (j:A->B)` THEN
    SUBGOAL_THEN
     `ring_sub rl (ring_pow rl ((j:A->B) a) 2)
        (ring_mul rl (ring_of_num rl 4) (j b)) = j(e:A)`
    SUBST1_TAC THENL
     [EXPAND_TAC "e" THEN ASM_SIMP_TAC[RING_POW; RING_MUL; RING_OF_NUM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `e:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `a:A`; `b:A`; `ring_of_num rk 2:A`]
    CBDALG_FIELD_HALF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM; GSYM CBDALG_RING_OF_NUM_4]; ALL_TAC] THEN
  ABBREV_TAC `z:A = ring_mul rk a (ring_inv rk (ring_of_num rk 2))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier rk` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_MUL; RING_INV; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z:A = ring_0 rk)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rk:A ring`; `z:A`; `2`] FIELD_POW_EQ_0) THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  REWRITE_TAC[twisted_norm_tube; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CBDALG_UNIPOTENT_TUBE_SCALAR_NORMALIZED THEN
  ASM_REWRITE_TAC[] THEN
  CBDALG_HOM_TAC `ring_homomorphism (rk,rl) (j:A->B)` THEN
  UNDISCH_THEN `ring_mul rk (ring_of_num rk 2) z:A = a`
   (SUBST1_TAC o SYM) THEN
  UNDISCH_THEN `ring_pow rk (z:A) 2 = b` (SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_OF_NUM] THEN
  MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `z:A`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Compactness modulo the twisted centralizer: the generic statement for a   *)
(* closed twisted conjugacy class (the proof of FLT/twistedtopology.ml,      *)
(* whose steps are local lemmas of GENERAL_LINEAR_GROUP_2_TWISTED_CONJ_      *)
(* COMPACT_PREIMAGE there), and the case of a regular norm in every degree.  *)
(* ------------------------------------------------------------------------- *)

let CBDALG_TWISTED_CONJ_COMPACT_PREIMAGE_CLOSED_ORBIT =
  let t5_sigc = prove
   (`!(top:A topology).
          hausdorff_space top /\ locally_compact_space top /\
          second_countable top
          ==> ?c. COUNTABLE c /\ (!k. k IN c ==> compact_in top k) /\
                  UNIONS c = topspace top`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `b:(A->bool)->bool` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [second_countable]) THEN
    EXISTS_TAC `IMAGE (\v. top closure_of v)
      {v:A->bool | v IN b /\ compact_in top (top closure_of v)}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
      EXISTS_TAC `b:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE; CLOSURE_OF_SUBSET_TOPSPACE];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o
      GEN_REWRITE_RULE I [locally_compact_space]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
     (X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:A->bool`; `x:A`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `top closure_of (v:A->bool) SUBSET k` ASSUME_TAC THENL
     [MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
      ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `k:A->bool` THEN
      ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF];
      ASM_MESON_TAC[CLOSURE_OF_SUBSET; OPEN_IN_SUBSET; SUBSET]]) in
  let t5_open = prove
   (`!(G:A group) (tg:A topology) (s:A->A) (d:A).
          topological_group G tg /\ hausdorff_space tg /\
          locally_compact_space tg /\ second_countable tg /\
          group_homomorphism(G,G) s /\ continuous_map (tg,tg) s /\
          d IN group_carrier G /\
          closed_in tg (IMAGE (\x. group_mul G (group_mul G (group_inv G x) d)
              (s x))
                         (group_carrier G))
          ==> open_map
               (tg,subtopology tg
                     (IMAGE (\x. group_mul G (group_mul G (group_inv G x) d) (s
                         x))
                           (group_carrier G)))
               (\g. group_mul G (group_mul G g d) (group_inv G (s g)))`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `orb = IMAGE (\x. group_mul G (group_mul G (group_inv G x) d)
        ((s:A->A) x))
                       (group_carrier G)` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [topological_group]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    SUBGOAL_THEN `(d:A) IN orb` ASSUME_TAC THENL
     [EXPAND_TAC "orb" THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `group_id G:A` THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology tg (subtopology tg orb),subtopology tg orb)
        (\z. group_mul G (group_mul G (FST z) (SND z))
                         (group_inv G ((s:A->A) (FST z))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
          ASM_REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
          MP_TAC(ISPECL [`tg:A topology`; `subtopology tg (orb:A->bool)`]
            CONTINUOUS_MAP_SND) THEN
          SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY];
          MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `(\z:A#A. (s:A->A) (FST z)) = s o FST` SUBST1_TAC THENL
           [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
          MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
          EXISTS_TAC `tg:A topology` THEN
          ASM_REWRITE_TAC[CONTINUOUS_MAP_FST]];
        REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY; SUBSET;
                    FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_INTER;
                    FST; SND] THEN
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY X_GEN_TAC [`g:A`; `e:A`] THEN STRIP_TAC THEN
        UNDISCH_TAC `(e:A) IN orb` THEN EXPAND_TAC "orb" THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `x:A`
          (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
        EXISTS_TAC `group_mul G x (group_inv G g):A` THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_MUL; GROUP_INV_INV;
                     GROUP_MUL_ASSOC] THEN
        MATCH_MP_TAC(GSYM GROUP_MUL_ASSOC) THEN
        ASM_SMT_TAC[GROUP_MUL; GROUP_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN topspace (subtopology tg orb)
          ==> ?g. g IN group_carrier G /\
                  group_mul G (group_mul G g d) (group_inv G ((s:A->A) g)) = y`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:A` THEN REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
      EXPAND_TAC "orb" THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
      EXISTS_TAC `group_inv G x:A` THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g h e. g IN group_carrier G /\ h IN group_carrier G /\
              e IN topspace (subtopology tg orb)
              ==> group_mul G (group_mul G (group_mul G g h) e)
                    (group_inv G ((s:A->A) (group_mul G g h))) =
                  group_mul G
                    (group_mul G g
                      (group_mul G (group_mul G h e) (group_inv G (s h))))
                    (group_inv G (s g))`
    ASSUME_TAC THENL
     [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(s:A->A) g IN group_carrier G /\ s h IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `group_inv G ((s:A->A) g) IN group_carrier G /\
                    group_inv G (s h) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV_MUL] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:A group`; `tg:A topology`; `subtopology tg (orb:A->bool)`;
      `\g e:A. group_mul G (group_mul G g e) (group_inv G ((s:A->A) g))`;
      `d:A`]
      OPEN_MAP_TRANSITIVE_GROUP_ACTION) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC t5_sigc THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ASM_SIMP_TAC[HAUSDORFF_SPACE_SUBTOPOLOGY;
        LOCALLY_COMPACT_SPACE_CLOSED_SUBSET;
      TOPSPACE_SUBTOPOLOGY; IN_INTER; GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID;
      GROUP_MUL_RID]) in
  let t5_grp = prove
   (`!(G:A group) a b c e f.
          a IN group_carrier G /\ b IN group_carrier G /\
          c IN group_carrier G /\ e IN group_carrier G /\
          f IN group_carrier G /\
          group_mul G (group_mul G (group_inv G a) b) c =
          group_mul G (group_mul G e b) (group_inv G f)
          ==> group_mul G (group_mul G (group_inv G (group_mul G a e)) b)
                (group_mul G c f) = b`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
    GROUP_TAC) in
  let t5_abs = prove
   (`!(G:A group) (tg:A topology) (s:A->A) (d:A) (S:A->bool).
          topological_group G tg /\ hausdorff_space tg /\
          locally_compact_space tg /\ second_countable tg /\
          group_homomorphism(G,G) s /\ continuous_map (tg,tg) s /\
          d IN group_carrier G /\
          closed_in tg
           (IMAGE (\x. group_mul G (group_mul G (group_inv G x) d) (s x))
                  (group_carrier G)) /\
          compact_in tg S
          ==> ?W. compact_in tg W /\
                  !x. x IN group_carrier G /\
                      group_mul G (group_mul G (group_inv G x) d) (s x) IN S
                      ==> ?t w. t IN group_carrier G /\
                                group_mul G (group_mul G (group_inv G t) d)
                                  (s t) = d /\
                                w IN W /\ x = group_mul G t w`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `orb = IMAGE (\x. group_mul G (group_mul G (group_inv G x) d)
                                   ((s:A->A) x)) (group_carrier G)` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [topological_group]) THEN
    MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `s:A->A`; `d:A`] t5_open) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    FIRST_ASSUM(MP_TAC o SPEC `group_id G:A` o
      GEN_REWRITE_RULE I [locally_compact_space]) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
     (X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `compact_in (subtopology tg orb) (S INTER orb:A->bool)`
    MP_TAC THENL
     [ASM_SIMP_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET;
         COMPACT_INTER_CLOSED_IN];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `IMAGE (\g. IMAGE (\y. group_mul G (group_mul G y d)
                              (group_inv G ((s:A->A) y)))
                       (left_coset G g u)) (group_carrier G)` o
      CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[open_map]) THEN
        MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `g:A`; `u:A->bool`]
          OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; UNIONS_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `y:A` THEN STRIP_TAC THEN
      UNDISCH_TAC `(y:A) IN orb` THEN EXPAND_TAC "orb" THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
      EXISTS_TAC `group_inv G x:A` THEN ASM_SIMP_TAC[GROUP_INV] THEN
      REWRITE_TAC[IN_IMAGE; LEFT_COSET_AS_IMAGE] THEN
      EXISTS_TAC `group_inv G x:A` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
        EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_INV]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_FINITE_SUBSET_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `fs:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cov")))) THEN
    EXISTS_TAC `UNIONS (IMAGE (\g. IMAGE (\z. group_inv G (group_mul G g z)) k)
                       (fs:A->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_UNIONS THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `tg:A topology` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    REMOVE_THEN "cov" (MP_TAC o SPEC
      `group_mul G (group_mul G (group_inv G x) d) ((s:A->A) x)` o
      REWRITE_RULE[SUBSET]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_INTER] THEN EXPAND_TAC "orb" THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM; IN_IMAGE; LEFT_COSET_AS_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))))
            THEN
    SUBGOAL_THEN `(g:A) IN group_carrier G /\ (z:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`group_mul G x (group_mul G g z):A`;
                          `group_inv G (group_mul G g z):A`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL];
      SUBGOAL_THEN
       `(s:A->A) (group_mul G x (group_mul G g z)) =
        group_mul G (s x) (s (group_mul G g z))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC t5_grp THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_MUL];
      REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM; IN_IMAGE] THEN
      EXISTS_TAC `g:A` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      GROUP_TAC]) in
  prove
   (`!(G:A group) (tg:A topology) (s:A->A) (d:A) (c:A->bool).
        topological_group G tg /\ hausdorff_space tg /\
        locally_compact_space tg /\ second_countable tg /\
        group_homomorphism(G,G) s /\ continuous_map (tg,tg) s /\
        d IN group_carrier G /\
        closed_in tg
         (IMAGE (\x. group_mul G (group_inv G x) (group_mul G d (s x)))
                (group_carrier G)) /\
        compact_in tg c
        ==> ?w. compact_in tg w /\
                !x. x IN group_carrier G /\
                    group_mul G (group_inv G x) (group_mul G d (s x)) IN c
                    ==> ?t y. t IN twisted_centralizer G s d /\ y IN w /\
                              x = group_mul G t y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    SUBGOAL_THEN
     `!x:A. x IN group_carrier G
            ==> group_mul G (group_mul G (group_inv G x) d) (s x) =
                group_mul G (group_inv G x) (group_mul G d (s x))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC(GSYM GROUP_MUL_ASSOC) THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `s:A->A`; `d:A`;
                   `c:A->bool`] t5_abs) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `IMAGE (\x:A. group_mul G (group_mul G (group_inv G x) d) (s x))
              (group_carrier G) =
        IMAGE (\x. group_mul G (group_inv G x) (group_mul G d (s x)))
              (group_carrier G)`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN u ==> (f:A->A) x = g x)
        ==> IMAGE f u = IMAGE g u`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "*"))) THEN
    EXISTS_TAC `w:A->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    REMOVE_THEN "*" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[twisted_centralizer; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(s:A->A) t IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `group_mul G (group_mul G (group_inv G t) d) ((s:A->A) t) = d` THEN
    GROUP_TAC);;

(* Trace and determinant are continuous on GL_2 of a topological ring.       *)
let CBDALG_CONTINUOUS_MAP_GL2_TRACE_DET = prove
 (`!(l:B ring) (top:B topology).
        topological_ring l top
        ==> continuous_map
              (general_linear_topology l top:(B^2^2)topology,top)
              (ring_matrix_trace l) /\
            continuous_map
              (general_linear_topology l top:(B^2^2)topology,top)
              (ring_matrix_det l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THENL
   [EXISTS_TAC `\m:B^2^2. ring_add l (m$1$1) (m$2$2)`;
    EXISTS_TAC `\m:B^2^2. ring_sub l (ring_mul l (m$1$1) (m$2$2))
                                     (ring_mul l (m$1$2) (m$2$1))`] THEN
  SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GENERAL_LINEAR_GROUP;
           IN_ELIM_THM; RING_MATRIX_TRACE_DET_2] THEN
  REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL) THEN
         ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; DIMINDEX_2; ARITH]);;

let TWISTED_CONJ_COMPACT_PREIMAGE_REGULAR = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
       (d:B^2^2) (c:B^2^2->bool). local_cyclic_pair (rk,fk) (rl,fl) j s n /\ d
       IN group_carrier(general_linear_group rl:(B^2^2)group) /\
       gl2_regular_semisimple rl (sigma_norm_pow (general_linear_group
       rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n (d)) /\ compact_in
       (general_linear_topology rl (mtopology(absolute_value_metric rl
       fl)):(B^2^2)topology) c
   ==> ?w. compact_in (general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) w /\ !x. x IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\ group_mul
       (general_linear_group rl:(B^2^2)group) (group_inv (general_linear_group
       rl:(B^2^2)group) (x)) (group_mul (general_linear_group rl:(B^2^2)group)
       (d) ((ring_matrix_map s:B^2^2->B^2^2) (x))) IN c
   ==> ?t y. t IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (d) /\ y IN w /\ x = group_mul
       (general_linear_group rl:(B^2^2)group) t y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_GL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_TOPOLOGY) THEN
  MATCH_MP_TAC CBDALG_TWISTED_CONJ_COMPACT_PREIMAGE_CLOSED_ORBIT THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `!top (u:B^2^2->bool) v. u = v /\ closed_in top v ==> closed_in top u`) THEN
  EXISTS_TAC
   `{e | e IN topspace(general_linear_topology rl
               (mtopology(absolute_value_metric rl fl))) /\
         (\e:B^2^2. ring_matrix_trace rl
            (sigma_norm_pow (general_linear_group rl)
               (ring_matrix_map s) n e)) e IN
         {ring_matrix_trace rl
            (sigma_norm_pow (general_linear_group rl)
               (ring_matrix_map s) n (d:B^2^2))}} INTER
    {e | e IN topspace(general_linear_topology rl
               (mtopology(absolute_value_metric rl fl))) /\
         (\e:B^2^2. ring_matrix_det rl
            (sigma_norm_pow (general_linear_group rl)
               (ring_matrix_map s) n e)) e IN
         {ring_matrix_det rl
            (sigma_norm_pow (general_linear_group rl)
               (ring_matrix_map s) n (d:B^2^2))}}` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `e:B^2^2` THEN
    REWRITE_TAC[IN_IMAGE; IN_INTER; IN_ELIM_THM; IN_SING;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:B^2^2`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                     `j:A->B`; `s:B->B`; `n:num`; `d:B^2^2`; `x:B^2^2`]
        TWISTED_NORM_SIGMA_CONJ) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; CBDALG_GL_CONJUGATE_TRACE_DET];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                     `j:A->B`; `s:B->B`; `n:num`; `d:B^2^2`; `e:B^2^2`]
        TWISTED_NORM_REGULAR_SIGMA_CONJ) THEN
      ASM_SIMP_TAC[CBDALG_IS_SIGMA_CONJ] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology rl
        (mtopology(absolute_value_metric rl fl)),
      mtopology(absolute_value_metric rl fl))
     (\e:B^2^2. ring_matrix_trace rl
        (sigma_norm_pow (general_linear_group rl)
           (ring_matrix_map (s:B->B)) n e)) /\
    continuous_map
     (general_linear_topology rl
        (mtopology(absolute_value_metric rl fl)),
      mtopology(absolute_value_metric rl fl))
     (\e:B^2^2. ring_matrix_det rl
        (sigma_norm_pow (general_linear_group rl)
           (ring_matrix_map (s:B->B)) n e))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rl:B ring`; `mtopology(absolute_value_metric rl fl):
                                 B topology`]
      CBDALG_CONTINUOUS_MAP_GL2_TRACE_DET) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `n:num`] TWISTED_NORM_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN
       `(\e:B^2^2. ring_matrix_trace rl
          (sigma_norm_pow (general_linear_group rl)
             (ring_matrix_map (s:B->B)) n e)) =
        ring_matrix_trace rl o
        (\e. sigma_norm_pow (general_linear_group rl)
               (ring_matrix_map s) n e)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC];
      SUBGOAL_THEN
       `(\e:B^2^2. ring_matrix_det rl
          (sigma_norm_pow (general_linear_group rl)
             (ring_matrix_map (s:B->B)) n e)) =
        ring_matrix_det rl o
        (\e. sigma_norm_pow (general_linear_group rl)
               (ring_matrix_map s) n e)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC]] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `general_linear_topology rl
                 (mtopology(absolute_value_metric rl fl)):(B^2^2)topology` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THEN
  MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `mtopology(absolute_value_metric rl fl):B topology` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CLOSED_IN_HAUSDORFF_SING THEN
  ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET]);;

(* ------------------------------------------------------------------------- *)
(* The norm of a cyclic pair of degree 2 or 3 as a product of conjugates.    *)
(* ------------------------------------------------------------------------- *)

let CBDALG_PAIR_NORM_2 = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) x.
     local_cyclic_pair (rk,fk) (rl,fl) j s 2 /\ x IN ring_carrier rl
     ==> j(algebra_norm (rk,rl) j x) = ring_mul rl x (s x) /\
         s(s x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_GALOIS) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `!x:B. x IN ring_carrier rl ==> ITER 2 s x = x` THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`; ITER]] THEN
  SUBGOAL_THEN `~(I:B->B = s)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `~(s:B->B = I)`)) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `rk:A ring`; `rl:B ring`; `x:B`]
    ALGEBRA_TRACE_NORM_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`j:A->B`; `rk:A ring`; `rl:B ring`; `s:B->B`]
    GALOIS_GROUP_QUADRATIC) THEN
  ASM_SIMP_TAC[GALOIS_IMP_SEPARABLE_EXTENSION] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`rl:B ring`; `\g:B->B. g(x:B)`; `I:B->B`; `s:B->B`]
    RING_PRODUCT_2) THEN
  ASM_SIMP_TAC[I_THM]);;

let CBDALG_PAIR_NORM_3 = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) x.
     local_cyclic_pair (rk,fk) (rl,fl) j s 3 /\ x IN ring_carrier rl
     ==> j(algebra_norm (rk,rl) j x) =
         ring_mul rl x (ring_mul rl (s x) (s(s x))) /\
         s(s(s x)) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_GALOIS) THEN
  SUBGOAL_THEN `!y:B. y IN ring_carrier rl ==> s(s(s y)) = y` ASSUME_TAC THENL
   [UNDISCH_TAC `!x:B. x IN ring_carrier rl ==> ITER 3 s x = x` THEN
    REWRITE_TAC[ARITH_RULE `3 = SUC(SUC(SUC 0))`; ITER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `~(!x:B. x IN ring_carrier rl ==> s x = x)` THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(I:B->B = s) /\ ~(I:B->B = s o s) /\ ~(s:B->B = s o s)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~((s:B->B) x0 = x0)`;
      `!y:B. y IN ring_carrier rl ==> s(s(s y)) = y`;
      `(x0:B) IN ring_carrier rl`] THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `rk:A ring`; `rl:B ring`; `x:B`]
    ALGEBRA_TRACE_NORM_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_carrier(galois_group (rk,rl) (j:A->B)) = {I, s, s o s}`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN CONJ_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; GALOIS_GROUP_I] THEN
      ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE];
      MP_TAC(ISPECL [`j:A->B`; `rk:A ring`; `rl:B ring`]
        GALOIS_EXTENSION_EQ_CARD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:B->B) x IN ring_carrier rl /\ s(s x) IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; o_THM; I_THM] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RID]);;

(* The determinant of the norm is the norm of the determinant (degree 3).    *)
let CBDALG_PAIR_DET_NORM_3 = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (d:B^2^2).
     local_cyclic_pair (rk,fk) (rl,fl) j s 3 /\
     d IN group_carrier(general_linear_group rl)
     ==> ring_matrix_det rl
           (sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) 3
              d) =
         j(algebra_norm (rk,rl) j (ring_matrix_det rl d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `ring_matrix_det rl (d:B^2^2)`]
    CBDALG_PAIR_NORM_3) THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_matrix rl (d:B^2^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:B^2^2. ring_matrix rl m
              ==> ring_matrix rl (ring_matrix_map (s:B->B) m) /\
                  ring_matrix_det rl (ring_matrix_map s m) =
                  s(ring_matrix_det rl m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:B^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `rl:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MATRIX_DET_MAP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CBDALG_HOM_TAC `ring_homomorphism (rl,rl) (s:B->B)` THEN
  REWRITE_TAC[ARITH_RULE `3 = SUC(SUC(SUC 0))`; sigma_norm_pow;
              GENERAL_LINEAR_GROUP] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_1;
               RING_MATRIX_DET_1; RING_MATRIX_DET; RING_MUL; RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* N6: in degree 3 a nonempty tube around z forces z to be a norm.           *)
(* ------------------------------------------------------------------------- *)

let CBDALG_RING_TUBE_IDENTITIES = prove
 (`!(r:A ring) v t.
        v IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_sub r (ring_add r v v) (ring_of_num r 2) =
            ring_mul r (ring_of_num r 2) (ring_sub r v (ring_1 r)) /\
            ring_add r (ring_sub r (ring_1 r) (ring_add r v v))
                       (ring_sub r (ring_mul r v v)
                                   (ring_mul r (ring_0 r) (ring_0 r))) =
            ring_pow r (ring_sub r v (ring_1 r)) 2 /\
            ring_sub r v (ring_1 r) =
            ring_add r (ring_sub r t (ring_of_num r 2))
                       (ring_add r (ring_sub r (ring_1 r) t) v)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let CBDALG_FIELD_CUBIC_NORM = prove
 (`!f w c d0 d1 d2:A.
        field f /\ w IN ring_carrier f /\ c IN ring_carrier f /\
        d0 IN ring_carrier f /\ d1 IN ring_carrier f /\
        d2 IN ring_carrier f /\
        ~(w = ring_0 f) /\ ~(d0 = ring_0 f) /\ ~(d1 = ring_0 f) /\
        ~(d2 = ring_0 f) /\
        ring_mul f c (ring_mul f c c) =
        ring_mul f (ring_pow f (ring_inv f w) 2)
                   (ring_mul f d0 (ring_mul f d1 d2))
        ==> ring_mul f (ring_mul f (ring_mul f w c) (ring_inv f d0))
              (ring_mul f (ring_mul f (ring_mul f w c) (ring_inv f d1))
                          (ring_mul f (ring_mul f w c) (ring_inv f d2))) =
            w`,
  FIELD_TAC);;

(* The scalar matrices in a tube.                                            *)
let CBDALG_SCALAR_IN_UNIPOTENT_TUBE = prove
 (`!(l:B ring) (f:B->real) v e.
        field l /\ nonarchimedean_absolute_value l f /\
        ring_unit l v /\ f(ring_sub l v (ring_1 l)) <= e
        ==> (ring_matrix_scalar l v:B^2^2) IN gl2_unipotent_tube (l,f) e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `(v:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[gl2_unipotent_tube; IN_ELIM_THM;
                  IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_0] THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B`; `v:B`] CBDALG_RING_TUBE_IDENTITIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL;
               RING_OF_NUM; RING_SUB; RING_1] THEN
  SUBGOAL_THEN `&0 <= (f:B->real) (ring_sub l v (ring_1 l))` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `l:B ring` THEN
    ASM_SIMP_TAC[RING_SUB; RING_1];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `&1 * (f:B->real) (ring_sub l v (ring_1 l))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[REAL_MUL_LID]];
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]]);;

let TWISTED_NORM_TUBE_CUBIC_NORM = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
       (n:num). local_cyclic_pair (rk,fk) (rl,fl) j s n /\ n = 3
   ==> ?r. &0 < r /\ !z (d:B^2^2). ring_unit rk z /\ d IN twisted_norm_tube
       (rl,fl) s n (j z) (r)
   ==> (?e. ring_unit rl e /\ algebra_norm (rk,rl) j e = z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_GL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_TOPOLOGY) THEN
  (* A radius r0 in the value group with 0 < r0 < |3|^2.                     *)
  MP_TAC(ISPEC `rl:B ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:B`) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `t:B`]
    LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier rl` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    MATCH_MP_TAC LOCAL_UNIFORMIZER_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `lam = (fl:B->real) (ring_of_num rl 3)` THEN
  SUBGOAL_THEN `&0 < lam /\ lam <= &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "lam" THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `rl:B ring` THEN
      ASM_REWRITE_TAC[RING_OF_NUM] THEN
      UNDISCH_TAC `ring_char (rl:B ring) = 0` THEN
      REWRITE_TAC[RING_CHAR_EQ_0] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC;
      MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `r0 = (fl:B->real) t * lam pow 2` THEN
  SUBGOAL_THEN `&0 < r0 /\ r0 < lam pow 2 /\ r0 < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r0" THEN
    SUBGOAL_THEN `&0 < lam pow 2 /\ lam pow 2 <= &1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT; REAL_POW_1_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
      TRANS_TAC REAL_LTE_TRANS `&1 * lam pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[REAL_MUL_LID]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?c:B. c IN ring_carrier rl /\ (fl:B->real) c = r0`
  ASSUME_TAC THENL
   [EXISTS_TAC `ring_mul rl t (ring_pow rl (ring_of_num rl 3) 2):B` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL;
                 RING_MUL; RING_POW; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `3`; `r0:real`]
    GL2_POWER_HOMEOMORPHISM_UNIPOTENT_TUBE) THEN
  ASM_REWRITE_TAC[ARITH_EQ; homeomorphic_maps] THEN
  DISCH_THEN(X_CHOOSE_THEN `rmap:B^2^2->B^2^2` STRIP_ASSUME_TAC) THEN
  (* The root of an element of the larger tube.                              *)
  SUBGOAL_THEN
   `!y:B^2^2.
        y IN gl2_unipotent_tube (rl,fl) (r0 * lam)
        ==> rmap y IN gl2_unipotent_tube (rl,fl) r0 /\
            group_pow (general_linear_group rl) (rmap y) 3 = y`
  (LABEL_TAC "root") THENL
   [X_GEN_TAC `y:B^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:B^2^2) IN
      topspace(subtopology
       (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
       (gl2_unipotent_tube (rl,fl) (r0 * lam)))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      UNDISCH_TAC `(y:B^2^2) IN gl2_unipotent_tube (rl,fl) (r0 * lam)` THEN
      SIMP_TAC[gl2_unipotent_tube; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:B^2^2` o CONJUNCT1 o
      GEN_REWRITE_RULE I [continuous_map] o
      check (fun th -> is_comb(concl th) &&
                       rand(concl th) = `rmap:B^2^2->B^2^2`)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER];
    ALL_TAC] THEN
  EXISTS_TAC `r0 * lam` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:A`; `d:B^2^2`] THEN
  REWRITE_TAC[twisted_norm_tube; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ABBREV_TAC `w:B = (j:A->B) z` THEN
  SUBGOAL_THEN `ring_unit rl (w:B)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `rk:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier rl /\ ~(w = ring_0 rl)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rl (w:B)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC
   `m:B^2^2 = sigma_norm_pow (general_linear_group rl)
                (ring_matrix_map (s:B->B)) 3 d` THEN
  SUBGOAL_THEN `(m:B^2^2) IN group_carrier(general_linear_group rl)`
  ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix rl (m:B^2^2) /\ ring_matrix rl (d:B^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  ABBREV_TAC `dl:B = ring_matrix_det rl (d:B^2^2)` THEN
  SUBGOAL_THEN `ring_unit rl (dl:B)` ASSUME_TAC THENL
   [EXPAND_TAC "dl" THEN
    UNDISCH_TAC `(d:B^2^2) IN group_carrier(general_linear_group rl)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit rl ((s:B->B) dl) /\ ring_unit rl (s(s dl))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`]
      RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(dl:B) IN ring_carrier rl /\ (s:B->B) dl IN ring_carrier rl /\
    s(s dl) IN ring_carrier rl /\
    ~(dl = ring_0 rl) /\ ~(s dl = ring_0 rl) /\ ~(s(s dl) = ring_0 rl)`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (fun th -> can (term_match [] `ring_unit (r:B ring) x`)
                     (concl th)))) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det rl (m:B^2^2) =
    ring_mul rl dl (ring_mul rl ((s:B->B) dl) (s(s dl)))`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "dl"] THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `d:B^2^2`] CBDALG_PAIR_DET_NORM_3) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `ring_matrix_det rl (d:B^2^2)`]
      CBDALG_PAIR_NORM_3) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_DET]; SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `g:B^2^2 =
    ring_matrix_mul rl (ring_matrix_scalar rl (ring_inv rl (w:B))) m` THEN
  REWRITE_TAC[gl2_unipotent_tube; IN_ELIM_THM] THEN STRIP_TAC THEN
  ABBREV_TAC `v:B = ring_matrix_det rl (g:B^2^2)` THEN
  SUBGOAL_THEN `ring_unit rl (v:B)` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    UNDISCH_TAC `(g:B^2^2) IN group_carrier(general_linear_group rl)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B) IN ring_carrier rl` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul rl (ring_pow rl (ring_inv rl w) 2)
      (ring_mul rl dl (ring_mul rl ((s:B->B) dl) (s(s dl)))) = v:B`
  (LABEL_TAC "v") THENL
   [MAP_EVERY EXPAND_TAC ["v"; "g"] THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_MUL; RING_INV; DIMINDEX_2];
    ALL_TAC] THEN
  (* v is fixed by s and close to 1.                                         *)
  SUBGOAL_THEN `(s:B->B) v = v` ASSUME_TAC THENL
   [REMOVE_THEN "v" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `dl:B`] CBDALG_PAIR_NORM_3) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`]
      RING_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:B`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(s:B->B) w = w` SUBST1_TAC THENL
     [EXPAND_TAC "w" THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    CBDALG_HOM_TAC `ring_homomorphism (rl,rl) (s:B->B)` THEN
    CBDALG_HOM_TAC `ring_homomorphism (rk,rl) (j:A->B)` THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fl:B->real) (ring_sub rl v (ring_1 rl)) <= r0 * lam`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rl:B ring`; `v:B`; `ring_matrix_trace rl (g:B^2^2)`]
      CBDALG_RING_TUBE_IDENTITIES) THEN
    ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_1; RING_OF_NUM;
                   RING_MATRIX_TRACE_IN_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a <= r /\ b <= r ==> x <= max a b ==> x <= r`) THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(r0 * lam) pow 2` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      TRANS_TAC REAL_LE_TRANS `&1 * &1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  (* The root of the scalar matrix v is central and fixed by s.              *)
  ABBREV_TAC `sv:B^2^2 = ring_matrix_scalar rl (v:B)` THEN
  SUBGOAL_THEN `(sv:B^2^2) IN gl2_unipotent_tube (rl,fl) (r0 * lam)`
  ASSUME_TAC THENL
   [EXPAND_TAC "sv" THEN MATCH_MP_TAC CBDALG_SCALAR_IN_UNIPOTENT_TUBE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sv:B^2^2) IN group_carrier(general_linear_group rl)`
  ASSUME_TAC THENL
   [EXPAND_TAC "sv" THEN ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
    ALL_TAC] THEN
  USE_THEN "root" (MP_TAC o SPEC `sv:B^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `rt:B^2^2 = (rmap:B^2^2->B^2^2) sv` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(rt:B^2^2) IN group_carrier(general_linear_group rl)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(rt:B^2^2) IN gl2_unipotent_tube (rl,fl) r0` THEN
    SIMP_TAC[gl2_unipotent_tube; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `r0:real`]
    GL2_UNIPOTENT_TUBE_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "conj")
   (CONJUNCTS_THEN2 (LABEL_TAC "aut") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!y:B^2^2.
        y IN gl2_unipotent_tube (rl,fl) r0 /\
        group_pow (general_linear_group rl) y 3 = sv
        ==> y = rt`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `3`; `r0:real`; `y:B^2^2`;
                   `rt:B^2^2`] GL2_POWER_INJECTIVE_UNIPOTENT_TUBE) THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rt:B^2^2) IN
    group_centralizer (general_linear_group rl)
      (group_carrier(general_linear_group rl))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B^2^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group rl)
        (group_inv (general_linear_group rl) (x:B^2^2))
        (group_mul (general_linear_group rl) rt x) = rt`
    MP_TAC THENL
     [REMOVE_THEN "inj" MATCH_MP_TAC THEN CONJ_TAC THENL
       [REMOVE_THEN "conj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[CBDALG_GROUP_POW_3_CONJUGATE] THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group rl) (sv:B^2^2) x =
        group_mul (general_linear_group rl) x sv`
      SUBST1_TAC THENL
       [SUBST1_TAC(SYM(ASSUME `ring_matrix_scalar rl (v:B):B^2^2 = sv`)) THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
        MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
        ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP];
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_LID]];
      GROUP_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_CENTRE_GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN `(c:B) IN ring_carrier rl /\ ~(c = ring_0 rl)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rl (c:B)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->B) c = c` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_matrix_map (s:B->B) (rt:B^2^2) = rt` MP_TAC THENL
     [REMOVE_THEN "inj" MATCH_MP_TAC THEN CONJ_TAC THENL
       [REMOVE_THEN "aut" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`general_linear_group rl:(B^2^2)group`;
          `general_linear_group rl:(B^2^2)group`;
          `ring_matrix_map (s:B->B):B^2^2->B^2^2`]
         GROUP_HOMOMORPHISM_POW) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`rt:B^2^2`; `3`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`; `v:B`]
         (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_SCALAR)) THEN
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`; `c:B`]
       (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_SCALAR)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_THEN `ring_matrix_scalar rl (c:B):B^2^2 = rt`
       (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MAT2_EQ] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul rl c (ring_mul rl c c):B = v` ASSUME_TAC THENL
   [UNDISCH_THEN `ring_matrix_scalar rl (c:B):B^2^2 = rt`
     (SUBST_ALL_TAC o SYM) THEN
    UNDISCH_THEN `ring_matrix_scalar rl (v:B):B^2^2 = sv`
     (SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC
     `group_pow (general_linear_group rl)
        (ring_matrix_scalar rl (c:B):B^2^2) 3 = ring_matrix_scalar rl v` THEN
    REWRITE_TAC[ARITH_RULE `3 = SUC(SUC(SUC 0))`; group_pow;
                GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_RID; RING_MATRIX_SCALAR;
                 RING_MATRIX_SCALAR_MUL; RING_MUL] THEN
    REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MAT2_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* The element whose norm is z.                                            *)
  EXISTS_TAC
   `ring_mul rl (ring_mul rl (w:B) c) (ring_inv rl (dl:B))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_MUL THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:A->B)
     (algebra_norm (rk,rl) j
       (ring_mul rl (ring_mul rl (w:B) c) (ring_inv rl (dl:B)))) = j(z:A)`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RING_MONOMORPHISM_INJECTIVE_EQ THEN
    EXISTS_TAC `rk:A ring` THEN EXISTS_TAC `rl:B ring` THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_UNIT_IN_CARRIER]] THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`;
    `ring_mul rl (ring_mul rl (w:B) c) (ring_inv rl (dl:B))`]
   CBDALG_PAIR_NORM_3) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(s:B->B) w = w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`]
    RING_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `dl:B` th) THEN MP_TAC(SPEC `(s:B->B) dl` th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  CBDALG_HOM_TAC `ring_homomorphism (rl,rl) (s:B->B)` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
  MATCH_MP_TAC CBDALG_FIELD_CUBIC_NORM THEN
  ASM_REWRITE_TAC[]);;

the_interface := cbd_bad_normclass_saved_interface;;
type_invention_error := cbd_bad_normclass_saved_tie;;
