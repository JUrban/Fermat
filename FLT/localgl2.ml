(* ========================================================================= *)
(* Local GL2 over the fraction field of a DVR.                               *)
(*                                                                           *)
(* Contents:                                                                 *)
(*   - hecke_coset_system G u g s reps: reps on s meet every left coset x u  *)
(*     inside the double coset u g u once;                                   *)
(*   - HECKE_COSET_SYSTEM_SUM_EQ: the Hecke sum does not depend on the       *)
(*     coset system;                                                         *)
(*   - GL2_IWASAWA_DECOMPOSITION: GL2(k) = B(k) GL2(r);                      *)
(*   - GL2_CARTAN_DECOMPOSITION: GL2(r) diag(p^m,p^n) GL2(r), m <= n, covers *)
(*     the matrices over r of nonzero determinant;                           *)
(*   - GL2_LOCAL_HECKE_COSET_SYSTEM: diag(1,p) and the [p b; 0 1], b in a   *)
(*     set c of representatives of r/p, form a coset system for the double   *)
(*     coset K diag(p,1) K, K = GL2(r) inside GL2(k).                        *)
(*   - hecke_functions G u r0 (the Hecke functions), hecke_convolution and   *)
(*     hecke_indicator; for GL2(k) and K = GL2(r) the convolution is         *)
(*     commutative and the indicators of K diag(p^m,p^n) K, m <= n, form a   *)
(*     basis.                                                                *)
(*   - K_0(p^n), K_1(p^n) (local_congruence_subgroup_0/1) are subgroups of   *)
(*     GL2(k), nested in GL2(r), equal to it at level 0 and antitone in n;   *)
(*     conductor_exponent and local_newvector, and a newvector exists when   *)
(*     some level has a nonzero fixed vector; principal_series_space and     *)
(*     whittaker_space are complex subspaces stable under right translation. *)
(* ========================================================================= *)
(* Pruned for this repository: 76 of the 95 theorems of this file are kept.  *)

needs "Library/matrix_groups.ml";;
needs "ANT/valuation_ring.ml";;
needs "Multivariate/transcendentals.ml";;
needs "FLT/gltopology.ml";;

(* ------------------------------------------------------------------------- *)
(* Tactics for explicit 2x2 matrices over a ring.                            *)
(* ------------------------------------------------------------------------- *)

let LOCALGL2_MAT2_MUL_TAC =
  REPEAT(W(fun (asl,w) ->
    let tm = find_term
      (fun t -> can (PART_MATCH (lhand o rand) RING_MATRIX_MUL_MAT2) t) w in
    MP_TAC(PART_MATCH (lhand o rand) RING_MATRIX_MUL_MAT2 tm) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL; RING_ADD; RING_SUB; RING_NEG;
                 RING_POW] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])));;


let LOCALGL2_CARRIER_TAC =
  REPEAT CONJ_TAC THEN
  REPEAT((FIRST_ASSUM ACCEPT_TAC ORELSE
          MATCH_ACCEPT_TAC RING_0 ORELSE MATCH_ACCEPT_TAC RING_1 ORELSE
          (MATCH_MP_TAC RING_ADD THEN CONJ_TAC) ORELSE
          (MATCH_MP_TAC RING_SUB THEN CONJ_TAC) ORELSE
          (MATCH_MP_TAC RING_MUL THEN CONJ_TAC) ORELSE
          MATCH_MP_TAC RING_NEG ORELSE MATCH_MP_TAC RING_POW ORELSE
          (MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN FIRST_ASSUM ACCEPT_TAC))
         THEN ALL_TAC);;

let LOCALGL2_RING_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;;


let LOCALGL2_MAT2_MUL_RW_TAC =
  REPEAT(W(fun (asl,w) ->
    let tm = find_term
      (fun t -> can (PART_MATCH (lhand o rand) RING_MATRIX_MUL_MAT2) t) w in
    let th0 = PART_MATCH (lhand o rand) RING_MATRIX_MUL_MAT2 tm in
    SUBGOAL_THEN (lhand(concl th0))
      (fun cth -> REWRITE_TAC[MP th0 cth]) THENL
     [ASM_SIMP_TAC[RING_0; RING_1; RING_MUL; RING_ADD; RING_SUB; RING_NEG;
                   RING_POW];
      ALL_TAC]));;

(* ------------------------------------------------------------------------- *)
(* D3. Hecke coset systems: reps, on the index set s, meet every left        *)
(* coset x u of the double coset u g u exactly once.                         *)
(* ------------------------------------------------------------------------- *)

let hecke_coset_system = new_definition
 `hecke_coset_system (G:A group) (u:A->bool) (g:A) (s:K->bool)
                     (reps:K->A) <=>
        (!i. i IN s ==> reps i IN group_setmul G (right_coset G u g) u) /\
        (!x. x IN group_setmul G (right_coset G u g) u
             ==> ?i. i IN s /\ left_coset G x u = left_coset G (reps i) u) /\
        (!i j. i IN s /\ j IN s /\
               left_coset G (reps i) u = left_coset G (reps j) u
               ==> i = j)`;;


let HECKE_COSET_SYSTEM_SUM_EQ = prove
 (`!(G:A group) (u:A->bool) (g:A) (s:K->bool) (reps:K->A)
   (t:L->bool) (reps':L->A) (f:A->complex) (x:A).
        u subgroup_of G /\ g IN group_carrier G /\
        hecke_coset_system G u g s reps /\
        hecke_coset_system G u g t reps' /\
        (!y v. y IN group_carrier G /\ v IN u
               ==> f(group_mul G y v) = f y) /\
        x IN group_carrier G
        ==> vsum t (\j. f(group_mul G x (reps' j))) =
            vsum s (\i. f(group_mul G x (reps i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coset_system] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_setmul G (right_coset G u g) (u:A->bool) SUBSET group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_SETMUL THEN
    ASM_SIMP_TAC[RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z:A. y IN group_carrier G /\ z IN group_carrier G /\
            left_coset G y u = left_coset G z u
            ==> (f:A->complex)(group_mul G x y) = f(group_mul G x z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G (group_inv G z) y IN (u:A->bool)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[LEFT_COSET_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `y = group_mul G z (group_mul G (group_inv G z) y):A`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    ABBREV_TAC `w = group_mul G (group_inv G z) (y:A)` THEN
    SUBGOAL_THEN `(w:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `sg = \j:L. @i:K. i IN s /\
                     left_coset G ((reps':L->A) j) u =
                     left_coset G (reps i) u` THEN
  SUBGOAL_THEN
   `!j:L. j IN t
          ==> (sg:L->K) j IN s /\
              left_coset G ((reps':L->A) j) u =
              left_coset G ((reps:K->A) (sg j)) u`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:L` THEN DISCH_TAC THEN EXPAND_TAC "sg" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL THEN EXISTS_TAC `sg:L->K` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE] THEN
    SUBGOAL_THEN
     `?j:L. j IN t /\
            left_coset G ((reps:K->A) i) u = left_coset G (reps' j) u`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `j:L` THEN ASM_SMT_TAC[];
    X_GEN_TAC `j:L` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    ASM_SMT_TAC[SUBSET]]);;



let VALUATION_RING_FRACTION_MULTIPLE = prove
 (`!(r:A ring) (k:B ring) (h:A->B) c d.
        valuation_ring r /\ field_of_fractions(r,k) h /\
        c IN ring_carrier k /\ d IN ring_carrier k
        ==> ?t. t IN ring_carrier r /\
                (d = ring_mul k c (h t) \/ c = ring_mul k d (h t))`,
  let lemma = INTEGRAL_DOMAIN_RULE
   `!k a b c d t:B.
      integral_domain k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
      c IN ring_carrier k /\ d IN ring_carrier k /\ t IN ring_carrier k /\
      ~(a = ring_0 k) /\ ~(b = ring_0 k) /\
      ring_mul k (ring_mul k b d) a =
      ring_mul k (ring_mul k (ring_mul k a c) b) t
      ==> d = ring_mul k c t` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VALUATION_RING_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [ring_homomorphism]) THEN SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `c:B` th) THEN MP_TAC(SPEC `d:B` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `s2:A`
    STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `s1:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~((h:A->B) s1 = ring_0 k) /\ ~(h s2 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ring_mul r a1 s2:A`; `ring_mul r a2 s1:A`] o
    CONJUNCT2 o GEN_REWRITE_RULE I [valuation_ring]) THEN
  ASM_SIMP_TAC[RING_MUL; ring_divides] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THENL [DISJ1_TAC; DISJ2_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `h:A->B`) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
    (ASSUME `ring_homomorphism (r,k) (h:A->B)`); RING_MUL] THEN
  REWRITE_TAC[GSYM(ASSUME `ring_mul k ((h:A->B) s2) d = h a2`);
              GSYM(ASSUME `ring_mul k ((h:A->B) s1) c = h a1`)] THEN
  DISCH_TAC THEN MATCH_MP_TAC lemma THENL
   [MAP_EVERY EXISTS_TAC [`(h:A->B) s1`; `(h:A->B) s2`];
    MAP_EVERY EXISTS_TAC [`(h:A->B) s2`; `(h:A->B) s1`]] THEN
  ASM_SIMP_TAC[]);;

(* Needs VALUATION_RING_FRACTION_MULTIPLE.                                  *)

let GL2_IWASAWA_DECOMPOSITION =
  let IW_MAT2 = prove
   (`!(r:A ring) (k:B ring) (h:A->B) x11 x12 x21 x22.
          DVR r /\ field_of_fractions(r,k) h /\
          ring_mat2 x11 x12 x21 x22 IN group_carrier(general_linear_group k)
          ==> ?b u. b IN group_carrier(general_linear_group k) /\
                    b$2$1 = ring_0 k /\
                    u IN IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group r)) /\
                    ring_mat2 x11 x12 x21 x22 = ring_matrix_mul k b u`,
    let mat_tac =
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_SUB; RING_MUL;
                   RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN RING_TAC
    and carrier_tac =
      MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_0] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] in
    let ida = prove
     (`!k x11 x12 x21 y:B.
        x11 IN ring_carrier k /\ x12 IN ring_carrier k /\
        x21 IN ring_carrier k /\ y IN ring_carrier k
        ==> ring_sub k (ring_mul k x11 (ring_mul k x21 y))
          (ring_mul k x12 x21) =
            ring_neg k
             (ring_sub k (ring_mul k (ring_sub k x12 (ring_mul k x11 y)) x21)
                         (ring_0 k)) /\
            ring_matrix_mul k
             (ring_mat2 (ring_sub k x12 (ring_mul k x11 y)) x11 (ring_0 k) x21)
             (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) y) =
            ring_mat2 x11 x12 x21 (ring_mul k x21 y)`,
      mat_tac)
    and idb = prove
     (`!k x11 x12 x22 y:B.
        x11 IN ring_carrier k /\ x12 IN ring_carrier k /\
        x22 IN ring_carrier k /\ y IN ring_carrier k
        ==> ring_sub k (ring_mul k (ring_sub k x11 (ring_mul k x12 y)) x22)
              (ring_0 k) =
            ring_sub k (ring_mul k x11 x22)
              (ring_mul k x12 (ring_mul k x22 y)) /\
            ring_matrix_mul k
             (ring_mat2 (ring_sub k x11 (ring_mul k x12 y)) x12 (ring_0 k) x22)
             (ring_mat2 (ring_1 k) (ring_0 k) y (ring_1 k)) =
            ring_mat2 x11 x12 (ring_mul k x22 y) x22`,
      mat_tac)
    and id0 = prove
     (`!k x11 x12 x22:B.
        x11 IN ring_carrier k /\ x12 IN ring_carrier k /\ x22 IN ring_carrier k
        ==> ring_matrix_mul k (ring_mat2 x11 x12 (ring_0 k) x22)
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_1 k)) =
            ring_mat2 x11 x12 (ring_0 k) x22`,
      mat_tac) in
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP DVR_IMP_VALUATION_RING) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
       [ring_homomorphism]) THEN SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    SUBGOAL_THEN
     `~(ring_sub (k:B ring) (ring_mul k x11 x22) (ring_mul k x12 x21) =
        ring_0 k)`
    ASSUME_TAC THENL [ASM_MESON_TAC[FIELD_UNIT]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; LEFT_AND_EXISTS_THM] THEN
    ASM_SIMP_TAC[FIELD_UNIT; IN_GENERAL_LINEAR_GROUP_MAT2;
                 RING_MATRIX_MAP_MAT2; RING_MAT2_COMPONENT] THEN
    ASM_CASES_TAC `x21:B = ring_0 k` THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_mat2 x11 x12 x21 x22:B^2^2`;
        `ring_matrix_map (h:A->B)
          (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r))`] THEN
      REWRITE_TAC[GSYM RIGHT_EXISTS_AND_THM] THEN
      EXISTS_TAC `ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r):A^2^2`
      THEN ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
      ASM_SIMP_TAC[id0; IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT; RING_0;
                   RING_1; RING_MAT2_COMPONENT] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_0; RING_1; RING_MUL_LZERO;
                   RING_MUL_LID; RING_SUB_RZERO; RING_UNIT_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `x21:B`; `x22:B`]
       VALUATION_RING_FRACTION_MULTIPLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `(h:A->B) t IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
      check (is_disj o concl)) THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_mat2 (ring_sub k x12 (ring_mul k x11 ((h:A->B) t))) x11
                   (ring_0 k) x21:B^2^2`;
        `ring_matrix_map (h:A->B)
          (ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) t)`] THEN
      REWRITE_TAC[GSYM RIGHT_EXISTS_AND_THM] THEN
      EXISTS_TAC `ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) t:A^2^2` THEN
      MP_TAC(ISPECL [`k:B ring`; `x11:B`; `x12:B`; `x21:B`; `(h:A->B) t`]
        ida) THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
                                 SUBST1_TAC) THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT; RING_0; RING_1;
                   RING_SUB; RING_MUL; RING_SUB_LZERO; RING_MUL_LZERO;
                   RING_MUL_LID; RING_UNIT_NEG; RING_UNIT_1;
                   RING_MAT2_COMPONENT] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN
      SUBGOAL_THEN `ring_sub k (ring_mul k (ring_sub k x12
         (ring_mul k x11 ((h:A->B) t))) x21) (ring_0 k) IN ring_carrier k`
      ASSUME_TAC THENL [carrier_tac; ALL_TAC] THEN
      ASM_MESON_TAC[RING_NEG_EQ_0];
      MAP_EVERY EXISTS_TAC
       [`ring_mat2 (ring_sub k x11 (ring_mul k x12 ((h:A->B) t))) x12
                   (ring_0 k) x22:B^2^2`;
        `ring_matrix_map (h:A->B)
          (ring_mat2 (ring_1 r) (ring_0 r) t (ring_1 r))`] THEN
      REWRITE_TAC[GSYM RIGHT_EXISTS_AND_THM] THEN
      EXISTS_TAC `ring_mat2 (ring_1 r) (ring_0 r) t (ring_1 r):A^2^2` THEN
      MP_TAC(ISPECL [`k:B ring`; `x11:B`; `x12:B`; `x22:B`; `(h:A->B) t`]
        idb) THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (fun th -> RULE_ASSUM_TAC(REWRITE_RULE
        [GSYM th])) SUBST1_TAC) THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT; RING_0; RING_1;
                   RING_SUB; RING_MUL; RING_MUL_RZERO; RING_MUL_LZERO;
                   RING_MUL_LID; RING_SUB_RZERO; RING_UNIT_1;
                   RING_MAT2_COMPONENT] THEN
      carrier_tac]) in
  prove
   (`!(r:A ring) (k:B ring) (h:A->B) (g:B^2^2).
          DVR r /\ field_of_fractions(r,k) h /\
          g IN group_carrier(general_linear_group k)
          ==> ?b u. b IN group_carrier(general_linear_group k) /\
                    b$2$1 = ring_0 k /\
                    u IN IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group r)) /\
                    g = ring_matrix_mul k b u`,
    REPEAT GEN_TAC THEN
    SUBST1_TAC(ISPEC `g:B^2^2` RING_MAT2_EXPAND) THEN
    MATCH_ACCEPT_TAC IW_MAT2);;

let GL2_IWASAWA_DECOMPOSITION_DIAG =
  let upper_diag = prove
   (`!(k:B ring) (b:B^2^2).
       b IN group_carrier(general_linear_group k) /\ b$2$1 = ring_0 k
       ==> ?z a1 a2. z IN ring_carrier k /\ ring_unit k a1 /\
                     ring_unit k a2 /\
                     b = ring_matrix_mul k
                          (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
                          (ring_mat2 a1 (ring_0 k) (ring_0 k) a2)`,
    GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2]
    THEN REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_MAT2_COMPONENT]) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_unit (k:B ring)
        (ring_sub k (ring_mul k (a:B) d) (ring_mul k b (ring_0 k)))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL;
                 RING_UNIT_MUL_EQ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_inv (k:B ring) d IN ring_carrier k` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul (k:B ring) b (ring_inv k d)`; `a:B`; `d:B`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN LOCALGL2_MAT2_MUL_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THENL
     [LOCALGL2_RING_TAC; ALL_TAC; LOCALGL2_RING_TAC; LOCALGL2_RING_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL; RING_INV;
                 GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_1; RING_ADD_LZERO]) in
  prove
 (`!(r:A ring) (k:B ring) (h:A->B) (g:B^2^2).
        DVR r /\ field_of_fractions(r,k) h /\
        g IN group_carrier(general_linear_group k)
        ==> ?z a1 a2 u.
              z IN ring_carrier k /\ ring_unit k a1 /\ ring_unit k a2 /\
              u IN IMAGE (ring_matrix_map h)
                         (group_carrier(general_linear_group r)) /\
              g = ring_matrix_mul k
                   (ring_matrix_mul k
                     (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
                     (ring_mat2 a1 (ring_0 k) (ring_0 k) a2))
                   u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `g:B^2^2`]
    GL2_IWASAWA_DECOMPOSITION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B^2^2`
   (X_CHOOSE_THEN `u:B^2^2` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:B ring`; `b:B^2^2`] upper_diag) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `a1:B`
   (X_CHOOSE_THEN `a2:B` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`z:B`; `a1:B`; `a2:B`; `u:B^2^2`] THEN
  ASM_REWRITE_TAC[]);;



let RING_IRREDUCIBLE_POW_UNIT_LE = prove
 (`!r (p:A) e f u v w.
        integral_domain r /\ ring_irreducible r p /\
        ring_unit r u /\ ring_unit r v /\ w IN ring_carrier r /\
        ring_mul r (ring_pow r p f) v =
        ring_mul r (ring_mul r (ring_pow r p e) u) w
        ==> e <= f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT; LT_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r /\ (v:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `v = ring_mul r p (ring_mul r (ring_pow r p m) (ring_mul r u w)):A`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_pow r p f:A`] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    ASM_SIMP_TAC[RING_POW_ADD; ring_pow] THEN RING_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ring_unit r (v:A)` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL_EQ; RING_POW; RING_MUL]);;

let GL2_CARTAN_MAT2_IDENTITY = prove
 (`!r P Q u v x y:A.
        P IN ring_carrier r /\ Q IN ring_carrier r /\
        u IN ring_carrier r /\ v IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_matrix_mul r
             (ring_matrix_mul r
               (ring_mat2 u (ring_0 r) (ring_mul r y u) v)
               (ring_mat2 P (ring_0 r) (ring_0 r) Q))
             (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r)) =
            ring_mat2 (ring_mul r P u) (ring_mul r (ring_mul r P u) x)
             (ring_mul r (ring_mul r P u) y)
             (ring_add r (ring_mul r (ring_mul r (ring_mul r P u) y) x)
                         (ring_mul r Q v))`,
  REPEAT STRIP_TAC THEN LOCALGL2_MAT2_MUL_TAC THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;


let GL2_CARTAN_NORMAL_MUL = prove
 (`!(r:A ring) (p:A) a x y z.
        DVR r /\ ring_irreducible r p /\
        a IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ z IN ring_carrier r /\
        ~(ring_matrix_det r
           (ring_mat2 a (ring_mul r a x) (ring_mul r a y) (ring_mul r a z)) =
          ring_0 r)
        ==> ?m n k1 k2.
              m <= n /\
              k1 IN group_carrier(general_linear_group r) /\
              k2 IN group_carrier(general_linear_group r) /\
              ring_mat2 a (ring_mul r a x) (ring_mul r a y) (ring_mul r a z) =
              ring_matrix_mul r
               (ring_matrix_mul r k1
                 (ring_mat2 (ring_pow r p m) (ring_0 r) (ring_0 r)
                            (ring_pow r p n)))
               k2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  SUBGOAL_THEN `integral_domain(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR_IMP_VALUATION_RING; valuation_ring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_mul r a z) (ring_mul r (ring_mul r a y) x):A IN
    ring_carrier r` ASSUME_TAC THENL
   [LOCALGL2_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = ring_0 r) /\
                ~(ring_sub r (ring_mul r a z) (ring_mul r (ring_mul r a y) x) =
                  ring_0 r)`
  STRIP_ASSUME_TAC
  THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `ring_mul r a x:A`; `ring_mul r a y:A`;
                   `ring_mul r a z:A`] RING_MATRIX_DET_MAT2) THEN
    ANTS_TAC THENL [LOCALGL2_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r a (ring_mul r a z))
                 (ring_mul r (ring_mul r a x) (ring_mul r a y)) =
      ring_mul r a
       (ring_sub r (ring_mul r a z) (ring_mul r (ring_mul r a y) x)):A`
    SUBST1_TAC THENL [LOCALGL2_RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `a:A`] DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `u:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`;
    `ring_sub r (ring_mul r a z) (ring_mul r (ring_mul r a y) x):A`]
    DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `v:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r /\ (v:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`i:num`; `j:num`;
    `ring_mat2 u (ring_0 r) (ring_mul r y u) v:A^2^2`;
    `ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r):A^2^2`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_IRREDUCIBLE_POW_UNIT_LE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `p:A`; `u:A`; `v:A`;
                          `ring_sub r z (ring_mul r y x):A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [LOCALGL2_CARRIER_TAC; ALL_TAC] THEN
    LOCALGL2_RING_TAC;
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r u v) (ring_mul r (ring_0 r) (ring_mul r y u)) =
      ring_mul r u v:A`
    SUBST1_TAC THENL [LOCALGL2_RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL] THEN LOCALGL2_CARRIER_TAC;
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r (ring_1 r) (ring_1 r)) (ring_mul r x (ring_0 r)) =
      ring_1 r:A`
    SUBST1_TAC THENL [LOCALGL2_RING_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_UNIT_1] THEN LOCALGL2_CARRIER_TAC;
    MP_TAC(ISPECL [`r:A ring`; `ring_pow r p i:A`; `ring_pow r p j:A`;
                   `u:A`; `v:A`; `x:A`; `y:A`] GL2_CARTAN_MAT2_IDENTITY) THEN
    ANTS_TAC THENL [LOCALGL2_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[RING_MAT2_EQ] THEN
    LOCALGL2_RING_TAC]);;

let GL2_CARTAN_NORMAL = prove
 (`!(r:A ring) (p:A) a b c d.
        DVR r /\ ring_irreducible r p /\
        ring_divides r a b /\ ring_divides r a c /\ ring_divides r a d /\
        ~(ring_matrix_det r (ring_mat2 a b c d) = ring_0 r)
        ==> ?m n k1 k2.
              m <= n /\
              k1 IN group_carrier(general_linear_group r) /\
              k2 IN group_carrier(general_linear_group r) /\
              ring_mat2 a b c d =
              ring_matrix_mul r
               (ring_matrix_mul r k1
                 (ring_mat2 (ring_pow r p m) (ring_0 r) (ring_0 r)
                            (ring_pow r p n)))
               k2`,
  REWRITE_TAC[ring_divides] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MATCH_MP_TAC GL2_CARTAN_NORMAL_MUL THEN ASM_REWRITE_TAC[]);;


let VALUATION_RING_DIVIDES_MIN4 = prove
 (`!r a b c d:A.
        valuation_ring r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> (ring_divides r a b /\ ring_divides r a c /\
             ring_divides r a d) \/
            (ring_divides r b a /\ ring_divides r b c /\
             ring_divides r b d) \/
            (ring_divides r c a /\ ring_divides r c b /\
             ring_divides r c d) \/
            (ring_divides r d a /\ ring_divides r d b /\
             ring_divides r d c)`,
  REWRITE_TAC[valuation_ring] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MAP_EVERY (fun (s,t) -> MP_TAC(SPECL [s; t] th))
     [`a:A`,`b:A`; `a:A`,`c:A`; `a:A`,`d:A`;
      `b:A`,`c:A`; `b:A`,`d:A`; `c:A`,`d:A`]) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[RING_DIVIDES_TRANS]);;

let RING_MATRIX_INVOLUTION_TRANSFER = prove
 (`!r (g:A^N^N) (h1:A^N^N) (h2:A^N^N) (k1:A^N^N) (k2:A^N^N) (m:A^N^N).
        ring_matrix r g /\ ring_matrix r h1 /\ ring_matrix r h2 /\
        ring_matrix r k1 /\ ring_matrix r k2 /\ ring_matrix r m /\
        ring_matrix_mul r h1 h1 = ring_matrix_1 r /\
        ring_matrix_mul r h2 h2 = ring_matrix_1 r /\
        ring_matrix_mul r (ring_matrix_mul r h1 g) h2 =
        ring_matrix_mul r (ring_matrix_mul r k1 m) k2
        ==> g = ring_matrix_mul r
                 (ring_matrix_mul r (ring_matrix_mul r h1 k1) m)
                 (ring_matrix_mul r k2 h2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul r
     (ring_matrix_mul r (ring_matrix_mul r (h1:A^N^N) (k1:A^N^N))
                        (m:A^N^N))
     (ring_matrix_mul r (k2:A^N^N) (h2:A^N^N)) =
    ring_matrix_mul r h1
     (ring_matrix_mul r (ring_matrix_mul r (ring_matrix_mul r k1 m) k2) h2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL;
               RING_MATRIX_MUL_RID] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL_LID]);;

let GL2_CARTAN_TRANSFER = prove
 (`!(r:A ring) (p:A) (g:A^2^2) h1 h2.
        p IN ring_carrier r /\ ring_matrix r g /\
        h1 IN group_carrier(general_linear_group r) /\
        h2 IN group_carrier(general_linear_group r) /\
        ring_matrix_mul r h1 h1 = ring_matrix_1 r /\
        ring_matrix_mul r h2 h2 = ring_matrix_1 r /\
        (?m n k1 k2.
              m <= n /\
              k1 IN group_carrier(general_linear_group r) /\
              k2 IN group_carrier(general_linear_group r) /\
              ring_matrix_mul r (ring_matrix_mul r h1 g) h2 =
              ring_matrix_mul r
               (ring_matrix_mul r k1
                 (ring_mat2 (ring_pow r p m) (ring_0 r) (ring_0 r)
                            (ring_pow r p n)))
               k2)
        ==> ?m n k1 k2.
              m <= n /\
              k1 IN group_carrier(general_linear_group r) /\
              k2 IN group_carrier(general_linear_group r) /\
              g = ring_matrix_mul r
                   (ring_matrix_mul r k1
                     (ring_mat2 (ring_pow r p m) (ring_0 r) (ring_0 r)
                                (ring_pow r p n)))
                   k2`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`; `n:num`; `ring_matrix_mul r (h1:A^2^2) (k1:A^2^2)`;
    `ring_matrix_mul r (k2:A^2^2) (h2:A^2^2)`] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MUL;
               RING_MATRIX_DET_MUL; RING_UNIT_MUL] THEN
  MATCH_MP_TAC RING_MATRIX_INVOLUTION_TRANSFER THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAT2] THEN LOCALGL2_CARRIER_TAC);;

let GL2_SWAP_INVOLUTIONS = prove
 (`!r:A ring.
        ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)
          IN group_carrier(general_linear_group r) /\
        ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r)
          IN group_carrier(general_linear_group r) /\
        ring_matrix_mul r
          (ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r))
          (ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)) =
        ring_matrix_1 r /\
        ring_matrix_mul r
          (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r))
          (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r)) =
        ring_matrix_1 r`,
  GEN_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MATRIX_1_MAT2;
              RING_0; RING_1] THEN
  LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_0; RING_1;
           RING_SUB_RZERO; RING_SUB_LZERO; RING_ADD_LZERO; RING_ADD_RZERO;
           RING_UNIT_NEG; RING_UNIT_1]);;

let GL2_SWAP_MAT2 = prove
 (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r
             (ring_matrix_mul r
               (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r))
               (ring_mat2 a b c d))
             (ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)) =
            ring_mat2 b a d c /\
            ring_matrix_mul r
             (ring_matrix_mul r
               (ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r))
               (ring_mat2 a b c d))
             (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r)) =
            ring_mat2 c d a b /\
            ring_matrix_mul r
             (ring_matrix_mul r
               (ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r))
               (ring_mat2 a b c d))
             (ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)) =
            ring_mat2 d c b a`,
  REPEAT STRIP_TAC THEN LOCALGL2_MAT2_MUL_TAC THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC);;

let GL2_SWAP_DET = prove
 (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_det r (ring_mat2 b a d c) =
            ring_neg r (ring_matrix_det r (ring_mat2 a b c d)) /\
            ring_matrix_det r (ring_mat2 c d a b) =
            ring_neg r (ring_matrix_det r (ring_mat2 a b c d)) /\
            ring_matrix_det r (ring_mat2 d c b a) =
            ring_matrix_det r (ring_mat2 a b c d)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
  REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC);;


let GL2_CARTAN_DECOMPOSITION =
  let CA_MAT2 = prove
   (`!(r:A ring) (p:A) a b c d.
          DVR r /\ ring_irreducible r p /\
          ring_matrix r (ring_mat2 a b c d) /\
          ~(ring_matrix_det r (ring_mat2 a b c d) = ring_0 r)
          ==> ?m n k1 k2.
                m <= n /\
                k1 IN group_carrier(general_linear_group r) /\
                k2 IN group_carrier(general_linear_group r) /\
                ring_mat2 a b c d =
                ring_matrix_mul r
                 (ring_matrix_mul r k1
                   (ring_mat2 (ring_pow r p m) (ring_0 r) (ring_0 r)
                              (ring_pow r p n)))
                 k2`,
    let swap_tac h1 h2 =
      MATCH_MP_TAC GL2_CARTAN_TRANSFER THEN
      MAP_EVERY EXISTS_TAC [h1; h2] THEN
      ASM_SIMP_TAC[GL2_SWAP_INVOLUTIONS; GL2_SWAP_MAT2; RING_MATRIX_MAT2] THEN
      MATCH_MP_TAC GL2_CARTAN_NORMAL THEN
      MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`; `c:A`; `d:A`] GL2_SWAP_DET) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_NEG_EQ_0; RING_MATRIX_DET]
    and ii = `ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r):A^2^2`
    and ss = `ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r):A^2^2` in
    REPEAT GEN_TAC THEN REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`; `c:A`; `d:A`]
      VALUATION_RING_DIVIDES_MIN4) THEN
    ASM_SIMP_TAC[DVR_IMP_VALUATION_RING] THEN
    STRIP_TAC THENL
     [MATCH_MP_TAC GL2_CARTAN_NORMAL THEN ASM_REWRITE_TAC[];
      swap_tac ii ss; swap_tac ss ii; swap_tac ss ss]) in
  prove
   (`!(r:A ring) (p:A) (g:A^2^2).
          DVR r /\ ring_irreducible r p /\ ring_matrix r g /\
          ~(ring_matrix_det r g = ring_0 r)
          ==> ?a b k1 k2.
                a <= b /\
                k1 IN group_carrier(general_linear_group r) /\
                k2 IN group_carrier(general_linear_group r) /\
                g = ring_matrix_mul r
                     (ring_matrix_mul r k1
                       (ring_mat2 (ring_pow r p a) (ring_0 r) (ring_0 r)
                                  (ring_pow r p b)))
                     k2`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`; `(g:A^2^2)$1$1`; `(g:A^2^2)$1$2`;
                   `(g:A^2^2)$2$1`; `(g:A^2^2)$2$2`] CA_MAT2) THEN
    REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[]);;


let IN_DOUBLE_COSET = prove
 (`!G (u:A->bool) g z.
        z IN group_setmul G (right_coset G u g) u <=>
        ?a b. a IN u /\ b IN u /\ z = group_mul G (group_mul G a g) b`,
  REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
  MESON_TAC[]);;

let LEFT_COSET_EQ_EXISTS = prove
 (`!G h x y:A.
        h subgroup_of G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> (left_coset G x h = left_coset G y h <=>
             ?m. m IN h /\ y = group_mul G x m)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LEFT_COSET_EQ] THEN EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `group_mul G (group_inv G x) (y:A)` THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_INV; GROUP_MUL_LID];
    DISCH_THEN(X_CHOOSE_THEN `m:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(m:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_INV;
                 GROUP_MUL_LID]]);;

let GENERAL_LINEAR_GROUP_IMP_RING_MATRIX = prove
 (`!r (m:A^N^N).
        m IN group_carrier(general_linear_group r) ==> ring_matrix r m`,
  SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let RING_MATRIX_2_ENTRIES = prove
 (`!r (m:A^2^2).
        ring_matrix r m
        ==> m$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
            m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MATRIX_MAT2]);;

let GENERAL_LINEAR_GROUP_RING_MATRIX_INV = prove
 (`!(r:A ring) (y:A^N^N).
        y IN group_carrier(general_linear_group r)
        ==> ring_matrix_inv r y IN group_carrier(general_linear_group r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group r:(A^N^N)group`; `y:A^N^N`]
                GROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let GENERAL_LINEAR_GROUP_RING_MATRIX_MUL = prove
 (`!(r:A ring) (x:A^N^N) y.
        x IN group_carrier(general_linear_group r) /\
        y IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r x y IN group_carrier(general_linear_group r) /\
            ring_matrix_mul r (ring_matrix_mul r x y) (ring_matrix_inv r y) =
            x /\
            ring_matrix_mul r (ring_matrix_mul r x (ring_matrix_inv r y)) y =
            x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group r) x y
    IN group_carrier(general_linear_group r) /\
    group_mul (general_linear_group r)
     (group_mul (general_linear_group r) x y)
     (group_inv (general_linear_group r) y) = x /\
    group_mul (general_linear_group r)
     (group_mul (general_linear_group r) x
       (group_inv (general_linear_group r) y)) y = (x:A^N^N)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    REWRITE_TAC[GENERAL_LINEAR_GROUP]]);;

let RING_MATRIX_MAP_GL_SUBGROUP = prove
 (`!r k (h:A->B).
        ring_homomorphism(r,k) h
        ==> IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group r:(A^N^N)group))
            subgroup_of general_linear_group k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `general_linear_group r:(A^N^N)group` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
               CARRIER_SUBGROUP_OF]);;

let RING_MATRIX_MAP_DOUBLE_COSET = prove
 (`!r k (h:A->B) (g:A^N^N) z.
        ring_homomorphism(r,k) h /\ ring_matrix r g
        ==> (z IN group_setmul (general_linear_group k)
                 (right_coset (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r)))
                   (ring_matrix_map h g))
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r))) <=>
             ?a b. a IN group_carrier(general_linear_group r) /\
                   b IN group_carrier(general_linear_group r) /\
                   z = ring_matrix_map h
                        (ring_matrix_mul r (ring_matrix_mul r a g) b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b:A^N^N.
      a IN group_carrier(general_linear_group r) /\
      b IN group_carrier(general_linear_group r)
      ==> ring_matrix_map (h:A->B)
           (ring_matrix_mul r (ring_matrix_mul r a g) b) =
          group_mul (general_linear_group k)
           (group_mul (general_linear_group k) (ring_matrix_map h a)
                      (ring_matrix_map h g))
           (ring_matrix_map h b)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ISPECL [`r:A ring`; `k:B ring`] RING_MATRIX_MAP_MUL;
                 RING_MATRIX_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[IN_DOUBLE_COSET; IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:B^N^N` (X_CHOOSE_THEN `b:B^N^N`
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a':A^N^N` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b':A^N^N` STRIP_ASSUME_TAC)
        ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`a':A^N^N`; `b':A^N^N`] THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:A^N^N` (X_CHOOSE_THEN `b:A^N^N`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`ring_matrix_map (h:A->B) (a:A^N^N)`;
                          `ring_matrix_map (h:A->B) (b:A^N^N)`] THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]);;

let RING_MATRIX_MAP_LEFT_COSET_EQ = prove
 (`!r k (h:A->B) (x:A^N^N) (y:A^N^N).
        ring_monomorphism(r,k) h /\ ring_matrix r x /\ ring_matrix r y /\
        ring_matrix_map h x IN group_carrier(general_linear_group k) /\
        ring_matrix_map h y IN group_carrier(general_linear_group k)
        ==> (left_coset (general_linear_group k) (ring_matrix_map h x)
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group r))) =
             left_coset (general_linear_group k) (ring_matrix_map h y)
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group r))) <=>
             ?m. m IN group_carrier(general_linear_group r) /\
                 y = ring_matrix_mul r x m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[LEFT_COSET_EQ_EXISTS; RING_MATRIX_MAP_GL_SUBGROUP] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A^N^N` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m:A^N^N` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `y:A^N^N`;
                   `ring_matrix_mul r (x:A^N^N) (m:A^N^N)`]
           RING_MATRIX_MAP_INJECTIVE) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL;
                 ISPECL [`r:A ring`; `k:B ring`] RING_MATRIX_MAP_MUL];
    ASM_SIMP_TAC[ISPECL [`r:A ring`; `k:B ring`] RING_MATRIX_MAP_MUL]]);;

let GL2_CARTAN_DIAG_CARTAN_REL_IFF =
  let mul_diag = prove
 (`!(r:A ring) x1 x2 x3 x4 y1 y2 y3 y4 s t.
     x1 IN ring_carrier r /\ x2 IN ring_carrier r /\ x3 IN ring_carrier r /\
     x4 IN ring_carrier r /\ y1 IN ring_carrier r /\ y2 IN ring_carrier r /\
     y3 IN ring_carrier r /\ y4 IN ring_carrier r /\ s IN ring_carrier r /\
     t IN ring_carrier r
     ==> ring_matrix_mul r
          (ring_matrix_mul r (ring_mat2 x1 x2 x3 x4)
            (ring_mat2 s (ring_0 r) (ring_0 r) (ring_mul r s t)))
          (ring_mat2 y1 y2 y3 y4) =
         ring_mat2
          (ring_mul r s (ring_add r (ring_mul r x1 y1)
                                    (ring_mul r (ring_mul r x2 t) y3)))
          (ring_mul r s (ring_add r (ring_mul r x1 y2)
                                    (ring_mul r (ring_mul r x2 t) y4)))
          (ring_mul r s (ring_add r (ring_mul r x3 y1)
                                    (ring_mul r (ring_mul r x4 t) y3)))
          (ring_mul r s (ring_add r (ring_mul r x3 y2)
                                    (ring_mul r (ring_mul r x4 t) y4)))`,
  REPEAT STRIP_TAC THEN LOCALGL2_MAT2_MUL_TAC THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC) in
  let exp_bound = prove
 (`!r (p:A) a b a' b' x1 x2 x3 x4 y1 y2 y3 y4.
     integral_domain r /\ ring_irreducible r p /\ a' <= b' /\
     x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
     x3 IN ring_carrier r /\ x4 IN ring_carrier r /\
     y1 IN ring_carrier r /\ y2 IN ring_carrier r /\
     y3 IN ring_carrier r /\ y4 IN ring_carrier r /\
     ring_unit r (ring_matrix_det r (ring_mat2 x1 x2 x3 x4)) /\
     ring_unit r (ring_matrix_det r (ring_mat2 y1 y2 y3 y4)) /\
     ring_mat2 (ring_pow r p a) (ring_0 r) (ring_0 r) (ring_pow r p b) =
     ring_matrix_mul r
      (ring_matrix_mul r (ring_mat2 x1 x2 x3 x4)
        (ring_mat2 (ring_pow r p a') (ring_0 r) (ring_0 r)
                   (ring_pow r p b')))
      (ring_mat2 y1 y2 y3 y4)
     ==> a' <= a /\ a' + b' <= a + b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  UNDISCH_TAC `a' <= (b':num)` THEN
  GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW; RING_0; mul_diag; RING_MAT2_EQ] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if lhs(concl th) = `ring_pow r (p:A) a` then
        MATCH_MP_TAC RING_IRREDUCIBLE_POW_UNIT_LE THEN
        MAP_EVERY EXISTS_TAC
         [`r:A ring`; `p:A`; `ring_1 r:A`; `ring_1 r:A`; rand(rhs(concl th))]
      else NO_TAC) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_MUL_RID; RING_POW; RING_MUL;
                 RING_ADD; RING_0; RING_1] THEN
    REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL ORELSE
            MATCH_MP_TAC RING_POW) THEN TRY CONJ_TAC) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o AP_TERM `ring_matrix_det (r:A ring):A^2^2->A` o
      check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_MAT2;
                 RING_POW; RING_0] THEN
    ABBREV_TAC `d1 = ring_matrix_det r (ring_mat2 x1 x2 x3 (x4:A))` THEN
    ABBREV_TAC `d2 = ring_matrix_det r (ring_mat2 y1 y2 y3 (y4:A))` THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_POW; RING_0; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_MUL] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(d1:A) IN ring_carrier r /\ (d2:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_unit]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_IRREDUCIBLE_POW_UNIT_LE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `p:A`; `ring_mul r d1 d2:A`; `ring_1 r:A`; `ring_1 r:A`] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_1; RING_1; RING_MUL_LID;
                 RING_MUL_RID; RING_POW; RING_MUL; RING_POW_ADD] THEN
    LOCALGL2_RING_TAC]) in
  let exp_bound_gl = prove
 (`!r (p:A) a b a' b' k1 k2.
     DVR r /\ ring_irreducible r p /\ a' <= b' /\
     k1 IN group_carrier (general_linear_group r) /\
     k2 IN group_carrier (general_linear_group r) /\
     ring_mat2 (ring_pow r p a) (ring_0 r) (ring_0 r) (ring_pow r p b) =
     ring_matrix_mul r
      (ring_matrix_mul r k1
        (ring_mat2 (ring_pow r p a') (ring_0 r) (ring_0 r)
                   (ring_pow r p b')))
      k2
     ==> a' <= a /\ a' + b' <= a + b`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `p:A`; `a:num`; `b:num`; `a':num`; `b':num`;
    `x1:A`; `x2:A`; `x3:A`; `x4:A`; `y1:A`; `y2:A`; `y3:A`; `y4:A`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `p:A`; `a:num`; `b:num`; `a':num`; `b':num`;
    `x1:A`; `x2:A`; `x3:A`; `x4:A`; `y1:A`; `y2:A`; `y3:A`; `y4:A`]
    exp_bound) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; DVR_IMP_VALUATION_RING;
               VALUATION_RING_IMP_INTEGRAL_DOMAIN]) in
  let cancel_gl = prove
 (`!r k1 k2 (n:A^2^2).
     k1 IN group_carrier (general_linear_group r) /\
     k2 IN group_carrier (general_linear_group r) /\ ring_matrix r n
     ==> ring_matrix_mul r
          (ring_matrix_mul r (ring_matrix_inv r k1)
            (ring_matrix_mul r (ring_matrix_mul r k1 n) k2))
          (ring_matrix_inv r k2) = n`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV;
               RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_LID] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV;
               RING_MATRIX_MUL_RINV; RING_MATRIX_MUL_RID]) in
  prove
 (`!(r:A ring) (p:A) (a:num) (b:num) (a':num) (b':num).
        DVR r /\ ring_irreducible r p /\ a <= b /\ a' <= b'
        ==> ((?k1 k2. k1 IN group_carrier(general_linear_group r) /\
                      k2 IN group_carrier(general_linear_group r) /\
                      ring_mat2 (ring_pow r p a) (ring_0 r) (ring_0 r)
                                (ring_pow r p b) =
                      ring_matrix_mul r
                       (ring_matrix_mul r k1
                         (ring_mat2 (ring_pow r p a') (ring_0 r) (ring_0 r)
                                    (ring_pow r p b')))
                       k2) <=>
             a = a' /\ b = b')`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `k1:A^2^2`
      (X_CHOOSE_THEN `k2:A^2^2` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`r:A ring`; `p:A`; `a:num`; `b:num`; `a':num`; `b':num`;
                  `k1:A^2^2`; `k2:A^2^2`] exp_bound_gl) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `p:A`; `a':num`; `b':num`; `a:num`; `b:num`;
                  `ring_matrix_inv r (k1:A^2^2)`;
                  `ring_matrix_inv r (k2:A^2^2)`] exp_bound_gl) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_INV; cancel_gl;
                 RING_MATRIX_MAT2; RING_POW; RING_0;
                 RING_IRREDUCIBLE_IN_CARRIER] THEN
    ASM_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`ring_matrix_1 r:A^2^2`; `ring_matrix_1 r:A^2^2`] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)); GROUP_ID] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID; RING_MATRIX_MUL;
                 RING_MATRIX_MAT2; RING_POW; RING_0;
                 RING_IRREDUCIBLE_IN_CARRIER]]);;

let GL2_EXISTS_UNIQUE_MEM_DOUBLE_COSET_ZPOW =
  let xpow_mat = prove
   (`!(k:B ring) x n.
       x IN ring_carrier k
       ==> group_pow (general_linear_group k)
             (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) n =
           ring_mat2 (ring_pow k x n) (ring_0 k) (ring_0 k) (ring_1 k)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
                    ring_pow] THEN
    LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC) in
  let ypow_mat = prove
   (`!(k:B ring) x n.
       x IN ring_carrier k
       ==> group_pow (general_linear_group k)
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) n =
           ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k x n)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
                    ring_pow] THEN
    LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC) in
  let xshift_mat = prove
   (`!(k:B ring) x a N.
       x IN ring_carrier k /\ ring_unit k x
       ==> group_mul (general_linear_group k)
             (group_pow (general_linear_group k)
                (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) N)
             (group_zpow (general_linear_group k)
                (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) (&a - &N)) =
           ring_mat2 (ring_pow k x a) (ring_0 k) (ring_0 k) (ring_1 k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k) IN
      group_carrier(general_linear_group (k:B ring))` ASSUME_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LZERO;
                   RING_MUL_RID; RING_SUB_RZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_POW; GSYM GROUP_ZPOW_ADD] THEN
    REWRITE_TAC[INT_ARITH `&N + (&a - &N):int = &a`; GROUP_ZPOW_POW] THEN
    ASM_SIMP_TAC[xpow_mat]) in
  let yshift_mat = prove
   (`!(k:B ring) x a N.
       x IN ring_carrier k /\ ring_unit k x
       ==> group_mul (general_linear_group k)
             (group_pow (general_linear_group k)
                (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) N)
             (group_zpow (general_linear_group k)
                (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) (&a - &N)) =
           ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k x a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x IN
      group_carrier(general_linear_group (k:B ring))` ASSUME_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LZERO;
                   RING_MUL_LID; RING_SUB_RZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_POW; GSYM GROUP_ZPOW_ADD] THEN
    REWRITE_TAC[INT_ARITH `&N + (&a - &N):int = &a`; GROUP_ZPOW_POW] THEN
    ASM_SIMP_TAC[ypow_mat]) in
  let diag_shift =
    let grp_four = prove
     (`!G p q a b:A.
         p IN group_carrier G /\ q IN group_carrier G /\
         a IN group_carrier G /\ b IN group_carrier G /\
         group_mul G q a = group_mul G a q
         ==> group_mul G (group_mul G p q) (group_mul G a b) =
             group_mul G (group_mul G p a) (group_mul G q b)`,
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
      AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC]) in
    prove
     (`!(k:B ring) x a b N.
         x IN ring_carrier k /\ ring_unit k x
         ==> group_mul (general_linear_group k)
               (ring_mat2 (ring_pow k x N) (ring_0 k) (ring_0 k)
                          (ring_pow k x N))
               (group_mul (general_linear_group k)
                 (group_zpow (general_linear_group k)
                   (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) (&a - &N))
                 (group_zpow (general_linear_group k)
                   (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) (&b - &N))) =
             ring_mat2 (ring_pow k x a) (ring_0 k) (ring_0 k) (ring_pow k x b)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k) IN
        group_carrier(general_linear_group (k:B ring)) /\
        ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x IN
        group_carrier(general_linear_group k)` STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
        ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LZERO;
                     RING_MUL_RID; RING_MUL_LID; RING_SUB_RZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mat2 (ring_pow k x N) (ring_0 k) (ring_0 k) (ring_pow k x N) =
        group_mul (general_linear_group (k:B ring))
         (group_pow (general_linear_group k)
           (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) N)
         (group_pow (general_linear_group k)
           (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) N)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[xpow_mat; ypow_mat; GENERAL_LINEAR_GROUP] THEN
        LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
        REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
        ALL_TAC] THEN
      W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) grp_four (lhs w))) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_POW; GROUP_ZPOW] THEN
        REWRITE_TAC[GSYM GROUP_ZPOW_POW] THEN
        MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN ASM_SIMP_TAC[GROUP_ZPOW] THEN
        CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
        LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
        REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[xshift_mat; yshift_mat] THEN
          REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC) in
  let diag_unique = prove
   (`!(r:A ring) (k:B ring) (h:A->B) p a b a' b'.
       DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
       a <= b /\ a' <= b' /\
       ring_mat2 (ring_pow k (h p) a) (ring_0 k) (ring_0 k)
                 (ring_pow k (h p) b) IN
       group_setmul (general_linear_group k)
         (right_coset (general_linear_group k)
           (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r)))
           (ring_mat2 (ring_pow k (h p) a') (ring_0 k) (ring_0 k)
                      (ring_pow k (h p) b')))
         (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r)))
       ==> a = a' /\ b = b'`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 5 DISCH_TAC
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b. ring_mat2 (ring_pow k ((h:A->B) p) a) (ring_0 k) (ring_0 k)
                      (ring_pow k (h p) b) =
            ring_matrix_map h
             (ring_mat2 (ring_pow r p a) (ring_0 r) (ring_0 r)
                        (ring_pow r p b))`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2;
        ISPECL [`r:A ring`; `k:B ring`; `h:A->B`] RING_HOMOMORPHISM_POW;
        ISPECL [`r:A ring`; `k:B ring`; `h:A->B`] RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_DOUBLE_COSET; RING_MATRIX_MAT2; RING_POW;
                 RING_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `u1:A^2^2` (X_CHOOSE_THEN `u2:A^2^2`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`r:A ring`; `p:A`; `a:num`; `b:num`; `a':num`; `b':num`]
      GL2_CARTAN_DIAG_CARTAN_REL_IFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MAP_EVERY EXISTS_TAC [`u1:A^2^2`; `u2:A^2^2`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
      RING_MATRIX_MAP_INJECTIVE) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_POW; RING_0; RING_MATRIX_MUL;
                 GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]) in
  let dcoset_same = prove
   (`!G (H:A->bool) x y z.
          H subgroup_of G /\ x IN group_carrier G /\ y IN group_carrier G /\
          z IN group_setmul G (right_coset G H x) H /\
          z IN group_setmul G (right_coset G H y) H
          ==> x IN group_setmul G (right_coset G H y) H`,
    let grp_eq1 = prove
     (`!G (u:A) v.
          u IN group_carrier G /\ v IN group_carrier G
          ==> group_mul G (group_inv G u) (group_mul G u v) = v /\
              group_mul G u (group_mul G (group_inv G u) v) = v`,
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RINV; GROUP_MUL_LID]) in
    let grp_eq2 = prove
     (`!G (p:A) q y r s.
          p IN group_carrier G /\ q IN group_carrier G /\
          y IN group_carrier G /\ r IN group_carrier G /\
          s IN group_carrier G
          ==> group_mul G p (group_mul G (group_mul G (group_mul G q y) r) s) =
              group_mul G (group_mul G (group_mul G p q) y) (group_mul G r s)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `group_mul G (r:A) s IN group_carrier G /\
                    group_mul G y (group_mul G r s) IN group_carrier G /\
                    group_mul G q y IN group_carrier G /\
                    group_mul G p q IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL]; ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC]]) in
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `(H:A->bool) subgroup_of G` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(y:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET] o
                GEN_REWRITE_RULE I [subgroup_of]) THEN
    ASM_SIMP_TAC[IN_DOUBLE_COSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A` STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `b2:A` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN `(a1:A) IN group_carrier G /\ b1 IN group_carrier G /\
                  a2 IN group_carrier G /\ b2 IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `group_mul G (group_inv G a1) (a2:A)` THEN
    EXISTS_TAC `group_mul G (b2:A) (group_inv G b1)` THEN
    REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
    SUBGOAL_THEN
     `x = group_mul G (group_inv G a1)
            (group_mul G (group_mul G (group_mul G a1 x) b1)
                         (group_inv G (b1:A)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                   GROUP_MUL_RINV; GROUP_MUL_RID; grp_eq1];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_comb o lhs o concl)) THEN
    MATCH_MP_TAC grp_eq2 THEN ASM_SIMP_TAC[GROUP_INV]) in
  let scalar_dcoset = prove
   (`!(k:B ring) (H:(B^2^2)->bool) c z d.
          H subgroup_of general_linear_group k /\
          c IN ring_carrier k /\ ring_unit k c /\
          d IN group_carrier(general_linear_group k) /\
          z IN group_setmul (general_linear_group k)
                 (right_coset (general_linear_group k) H d) H
          ==> group_mul (general_linear_group k)
                (ring_mat2 c (ring_0 k) (ring_0 k) c) z IN
              group_setmul (general_linear_group k)
               (right_coset (general_linear_group k) H
                 (group_mul (general_linear_group k)
                   (ring_mat2 c (ring_0 k) (ring_0 k) c) d)) H`,
    let central_dcoset = prove
     (`!G (H:A->bool) s d z.
          H subgroup_of G /\ s IN group_carrier G /\ d IN group_carrier G /\
          (!a. a IN H ==> group_mul G s a = group_mul G a s) /\
          z IN group_setmul G (right_coset G H d) H
          ==> group_mul G s z IN
              group_setmul G (right_coset G H (group_mul G s d)) H`,
      REWRITE_TAC[IN_DOUBLE_COSET] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1 o
                  GEN_REWRITE_RULE I [subgroup_of]) THEN
      SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `a:A` THEN EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!m. m IN group_carrier(general_linear_group k)
          ==> group_mul (general_linear_group k)
                (ring_mat2 c (ring_0 k) (ring_0 k) c) m =
              group_mul (general_linear_group k) m
                (ring_mat2 c (ring_0 k) (ring_0 k) (c:B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC central_dcoset THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_MUL_LZERO; RING_SUB_RZERO;
                   RING_MUL; RING_UNIT_MUL];
      X_GEN_TAC `a:B^2^2` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1 o
                  GEN_REWRITE_RULE I [subgroup_of]) THEN
      ASM_REWRITE_TAC[]]) in
  let dcoset_unique = prove
   (`!(r:A ring) (k:B ring) (h:A->B) p m n m' n'.
          DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
          m <= n /\ m' <= n' /\
          group_mul (general_linear_group k)
           (group_zpow (general_linear_group k)
             (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) m)
           (group_zpow (general_linear_group k)
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) n) IN
          group_setmul (general_linear_group k)
           (right_coset (general_linear_group k)
             (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group r)))
             (group_mul (general_linear_group k)
               (group_zpow (general_linear_group k)
                 (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) m')
               (group_zpow (general_linear_group k)
                 (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) n')))
           (IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group r)))
          ==> m = m' /\ n = n'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ring_unit k (h p)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k) IN
      group_carrier(general_linear_group k) /\
      ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p) IN
      group_carrier(general_linear_group k)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LZERO;
                   RING_MUL_RID; RING_MUL_LID; RING_SUB_RZERO];
      ALL_TAC] THEN
    ABBREV_TAC `N = num_of_int(abs m + abs n + abs m' + abs n')` THEN
    SUBGOAL_THEN
     `?a b a' b'. (m:int) = &a - &N /\ (n:int) = &b - &N /\
                  (m':int) = &a' - &N /\ (n':int) = &b' - &N`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `&N:int = abs m + abs n + abs m' + abs n'` ASSUME_TAC THENL
       [EXPAND_TAC "N" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`num_of_int(m + &N)`; `num_of_int(n + &N)`;
        `num_of_int(m' + &N)`; `num_of_int(n' + &N)`] THEN
      SUBGOAL_THEN `&0 <= (m:int) + &N /\ &0 <= (n:int) + &N /\
                    &0 <= (m':int) + &N /\ &0 <= (n':int) + &N`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `&N:int = abs m + abs n + abs m' + abs n'` THEN
        INT_ARITH_TAC;
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      let l = lhs(concl th) in is_var l && type_of l = `:int`))) THEN
    SUBGOAL_THEN `a:num = a' /\ b:num = b'` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
        diag_unique) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
      UNDISCH_TAC `&a - &N:int <= &b - &N` THEN INT_ARITH_TAC;
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
      UNDISCH_TAC `&a' - &N:int <= &b' - &N` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] diag_shift) THEN
    REWRITE_TAC[ASSUME `(h:A->B) p IN ring_carrier k`;
                ASSUME `ring_unit k ((h:A->B) p)`] THEN DISCH_THEN(fun th ->
      SUBST1_TAC(SYM(SPECL [`a:num`; `b:num`; `N:num`] th)) THEN
      SUBST1_TAC(SYM(SPECL [`a':num`; `b':num`; `N:num`] th))) THEN
    MATCH_MP_TAC scalar_dcoset THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_GL_SUBGROUP; RING_POW; RING_UNIT_POW;
                 GROUP_MUL; GROUP_ZPOW]) in
  let dcoset_exists =
    let clear_den = prove
     (`!(r:A ring) (k:B ring) (h:A->B) p c.
          DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
          c IN ring_carrier k
          ==> ?n0. !n. n0 <= n
                   ==> ?t. t IN ring_carrier r /\
                           h t = ring_mul k (ring_pow k (h p) n) c`,
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions])
          THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
        [RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW])
            THEN
      SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
        ALL_TAC] THEN
      SUBGOAL_THEN `!x. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
        THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
        ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B) p IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))
          THEN
      MP_TAC(ISPECL [`r:A ring`; `p:A`; `b:A`] DVR_IRREDUCIBLE_UNIT_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `n0:num` (X_CHOOSE_THEN `u:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `h:A->B`) THEN ASM_SIMP_TAC[] THEN
      DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul k ((h:A->B) (ring_mul r (ring_pow r p n0) u)) c = h a` THEN
      ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
      EXISTS_TAC `n0:num` THEN X_GEN_TAC `n:num` THEN
      DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC o REWRITE_RULE[LE_EXISTS])
          THEN
      EXISTS_TAC `ring_mul r (ring_pow r p d) (ring_mul r a v):A` THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; RING_POW_ADD] THEN RING_TAC THEN
      ASM_SIMP_TAC[RING_1]) in
    let scalar_cancel = prove
     (`!(k:B ring) x y.
          x IN ring_carrier k /\ ring_unit k x /\
          y IN group_carrier(general_linear_group k)
          ==> group_mul (general_linear_group k)
               (ring_mat2 (ring_inv k x) (ring_0 k) (ring_0 k) (ring_inv k x))
               (group_mul (general_linear_group k)
                 (ring_mat2 x (ring_0 k) (ring_0 k) x) y) = y`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_inv k x IN ring_carrier k /\
                    ring_unit k (ring_inv k (x:B))` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV; RING_UNIT_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mat2 x (ring_0 k) (ring_0 k) (x:B) IN
        group_carrier(general_linear_group k) /\
        ring_mat2 (ring_inv k x) (ring_0 k) (ring_0 k) (ring_inv k x) IN
        group_carrier(general_linear_group k)` STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
        ASM_SIMP_TAC[RING_0; RING_MUL; RING_MUL_RZERO; RING_SUB_RZERO;
                     RING_UNIT_MUL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group k)
          (ring_mat2 (ring_inv k x) (ring_0 k) (ring_0 k) (ring_inv k x))
          (ring_mat2 x (ring_0 k) (ring_0 k) (x:B)) =
        group_id(general_linear_group k)` SUBST1_TAC THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
        LOCALGL2_MAT2_MUL_TAC THEN
        ASM_SIMP_TAC[RING_MAT2_EQ; RING_MUL_LINV; RING_MUL_LZERO; RING_0;
                     RING_1; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO];
        ASM_SIMP_TAC[GROUP_MUL_LID]]) in
    prove
     (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (g:B^2^2).
          DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
          g IN group_carrier(general_linear_group k)
          ==> ?m n. m <= n /\
                g IN group_setmul (general_linear_group k)
                      (right_coset (general_linear_group k)
                        (IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group r)))
                        (group_mul (general_linear_group k)
                          (group_zpow (general_linear_group k)
                            (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1
                                k)) m)
                          (group_zpow (general_linear_group k)
                            (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))
                            n)))
                      (IMAGE (ring_matrix_map h)
                             (group_carrier(general_linear_group r)))`,
      REWRITE_TAC[FORALL_RING_MAT2] THEN
      MAP_EVERY X_GEN_TAC [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`;
                           `g11:B`; `g12:B`; `g21:B`; `g22:B`] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2])
          THEN
      STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
        [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_MUL;
         RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_POW]) THEN
      SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
        ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ring_unit k (h p)`
      STRIP_ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
        THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
        ASM_SIMP_TAC[FIELD_UNIT; RING_MONOMORPHISM_EQ_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `!n. ring_pow k ((h:A->B) p) n IN ring_carrier k /\
                        ring_unit k (ring_pow k (h p) n)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POW; RING_UNIT_POW]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k) IN
        group_carrier(general_linear_group k) /\
        ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p) IN
        group_carrier(general_linear_group k)` STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
        ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LZERO;
                     RING_MUL_RID; RING_MUL_LID; RING_SUB_RZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!m n. group_mul (general_linear_group k)
               (group_zpow (general_linear_group k)
                 (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) m)
               (group_zpow (general_linear_group k)
                 (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) n) IN
              group_carrier(general_linear_group k)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
      MAP_EVERY (fun v -> MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                                         `p:A`; v] clear_den))
        [`g11:B`; `g12:B`; `g21:B`; `g22:B`] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `n4:num`) THEN
      DISCH_THEN(X_CHOOSE_TAC `n3:num`) THEN
      DISCH_THEN(X_CHOOSE_TAC `n2:num`) THEN
      DISCH_THEN(X_CHOOSE_TAC `n1:num`) THEN
      MAP_EVERY (fun v ->
        FIRST_X_ASSUM(MP_TAC o SPEC `n1 + n2 + n3 + n4:num`) THEN
        ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN v MP_TAC))
        [`t1:A`; `t2:A`; `t3:A`; `t4:A`] THEN
      SUBGOAL_THEN `?N:num. (n1:num) + n2 + n3 + n4 = N`
        (X_CHOOSE_THEN `N:num` SUBST1_TAC) THENL
       [EXISTS_TAC `n1 + n2 + n3 + n4:num` THEN REFL_TAC; ALL_TAC] THEN
      REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `ring_matrix_map (h:A->B) (ring_mat2 t1 t2 t3 t4) =
        group_mul (general_linear_group k)
         (ring_mat2 (ring_pow k (h p) N) (ring_0 k) (ring_0 k)
                    (ring_pow k (h p) N))
         (ring_mat2 g11 g12 g21 g22)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2; GENERAL_LINEAR_GROUP] THEN
        LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
        REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_mat2 (t1:A) t2 t3 t4`]
        GL2_CARTAN_DECOMPOSITION) THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAT2] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
        MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
          `ring_sub r (ring_mul r t1 t4) (ring_mul r t2 t3):A`]
          RING_MONOMORPHISM_EQ_0) THEN
        ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC(INTEGRAL_DOMAIN_RULE
         `!k y a b c d:B.
            integral_domain k /\ y IN ring_carrier k /\
            a IN ring_carrier k /\ b IN ring_carrier k /\
            c IN ring_carrier k /\ d IN ring_carrier k /\ ~(y = ring_0 k) /\
            ~(ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_0 k)
            ==> ~(ring_sub k (ring_mul k (ring_mul k y a) (ring_mul k y d))
                    (ring_mul k (ring_mul k y b) (ring_mul k y c)) =
                  ring_0 k)`) THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
        ASM_SMT_TAC[FIELD_UNIT];
        ALL_TAC] THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`e:num`; `f:num`; `k1:A^2^2`; `k2:A^2^2`] THEN
      STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`&e - &N:int`; `&f - &N:int`] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[INT_ARITH `x - z:int <= y - z <=> x <= y`;
                        INT_OF_NUM_LE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!(m1:A^2^2) (m2:A^2^2). ring_matrix (r:A ring) m1 /\ ring_matrix r m2
          ==> ring_matrix_map (h:A->B) (ring_matrix_mul r m1 m2) =
              ring_matrix_mul (k:B ring) (ring_matrix_map h m1)
                              (ring_matrix_map h m2)`
      ASSUME_TAC THENL [ASM_SMT_TAC[RING_MATRIX_MAP_MUL]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:B ring`;
        `IMAGE (ring_matrix_map (h:A->B):A^2^2->B^2^2)
           (group_carrier(general_linear_group (r:A ring)))`;
        `ring_inv k (ring_pow k ((h:A->B) p) N)`;
        `group_mul (general_linear_group k)
          (ring_mat2 (ring_pow k ((h:A->B) p) N) (ring_0 k) (ring_0 k)
                     (ring_pow k (h p) N)) (ring_mat2 g11 g12 g21 g22)`;
        `ring_mat2 (ring_pow k ((h:A->B) p) e) (ring_0 k) (ring_0 k)
                   (ring_pow k (h p) f)`] scalar_dcoset) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MATRIX_MAP_GL_SUBGROUP; RING_INV; RING_UNIT_INV] THEN
        CONJ_TAC THENL
         [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
          ASM_SIMP_TAC[RING_0; RING_MUL; RING_MUL_RZERO; RING_SUB_RZERO;
                       RING_UNIT_MUL];
          ALL_TAC] THEN
        REWRITE_TAC[IN_DOUBLE_COSET] THEN
        MAP_EVERY EXISTS_TAC
         [`ring_matrix_map (h:A->B) (k1:A^2^2)`;
          `ring_matrix_map (h:A->B) (k2:A^2^2)`] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
        FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_MAT2; RING_0; RING_POW;
                     GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
        ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2; GENERAL_LINEAR_GROUP];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`; `e:num`; `f:num`; `N:num`]
        diag_shift) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[scalar_cancel]) in
  prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (g:B^2^2).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        g IN group_carrier(general_linear_group k)
        ==> ?!mn:int#int.
              FST mn <= SND mn /\
              g IN group_setmul (general_linear_group k)
                    (right_coset (general_linear_group k)
                      (IMAGE (ring_matrix_map h)
                             (group_carrier(general_linear_group r)))
                      (group_mul (general_linear_group k)
                        (group_zpow (general_linear_group k)
                          (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))
                          (FST mn))
                        (group_zpow (general_linear_group k)
                          (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))
                          (SND mn))))
                    (IMAGE (ring_matrix_map h)
                           (group_carrier(general_linear_group r)))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
    REWRITE_TAC[FST; SND; PAIR_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC dcoset_exists THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:int`; `n:int`; `m':int`; `n':int`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ring_unit k (h p)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k) IN
      group_carrier(general_linear_group k) /\
      ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p) IN
      group_carrier(general_linear_group k)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LZERO;
                   RING_MUL_RID; RING_MUL_LID; RING_SUB_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`;
                   `m:int`; `n:int`; `m':int`; `n':int`] dcoset_unique) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`general_linear_group (k:B ring):(B^2^2)group`;
      `IMAGE (ring_matrix_map (h:A->B):A^2^2->B^2^2)
         (group_carrier(general_linear_group (r:A ring)))`;
      `group_mul (general_linear_group (k:B ring))
         (group_zpow (general_linear_group k)
           (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
           (m:int))
         (group_zpow (general_linear_group k)
           (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))
           (n:int))`;
      `group_mul (general_linear_group (k:B ring))
         (group_zpow (general_linear_group k)
           (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
           (m':int))
         (group_zpow (general_linear_group k)
           (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))
           (n':int))`;
      `g:B^2^2`] dcoset_same) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_GL_SUBGROUP; GROUP_MUL; GROUP_ZPOW]);;

let GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON =
  let pow_reps = prove
   (`!(r:A ring) (p:A) (c:A->bool).
          p IN ring_carrier r /\ FINITE c /\ c SUBSET ring_carrier r /\
          (!x. x IN ring_carrier r
               ==> ?b. b IN c /\ ring_divides r p (ring_sub r x b))
          ==> !n. ?d. FINITE d /\ d SUBSET ring_carrier r /\
                      !x. x IN ring_carrier r
                          ==> ?b. b IN d /\
                                  ring_divides r (ring_pow r p n)
                                                 (ring_sub r x b)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c")))) THEN
    INDUCT_TAC THENL
     [EXISTS_TAC `{ring_0 r:A}` THEN
      REWRITE_TAC[FINITE_SING; SING_SUBSET; RING_0; IN_SING; UNWIND_THM2] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      REWRITE_TAC[ring_pow; ring_divides] THEN
      ASM_SIMP_TAC[RING_1; RING_SUB; RING_0] THEN
      EXISTS_TAC `ring_sub r x (ring_0 r):A` THEN
      ASM_SIMP_TAC[RING_SUB; RING_0; RING_MUL_LID];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")))) THEN
    EXISTS_TAC `{ring_add r a (ring_mul r (ring_pow r p n) b) |
                 (a:A) IN d /\ (b:A) IN c}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      ASM_MESON_TAC[SUBSET; RING_ADD; RING_MUL; RING_POW];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC))) THEN
    USE_THEN "c" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ring_divides]] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC))))) THEN
    EXISTS_TAC `ring_add r a (ring_mul r (ring_pow r p n) b):A` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (b:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ring_pow; RING_POW; RING_MUL; RING_ADD; RING_SUB] THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `q = ring_pow (r:A ring) p n` THEN
    UNDISCH_TAC `ring_sub r x a = ring_mul r (q:A) y` THEN
    UNDISCH_TAC `ring_sub r y b = ring_mul r (p:A) z` THEN
    RING_TAC) in
  let prime_reps = prove
   (`!(r:A ring) p.
          p IN ring_carrier r /\
          FINITE(ring_carrier(quotient_ring r (ideal_generated r {p})))
          ==> ?c. FINITE c /\ c SUBSET ring_carrier r /\
                  !x. x IN ring_carrier r
                      ==> ?b. b IN c /\ ring_divides r p (ring_sub r x b)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `j = ideal_generated r {p:A}` THEN
    SUBGOAL_THEN `ring_ideal r (j:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      ALL_TAC] THEN
    UNDISCH_TAC `FINITE(ring_carrier(quotient_ring r (j:A->bool)))` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!z. ?y. z IN {ring_coset r j a | a | a IN ring_carrier r}
              ==> (y:A) IN ring_carrier r /\ ring_coset r j y = z`
    MP_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; REWRITE_TAC[SKOLEM_THM]] THEN
    DISCH_THEN(X_CHOOSE_TAC `g:(A->bool)->A`) THEN
    EXISTS_TAC `IMAGE (g:(A->bool)->A)
                  {ring_coset r j a | a | a IN ring_carrier r}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXISTS_TAC `(g:(A->bool)->A) (ring_coset r j x)` THEN
    SUBGOAL_THEN `ring_coset r j (x:A) IN
                  {ring_coset r j a | a | (a:A) IN ring_carrier r}`
    ASSUME_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
                      ALL_TAC] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_coset r j (x:A)`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`;
                   `(g:(A->bool)->A) (ring_coset r j x)`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "j" THEN
    SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM;
             ASSUME `(p:A) IN ring_carrier r`]) in
  let elt_reps = prove
   (`!(r:A ring) p e.
          DVR r /\ ring_irreducible r p /\
          FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
          e IN ring_carrier r /\ ~(e = ring_0 r)
          ==> ?d. FINITE d /\ d SUBSET ring_carrier r /\
                  !x. x IN ring_carrier r
                      ==> ?b. b IN d /\ ring_divides r e (ring_sub r x b)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`; `e:A`] DVR_IRREDUCIBLE_UNIT_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:A`
      (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`] prime_reps) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`; `c:A->bool`] pow_reps) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A` THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
    EXISTS_TAC `ring_mul r (v:A) q` THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC) in
  let finite_image_factor = prove
   (`!(f:X->Y) (e:X->Z) s.
          FINITE(IMAGE e s) /\
          (!x y. x IN s /\ y IN s /\ e x = e y ==> f x = f y)
          ==> FINITE(IMAGE f s)`,
    (* ANT/algmisc.ml *)
    MATCH_ACCEPT_TAC FINITE_IMAGE_FACTOR) in
  let shift_factor = prove
   (`!(r:A ring) e a b c d w1 w2 w3 w4 b1 b2 b3 b4 i1.
          e = ring_sub r (ring_mul r b1 b4) (ring_mul r b2 b3) /\
          a IN ring_carrier r /\ b IN ring_carrier r /\
          c IN ring_carrier r /\ d IN ring_carrier r /\
          w1 IN ring_carrier r /\ w2 IN ring_carrier r /\
          w3 IN ring_carrier r /\ w4 IN ring_carrier r /\
          b1 IN ring_carrier r /\ b2 IN ring_carrier r /\
          b3 IN ring_carrier r /\ b4 IN ring_carrier r /\
          i1 IN ring_carrier r /\
          ring_mul r (ring_sub r (ring_mul r a d) (ring_mul r b c)) i1 =
          ring_1 r /\
          ring_mat2 (ring_add r a (ring_mul r e w1))
                    (ring_add r b (ring_mul r e w2))
                    (ring_add r c (ring_mul r e w3))
                    (ring_add r d (ring_mul r e w4))
          IN group_carrier(general_linear_group r)
          ==> ?m. m IN group_carrier(general_linear_group r) /\
                  ring_matrix_mul r
                   (ring_mat2 (ring_add r a (ring_mul r e w1))
                              (ring_add r b (ring_mul r e w2))
                              (ring_add r c (ring_mul r e w3))
                              (ring_add r d (ring_mul r e w4)))
                   (ring_mat2 b1 b2 b3 b4) =
                  ring_matrix_mul r
                   (ring_matrix_mul r (ring_mat2 a b c d)
                                      (ring_mat2 b1 b2 b3 b4)) m`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN
                         SUBST1_TAC(CONJUNCT1 th)) THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `ring_mat2 (ring_add (r:A ring) (ring_1 r) (ring_mul r (i1) (ring_sub r
       (ring_mul
       r (b4) (ring_add r (ring_mul r (ring_sub r (ring_mul r (d) (w1))
       (ring_mul r (b) (w3))) (b1)) (ring_mul r (ring_sub r (ring_mul r (d)
       (w2)) (ring_mul r (b) (w4))) (b3)))) (ring_mul r (b2) (ring_add r
       (ring_mul r (ring_sub r (ring_mul r (a) (w3)) (ring_mul r (c) (w1)))
       (b1)) (ring_mul r (ring_sub r (ring_mul r (a) (w4)) (ring_mul r (c)
       (w2))) (b3))))))) (ring_mul r (i1) (ring_sub r (ring_mul r (b4)
       (ring_add r (ring_mul r (ring_sub r (ring_mul r (d) (w1)) (ring_mul r
       (b) (w3))) (b2)) (ring_mul r (ring_sub r (ring_mul r (d) (w2)) (ring_mul
       r (b) (w4))) (b4)))) (ring_mul r (b2) (ring_add r (ring_mul r (ring_sub
       r (ring_mul r (a) (w3)) (ring_mul r (c) (w1))) (b2)) (ring_mul r
       (ring_sub r (ring_mul r (a) (w4)) (ring_mul r (c) (w2))) (b4))))))
       (ring_mul r (i1) (ring_sub r (ring_mul r (b1) (ring_add r (ring_mul r
       (ring_sub r (ring_mul r (a) (w3)) (ring_mul r (c) (w1))) (b1)) (ring_mul
       r (ring_sub r (ring_mul r (a) (w4)) (ring_mul r (c) (w2))) (b3))))
       (ring_mul r (b3) (ring_add r (ring_mul r (ring_sub r (ring_mul r (d)
       (w1)) (ring_mul r (b) (w3))) (b1)) (ring_mul r (ring_sub r (ring_mul r
       (d) (w2)) (ring_mul r (b) (w4))) (b3)))))) (ring_add r (ring_1 r)
       (ring_mul r (i1) (ring_sub r (ring_mul r (b1) (ring_add r (ring_mul r
       (ring_sub r (ring_mul r (a) (w3)) (ring_mul r (c) (w1))) (b2)) (ring_mul
       r (ring_sub r (ring_mul r (a) (w4)) (ring_mul r (c) (w2))) (b4))))
       (ring_mul r (b3) (ring_add r (ring_mul r (ring_sub r (ring_mul r (d)
       (w1)) (ring_mul r (b) (w3))) (b2)) (ring_mul r (ring_sub r (ring_mul r
       (d) (w2)) (ring_mul r (b) (w4))) (b4)))))))` THEN
    UNDISCH_TAC `ring_mat2 (ring_add r a (ring_mul r (ring_sub r
       (ring_mul r b1 b4) (ring_mul r b2 b3)) w1))
       (ring_add r b (ring_mul r (ring_sub r
       (ring_mul r b1 b4) (ring_mul r b2 b3)) w2))
       (ring_add r c (ring_mul r (ring_sub r
       (ring_mul r b1 b4) (ring_mul r b2 b3)) w3))
       (ring_add r d (ring_mul r (ring_sub r
       (ring_mul r b1 b4) (ring_mul r b2 b3)) w4))
       IN group_carrier(general_linear_group (r:A ring))` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `j2:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
    REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
     [EXISTS_TAC `ring_mul r (ring_sub r (ring_mul r a d) (ring_mul r b c))
                             (j2:A)` THEN
      CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
      LOCALGL2_MAT2_MUL_RW_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC]) in
  let shift_factor_mat2 = prove
   (`!(r:A ring) e a b c d w1 w2 w3 w4 b1 b2 b3 b4 i1.
          e = ring_sub r (ring_mul r b1 b4) (ring_mul r b2 b3) /\
          a IN ring_carrier r /\ b IN ring_carrier r /\
          c IN ring_carrier r /\ d IN ring_carrier r /\
          w1 IN ring_carrier r /\ w2 IN ring_carrier r /\
          w3 IN ring_carrier r /\ w4 IN ring_carrier r /\
          b1 IN ring_carrier r /\ b2 IN ring_carrier r /\
          b3 IN ring_carrier r /\ b4 IN ring_carrier r /\
          i1 IN ring_carrier r /\
          ring_mul r (ring_sub r (ring_mul r a d) (ring_mul r b c)) i1 =
          ring_1 r /\
          ring_mat2 (ring_add r a (ring_mul r e w1))
                    (ring_add r b (ring_mul r e w2))
                    (ring_add r c (ring_mul r e w3))
                    (ring_add r d (ring_mul r e w4))
          IN group_carrier(general_linear_group r)
          ==> ?z1 z2 z3 z4.
                ring_mat2 z1 z2 z3 z4 IN
                  group_carrier(general_linear_group r) /\
                  ring_matrix_mul r
                   (ring_mat2 (ring_add r a (ring_mul r e w1))
                              (ring_add r b (ring_mul r e w2))
                              (ring_add r c (ring_mul r e w3))
                              (ring_add r d (ring_mul r e w4)))
                   (ring_mat2 b1 b2 b3 b4) =
                  ring_matrix_mul r
                   (ring_matrix_mul r (ring_mat2 a b c d)
                                      (ring_mat2 b1 b2 b3 b4))
                   (ring_mat2 z1 z2 z3 z4)`,
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP shift_factor) THEN
    DISCH_THEN(X_CHOOSE_TAC `m:A^2^2`) THEN
    MAP_EVERY EXISTS_TAC
     [`(m:A^2^2)$1$1`; `(m:A^2^2)$1$2`; `(m:A^2^2)$2$1`; `(m:A^2^2)$2$2`] THEN
    ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND]) in
  let cancel_scalar = prove
   (`!(k:B ring) p q g1 g2 g3 g4 c1 c2 c3 c4 x1 x2 x3 x4 y1 y2 y3 y4
       z1 z2 z3 z4.
          p IN ring_carrier k /\ q IN ring_carrier k /\
          g1 IN ring_carrier k /\ g2 IN ring_carrier k /\
          g3 IN ring_carrier k /\ g4 IN ring_carrier k /\
          c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
          c3 IN ring_carrier k /\ c4 IN ring_carrier k /\
          x1 IN ring_carrier k /\ x2 IN ring_carrier k /\
          x3 IN ring_carrier k /\ x4 IN ring_carrier k /\
          y1 IN ring_carrier k /\ y2 IN ring_carrier k /\
          y3 IN ring_carrier k /\ y4 IN ring_carrier k /\
          z1 IN ring_carrier k /\ z2 IN ring_carrier k /\
          z3 IN ring_carrier k /\ z4 IN ring_carrier k /\
          ring_mul k p q = ring_1 k /\
          ring_mul k p g1 = c1 /\ ring_mul k p g2 = c2 /\
          ring_mul k p g3 = c3 /\ ring_mul k p g4 = c4 /\
          ring_matrix_mul k (ring_mat2 y1 y2 y3 y4) (ring_mat2 c1 c2 c3 c4) =
          ring_matrix_mul k
           (ring_matrix_mul k (ring_mat2 x1 x2 x3 x4) (ring_mat2 c1 c2 c3 c4))
           (ring_mat2 z1 z2 z3 z4)
          ==> ring_matrix_mul k (ring_mat2 y1 y2 y3 y4)
                                (ring_mat2 g1 g2 g3 g4) =
              ring_matrix_mul k
               (ring_matrix_mul k (ring_mat2 x1 x2 x3 x4)
                                  (ring_mat2 g1 g2 g3 g4))
               (ring_mat2 z1 z2 z3 z4)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MP_TAC(last(CONJUNCTS th)) THEN
                         STRIP_ASSUME_TAC th) THEN
    LOCALGL2_MAT2_MUL_RW_TAC THEN TRY RING_CARRIER_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC) in
  let clear_den4 = prove
   (`!(r:A ring) (k:B ring) (h:A->B) p g1 g2 g3 g4.
          DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
          g1 IN ring_carrier k /\ g2 IN ring_carrier k /\
          g3 IN ring_carrier k /\ g4 IN ring_carrier k
          ==> ?n b1 b2 b3 b4.
                b1 IN ring_carrier r /\ b2 IN ring_carrier r /\
                b3 IN ring_carrier r /\ b4 IN ring_carrier r /\
                h b1 = ring_mul k (ring_pow k (h p) n) g1 /\
                h b2 = ring_mul k (ring_pow k (h p) n) g2 /\
                h b3 = ring_mul k (ring_pow k (h p) n) g3 /\
                h b4 = ring_mul k (ring_pow k (h p) n) g4`,
    let clear_den = prove
     (`!(r:A ring) (k:B ring) (h:A->B) p c.
          DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
          c IN ring_carrier k
          ==> ?n0. !n. n0 <= n
                   ==> ?t. t IN ring_carrier r /\
                           h t = ring_mul k (ring_pow k (h p) n) c`,
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions])
          THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
        [RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW])
            THEN
      SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
        ALL_TAC] THEN
      SUBGOAL_THEN `!x. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
        THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
        ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B) p IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))
          THEN
      MP_TAC(ISPECL [`r:A ring`; `p:A`; `b:A`] DVR_IRREDUCIBLE_UNIT_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `n0:num` (X_CHOOSE_THEN `u:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `h:A->B`) THEN ASM_SIMP_TAC[] THEN
      DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul k ((h:A->B) (ring_mul r (ring_pow r p n0) u)) c = h a` THEN
      ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
      EXISTS_TAC `n0:num` THEN X_GEN_TAC `n:num` THEN
      DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC o REWRITE_RULE[LE_EXISTS])
          THEN
      EXISTS_TAC `ring_mul r (ring_pow r p d) (ring_mul r a v):A` THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; RING_POW_ADD] THEN RING_TAC THEN
      ASM_SIMP_TAC[RING_1]) in
    REPEAT STRIP_TAC THEN
    MAP_EVERY (fun (g,n) ->
      MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; g] clear_den) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC n))
     [`g1:B`,`n1:num`; `g2:B`,`n2:num`; `g3:B`,`n3:num`; `g4:B`,`n4:num`] THEN
    EXISTS_TAC `n1 + n2 + n3 + n4:num` THEN
    MAP_EVERY (fun b ->
      FIRST_X_ASSUM(MP_TAC o SPEC `n1 + n2 + n3 + n4:num`) THEN
      ANTS_TAC THENL [ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN b STRIP_ASSUME_TAC)])
     [`b4:A`; `b3:A`; `b2:A`; `b1:A`] THEN
    MAP_EVERY EXISTS_TAC [`b1:A`; `b2:A`; `b3:A`; `b4:A`] THEN
    ASM_REWRITE_TAC[]) in
  let integral_scale = prove
   (`!(r:A ring) (k:B ring) (h:A->B) p g1 g2 g3 g4.
          DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
          ring_mat2 g1 g2 g3 g4 IN group_carrier(general_linear_group k)
          ==> ?n b1 b2 b3 b4 q.
                b1 IN ring_carrier r /\ b2 IN ring_carrier r /\
                b3 IN ring_carrier r /\ b4 IN ring_carrier r /\
                q IN ring_carrier k /\
                ring_mul k (ring_pow k (h p) n) q = ring_1 k /\
                ring_mul k (ring_pow k (h p) n) g1 = h b1 /\
                ring_mul k (ring_pow k (h p) n) g2 = h b2 /\
                ring_mul k (ring_pow k (h p) n) g3 = h b3 /\
                ring_mul k (ring_pow k (h p) n) g4 = h b4 /\
                ~(ring_sub r (ring_mul r b1 b4) (ring_mul r b2 b3) =
                  ring_0 r)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM)
    THEN
    FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
    REWRITE_TAC[ring_unit] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`;
                   `g1:B`; `g2:B`; `g3:B`; `g4:B`] clear_den4) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
      (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A` STRIP_ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `b1:A`; `b2:A`; `b3:A`; `b4:A`] THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
      THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_pow k ((h:A->B) p) n = ring_0 k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (ring_pow k ((h:A->B) p) n)
                   (ring_inv k (ring_pow k (h p) n)) = ring_1 k /\
                  ring_inv k (ring_pow k ((h:A->B) p) n) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_POW; RING_INV]; ALL_TAC] THEN
    EXISTS_TAC `ring_inv k (ring_pow k ((h:A->B) p) n)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `h:A->B`) THEN
    FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
      [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check
      (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
                 rator(lhs(concl th)) = `h:A->B`))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (fun th -> is_eq(concl th) && rhs(concl th) = `ring_1 (k:B ring)`))) THEN
    RING_TAC) in
  let residue_shift = prove
   (`!(r:A ring) e x y z.
          e IN ring_carrier r /\ x IN ring_carrier r /\
          y IN ring_carrier r /\ z IN ring_carrier r /\
          ring_divides r e (ring_sub r x z) /\
          ring_divides r e (ring_sub r y z)
          ==> ?w. w IN ring_carrier r /\ y = ring_add r x (ring_mul r e w)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)))
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)))))))) THEN
    EXISTS_TAC `ring_sub r (v:A) u` THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC) in
  let coset_absorb = prove
   (`!G K x y m:A.
          K subgroup_of G /\ x IN group_carrier G /\ m IN K /\
          y = group_mul G x m
          ==> left_coset G x K = left_coset G y K`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(m:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_LID]) in
  prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (g:B^2^2).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
        g IN group_carrier(general_linear_group k)
        ==> FINITE {left_coset (general_linear_group k) x
                      (IMAGE (ring_matrix_map h)
                             (group_carrier(general_linear_group r))) | x |
                    x IN right_coset (general_linear_group k)
                          (IMAGE (ring_matrix_map h)
                                 (group_carrier(general_linear_group r)))
                          g}`,
    (MAP_EVERY X_GEN_TAC [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`] THEN
    REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`g1:B`; `g2:B`; `g3:B`; `g4:B`] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
       FIELD_OF_FRACTIONS_IMP_MONOMORPHISM)) THEN
    (MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`;
                   `g1:B`; `g2:B`; `g3:B`; `g4:B`] integral_scale) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
      (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
      (X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC))))))) THEN
    (MP_TAC(ISPECL [`r:A ring`; `p:A`;
      `ring_sub r (ring_mul r b1 b4) (ring_mul r (b2:A) b3)`] elt_reps) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC]) THEN
    (DISCH_THEN(X_CHOOSE_THEN `dd:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `R:A->A`)) THEN
    (REWRITE_TAC[RIGHT_COSET_AS_IMAGE; SIMPLE_IMAGE; GSYM IMAGE_o;
       o_DEF]) THEN
    (MATCH_MP_TAC(ISPEC
      `\m:A^2^2. (R(m$1$1):A, R(m$1$2):A, R(m$2$1):A, R(m$2$2):A)`
      (ONCE_REWRITE_RULE[SWAP_FORALL_THM] finite_image_factor)) THEN
    BETA_TAC THEN CONJ_TAC) THENL
    [(MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(dd:A->bool) CROSS dd CROSS dd CROSS dd` THEN
    ASM_SIMP_TAC[FINITE_CROSS] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS; FORALL_RING_MAT2;
                RING_MAT2_COMPONENT; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[]); ALL_TAC] THEN
    (REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
      IN_GENERAL_LINEAR_GROUP_MAT2; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x1:A`; `x2:A`; `x3:A`; `x4:A`] THEN
    MAP_EVERY X_GEN_TAC [`y1:A`; `y2:A`; `y3:A`; `y4:A`] THEN
    STRIP_TAC) THEN
    (SUBGOAL_THEN
     `!u v. u IN ring_carrier r /\ v IN ring_carrier r /\ (R:A->A) u = R v
            ==> ?w. w IN ring_carrier r /\
                    v = ring_add r u
                         (ring_mul r (ring_sub r (ring_mul r b1 b4)
                                      (ring_mul r b2 b3)) w)`
     MP_TAC THENL
    [REPEAT STRIP_TAC THEN MATCH_MP_TAC residue_shift THEN
     EXISTS_TAC `(R:A->A) u` THEN
     FIRST_ASSUM(fun th ->
       MP_TAC(SPEC `u:A` th) THEN MP_TAC(SPEC `v:A` th)) THEN
     ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
     REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN ASM SET_TAC[];
     ALL_TAC]) THEN
    (DISCH_THEN(fun th -> MAP_EVERY (fun (u,v) -> MP_TAC(SPECL [u;v] th))
      [`x1:A`,`y1:A`; `x2:A`,`y2:A`; `x3:A`,`y3:A`; `x4:A`,`y4:A`]) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun w -> DISCH_THEN(X_CHOOSE_THEN w
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))
      [`w4:A`; `w3:A`; `w2:A`; `w1:A`]) THEN
    (FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_irreducible])
    THEN MP_TAC(ASSUME `ring_unit (r:A ring)
       (ring_sub r (ring_mul r x1 x4) (ring_mul r x2 x3))`) THEN
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `i1:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
    MP_TAC(ISPECL [`r:A ring`;
      `ring_sub (r:A ring) (ring_mul r b1 b4) (ring_mul r b2 b3)`;
      `x1:A`; `x2:A`; `x3:A`; `x4:A`; `w1:A`; `w2:A`; `w3:A`; `w4:A`;
      `b1:A`; `b2:A`; `b3:A`; `b4:A`; `i1:A`] shift_factor_mat2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z1:A` (X_CHOOSE_THEN `z2:A` (X_CHOOSE_THEN `z3:A`
     (X_CHOOSE_THEN `z4:A` (CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
       STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2] th))
      (LABEL_TAC "zeq"))))))) THEN
    (MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
      [`r:A ring`; `k:B ring`; `h:A->B`] RING_MATRIX_MAP_GL_SUBGROUP)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    (MATCH_MP_TAC coset_absorb THEN
    EXISTS_TAC `ring_matrix_map (h:A->B) (ring_mat2 z1 z2 z3 z4)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
    [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
     FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1 o
       GEN_REWRITE_RULE I [subgroup_of]) THEN
     MATCH_MP_TAC FUN_IN_IMAGE THEN
     ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2];
     MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
    (REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_MAP_MAT2] THEN
    MATCH_MP_TAC cancel_scalar THEN
    MAP_EVERY EXISTS_TAC [`ring_pow (k:B ring) ((h:A->B) p) n`; `q:B`;
      `(h:A->B) b1`; `(h:A->B) b2`; `(h:A->B) b3`; `(h:A->B) b4`] THEN
    REPEAT CONJ_TAC THEN FIRST
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MATCH_MP_TAC RING_POW THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      ASM_REWRITE_TAC[] THEN NO_TAC;
      USE_THEN "zeq" (MP_TAC o AP_TERM `ring_matrix_map (h:A->B):A^2^2->B^2^2`)
      THEN ASM_SIMP_TAC[ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
        RING_MATRIX_MAP_MUL; RING_MATRIX_MUL; RING_MATRIX_MAT2;
        RING_MATRIX_MAP_MAT2] THEN NO_TAC]));;

let GL2_COLUMN_TRIANGULAR = prove
 (`!r a b c d:A.
        valuation_ring r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ?x y z u m.
              x IN ring_carrier r /\ y IN ring_carrier r /\
              z IN ring_carrier r /\ ring_unit r u /\
              ring_mul r x z =
              ring_mul r u (ring_sub r (ring_mul r a d) (ring_mul r b c)) /\
              m IN group_carrier(general_linear_group r) /\
              ring_mat2 a b c d =
              ring_matrix_mul r (ring_mat2 x y (ring_0 r) z) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_divides r c d \/ ring_divides r d (c:A)` MP_TAC THENL
   [ASM_MESON_TAC[valuation_ring]; ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `t:A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_sub r b (ring_mul r a t):A`; `a:A`; `c:A`;
      `ring_neg r (ring_1 r):A`;
      `ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (t:A)`];
    MAP_EVERY EXISTS_TAC
     [`ring_sub r a (ring_mul r b t):A`; `b:A`; `d:A`; `ring_1 r:A`;
      `ring_mat2 (ring_1 r) (ring_0 r) t (ring_1 r):A^2^2`]] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_SUB; RING_MUL; RING_NEG; RING_UNIT_1;
               RING_UNIT_NEG_EQ; RING_MUL_LZERO; RING_MUL_LID;
               RING_SUB_LZERO; RING_SUB_RZERO] THEN
  (CONJ_TAC THENL [LOCALGL2_RING_TAC; ALL_TAC]) THEN
  LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC);;

let GL2_UPPER_HECKE_REP = prove
 (`!r (p:A) (c:A->bool) a y d e.
        DVR r /\ ring_irreducible r p /\ c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?b. b IN c /\ ring_divides r p (ring_sub r x b)) /\
        a IN ring_carrier r /\ y IN ring_carrier r /\ d IN ring_carrier r /\
        ring_unit r e /\ ring_mul r a d = ring_mul r p e
        ==> ?i m. i IN (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p INSERT
                        IMAGE (\b. ring_mat2 p b (ring_0 r) (ring_1 r)) c) /\
                  m IN group_carrier(general_linear_group r) /\
                  ring_mat2 a y (ring_0 r) d = ring_matrix_mul r i m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p IN ring_carrier r /\ ~(p = ring_0 r) /\ ~ring_unit r (p:A)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (r:A ring) /\ ring_prime r (p:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN; PID_IRREDUCIBLE_EQ_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r p a \/ ring_divides r p (d:A)` MP_TAC THENL
   [UNDISCH_TAC `ring_prime r (p:A)` THEN REWRITE_TAC[ring_prime] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[RING_MUL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `t:A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
   [SUBGOAL_THEN `ring_mul r t d = (e:A)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_mul r t d:A`; `e:A`]
        INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit r t /\ ring_unit r (d:A)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_MUL_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `?d'. d' IN ring_carrier r /\ ring_mul r d d' = ring_1 r:A`
    (X_CHOOSE_THEN `d':A` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?b0 q. b0 IN c /\ q IN ring_carrier r /\
             ring_sub r (ring_mul r y d') b0 = ring_mul r p (q:A)`
    (X_CHOOSE_THEN `b0:A` (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)) THENL
     [ASM_SMT_TAC[ring_divides; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `(b0:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mat2 p b0 (ring_0 r) (ring_1 r):A^2^2`;
      `ring_mat2 t (ring_mul r q d) (ring_0 r) d:A^2^2`] THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    REPEAT CONJ_TAC THENL
     [DISJ2_TAC THEN EXISTS_TAC `b0:A` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]; ASM_SIMP_TAC[RING_MUL]; REWRITE_TAC[RING_0];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL];
      LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN RING_TAC];
    SUBGOAL_THEN `ring_mul r a t = (e:A)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_mul r a t:A`; `e:A`]
        INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p:A^2^2`;
      `ring_mat2 a y (ring_0 r) t:A^2^2`] THEN
    REWRITE_TAC[IN_INSERT; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL] THEN
    LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC]);;

let GL2_HECKE_REPS_RING_MATRIX = prove
 (`!r (p:A) c i.
        p IN ring_carrier r /\ c SUBSET ring_carrier r /\
        i IN (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p INSERT
              IMAGE (\b. ring_mat2 p b (ring_0 r) (ring_1 r)) c)
        ==> ring_matrix r i`,
  REWRITE_TAC[IN_INSERT; IN_IMAGE; SUBSET] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1]);;

let GL2_HECKE_REP_EXISTS = prove
 (`!r (p:A) (c:A->bool) (a:A^2^2) (b:A^2^2).
        DVR r /\ ring_irreducible r p /\ c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?b. b IN c /\ ring_divides r p (ring_sub r x b)) /\
        a IN group_carrier(general_linear_group r) /\
        b IN group_carrier(general_linear_group r)
        ==> ?i m. i IN (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p INSERT
                        IMAGE (\b. ring_mat2 p b (ring_0 r) (ring_1 r)) c) /\
                  m IN group_carrier(general_linear_group r) /\
                  ring_matrix_mul r
                   (ring_matrix_mul r a
                     (ring_mat2 p (ring_0 r) (ring_0 r) (ring_1 r))) b =
                  ring_matrix_mul r i m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix r (a:A^2^2) /\ ring_unit r (ring_matrix_det r a) /\
    ring_matrix r (b:A^2^2) /\ ring_unit r (ring_matrix_det r b)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(a:A^2^2) IN group_carrier(general_linear_group r)`;
      `(b:A^2^2) IN group_carrier(general_linear_group r)`] THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `a:A^2^2`] RING_MATRIX_DET) THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `b:A^2^2`] RING_MATRIX_DET) THEN
  SUBGOAL_THEN
   `ring_matrix r (ring_matrix_mul r (ring_matrix_mul r a
       (ring_mat2 p (ring_0 r) (ring_0 r) (ring_1 r))) (b:A^2^2)) /\
    ring_matrix_det r (ring_matrix_mul r (ring_matrix_mul r a
       (ring_mat2 p (ring_0 r) (ring_0 r) (ring_1 r))) (b:A^2^2)) =
    ring_mul r p (ring_mul r (ring_matrix_det r a) (ring_matrix_det r b))`
  MP_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_MAT2;
                 RING_0; RING_1; RING_MATRIX_DET_MAT2] THEN
    LOCALGL2_RING_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`ring_matrix_mul r (ring_matrix_mul r (a:A^2^2)
       (ring_mat2 p (ring_0 r) (ring_0 r) (ring_1 r))) (b:A^2^2)`,
           `mm:A^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`x11:A`; `x12:A`; `x21:A`; `x22:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `x11:A`; `x12:A`; `x21:A`; `x22:A`]
    GL2_COLUMN_TRIANGULAR) THEN
  ASM_SIMP_TAC[DVR_IMP_VALUATION_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `z:A`
    (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `m0:A^2^2` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `c:A->bool`; `x:A`; `y:A`; `z:A`;
    `ring_mul r u (ring_mul r (ring_matrix_det r (a:A^2^2))
                               (ring_matrix_det r (b:A^2^2)))`]
    GL2_UPPER_HECKE_REP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL] THEN LOCALGL2_RING_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A^2^2` (X_CHOOSE_THEN `m1:A^2^2`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`i:A^2^2`; `ring_matrix_mul r (m1:A^2^2) (m0:A^2^2)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
    THEN MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `p:A`; `c:A->bool`; `i:A^2^2`]
      GL2_HECKE_REPS_RING_MATRIX) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC;
                 GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]]);;


let GL2_HECKE_REP_UNIQUE = prove
 (`!r (p:A) (c:A->bool) i j m11 m12 m21 m22.
        ring_irreducible r p /\ c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!b. b IN c /\ ring_divides r p (ring_sub r x b)) /\
        i IN (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p INSERT
              IMAGE (\b. ring_mat2 p b (ring_0 r) (ring_1 r)) c) /\
        j IN (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p INSERT
              IMAGE (\b. ring_mat2 p b (ring_0 r) (ring_1 r)) c) /\
        m11 IN ring_carrier r /\ m12 IN ring_carrier r /\
        m21 IN ring_carrier r /\ m22 IN ring_carrier r /\
        j = ring_matrix_mul r i (ring_mat2 m11 m12 m21 m22)
        ==> i = j`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
  REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  SUBGOAL_THEN `p IN ring_carrier r /\ ~ring_unit r (p:A)` STRIP_ASSUME_TAC
  THENL [UNDISCH_TAC `ring_irreducible r (p:A)` THEN
         SIMP_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN c ==> x IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A->bool) SUBSET ring_carrier r` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE DISCH_TAC) THEN
  TRY(SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  TRY(SUBGOAL_THEN `(x':A) IN ring_carrier r` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  LOCALGL2_MAT2_MUL_RW_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THENL
   [UNDISCH_TAC `~ring_unit r (p:A)` THEN
    MATCH_MP_TAC(TAUT `a ==> ~a ==> b`) THEN
    REWRITE_TAC[ring_unit] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `m22:A` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; RING_TAC]];
    UNDISCH_TAC `~ring_unit r (p:A)` THEN
    MATCH_MP_TAC(TAUT `a ==> ~a ==> b`) THEN
    REWRITE_TAC[ring_unit] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `m11:A` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; RING_TAC]];
    SUBGOAL_THEN `ring_sub r x' (x:A) = ring_mul r p m12` MP_TAC THENL
     [RING_TAC; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_divides r p (ring_sub r x' (x:A)) /\
      ring_divides r p (ring_sub r x' (x':A))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0] THEN
      REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
      EXISTS_TAC `m12:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `!x:A. x IN ring_carrier r
                 ==> ?!b. b IN c /\ ring_divides r (p:A) (ring_sub r x b)` THEN
    DISCH_THEN(MP_TAC o SPEC `x':A`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

let GL2_HECKE_REPS_IN_DOUBLE_COSET = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool) i.
        ring_homomorphism(r,k) h /\ p IN ring_carrier r /\
        c SUBSET ring_carrier r /\
        i IN (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p INSERT
              IMAGE (\b. ring_mat2 p b (ring_0 r) (ring_1 r)) c)
        ==> ring_matrix_map h i IN
            group_setmul (general_linear_group k)
             (right_coset (general_linear_group k)
               (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group r)))
               (ring_matrix_map h
                 (ring_mat2 p (ring_0 r) (ring_0 r) (ring_1 r))))
             (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group r)))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT;
              FORALL_IN_IMAGE] THEN
  REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_DOUBLE_COSET; RING_MATRIX_MAT2; RING_0;
               RING_1] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r):A^2^2`;
      `ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r):A^2^2`];
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mat2 (ring_1 r) b (ring_0 r) (ring_1 r):A^2^2`;
      `ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r):A^2^2`]] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_MUL_LID; RING_MUL_RID; RING_SUB_LZERO; RING_SUB_RZERO;
               RING_UNIT_NEG_EQ; RING_UNIT_1] THEN
  AP_TERM_TAC THEN LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC);;

let GL2_HECKE_LOCAL_SETUP = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A).
        field_of_fractions(r,k) h /\ p IN ring_carrier r /\ ~(p = ring_0 r)
        ==> ring_matrix_map h (ring_mat2 p (ring_0 r) (ring_0 r) (ring_1 r))
              IN group_carrier(general_linear_group k) /\
            group_setmul (general_linear_group k)
             (right_coset (general_linear_group k)
               (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group r)))
               (ring_matrix_map h
                 (ring_mat2 p (ring_0 r) (ring_0 r) (ring_1 r))))
             (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group r)))
            SUBSET group_carrier(general_linear_group k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(h:A->B)(ring_0 r) = ring_0 k /\ h(ring_1 r) = ring_1 k /\
      h p IN ring_carrier k /\ ~(h p = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
                    RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RID; RING_MUL_LZERO;
                 RING_SUB_RZERO; FIELD_UNIT];
    DISCH_TAC THEN MATCH_MP_TAC GROUP_SETMUL THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_map (h:A->B))
        (group_carrier(general_linear_group r:(A^2^2)group))
      subgroup_of general_linear_group k`
    MP_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_MAP_GL_SUBGROUP]; ALL_TAC] THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[RIGHT_COSET]]);;

let GL2_HECKE_REPS_IN_GL = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool) i.
        field_of_fractions(r,k) h /\ p IN ring_carrier r /\
        ~(p = ring_0 r) /\ c SUBSET ring_carrier r /\
        i IN (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p INSERT
              IMAGE (\b. ring_mat2 p b (ring_0 r) (ring_1 r)) c)
        ==> ring_matrix r i /\
            ring_matrix_map h i IN group_carrier(general_linear_group k)`,
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[GL2_HECKE_REPS_RING_MATRIX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    GL2_HECKE_LOCAL_SETUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `c:A->bool`;
                 `i:A^2^2`] GL2_HECKE_REPS_IN_DOUBLE_COSET) THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM] THEN SET_TAC[]);;

let GL2_HECKE_DOUBLE_COSET_REP = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool) z.
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?b. b IN c /\ ring_divides r p (ring_sub r x b)) /\
        z IN group_setmul (general_linear_group k)
              (right_coset (general_linear_group k)
                (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group r)))
                (ring_matrix_map h
                  (ring_mat2 p (ring_0 r) (ring_0 r) (ring_1 r))))
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group r)))
        ==> ?i. i IN (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p INSERT
                      IMAGE (\b. ring_mat2 p b (ring_0 r) (ring_1 r)) c) /\
                left_coset (general_linear_group k) z
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r))) =
                left_coset (general_linear_group k) (ring_matrix_map h i)
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `p IN ring_carrier r /\ ~(p = ring_0 r:A)` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    GL2_HECKE_LOCAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:B^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                 `ring_mat2 p (ring_0 r) (ring_0 r) (ring_1 r):A^2^2`;
                 `z:B^2^2`] RING_MATRIX_MAP_DOUBLE_COSET) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A^2^2` (X_CHOOSE_THEN `b:A^2^2`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `c:A->bool`; `a:A^2^2`; `b:A^2^2`]
    GL2_HECKE_REP_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A^2^2` (X_CHOOSE_THEN `m:A^2^2`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `i:A^2^2` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `c:A->bool`;
                 `i:A^2^2`] GL2_HECKE_REPS_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `i:A^2^2`;
                 `ring_matrix_mul r (i:A^2^2) (m:A^2^2)`]
    RING_MATRIX_MAP_LEFT_COSET_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `m:A^2^2` THEN
    ASM_REWRITE_TAC[]]);;

let GL2_HECKE_LEFT_COSETS_DISTINCT = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool) i j.
        field_of_fractions(r,k) h /\ ring_irreducible r p /\
        c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!b. b IN c /\ ring_divides r p (ring_sub r x b)) /\
        i IN (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p INSERT
              IMAGE (\b. ring_mat2 p b (ring_0 r) (ring_1 r)) c) /\
        j IN (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p INSERT
              IMAGE (\b. ring_mat2 p b (ring_0 r) (ring_1 r)) c) /\
        left_coset (general_linear_group k) (ring_matrix_map h i)
         (IMAGE (ring_matrix_map h)
                (group_carrier(general_linear_group r))) =
        left_coset (general_linear_group k) (ring_matrix_map h j)
         (IMAGE (ring_matrix_map h)
                (group_carrier(general_linear_group r)))
        ==> i = j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `p IN ring_carrier r /\ ~(p = ring_0 r:A)` STRIP_ASSUME_TAC
  THENL [UNDISCH_TAC `ring_irreducible r (p:A)` THEN
         SIMP_TAC[ring_irreducible]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `c:A->bool`;
                 `i:A^2^2`] GL2_HECKE_REPS_IN_GL) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `c:A->bool`;
                 `j:A^2^2`] GL2_HECKE_REPS_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `i:A^2^2`; `j:A^2^2`]
    RING_MATRIX_MAP_LEFT_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A^2^2` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC GL2_HECKE_REP_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `p:A`; `c:A->bool`; `(m:A^2^2)$1$1`; `(m:A^2^2)$1$2`;
    `(m:A^2^2)$2$1`; `(m:A^2^2)$2$2`] THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MATRIX_2_ENTRIES THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]);;

let GL2_LOCAL_HECKE_IMAGE = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!b. b IN c /\ ring_divides r p (ring_sub r x b))
        ==> hecke_coset_system (general_linear_group k)
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group r)))
              (ring_matrix_map h
                (ring_mat2 p (ring_0 r) (ring_0 r) (ring_1 r)))
              (IMAGE (ring_matrix_map h)
                (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p INSERT
                 IMAGE (\b. ring_mat2 p b (ring_0 r) (ring_1 r)) c))
              (\y:B^2^2. y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier r
        ==> ?b. b IN c /\ ring_divides r p (ring_sub r x (b:A))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    UNDISCH_TAC `!x:A. x IN ring_carrier r
                 ==> ?!b. b IN c /\ ring_divides r (p:A) (ring_sub r x b)` THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_coset_system; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:A^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `c:A->bool`;
                   `i:A^2^2`] GL2_HECKE_REPS_IN_DOUBLE_COSET) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:B^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `c:A->bool`;
                   `z:B^2^2`] GL2_HECKE_DOUBLE_COSET_REP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    X_GEN_TAC `i:A^2^2` THEN DISCH_TAC THEN
    X_GEN_TAC `j:A^2^2` THEN DISCH_TAC THEN DISCH_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `c:A->bool`;
                   `i:A^2^2`; `j:A^2^2`] GL2_HECKE_LEFT_COSETS_DISTINCT) THEN
    ASM_REWRITE_TAC[]]);;

let GL2_LOCAL_HECKE_COSET_SYSTEM = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool).
         DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
         c SUBSET ring_carrier r /\
         (!x. x IN ring_carrier r
              ==> ?!b. b IN c /\ ring_divides r p (ring_sub r x b))
         ==> hecke_coset_system (general_linear_group k)
               (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group r)))
               (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))
               (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p) INSERT
                IMAGE (\b. ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k)) c)
               (\y:B^2^2. y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(h:A->B)(ring_0 r) = ring_0 k /\ h(ring_1 r) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
                   RING_HOMOMORPHISM_0;
                 ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
                   RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k) =
    ring_matrix_map (h:A->B)
      (ring_mat2 p (ring_0 r) (ring_0 r) (ring_1 r)) /\
    ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p) INSERT
    IMAGE (\b. ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k)) c =
    IMAGE (ring_matrix_map h)
     (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p INSERT
      IMAGE (\b. ring_mat2 p b (ring_0 r) (ring_1 r)) c)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[IMAGE_CLAUSES; GSYM IMAGE_o; o_DEF;
                    RING_MATRIX_MAP_MAT2];
    MATCH_MP_TAC GL2_LOCAL_HECKE_IMAGE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Hecke algebras of a pair (G,u): the functions on G with values in r0     *)
(* that                                                                     *)
(* are invariant under u on both sides and supported on finitely many left  *)
(* cosets x u, multiplied by convolution (a sum over the left cosets), and  *)
(* the indicators of double cosets u g u. For G = GL2(k), u = GL2(r) the    *)
(* algebra is commutative and the indicators of the u diag(p^m,p^n) u with  *)
(* m                                                                        *)
(* <= n form a basis.                                                       *)
(* ------------------------------------------------------------------------- *)

let hecke_functions = new_definition
 `hecke_functions (G:A group) (u:A->bool) (r0:R ring) =
    {f:A->R | (!x. x IN group_carrier G ==> f x IN ring_carrier r0) /\
              (!x. ~(x IN group_carrier G) ==> f x = ring_0 r0) /\
              (!y x. y IN u /\ x IN group_carrier G
                     ==> f(group_mul G y x) = f x /\
                         f(group_mul G x y) = f x) /\
              FINITE {left_coset G x u | x |
                      x IN group_carrier G /\ ~(f x = ring_0 r0)}}`;;

let hecke_convolution = new_definition
 `hecke_convolution (G:A group) (u:A->bool) (r0:R ring) (f1:A->R) (f2:A->R) =
    \x. if x IN group_carrier G
        then ring_sum r0 {left_coset G y u | y | y IN group_carrier G}
               (\c. ring_mul r0 (f1(@y. y IN c))
                      (f2(group_mul G (group_inv G (@y. y IN c)) x)))
        else ring_0 r0`;;

let hecke_indicator = new_definition
 `hecke_indicator (G:A group) (u:A->bool) (r0:R ring) (g:A) =
    \x. if x IN group_setmul G (right_coset G u g) u then ring_1 r0
        else ring_0 r0`;;

let HECKE_INDICATOR_IN_HECKE_FUNCTIONS = prove
 (`!(G:A group) u (r0:R ring) g.
        u subgroup_of G /\ g IN group_carrier G /\
        FINITE {left_coset G x u | x | x IN right_coset G u g}
        ==> hecke_indicator G u r0 g IN hecke_functions G u r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN group_setmul G (right_coset G u g) u <=>
          ?a b. a IN u /\ b IN u /\ x = group_mul G (group_mul G a g) b`
  ASSUME_TAC THENL
   [REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  REWRITE_TAC[hecke_functions; hecke_indicator; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `a:A`
      (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    ASM_SMT_TAC[GROUP_MUL];
    MAP_EVERY X_GEN_TAC [`y:A`; `x:A`] THEN STRIP_TAC THEN CONJ_TAC THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EQ_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`group_mul G (group_inv G y) a:A`; `b:A`] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `group_mul G (group_inv G y):A->A`) THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID;
                   GROUP_MUL];
      MAP_EVERY EXISTS_TAC [`group_mul G y a:A`; `b:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
      MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G b (group_inv G y):A`] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `\z:A. group_mul G z (group_inv G y)`) THEN
      REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID; GROUP_MUL];
      MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G b y:A`] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL]];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{left_coset G x u | x | x IN right_coset G u (g:A)}` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `a:A`
      (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `group_mul G a g:A` THEN CONJ_TAC THENL
     [REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      ASM_MESON_TAC[];
      ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL; GROUP_INV_MUL; GROUP_INV] THEN
      ASM_SIMP_TAC[GROUP_RULE
       `group_mul (G:A group)
          (group_mul G (group_inv G b)
             (group_mul G (group_inv G g) (group_inv G a)))
          (group_mul G a g) = group_inv G b`]]]);;

let HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS = prove
 (`!(G:A group) u (r0:R ring) f1 f2.
        u subgroup_of G /\
        f1 IN hecke_functions G u r0 /\ f2 IN hecke_functions G u r0
        ==> hecke_convolution G u r0 f1 f2 IN hecke_functions G u r0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN
   `!z:A. z IN group_carrier G
          ==> ?b. b IN u /\ (@y. y IN left_coset G z u) = group_mul G z b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@y. y IN IMAGE (group_mul G z) u) IN IMAGE (group_mul G (z:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`z:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z x:A.
      z IN group_carrier G /\ x IN group_carrier G
      ==> ring_mul (r0:R ring) ((f1:A->R)(@y. y IN left_coset G z u))
            ((f2:A->R)
             (group_mul G (group_inv G (@y. y IN left_coset G z u)) x)) =
          ring_mul r0 (f1 z) (f2(group_mul G (group_inv G z) x))`
  (LABEL_TAC "summand") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[hecke_convolution] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_SUM; RING_0];
    SIMP_TAC[hecke_convolution];
    MAP_EVERY X_GEN_TAC [`y:A`; `x:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(y:A) IN group_carrier G /\ group_inv G y IN group_carrier G /\
      group_inv G y IN u /\ group_mul G y x IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[hecke_convolution; GROUP_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
      MAP_EVERY EXISTS_TAC [`\c:A->bool. left_coset G (group_inv G y) c`;
                            `\c:A->bool. left_coset G y c`] THEN
      REWRITE_TAC[FORALL_IN_GSPEC] THEN CONJ_TAC THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      (SUBGOAL_THEN
        `group_mul G y z IN group_carrier G /\
         group_mul G (group_inv G y) z IN group_carrier (G:A group)`
       STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC]) THEN
      ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET] THEN
      ASM_SIMP_TAC[GROUP_RULE
        `group_mul (G:A group) (group_inv G y) (group_mul G y z) = z`;
       GROUP_RULE
        `group_mul (G:A group) y (group_mul G (group_inv G y) z) = z`] THEN
      REWRITE_TAC[IN_ELIM_THM] THENL
       [ASM_SMT_TAC[]; CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]] THEN
      USE_THEN "summand"
       (MP_TAC o SPECL [`group_mul G (group_inv G y) z:A`; `x:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "summand" (MP_TAC o SPECL [`z:A`; `group_mul G y x:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[GROUP_RULE
       `group_mul (G:A group) (group_inv G (group_mul G (group_inv G y) z)) x =
        group_mul G (group_inv G z) (group_mul G y x)`];
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV]];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\(c,d). left_coset G (@y. y IN c) d)
        ({left_coset G x u | x |
          x IN group_carrier G /\ ~((f1:A->R) x = ring_0 r0)} CROSS
         {left_coset G x u | x |
          x IN group_carrier G /\ ~((f2:A->R) x = ring_0 r0)})` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[hecke_convolution] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (MESON[RING_SUM_EQ_0]
     `~(ring_sum (r:R ring) s (f:K->R) = ring_0 r)
      ==> ?a. a IN s /\ ~(f a = ring_0 r)`)) THEN
    REWRITE_TAC[EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY EXISTS_TAC
     [`left_coset G z u:A->bool`;
      `left_coset G (group_mul G (group_inv G (group_mul G z b)) x)
                  u:A->bool`] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[th] THEN
                            RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    SUBGOAL_THEN `(b:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G z b IN group_carrier G /\
      group_mul G (group_inv G (group_mul G z b)) x IN
      group_carrier (G:A group)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`group_mul G z b:A`;
                     `group_mul G (group_inv G (group_mul G z b)) x:A`;
                     `u:A->bool`] LEFT_COSET_LEFT_COSET) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[GROUP_RULE
       `group_mul (G:A group) (group_mul G z b)
          (group_mul G (group_inv G (group_mul G z b)) x) = x`];
      EXISTS_TAC `group_mul G z b:A` THEN ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
      ASM_SIMP_TAC[GROUP_RULE
       `group_mul (G:A group) (group_inv G z) (group_mul G z b) = b`] THEN
      DISCH_TAC THEN UNDISCH_TAC
       `~(ring_mul r0 ((f1:A->R) (group_mul G z b))
          ((f2:A->R) (group_mul G (group_inv G (group_mul G z b)) x)) =
          ring_0 r0)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      EXISTS_TAC `group_mul G (group_inv G (group_mul G z b)) x:A` THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN UNDISCH_TAC
       `~(ring_mul r0 ((f1:A->R) (group_mul G z b))
          ((f2:A->R) (group_mul G (group_inv G (group_mul G z b)) x)) =
          ring_0 r0)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO]]]);;

let GL2_LOCAL_HECKE_MUL_COMM =
  let a1t_gelfand = prove
   (`!(G:A group) u (r0:R ring) (t:A->A) f1 f2.
          u subgroup_of G /\
          (!x. x IN group_carrier G ==> t x IN group_carrier G /\ t(t x) = x) /\
          (!x y. x IN group_carrier G /\ y IN group_carrier G
                 ==> t(group_mul G x y) = group_mul G (t y) (t x)) /\
          (!x. x IN u ==> t x IN u) /\
          (!f x. f IN hecke_functions G u r0 /\ x IN group_carrier G
                 ==> f(t x) = f x) /\
          f1 IN hecke_functions G u r0 /\ f2 IN hecke_functions G u r0
          ==> hecke_convolution G u r0 f1 f2 = hecke_convolution G u r0 f2 f1`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tinvol")
     (CONJUNCTS_THEN2 (LABEL_TAC "anti") (CONJUNCTS_THEN2 (LABEL_TAC "tu")
     (CONJUNCTS_THEN2 (LABEL_TAC "fix") STRIP_ASSUME_TAC))))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    SUBGOAL_THEN
     `!f:A->R. f IN hecke_functions G u r0
               ==> (!x. x IN group_carrier G ==> f x IN ring_carrier r0) /\
                   (!y x. y IN u /\ x IN group_carrier G
                          ==> f(group_mul G y x) = f x /\
                              f(group_mul G x y) = f x)`
    (LABEL_TAC "hk") THENL
     [REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "hk" (fun th -> MAP_EVERY (fun v -> STRIP_ASSUME_TAC
      (MATCH_MP th (ASSUME v)))
      [`(f1:A->R) IN hecke_functions G u r0`;
       `(f2:A->R) IN hecke_functions G u r0`]) THEN
    SUBGOAL_THEN
     `!z:A. z IN group_carrier G
            ==> ?b. b IN u /\ (@y. y IN left_coset G z u) = group_mul G z b`
    (LABEL_TAC "rep") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
      SUBGOAL_THEN
       `(@y. y IN IMAGE (group_mul G z) u) IN IMAGE (group_mul G (z:A)) u`
      MP_TAC THENL
       [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
        MAP_EVERY EXISTS_TAC [`z:A`; `group_id G:A`] THEN
        ASM_SIMP_TAC[GROUP_MUL_RID];
        REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(f:A->R) (g:A->R) z w.
        f IN hecke_functions G u r0 /\ g IN hecke_functions G u r0 /\
        z IN group_carrier G /\ w IN group_carrier G
        ==> ring_mul (r0:R ring) (f(@y. y IN left_coset G z u))
              (g(group_mul G (group_inv G (@y. y IN left_coset G z u)) w)) =
            ring_mul r0 (f z) (g(group_mul G (group_inv G z) w))`
    (LABEL_TAC "summ") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "hk" (fun th -> MAP_EVERY (fun v -> STRIP_ASSUME_TAC
        (MATCH_MP th (ASSUME v)))
        [`(f:A->R) IN hecke_functions G u r0`;
         `(g:A->R) IN hecke_functions G u r0`]) THEN
      USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
          THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:A. y IN group_carrier G
            ==> left_coset G y u IN {left_coset G y u | y | y IN group_carrier
                G}`
    (LABEL_TAC "inS") THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
     [ALL_TAC; ASM_REWRITE_TAC[hecke_convolution]] THEN
    SUBGOAL_THEN `(t:A->A) x IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN group_carrier G
            ==> left_coset G (group_mul G x (group_inv G
                   ((t:A->A)(@y. y IN left_coset G z u)))) u =
                left_coset G (group_mul G x (group_inv G (t z))) u`
    (LABEL_TAC "hz") THENL
     [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
          THEN
      SUBGOAL_THEN
       `(b:A) IN group_carrier G /\ (t:A->A) b IN group_carrier G /\
        (t:A->A) z IN group_carrier G /\ (t:A->A) b IN u`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(t:A->A)(group_mul G z b) = group_mul G (t b) (t z)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      W(fun (asl,w) -> let l,r = dest_eq w in
        MP_TAC(ISPECL [`G:A group`; `u:A->bool`; rand(rator l); rand(rator r)]
                      LEFT_COSET_EQ)) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_RULE
       `group_mul (G:A group)
          (group_inv G (group_mul G x (group_inv G (group_mul G a c))))
          (group_mul G x (group_inv G c)) = a`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w:A. w IN group_carrier G
            ==> left_coset G ((t:A->A)(group_mul G
                   (group_inv G (@y. y IN left_coset G w u)) x)) u =
                left_coset G (t(group_mul G (group_inv G w) x)) u`
    (LABEL_TAC "kz") THENL
     [X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `w:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
          THEN
      SUBGOAL_THEN
       `(b:A) IN group_carrier G /\ group_inv G b IN u /\
        group_inv G b IN group_carrier G /\
        group_mul G (group_inv G w) x IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G (group_mul G w b)) x =
        group_mul G (group_inv G b) (group_mul G (group_inv G w) (x:A))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_RULE
         `group_mul (G:A group) (group_inv G (group_mul G w b)) x =
          group_mul G (group_inv G b) (group_mul G (group_inv G w) x)`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(t:A->A)(group_mul G (group_inv G b) (group_mul G (group_inv G w) x)) =
        group_mul G (t(group_mul G (group_inv G w) x)) (t(group_inv G b))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(t:A->A)(group_mul G (group_inv G w) x) IN group_carrier G /\
        (t:A->A)(group_inv G b) IN group_carrier G /\
        (t:A->A)(group_inv G b) IN u`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(t:A->A)(group_inv G w) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G ((t:A->A) x) (t(group_inv G w)) IN group_carrier G`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      W(fun (asl,w) -> let l,r = dest_eq w in
        MP_TAC(ISPECL [`G:A group`; `u:A->bool`; rand(rator l); rand(rator r)]
                      LEFT_COSET_EQ)) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_RULE
       `group_mul (G:A group) (group_inv G (group_mul G a c)) a =
        group_inv G c`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN group_carrier G
            ==> (f2:A->R)(group_mul G (group_inv G z) ((t:A->A) x)) =
                f2(group_mul G x (group_inv G (t z)))`
    (LABEL_TAC "f2t") THENL
     [SUBGOAL_THEN `(t:A->A)(group_id G) = group_id G` ASSUME_TAC THENL
       [USE_THEN "tinvol" (MP_TAC o SPEC `group_id G:A`) THEN
        REWRITE_TAC[GROUP_ID] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `group_mul G ((t:A->A)(group_id G)) (t(group_id G)) =
          group_mul G (t(group_id G)) (group_id G)` MP_TAC THENL
         [USE_THEN "anti" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
            (CONJ (SPEC `G:A group` GROUP_ID) (SPEC `G:A group` GROUP_ID)))])
                THEN
          REWRITE_TAC[MATCH_MP GROUP_MUL_LID (SPEC `G:A group` GROUP_ID)] THEN
          ASM_SIMP_TAC[GROUP_MUL_RID];
          ASM_SIMP_TAC[GROUP_MUL_LCANCEL; GROUP_ID]];
        ALL_TAC] THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(t:A->A)(group_inv G z) IN group_carrier G /\
        (t:A->A) z IN group_carrier G /\ group_inv G z IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN `(t:A->A)(group_inv G z) = group_inv G (t z)` ASSUME_TAC
          THENL
       [SUBGOAL_THEN
         `group_mul G ((t:A->A) z) (t(group_inv G z)) =
          group_mul G (t z) (group_inv G (t z))` MP_TAC THENL
         [USE_THEN "anti" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
            (CONJ (ASSUME `group_inv G (z:A) IN group_carrier G`)
                  (ASSUME `(z:A) IN group_carrier G`)))]) THEN
          REWRITE_TAC[MATCH_MP GROUP_MUL_LINV
                        (ASSUME `(z:A) IN group_carrier G`);
                      MATCH_MP GROUP_MUL_RINV
                        (ASSUME `(t:A->A) z IN group_carrier G`)] THEN
          ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[GROUP_MUL_LCANCEL; GROUP_INV]];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `(f2:A->R)((t:A->A)(group_mul G (group_inv G z) (t x)))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "fix" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "anti" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `hecke_convolution G u (r0:R ring) (f1:A->R) f2 x =
      hecke_convolution G u r0 f1 f2 ((t:A->A) x)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "fix" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS];
      ALL_TAC] THEN
    REWRITE_TAC[hecke_convolution] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC
     [`\c:A->bool. left_coset G (group_mul G x
                     (group_inv G ((t:A->A)(@y. y IN c)))) u`;
      `\c:A->bool. left_coset G ((t:A->A)(group_mul G
                     (group_inv G (@y. y IN c)) x)) u`] THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN BETA_TAC THEN CONJ_TAC THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `group_mul G (group_inv G z) x IN group_carrier G /\
        (t:A->A)(group_mul G (group_inv G z) x) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_RULE
       `group_mul (G:A group) x (group_inv G (group_mul G (group_inv G z) x)) =
        z`];
      SUBGOAL_THEN
       `(t:A->A) z IN group_carrier G /\
        group_mul G x (group_inv G ((t:A->A) z)) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_RULE
       `group_mul (G:A group) (group_inv G (group_mul G x (group_inv G c))) x =
        c`] THEN
      USE_THEN "f2t" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(z:A) IN group_carrier G`)]) THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]) in
  let a1t_dvr_irr = prove
   (`!R:A ring. DVR R ==> ?p. ring_irreducible R p`,
    (* ANT/dedekind_struct.ml *)
    MATCH_ACCEPT_TAC DVR_EXISTS_IRREDUCIBLE) in
  let a1t_fmat2 = prove
   (`!P. (!m:A^2^2. P m) <=> (!a b c d. P(ring_mat2 a b c d))`,
    GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN MESON_TAC[RING_MAT2_EXPAND]) in
  let a1t_trgl = prove
   (`!(k:A ring) a b c d.
          ring_mat2 a b c d IN group_carrier(general_linear_group k)
          ==> ring_mat2 a c b d IN group_carrier(general_linear_group k)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_unit k (ring_matrix_det k (ring_mat2 a b c d:A^2^2))` THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN LOCALGL2_RING_TAC) in
  let a1t_zdiag =
    let ex2 = MESON[]
     `!s X Y:A. X IN s /\ Y IN s
                ==> ?a' d'. a' IN s /\ d' IN s /\ X = a' /\ Y = d'` in
    prove
   (`!(k:A ring) a d n.
          a IN ring_carrier k /\ d IN ring_carrier k
          ==> ?a' d'. a' IN ring_carrier k /\ d' IN ring_carrier k /\
                      group_zpow (general_linear_group k)
                        (ring_mat2 a (ring_0 k) (ring_0 k) d) n =
                      ring_mat2 a' (ring_0 k) (ring_0 k) d'`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x y:A. x IN ring_carrier k /\ y IN ring_carrier k
              ==> ?a' d'. a' IN ring_carrier k /\ d' IN ring_carrier k /\
                          ring_matrix_inv k
                            (ring_mat2 x (ring_0 k) (ring_0 k) y) =
                          ring_mat2 a' (ring_0 k) (ring_0 k) d'`
    (LABEL_TAC "inv") THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_0] THEN
      SUBGOAL_THEN
       `ring_inv (k:A ring) (ring_sub k (ring_mul k (x:A) y)
                     (ring_mul k (ring_0 k) (ring_0 k))) IN ring_carrier k`
      ASSUME_TAC THENL [MATCH_MP_TAC RING_INV THEN LOCALGL2_CARRIER_TAC;
                        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_NEG_0; RING_MUL_RZERO; RING_MAT2_EQ] THEN
      MATCH_MP_TAC ex2 THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[group_zpow; GENERAL_LINEAR_GROUP] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MAT2_DIAGONAL_POW; RING_MAT2_EQ] THEN
    FIRST [MATCH_MP_TAC ex2 THEN ASM_SIMP_TAC[RING_POW];
           USE_THEN "inv" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW]]) in
  let a1t_diaggl = prove
   (`!(k:A ring) a d.
          ring_unit k a /\ ring_unit k d
          ==> ring_mat2 a (ring_0 k) (ring_0 k) d IN
              group_carrier(general_linear_group k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k /\ d IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2;
                 RING_MATRIX_DET_MAT2; RING_0] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k a d) (ring_mul k (ring_0 k) (ring_0 k)) =
      ring_mul (k:A ring) a d`
    SUBST1_TAC THENL [LOCALGL2_RING_TAC; ASM_SIMP_TAC[RING_UNIT_MUL]]) in
  prove
   (`!(r:A ring) (k:B ring) (h:A->B) (r0:R ring) (f1:B^2^2->R) f2.
          DVR r /\ field_of_fractions(r,k) h /\
          f1 IN hecke_functions (general_linear_group k)
                  (IMAGE (ring_matrix_map h)
                         (group_carrier(general_linear_group r))) r0 /\
          f2 IN hecke_functions (general_linear_group k)
                  (IMAGE (ring_matrix_map h)
                         (group_carrier(general_linear_group r))) r0
          ==> hecke_convolution (general_linear_group k)
                (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group r))) r0 f1 f2 =
              hecke_convolution (general_linear_group k)
                (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group r))) r0 f2 f1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM)
        THEN
    FIRST_ASSUM(X_CHOOSE_TAC `p:A` o MATCH_MP a1t_dvr_irr) THEN
    SUBGOAL_THEN `IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier(general_linear_group r:(A^2^2)group))
                      subgroup_of general_linear_group (k:B ring)` ASSUME_TAC
                          THENL
     [ASM_SIMP_TAC[RING_MATRIX_MAP_GL_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `!y:B^2^2. y IN IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier(general_linear_group r:(A^2^2)group)) ==> y IN
                      group_carrier(general_linear_group (k:B
                          ring):(B^2^2)group)` (LABEL_TAC "KG") THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ring_unit k ((h:A->B) p)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      REWRITE_TAC[ring_homomorphism] THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (MP_TAC o SPECL [`p:A`; `ring_0 r:A`])) THEN
      ASM_REWRITE_TAC[RING_0] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `tr = \g:B^2^2. ring_mat2 (g$1$1) (g$2$1) (g$1$2) (g$2$2)` THEN
    SUBGOAL_THEN `!a b c d:B. tr(ring_mat2 a b c d) = ring_mat2 a c b d`
    (LABEL_TAC "trm") THENL
     [EXPAND_TAC "tr" THEN REWRITE_TAC[RING_MAT2_COMPONENT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier(general_linear_group (k:B ring):(B^2^2)group) ==>
         (tr:B^2^2->B^2^2) g IN group_carrier(general_linear_group (k:B
             ring):(B^2^2)group) /\ tr(tr g) = g`
    (LABEL_TAC "trgl") THENL
     [REWRITE_TAC[a1t_fmat2] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[a1t_trgl];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN group_carrier(general_linear_group (k:B ring):(B^2^2)group) /\
         y IN group_carrier(general_linear_group (k:B ring):(B^2^2)group)
            ==> (tr:B^2^2->B^2^2)(group_mul (general_linear_group k) x y) =
                group_mul (general_linear_group k) (tr y) (tr x)`
    (LABEL_TAC "tranti") THENL
     [REWRITE_TAC[a1t_fmat2; GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                  RING_MATRIX_MAT2] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN LOCALGL2_MAT2_MUL_TAC THEN
      ASM_REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier(general_linear_group r:(A^2^2)group)) ==>
                      (tr:B^2^2->B^2^2) x IN IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier(general_linear_group r:(A^2^2)group))`
    (LABEL_TAC "trK") THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN
      REWRITE_TAC[a1t_fmat2; RING_MATRIX_MAP_MAT2] THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_mat2 a c b d:A^2^2` THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2; a1t_trgl];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!mn:int#int. (tr:B^2^2->B^2^2)(group_mul (general_linear_group k)
               (group_zpow (general_linear_group k)
                 (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                 (FST(mn:int#int)))
               (group_zpow (general_linear_group k)
                 (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (SND mn))) =
                     group_mul (general_linear_group k)
               (group_zpow (general_linear_group k)
                 (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                 (FST(mn:int#int)))
               (group_zpow (general_linear_group k)
                 (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (SND mn)) /\
                     group_mul (general_linear_group k)
               (group_zpow (general_linear_group k)
                 (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                 (FST(mn:int#int)))
               (group_zpow (general_linear_group k)
                 (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (SND mn)) IN
                     group_carrier(general_linear_group (k:B
                         ring):(B^2^2)group)`
    (LABEL_TAC "trD") THENL
     [GEN_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`; `ring_1 k:B`;
                       `FST(mn:int#int)`] a1t_zdiag) THEN
        MP_TAC(ISPECL [`k:B ring`; `ring_1 k:B`; `(h:A->B) p`;
                       `SND(mn:int#int)`] a1t_zdiag) THEN
        ASM_REWRITE_TAC[RING_1] THEN
        DISCH_THEN(X_CHOOSE_THEN `a2:B` (X_CHOOSE_THEN `d2:B` STRIP_ASSUME_TAC))
            THEN
        DISCH_THEN(X_CHOOSE_THEN `a1:B` (X_CHOOSE_THEN `d1:B` STRIP_ASSUME_TAC))
            THEN
        ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN LOCALGL2_MAT2_MUL_TAC THEN
        ASM_REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
            LOCALGL2_RING_TAC;
        MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN MATCH_MP_TAC GROUP_ZPOW THEN
        MATCH_MP_TAC a1t_diaggl THEN ASM_REWRITE_TAC[RING_UNIT_1]];
      ALL_TAC] THEN
    MATCH_MP_TAC a1t_gelfand THEN EXISTS_TAC `tr:B^2^2->B^2^2` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`f:B^2^2->R`; `x:B^2^2`] THEN STRIP_TAC THEN
    UNDISCH_TAC `(f:B^2^2->R) IN hecke_functions (general_linear_group k)
      (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier(general_linear_group r:(A^2^2)group))) r0` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `x:B^2^2`]
           GL2_EXISTS_UNIQUE_MEM_DOUBLE_COSET_ZPOW) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `mn:int#int` (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) o
               CONJUNCT1) THEN
    USE_THEN "trD" (MP_TAC o SPEC `mn:int#int`) THEN
    ABBREV_TAC `D = group_mul (general_linear_group k)
               (group_zpow (general_linear_group k)
                 (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                 (FST(mn:int#int)))
               (group_zpow (general_linear_group k)
                 (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (SND mn))`
                     THEN STRIP_TAC THEN
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B^2^2` (X_CHOOSE_THEN `b:B^2^2`
      (CONJUNCTS_THEN2 (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `c:B^2^2` (X_CHOOSE_THEN `d:B^2^2`
          (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dD"))
                           (LABEL_TAC "acd"))))
        ASSUME_TAC) SUBST1_TAC))) THEN
    USE_THEN "acd" SUBST1_TAC THEN USE_THEN "dD" SUBST1_TAC THEN
    SUBGOAL_THEN `(c:B^2^2) IN group_carrier(general_linear_group (k:B
        ring):(B^2^2)group) /\ b IN group_carrier(general_linear_group (k:B
            ring):(B^2^2)group)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(tr:B^2^2->B^2^2) c IN (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier(general_linear_group r:(A^2^2)group))) /\ tr b
                      IN (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier(general_linear_group r:(A^2^2)group)))`
                      STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(tr:B^2^2->B^2^2) c IN group_carrier(general_linear_group (k:B
        ring):(B^2^2)group) /\ tr b IN group_carrier(general_linear_group (k:B
            ring):(B^2^2)group)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul (general_linear_group k) c D IN
        group_carrier(general_linear_group (k:B ring):(B^2^2)group) /\ group_mul
            (general_linear_group k) D ((tr:B^2^2->B^2^2) c) IN
                group_carrier(general_linear_group (k:B ring):(B^2^2)group)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(tr:B^2^2->B^2^2)(group_mul (general_linear_group k) (group_mul
         (general_linear_group k) c D) b) = group_mul (general_linear_group k)
             (tr b) (group_mul (general_linear_group k) D (tr c))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[]);;

(* Ring structure of the Hecke algebra. *)

(* Part of the ring structure of the Hecke algebra (closure under +).        *)
let HECKE_FUNCTIONS_ADD = prove
 (`!(G:A group) u (r0:R ring) f1 f2.
        f1 IN hecke_functions G u r0 /\ f2 IN hecke_functions G u r0
        ==> (\x. ring_add r0 (f1 x) (f2 x)) IN hecke_functions G u r0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_ADD_LZERO; RING_0] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{left_coset G x u | x |
     x IN group_carrier G /\ ~((f1:A->R) x = ring_0 r0)} UNION
    {left_coset G x u | x |
     x IN group_carrier G /\ ~((f2:A->R) x = ring_0 r0)}` THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNION] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(f1:A->R) x = ring_0 r0` THENL
   [DISJ2_TAC THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(ring_add r0 ((f1:A->R) x) (f2 x) = ring_0 r0)` THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
    DISJ1_TAC THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]]);;

(* Part of the ring structure of the Hecke algebra (closure under scalars).  *)
let HECKE_FUNCTIONS_MUL = prove
 (`!(G:A group) u (r0:R ring) c f.
        c IN ring_carrier r0 /\ f IN hecke_functions G u r0
        ==> (\x. ring_mul r0 c (f x)) IN hecke_functions G u r0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_MUL_RZERO] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    FINITE_SUBSET)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(ring_mul r0 (c:R) (ring_0 r0) = ring_0 r0)` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO]);;

(* Part of the ring structure of the Hecke algebra (left distributivity).    *)
let HECKE_CONVOLUTION_LADD =
  let rsadd = prove
   (`!r s (f:K->A) g.
        FINITE {a | a IN s /\ ~(f a = ring_0 r)} /\
        FINITE {a | a IN s /\ ~(g a = ring_0 r)} /\
        (!a. a IN s ==> f a IN ring_carrier r /\ g a IN ring_carrier r)
        ==> ring_sum r s (\x. ring_add r (f x) (g x)) =
            ring_add r (ring_sum r s f) (ring_sum r s g)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `t = {a | a IN s /\ ~((f:K->A) a = ring_0 r)} UNION
                    {a | a IN s /\ ~(g a = ring_0 r)}` THEN
    SUBGOAL_THEN `t SUBSET (s:K->bool) /\ FINITE t /\
                  (!a. a IN s /\ ~(a IN t)
                       ==> (f:K->A) a = ring_0 r /\ g a = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[FINITE_UNION] THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h:K->A. (!a. a IN s /\ ~(a IN t) ==> h a = ring_0 r)
               ==> ring_sum r s h = ring_sum r t h`
    (LABEL_TAC "sup") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "sup" (fun th -> MAP_EVERY (fun tm -> MP_TAC(SPEC tm th))
     [`\x. ring_add r ((f:K->A) x) (g x)`; `f:K->A`; `g:K->A`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_ADD THEN ASM SET_TAC[]) in
  prove
 (`!(G:A group) u (r0:R ring) f1 f2 f3.
        u subgroup_of G /\
        f1 IN hecke_functions G u r0 /\ f2 IN hecke_functions G u r0 /\
        f3 IN hecke_functions G u r0
        ==> hecke_convolution G u r0 (\x. ring_add r0 (f1 x) (f2 x)) f3 =
            (\x. ring_add r0 (hecke_convolution G u r0 f1 f3 x)
                             (hecke_convolution G u r0 f2 f3 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `!f (x:A). f IN hecke_functions G u r0 ==> (f x:R) IN ring_carrier r0`
  (LABEL_TAC "val") THENL
   [REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN SMT_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f (g:(A->bool)->R).
        f IN hecke_functions G u r0 /\ (!c. g c IN ring_carrier r0)
        ==> FINITE {c | c IN {left_coset G y u | y | y IN group_carrier G} /\
                        ~(ring_mul r0 (f(@y. y IN c)) (g c) = ring_0 r0)}`
  (LABEL_TAC "supp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{left_coset G y u | y |
                 y IN group_carrier G /\ ~((f:A->R) y = ring_0 r0)}` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
      SIMP_TAC[hecke_functions; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
      MP_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    DISCH_TAC THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul r0 ((f:A->R)(group_mul G y b))
                    (g(left_coset G y u)) = ring_0 r0)` THEN
    UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_convolution] THEN X_GEN_TAC `x:A` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0] THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB] THEN MATCH_MP_TAC rsadd THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* Part of the ring structure of the Hecke algebra (right distributivity).   *)
let HECKE_CONVOLUTION_RADD =
  let rsadd = prove
   (`!r s (f:K->A) g.
        FINITE {a | a IN s /\ ~(f a = ring_0 r)} /\
        FINITE {a | a IN s /\ ~(g a = ring_0 r)} /\
        (!a. a IN s ==> f a IN ring_carrier r /\ g a IN ring_carrier r)
        ==> ring_sum r s (\x. ring_add r (f x) (g x)) =
            ring_add r (ring_sum r s f) (ring_sum r s g)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `t = {a | a IN s /\ ~((f:K->A) a = ring_0 r)} UNION
                    {a | a IN s /\ ~(g a = ring_0 r)}` THEN
    SUBGOAL_THEN `t SUBSET (s:K->bool) /\ FINITE t /\
                  (!a. a IN s /\ ~(a IN t)
                       ==> (f:K->A) a = ring_0 r /\ g a = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[FINITE_UNION] THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h:K->A. (!a. a IN s /\ ~(a IN t) ==> h a = ring_0 r)
               ==> ring_sum r s h = ring_sum r t h`
    (LABEL_TAC "sup") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "sup" (fun th -> MAP_EVERY (fun tm -> MP_TAC(SPEC tm th))
     [`\x. ring_add r ((f:K->A) x) (g x)`; `f:K->A`; `g:K->A`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_ADD THEN ASM SET_TAC[]) in
  prove
 (`!(G:A group) u (r0:R ring) f1 f2 f3.
        u subgroup_of G /\
        f1 IN hecke_functions G u r0 /\ f2 IN hecke_functions G u r0 /\
        f3 IN hecke_functions G u r0
        ==> hecke_convolution G u r0 f1 (\x. ring_add r0 (f2 x) (f3 x)) =
            (\x. ring_add r0 (hecke_convolution G u r0 f1 f2 x)
                             (hecke_convolution G u r0 f1 f3 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `!f (x:A). f IN hecke_functions G u r0 ==> (f x:R) IN ring_carrier r0`
  (LABEL_TAC "val") THENL
   [REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN SMT_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f (g:(A->bool)->R).
        f IN hecke_functions G u r0 /\ (!c. g c IN ring_carrier r0)
        ==> FINITE {c | c IN {left_coset G y u | y | y IN group_carrier G} /\
                        ~(ring_mul r0 (f(@y. y IN c)) (g c) = ring_0 r0)}`
  (LABEL_TAC "supp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{left_coset G y u | y |
                 y IN group_carrier G /\ ~((f:A->R) y = ring_0 r0)}` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
      SIMP_TAC[hecke_functions; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
      MP_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    DISCH_TAC THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul r0 ((f:A->R)(group_mul G y b))
                    (g(left_coset G y u)) = ring_0 r0)` THEN
    UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_convolution] THEN X_GEN_TAC `x:A` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0] THEN
  ASM_SIMP_TAC[RING_ADD_LDISTRIB] THEN MATCH_MP_TAC rsadd THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* Part of the ring structure of the Hecke algebra (scalars on the left      *)
(* factor).                                                                  *)
let HECKE_CONVOLUTION_LMUL =
  let rslmul = prove
   (`!r s (f:K->A) c.
        FINITE {a | a IN s /\ ~(f a = ring_0 r)} /\ c IN ring_carrier r /\
        (!a. a IN s ==> f a IN ring_carrier r)
        ==> ring_sum r s (\x. ring_mul r c (f x)) =
            ring_mul r c (ring_sum r s f)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `\x. ring_mul r c ((f:K->A) x)`;
                   `{a | a IN s /\ ~((f:K->A) a = ring_0 r)}`; `s:K->bool`]
                  RING_SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_MUL_RZERO];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `f:K->A`;
                   `{a | a IN s /\ ~((f:K->A) a = ring_0 r)}`; `s:K->bool`]
                  RING_SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[IN_ELIM_THM]) in
  prove
 (`!(G:A group) u (r0:R ring) c f1 f2.
        u subgroup_of G /\ c IN ring_carrier r0 /\
        f1 IN hecke_functions G u r0 /\ f2 IN hecke_functions G u r0
        ==> hecke_convolution G u r0 (\x. ring_mul r0 c (f1 x)) f2 =
            (\x. ring_mul r0 c (hecke_convolution G u r0 f1 f2 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `!f (x:A). f IN hecke_functions G u r0 ==> (f x:R) IN ring_carrier r0`
  (LABEL_TAC "val") THENL
   [REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN SMT_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f (g:(A->bool)->R).
        f IN hecke_functions G u r0 /\ (!c. g c IN ring_carrier r0)
        ==> FINITE {c | c IN {left_coset G y u | y | y IN group_carrier G} /\
                        ~(ring_mul r0 (f(@y. y IN c)) (g c) = ring_0 r0)}`
  (LABEL_TAC "supp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{left_coset G y u | y |
                 y IN group_carrier G /\ ~((f:A->R) y = ring_0 r0)}` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
      SIMP_TAC[hecke_functions; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
      MP_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    DISCH_TAC THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul r0 ((f:A->R)(group_mul G y b))
                    (g(left_coset G y u)) = ring_0 r0)` THEN
    UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_convolution] THEN X_GEN_TAC `x:A` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN MATCH_MP_TAC rslmul THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* Part of the ring structure of the Hecke algebra (scalars on the right     *)
(* factor).                                                                  *)
let HECKE_CONVOLUTION_RMUL =
  let rslmul = prove
   (`!r s (f:K->A) c.
        FINITE {a | a IN s /\ ~(f a = ring_0 r)} /\ c IN ring_carrier r /\
        (!a. a IN s ==> f a IN ring_carrier r)
        ==> ring_sum r s (\x. ring_mul r c (f x)) =
            ring_mul r c (ring_sum r s f)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `\x. ring_mul r c ((f:K->A) x)`;
                   `{a | a IN s /\ ~((f:K->A) a = ring_0 r)}`; `s:K->bool`]
                  RING_SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_MUL_RZERO];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `f:K->A`;
                   `{a | a IN s /\ ~((f:K->A) a = ring_0 r)}`; `s:K->bool`]
                  RING_SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[IN_ELIM_THM]) in
  prove
 (`!(G:A group) u (r0:R ring) c f1 f2.
        u subgroup_of G /\ c IN ring_carrier r0 /\
        f1 IN hecke_functions G u r0 /\ f2 IN hecke_functions G u r0
        ==> hecke_convolution G u r0 f1 (\x. ring_mul r0 c (f2 x)) =
            (\x. ring_mul r0 c (hecke_convolution G u r0 f1 f2 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `!f (x:A). f IN hecke_functions G u r0 ==> (f x:R) IN ring_carrier r0`
  (LABEL_TAC "val") THENL
   [REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN SMT_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f (g:(A->bool)->R).
        f IN hecke_functions G u r0 /\ (!c. g c IN ring_carrier r0)
        ==> FINITE {c | c IN {left_coset G y u | y | y IN group_carrier G} /\
                        ~(ring_mul r0 (f(@y. y IN c)) (g c) = ring_0 r0)}`
  (LABEL_TAC "supp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{left_coset G y u | y |
                 y IN group_carrier G /\ ~((f:A->R) y = ring_0 r0)}` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
      SIMP_TAC[hecke_functions; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
      MP_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    DISCH_TAC THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul r0 ((f:A->R)(group_mul G y b))
                    (g(left_coset G y u)) = ring_0 r0)` THEN
    UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a d. a IN ring_carrier r0 /\ d IN ring_carrier r0
          ==> ring_mul r0 a (ring_mul r0 c d) =
              ring_mul r0 c (ring_mul r0 (a:R) d)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
    ASM_SMT_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_convolution] THEN X_GEN_TAC `x:A` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  MATCH_MP_TAC rslmul THEN ASM_SIMP_TAC[RING_MUL]);;

(* Part of the ring structure of the Hecke algebra (T(1) is a left unit).    *)
let HECKE_CONVOLUTION_LID = prove
 (`!(G:A group) u (r0:R ring) f.
        u subgroup_of G /\ f IN hecke_functions G u r0
        ==> hecke_convolution G u r0 (hecke_indicator G u r0 (group_id G)) f =
            f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN
   `group_setmul G (right_coset G u (group_id G)) u = (u:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RIGHT_COSET_ID; GROUP_SETMUL_SUBGROUP]; ALL_TAC] THEN
  UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:A. (f:A->R) z IN ring_carrier r0` (LABEL_TAC "val") THENL
   [GEN_TAC THEN ASM_CASES_TAC `(z:A) IN group_carrier G` THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y b:A. y IN group_carrier G /\ b IN u
            ==> (group_mul G y b IN u <=> y IN u)`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `y = group_mul G (group_mul G y b) (group_inv G (b:A))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID];
        ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_convolution; hecke_indicator] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r0 {u:A->bool}
     (\c. ring_mul r0 (if (@y:A. y IN c) IN u then ring_1 r0 else ring_0 r0)
                      ((f:A->R)
                       (group_mul G (group_inv G (@y. y IN c)) x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SING_SUBSET; IN_ELIM_THM] THEN
      EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[LEFT_COSET_ID; GROUP_ID];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
      MP_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(@y:A. y IN u) IN u` ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_SING] THEN ASM_SIMP_TAC[RING_MUL_LID]);;

(* Part of the ring structure of the Hecke algebra (T(1) is a right unit).   *)
let HECKE_CONVOLUTION_RID = prove
 (`!(G:A group) u (r0:R ring) f.
        u subgroup_of G /\ f IN hecke_functions G u r0
        ==> hecke_convolution G u r0 f (hecke_indicator G u r0 (group_id G)) =
            f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN
   `group_setmul G (right_coset G u (group_id G)) u = (u:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RIGHT_COSET_ID; GROUP_SETMUL_SUBGROUP]; ALL_TAC] THEN
  UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:A. (f:A->R) z IN ring_carrier r0` (LABEL_TAC "val") THENL
   [GEN_TAC THEN ASM_CASES_TAC `(z:A) IN group_carrier G` THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:A. a IN group_carrier G /\ b IN u
            ==> (group_mul G b a IN u <=> a IN u)`
  (LABEL_TAC "lkey") THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `a = group_mul G (group_inv G b) (group_mul G b (a:A))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_LID];
        ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_convolution; hecke_indicator] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!y b:A. y IN group_carrier G /\ b IN u
            ==> (group_mul G (group_inv G (group_mul G y b)) x IN u <=>
                 left_coset G y u = left_coset G x u)`
  (LABEL_TAC "cond") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r0 {left_coset G x u}
     (\c. ring_mul r0 ((f:A->R)(@y:A. y IN c))
           (if group_mul G (group_inv G (@y. y IN c)) x IN u then ring_1 r0
            else ring_0 r0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SING_SUBSET; IN_ELIM_THM] THEN
      EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
      MP_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_SING] THEN
  USE_THEN "rep" (MP_TAC o SPEC `x:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[RING_MUL_RID]);;

(* Part of the ring structure of the Hecke algebra (associativity).          *)
let HECKE_CONVOLUTION_ASSOC =
  let shift = prove
   (`!(G:A group) u (r0:R ring) f2 f3 v w.
          u subgroup_of G /\
          f2 IN hecke_functions G u r0 /\ f3 IN hecke_functions G u r0 /\
          v IN group_carrier G /\ w IN group_carrier G
          ==> hecke_convolution G u r0 f2 f3 (group_mul G (group_inv G v) w) =
              ring_sum r0 {left_coset G y u | y | y IN group_carrier G}
               (\d. ring_mul r0 (f2(group_mul G (group_inv G v) (@y. y IN d)))
                                (f3(group_mul G (group_inv G (@y. y IN d))
                                    w)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    SUBGOAL_THEN
     `!y:A. y IN group_carrier G
            ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
    (LABEL_TAC "rep") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
      SUBGOAL_THEN
       `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
      MP_TAC THENL
       [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
        MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
        ASM_SIMP_TAC[GROUP_MUL_RID];
        REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `(f2:A->R) IN hecke_functions G u r0` THEN
    UNDISCH_TAC `(f3:A->R) IN hecke_functions G u r0` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
    REPEAT DISCH_TAC THEN FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN
     `!a z t:A.
        a IN group_carrier G /\ z IN group_carrier G /\ t IN group_carrier G
        ==> ring_mul (r0:R ring)
              ((f2:A->R)(group_mul G a (@y. y IN left_coset G z u)))
              ((f3:A->R)
               (group_mul G (group_inv G (@y. y IN left_coset G z u)) t)) =
            ring_mul r0 (f2(group_mul G a z))
                        (f3(group_mul G (group_inv G z) t))`
    (LABEL_TAC "summandv") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[GROUP_RULE
       `group_mul (G:A group) (group_inv G (group_mul G z b)) t =
        group_mul G (group_inv G b) (group_mul G (group_inv G z) t)`;
       GROUP_INV; GROUP_MUL] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z t:A.
        z IN group_carrier G /\ t IN group_carrier G
        ==> ring_mul (r0:R ring) ((f2:A->R)(@y. y IN left_coset G z u))
              ((f3:A->R)
               (group_mul G (group_inv G (@y. y IN left_coset G z u)) t)) =
            ring_mul r0 (f2 z) (f3(group_mul G (group_inv G z) t))`
    (LABEL_TAC "summand0") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[hecke_convolution; GROUP_MUL; GROUP_INV] THEN
    MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC [`\c:A->bool. left_coset G v c`;
                          `\c:A->bool. left_coset G (group_inv G v) c`] THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN CONJ_TAC THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    (SUBGOAL_THEN
      `group_mul G v z IN group_carrier G /\
       group_mul G (group_inv G v) z IN group_carrier (G:A group)`
     STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC]) THEN
    ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET; GROUP_INV] THEN
    ASM_SIMP_TAC[GROUP_RULE
      `group_mul (G:A group) (group_inv G v) (group_mul G v z) = z`;
     GROUP_RULE
      `group_mul (G:A group) v (group_mul G (group_inv G v) z) = z`] THEN
    REWRITE_TAC[IN_ELIM_THM] THENL
     [ASM_SMT_TAC[]; CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]] THEN
    USE_THEN "summandv"
     (MP_TAC o SPECL [`group_inv G v:A`; `group_mul G v z:A`; `w:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "summand0"
     (MP_TAC o SPECL [`z:A`; `group_mul G (group_inv G v) w:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_RULE
      `group_mul (G:A group) (group_inv G v) (group_mul G v z) = z`;
     GROUP_RULE
      `group_mul (G:A group) (group_inv G (group_mul G v z)) w =
       group_mul G (group_inv G z) (group_mul G (group_inv G v) w)`])
  and fubini = prove
   (`!(r:R ring) (s:K->bool) (t:L->bool) s1 t1 p q w.
       FINITE s1 /\ s1 SUBSET s /\ FINITE t1 /\ t1 SUBSET t /\
       (!i. p i IN ring_carrier r) /\ (!i j. q i j IN ring_carrier r) /\
       (!j. w j IN ring_carrier r) /\
       (!i. i IN s /\ ~(i IN s1) ==> p i = ring_0 r) /\
       (!i j. i IN s1 /\ j IN t /\ ~(j IN t1) ==> q i j = ring_0 r)
       ==> ring_sum r s (\i. ring_mul r (p i)
                          (ring_sum r t (\j. ring_mul r (q i j) (w j)))) =
           ring_sum r t (\j. ring_mul r
                          (ring_sum r s (\i. ring_mul r (p i) (q i j))) (w j))`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (s1:K->bool) (\i. ring_mul r ((p:K->R) i)
        (ring_sum r (t1:L->bool)
           (\j. ring_mul r ((q:K->L->R) i j) ((w:L->R) j))))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum r (s1:K->bool) (\i. ring_mul r ((p:K->R) i)
          (ring_sum r (t:L->bool)
             (\j. ring_mul r ((q:K->L->R) i j) ((w:L->R) j))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_SUPERSET THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUM];
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        BETA_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
        ASM_SIMP_TAC[RING_MUL_LZERO]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (s1:K->bool) (\i. ring_sum r (t1:L->bool)
        (\j. ring_mul r ((p:K->R) i)
               (ring_mul r ((q:K->L->R) i j) ((w:L->R) j))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (t1:L->bool) (\j. ring_sum r (s1:K->bool)
        (\i. ring_mul r ((p:K->R) i)
               (ring_mul r ((q:K->L->R) i j) ((w:L->R) j))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:R ring`;
        `\i j. ring_mul r ((p:K->R) i)
                 (ring_mul r ((q:K->L->R) i j) ((w:L->R) j))`;
        `s1:K->bool`; `t1:L->bool`] RING_SUM_SWAP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o BETA_RULE);
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (t1:L->bool) (\j. ring_sum r (s1:K->bool)
        (\i. ring_mul r (ring_mul r ((p:K->R) i) ((q:K->L->R) i j))
                        ((w:L->R) j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN
      DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (t1:L->bool) (\j. ring_mul r
        (ring_sum r (s1:K->bool)
          (\i. ring_mul r ((p:K->R) i) ((q:K->L->R) i j)))
        ((w:L->R) j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_SUM_RMUL THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (t:L->bool) (\j. ring_mul r
        (ring_sum r (s1:K->bool)
          (\i. ring_mul r ((p:K->R) i) ((q:K->L->R) i j)))
        ((w:L->R) j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
      BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_SIMP_TAC[RING_MUL_LZERO];
      MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:L` THEN STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN
       `ring_sum r (s1:K->bool)
          (\i. ring_mul r ((p:K->R) i) ((q:K->L->R) i j)) = ring_0 r`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[RING_MUL_RZERO];
        ASM_SIMP_TAC[RING_MUL_LZERO]]]) in
  prove
   (`!(G:A group) u (r0:R ring) f1 f2 f3.
          u subgroup_of G /\
          f1 IN hecke_functions G u r0 /\ f2 IN hecke_functions G u r0 /\
          f3 IN hecke_functions G u r0
          ==> hecke_convolution G u r0 f1 (hecke_convolution G u r0 f2 f3) =
              hecke_convolution G u r0 (hecke_convolution G u r0 f1 f2) f3`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:A` THEN ONCE_REWRITE_TAC[hecke_convolution] THEN
    BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    SUBGOAL_THEN
     `!y:A. y IN group_carrier G
            ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
    (LABEL_TAC "rep") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
      SUBGOAL_THEN
       `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
      MP_TAC THENL
       [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
        MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
        ASM_SIMP_TAC[GROUP_MUL_RID];
        REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:A. y IN group_carrier G
            ==> (@z. z IN left_coset G y u) IN group_carrier G`
    (LABEL_TAC "repG") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
     `ring_sum (r0:R ring)
        {left_coset (G:A group) y u | y | y IN group_carrier G}
       (\c. ring_mul r0 ((f1:A->R)(@y. y IN c))
             (ring_sum r0 {left_coset G y u | y | y IN group_carrier G}
               (\d. ring_mul r0
                     ((f2:A->R)(group_mul G (group_inv G (@y. y IN c))
                                            (@y. y IN d)))
                     ((f3:A->R)
                      (group_mul G (group_inv G (@y. y IN d)) x)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC shift THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
     `ring_sum (r0:R ring)
        {left_coset (G:A group) y u | y | y IN group_carrier G}
       (\d. ring_mul r0
             (ring_sum r0 {left_coset G y u | y | y IN group_carrier G}
               (\c. ring_mul r0 ((f1:A->R)(@y. y IN c))
                     ((f2:A->R)(group_mul G (group_inv G (@y. y IN c))
                                            (@y. y IN d)))))
             ((f3:A->R)(group_mul G (group_inv G (@y. y IN d)) x)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN BETA_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[hecke_convolution] THEN ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
     `(f1:A->R) IN hecke_functions G u r0 /\
      (f2:A->R) IN hecke_functions G u r0 /\
      (f3:A->R) IN hecke_functions G u r0`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:A. (f1:A->R) z IN ring_carrier r0 /\ (f2:A->R) z IN ring_carrier r0 /\
            (f3:A->R) z IN ring_carrier r0`
    (LABEL_TAC "car") THENL
     [GEN_TAC THEN ASM_CASES_TAC `(z:A) IN group_carrier G` THEN
      ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:A. y IN group_carrier G
            ==> left_coset G (@z. z IN left_coset G y u) u = left_coset G y u`
    (LABEL_TAC "repco") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL; GROUP_RULE
       `group_mul (G:A group) (group_inv G (group_mul G y b)) y =
        group_inv G b`];
      ALL_TAC] THEN
  MATCH_MP_TAC fubini THEN
    EXISTS_TAC
     `{left_coset G y u | y |
       y IN group_carrier G /\ ~((f1:A->R) y = ring_0 r0)}` THEN
    EXISTS_TAC
     `IMAGE (\(c1,d1). left_coset G (@y. y IN c1) d1)
       ({left_coset G y u | y |
         y IN group_carrier G /\ ~((f1:A->R) y = ring_0 r0)} CROSS
        {left_coset G y u | y |
         y IN group_carrier G /\ ~((f2:A->R) y = ring_0 r0)})` THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[];
      MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_CROSS THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`c:A->bool`; `d:A->bool`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC)
                                 (X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET] THEN
      EXISTS_TAC `group_mul G (@z. z IN left_coset G y1 u) (y2:A)` THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN X_GEN_TAC `z:A` THEN
      DISCH_TAC THEN USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[] THEN ONCE_REWRITE_TAC[TAUT `~p ==> q <=> ~q ==> p`] THEN
      DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `z:A` THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`c:A->bool`; `d:A->bool`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC)
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC) MP_TAC)) THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[TAUT `~p ==> q <=> ~q ==> p`] THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY EXISTS_TAC
       [`left_coset G y1 u:A->bool`;
        `left_coset G (group_mul G (group_inv G (@z. z IN left_coset G y1 u))
                                   (@z. z IN left_coset G y2 u))
                     u:A->bool`] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      SUBGOAL_THEN
       `(@z. z IN left_coset G y1 u) IN group_carrier G /\
        (@z. z IN left_coset G y2 u) IN group_carrier (G:A group)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET; GROUP_MUL; GROUP_INV;
                     GEN_ALL(GROUP_RULE
          `group_mul (G:A group) a (group_mul G (group_inv G a) b) = b`)];
        REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `y1:A` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `group_mul G (group_inv G (@z. z IN left_coset G y1 u))
                                (@z. z IN left_coset G y2 u):A` THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]]);;

(* Part of the ring structure of the Hecke algebra (shift by a central z).   *)
let HECKE_INDICATOR_CENTRAL_MUL =
  let dmem = prove
   (`!G u h w:A.
        w IN group_setmul G (right_coset G u h) u <=>
        ?a b. a IN u /\ b IN u /\ w = group_mul G (group_mul G a h) b`,
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[])
  and gnorm = [GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_ID;
               GROUP_MUL_LINV; GROUP_MUL_RINV; GROUP_MUL_LID;
               GROUP_MUL_RID] in
  prove
 (`!(G:A group) u (r0:R ring) z g.
        u subgroup_of G /\ z IN group_carrier G /\ g IN group_carrier G /\
        (!x. x IN group_carrier G ==> group_mul G z x = group_mul G x z)
        ==> hecke_convolution G u r0 (hecke_indicator G u r0 z)
              (hecke_indicator G u r0 g) =
            hecke_indicator G u r0 (group_mul G z g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o GSYM)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN
   `!P. (if P then ring_1 r0 else ring_0 r0) IN ring_carrier (r0:R ring)`
  (LABEL_TAC "ind01") THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> ?b. b IN u /\ (@t. t IN left_coset G y u) = group_mul G y b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@t. t IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y b:A. y IN group_carrier G /\ b IN u
            ==> (group_mul G y b IN u <=> y IN u)`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `y = group_mul G (group_mul G y b) (group_inv G (b:A))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID];
        ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A. w IN group_carrier G
          ==> (w IN group_setmul G (right_coset G u z) u <=>
               group_mul G (group_inv G z) w IN u)`
  (LABEL_TAC "z1") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[dmem] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC gnorm;
      DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul G (group_inv G z) w:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC gnorm];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A. w IN group_carrier G
          ==> (w IN group_setmul G (right_coset G u (group_mul G z g)) u <=>
               group_mul G (group_inv G z) w IN
               group_setmul G (right_coset G u g) u)`
  (LABEL_TAC "z2") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[dmem] THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC gnorm;
      SUBGOAL_THEN
       `group_mul G (group_mul G a (group_mul G z g)) b =
        group_mul G z (group_mul G (group_mul G a g) (b:A))`
      SUBST1_TAC THENL [ASM_SIMP_TAC gnorm; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC gnorm];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b w:A. b IN u /\ w IN group_carrier G
            ==> (group_mul G b w IN group_setmul G (right_coset G u g) u <=>
                 w IN group_setmul G (right_coset G u g) u)`
  (LABEL_TAC "z3") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[dmem] THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `c:A`
      STRIP_ASSUME_TAC)) THENL
     [FIRST_X_ASSUM(MP_TAC o AP_TERM `group_mul G (group_inv G b):A->A`) THEN
      ASM_SIMP_TAC gnorm THEN DISCH_THEN SUBST1_TAC THEN
      MAP_EVERY EXISTS_TAC [`group_mul G (group_inv G b) a:A`; `c:A`] THEN
      ASM_SIMP_TAC gnorm;
      MAP_EVERY EXISTS_TAC [`group_mul G b a:A`; `c:A`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC gnorm];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_convolution; hecke_indicator] THEN
  X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    REWRITE_TAC[dmem] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `~((x:A) IN group_carrier G)` THEN ASM_SIMP_TAC[GROUP_MUL]] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r0 {left_coset G z u}
     (\c. ring_mul r0
           (if (@y:A. y IN c) IN group_setmul G (right_coset G u z) u
            then ring_1 r0 else ring_0 (r0:R ring))
           (if group_mul G (group_inv G (@y. y IN c)) x IN
               group_setmul G (right_coset G u g) u
            then ring_1 r0 else ring_0 r0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SING_SUBSET; IN_ELIM_THM] THEN
      EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
      MP_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    DISCH_THEN(MP_TAC o GSYM) THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL;
                 RING_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_SING] THEN
  USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RINV; GROUP_MUL_LID;
               GROUP_INV; GROUP_MUL] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL;
               RING_MUL_LID]);;

let GL2_EXISTS_BASIS_HECKE_INDICATOR_ZPOW =
  let a1t_diaggl = prove
   (`!(k:A ring) a d.
          ring_unit k a /\ ring_unit k d
          ==> ring_mat2 a (ring_0 k) (ring_0 k) d IN
              group_carrier(general_linear_group k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k /\ d IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2;
                 RING_MATRIX_DET_MAT2; RING_0] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k a d) (ring_mul k (ring_0 k) (ring_0 k)) =
      ring_mul (k:A ring) a d`
    SUBST1_TAC THENL [LOCALGL2_RING_TAC; ASM_SIMP_TAC[RING_UNIT_MUL]]) in
  let a1t_sumev = prove
   (`!(G:A group) u (r0:R ring) (D:I->A) s (c:I->R) x i0.
          (!i. c i IN ring_carrier r0) /\ i0 IN s /\
          (!i. i IN s
               ==> (x IN group_setmul G (right_coset G u (D i)) u <=> i = i0))
          ==> ring_sum r0 s
                (\i. ring_mul r0 (c i) (hecke_indicator G u r0 (D i) x)) =
              c i0`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r0 s (\i:I. if i = i0 then (c:I->R) i0 else ring_0 r0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[hecke_indicator] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA]]) in
  let a1t_basisg = prove
   (`!(G:A group) u (r0:R ring) (D:I->A) s.
          u subgroup_of G /\
          (!i. i IN s ==> D i IN group_carrier G) /\
          (!x. x IN group_carrier G
               ==> ?!i. i IN s /\ x IN group_setmul G (right_coset G u (D i)) u)
          ==> !f. f IN hecke_functions G u r0
                  ==> ?!c:I->R.
                        (!i. c i IN ring_carrier r0) /\
                        (!i. ~(i IN s) ==> c i = ring_0 r0) /\
                        FINITE {i | ~(c i = ring_0 r0)} /\
                        f = (\x. ring_sum r0 s
                                   (\i. ring_mul r0 (c i)
                                          (hecke_indicator G u r0 (D i) x)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dc") (LABEL_TAC "eu"))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN `!x:A. x IN u ==> x IN group_carrier G` (LABEL_TAC "uc") THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `f:A->R` THEN REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc") (CONJUNCTS_THEN2 (LABEL_TAC
        "f0")
      (CONJUNCTS_THEN2 (LABEL_TAC "finv") (LABEL_TAC "ffin")))) THEN
    SUBGOAL_THEN
     `!i x. x IN group_setmul G (right_coset G u ((D:I->A) i)) u <=>
            ?a b. a IN u /\ b IN u /\ x = group_mul G (group_mul G a (D i)) b`
    (LABEL_TAC "dcx") THENL
     [REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i (x:A). i IN s /\ x IN group_setmul G (right_coset G u ((D:I->A) i)) u
               ==> x IN group_carrier G /\ (f:A->R) x = f(D i)`
    (LABEL_TAC "dcc") THENL
     [REPEAT GEN_TAC THEN USE_THEN "dcx" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:A`
        (X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(f:A->R)(group_mul G a ((D:I->A) i))` THEN
      CONJ_TAC THEN ASM_SMT_TAC[GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i IN s ==> (D:I->A) i IN group_setmul G (right_coset G u (D i)) u`
    (LABEL_TAC "self") THENL
     [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      USE_THEN "dcx" (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY EXISTS_TAC [`group_id G:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i (y:A). i IN s /\ y IN left_coset G ((D:I->A) i) u
               ==> y IN group_setmul G (right_coset G u (D i)) u`
    (LABEL_TAC "lcdc") THENL
     [REPEAT GEN_TAC THEN USE_THEN "dcx" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:A`
        (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`group_id G:A`; `b:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID];
      ALL_TAC] THEN
    REMOVE_THEN "dcx" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `!i j (x:A). i IN s /\ j IN s /\
                  x IN group_setmul G (right_coset G u ((D:I->A) i)) u /\
                  x IN group_setmul G (right_coset G u (D j)) u ==> i = j`
    (LABEL_TAC "uniq") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "eu" (MP_TAC o CONJUNCT2 o REWRITE_RULE[EXISTS_UNIQUE_THM] o
                     C MP (ASSUME `(x:A) IN group_carrier G`) o SPEC `x:A`) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(x:A) i0. i0 IN s /\
                 x IN group_setmul G (right_coset G u ((D:I->A) i0)) u
                 ==> !i. i IN s
                         ==> (x IN group_setmul G (right_coset G u (D i)) u <=>
                              i = i0)`
    (LABEL_TAC "sepx") THENL
     [REPEAT STRIP_TAC THEN EQ_TAC THENL
       [DISCH_TAC THEN USE_THEN "uniq" MATCH_MP_TAC THEN
        EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:I->R. (!i. c i IN ring_carrier r0) /\
               (f:A->R) = (\x. ring_sum r0 s
                           (\i. ring_mul r0 (c i)
                                  (hecke_indicator G u r0 ((D:I->A) i) x)))
               ==> !i. i IN s ==> c i = f(D i)`
    (LABEL_TAC "cf") THENL
     [X_GEN_TAC `c:I->R` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      X_GEN_TAC `j:I` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC a1t_sumev THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "sepx" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `\i:I. if i IN s then (f:A->R)((D:I->A) i) else ring_0 r0` THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
        SIMP_TAC[];
        MP_TAC(ISPECL [`\i:I. left_coset G ((D:I->A) i) u`;
                       `{left_coset G x u | x |
                         x IN group_carrier G /\ ~((f:A->R) x = ring_0 r0)}`;
                       `s:I->bool`] FINITE_IMAGE_INJ_GENERAL) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [MAP_EVERY X_GEN_TAC [`i:I`; `j:I`] THEN STRIP_TAC THEN
          USE_THEN "uniq" MATCH_MP_TAC THEN EXISTS_TAC `(D:I->A) j` THEN
          ASM_SIMP_TAC[] THEN USE_THEN "lcdc" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
          MAP_EVERY EXISTS_TAC [`(D:I->A) j`; `group_id G:A`] THEN
          ASM_SIMP_TAC[GROUP_MUL_RID];
          MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:I` THEN
          COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          EXISTS_TAC `(D:I->A) i` THEN ASM_SIMP_TAC[]];
        REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
        ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
         [USE_THEN "eu" (MP_TAC o CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM] o
                     C MP (ASSUME `(x:A) IN group_carrier G`) o SPEC `x:A`) THEN
          DISCH_THEN(X_CHOOSE_THEN `i0:I` STRIP_ASSUME_TAC) THEN
          MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:R ring`; `D:I->A`;
                         `s:I->bool`;
                         `\i:I. if i IN s then (f:A->R)(D i) else ring_0 r0`;
                         `x:A`; `i0:I`] a1t_sumev) THEN
          REWRITE_TAC[] THEN ANTS_TAC THENL
           [REPEAT CONJ_TAC THENL
             [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
              USE_THEN "fc" MATCH_MP_TAC THEN USE_THEN "dc" MATCH_MP_TAC THEN
              FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC;
              USE_THEN "sepx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
            DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
            ASM_SMT_TAC[]];
          USE_THEN "f0" (fun th ->
            REWRITE_TAC[MATCH_MP th (ASSUME `~((x:A) IN group_carrier G)`)])
                THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
          X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
          SUBGOAL_THEN
           `hecke_indicator G u (r0:R ring) ((D:I->A) i) x = ring_0 r0`
          SUBST1_TAC THENL
           [REWRITE_TAC[hecke_indicator] THEN COND_CASES_TAC THEN
            REWRITE_TAC[] THEN USE_THEN "dcc" (MP_TAC o SPECL [`i:I`; `x:A`])
                THEN
            REWRITE_TAC[ASSUME `(i:I) IN s`;
              ASSUME `(x:A) IN group_setmul G (right_coset G u ((D:I->A) i)) u`;
              ASSUME `~((x:A) IN group_carrier G)`];
            MATCH_MP_TAC RING_MUL_RZERO THEN COND_CASES_TAC THEN
            REWRITE_TAC[RING_0] THEN USE_THEN "fc" MATCH_MP_TAC THEN
            USE_THEN "dc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]];
      MAP_EVERY X_GEN_TAC [`c1:I->R`; `c2:I->R`] THEN
      USE_THEN "cf" (fun cf -> DISCH_THEN(fun th ->
        let t1,t2 = CONJ_PAIR th in
        let g t = MATCH_MP cf
          (CONJ (CONJUNCT1 t) (CONJUNCT2(CONJUNCT2(CONJUNCT2 t)))) in
        MP_TAC(g t1) THEN MP_TAC(g t2) THEN
        MP_TAC(CONJUNCT1(CONJUNCT2 t1)) THEN
        MP_TAC(CONJUNCT1(CONJUNCT2 t2)))) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN SMT_TAC[]]) in
  prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring).
          DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
          (!g:B^2^2.
             g IN group_carrier(general_linear_group k)
             ==> FINITE {left_coset (general_linear_group k) x
                           (IMAGE (ring_matrix_map h)
                                  (group_carrier(general_linear_group r))) | x |
                         x IN right_coset (general_linear_group k)
                                (IMAGE (ring_matrix_map h)
                                       (group_carrier(general_linear_group r)))
                                g})
          ==> (!mn:int#int.
                 hecke_indicator (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0
                   (group_mul (general_linear_group k)
                     (group_zpow (general_linear_group k)
                       (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))
                       (FST mn))
                     (group_zpow (general_linear_group k)
                       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))
                       (SND mn))) IN
                 hecke_functions (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0) /\
              (!f. f IN hecke_functions (general_linear_group k)
                          (IMAGE (ring_matrix_map h)
                                 (group_carrier(general_linear_group r))) r0
                   ==> ?!c:int#int->R.
                         (!mn. c mn IN ring_carrier r0) /\
                         (!mn. ~(FST mn <= SND mn) ==> c mn = ring_0 r0) /\
                         FINITE {mn | ~(c mn = ring_0 r0)} /\
                         f = (\x. ring_sum r0 {mn | FST mn <= SND mn}
                                    (\mn. ring_mul r0 (c mn)
                                      (hecke_indicator (general_linear_group k)
                                        (IMAGE (ring_matrix_map h)
                                         (group_carrier(general_linear_group
                                             r)))
                                        r0
                                        (group_mul (general_linear_group k)
                                          (group_zpow (general_linear_group k)
                                            (ring_mat2 (h p) (ring_0 k)
                                                       (ring_0 k) (ring_1 k))
                                            (FST mn))
                                          (group_zpow (general_linear_group k)
                                            (ring_mat2 (ring_1 k) (ring_0 k)
                                                       (ring_0 k) (h p))
                                            (SND mn))) x))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    SUBGOAL_THEN `IMAGE (ring_matrix_map (h:A->B))
                   (group_carrier(general_linear_group r:(A^2^2)group))
                  subgroup_of general_linear_group (k:B ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MAP_GL_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ring_unit k ((h:A->B) p)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      REWRITE_TAC[ring_homomorphism] THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (MP_TAC o SPECL [`p:A`; `ring_0 r:A`])) THEN
      ASM_REWRITE_TAC[RING_0] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!mn:int#int.
        group_mul (general_linear_group k)
          (group_zpow (general_linear_group k)
            (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST mn))
          (group_zpow (general_linear_group k)
            (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (SND mn)) IN
        group_carrier(general_linear_group (k:B ring):(B^2^2)group)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC GROUP_ZPOW THEN MATCH_MP_TAC a1t_diaggl THEN
      ASM_REWRITE_TAC[RING_UNIT_1];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`general_linear_group (k:B ring):(B^2^2)group`;
        `IMAGE (ring_matrix_map (h:A->B))
               (group_carrier(general_linear_group r:(A^2^2)group))`;
        `r0:R ring`;
        `\mn:int#int.
           group_mul (general_linear_group k)
             (group_zpow (general_linear_group k)
               (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
               (FST mn))
             (group_zpow (general_linear_group k)
               (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (SND mn))`;
        `{mn:int#int | FST mn <= SND mn}`] a1t_basisg) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B^2^2` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `g:B^2^2`]
               GL2_EXISTS_UNIQUE_MEM_DOUBLE_COSET_ZPOW) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC;
        DISCH_THEN MATCH_ACCEPT_TAC]]);;

(* Helper (generic; the core of the theorem below): for g central in G the   *)
(* double coset u g u is the single left coset g u, so the indicator of g is *)
(* a Hecke function, commutes with every Hecke function and is a unit with   *)
(* inverse the indicator of g^-1 (1 is the indicator of group_id G).         *)
let HECKE_INDICATOR_CENTRAL_UNIT =
  let o42_ind = prove
   (`!(G:A group) u (r0:R ring) g.
          u subgroup_of G /\ g IN group_carrier G /\
          (!x. x IN group_carrier G ==> group_mul G g x = group_mul G x g)
          ==> hecke_indicator G u r0 g =
              (\x. if x IN left_coset G g u then ring_1 r0 else ring_0 r0)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_indicator] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN `right_coset G u (g:A) = left_coset G g u` SUBST1_TAC THENL
     [REWRITE_TAC[right_coset; left_coset; group_setmul; EXTENSION;
                  IN_ELIM_THM; IN_SING] THEN
      ASM_MESON_TAC[SUBSET];
      REWRITE_TAC[left_coset] THEN
      ASM_SIMP_TAC[GSYM GROUP_SETMUL_ASSOC; SING_SUBSET;
                   GROUP_SETMUL_SUBGROUP]]) in
  let o42_rep = prove
   (`!(G:A group) u c.
          u subgroup_of G /\
          c IN {left_coset G y u | y | y IN group_carrier G}
          ==> (@y. y IN c) IN group_carrier G /\
              c = left_coset G (@y. y IN c) u`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN `(@z:A. z IN left_coset G y u) IN left_coset G y u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `y:A` THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
      EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_RID];
      ALL_TAC] THEN
    SPEC_TAC(`@z:A. z IN left_coset G y u`,`z:A`) THEN
    X_GEN_TAC `z:A` THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(b:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM LEFT_COSET_AS_IMAGE] THEN
    ASM_SIMP_TAC[GROUP_MUL; LEFT_COSET_EQ; GROUP_INV; GROUP_MUL_ASSOC;
                 GROUP_MUL_LINV; GROUP_MUL_LID]) in
  let o42_lconv = prove
   (`!(G:A group) u (r0:R ring) g f x.
          u subgroup_of G /\ g IN group_carrier G /\
          hecke_indicator G u r0 g =
          (\x. if x IN left_coset G g u then ring_1 r0 else ring_0 r0) /\
          f IN hecke_functions G u r0 /\ x IN group_carrier G
          ==> hecke_convolution G u r0 (hecke_indicator G u r0 g) f x =
              f(group_mul G (group_inv G g) x)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2
       (fun th -> ASSUME_TAC th THEN
                  STRIP_ASSUME_TAC
                   (REWRITE_RULE[hecke_functions; IN_ELIM_THM] th))
       ASSUME_TAC)))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN `group_mul G (group_inv G g) x IN group_carrier (G:A group)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[hecke_convolution] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r0 {left_coset (G:A group) y u | y | y IN group_carrier G}
        (\c. if c = left_coset G g u then f(group_mul G (group_inv G g) x)
             else ring_0 r0):R` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `c:A->bool`] o42_rep) THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      SPEC_TAC(`@y:A. y IN c`,`z:A`) THEN X_GEN_TAC `z:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      SUBGOAL_THEN `group_mul G (group_inv G z) x IN group_carrier (G:A group)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN `(f:A->R)(group_mul G (group_inv G z) x) IN ring_carrier r0`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(z:A) IN left_coset G g u <=>
                    left_coset G z u = left_coset G g u`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[IN_LEFT_COSET; LEFT_COSET_EQ] THEN
        MATCH_MP_TAC(TAUT `(p ==> q) /\ (q ==> p) ==> (p <=> q)`) THEN
        CONJ_TAC THEN
        DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th)) THEN
        ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV];
        ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO] THEN
      SUBGOAL_THEN `group_mul G (group_inv G z) (g:A) IN u` ASSUME_TAC THENL
       [UNDISCH_TAC `left_coset G (z:A) u = left_coset G g u` THEN
        ASM_SIMP_TAC[LEFT_COSET_EQ];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `f(group_mul (G:A group) (group_mul G (group_inv G z) g)
                    (group_mul G (group_inv G g) x)):R` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
        AP_TERM_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
        ASM_SIMP_TAC[]];
      REWRITE_TAC[RING_SUM_DELTA] THEN
      MATCH_MP_TAC(MESON[] `p ==> (if p then a else b:R) = a`) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ASM_SIMP_TAC[]]]) in
  let o42_rconv = prove
   (`!(G:A group) u (r0:R ring) g f x.
          u subgroup_of G /\ g IN group_carrier G /\
          hecke_indicator G u r0 g =
          (\x. if x IN left_coset G g u then ring_1 r0 else ring_0 r0) /\
          (!z. z IN group_carrier G
               ==> group_mul G (group_inv G g) (group_inv G z) =
                   group_mul G (group_inv G z) (group_inv G g)) /\
          f IN hecke_functions G u r0 /\ x IN group_carrier G
          ==> hecke_convolution G u r0 f (hecke_indicator G u r0 g) x =
              f(group_mul G (group_inv G g) x)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (fun th -> ASSUME_TAC th THEN
                  STRIP_ASSUME_TAC
                   (REWRITE_RULE[hecke_functions; IN_ELIM_THM] th))
       ASSUME_TAC))))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN `group_mul G (group_inv G g) x IN group_carrier (G:A group)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[hecke_convolution] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r0 {left_coset (G:A group) y u | y | y IN group_carrier G}
        (\c. if c = left_coset G (group_mul G (group_inv G g) x) u
             then f(group_mul G (group_inv G g) x) else ring_0 r0):R` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `c:A->bool`] o42_rep) THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      SPEC_TAC(`@y:A. y IN c`,`z:A`) THEN X_GEN_TAC `z:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      SUBGOAL_THEN `group_mul G (group_inv G z) x IN group_carrier (G:A group)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN `(f:A->R) z IN ring_carrier r0` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G z) x IN left_coset G g u <=>
        left_coset G (z:A) u = left_coset G (group_mul G (group_inv G g) x) u`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[IN_LEFT_COSET; LEFT_COSET_EQ] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV];
        ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G z) (group_mul G (group_inv G g) x) IN
        (u:A->bool)`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `left_coset G (z:A) u =
          left_coset G (group_mul G (group_inv G g) x) u` THEN
        ASM_SIMP_TAC[LEFT_COSET_EQ];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `f(group_mul (G:A group) z
           (group_mul G (group_inv G z)
             (group_mul G (group_inv G g) x))):R` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
        AP_TERM_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_RINV;
                     GROUP_MUL_LID]];
      REWRITE_TAC[RING_SUM_DELTA] THEN
      MATCH_MP_TAC(MESON[] `p ==> (if p then a else b:R) = a`) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ASM_SIMP_TAC[]]]) in
  let o42_mem = prove
   (`!(G:A group) u (r0:R ring) g.
          u subgroup_of G /\ g IN group_carrier G /\
          (!x. x IN group_carrier G ==> group_mul G g x = group_mul G x g)
          ==> hecke_indicator G u r0 g IN hecke_functions G u r0`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{left_coset G (g:A) u}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `y = group_mul G g (a:A)` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `g:A`; `group_mul G g (a:A)`]
      LEFT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `group_mul G (group_inv G g) (group_mul G g a) = (a:A)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID;
             ASSUME `(g:A) IN group_carrier G`;
             ASSUME `(a:A) IN group_carrier G`]) in
  prove
   (`!(G:A group) u (r0:R ring) g.
          u subgroup_of G /\ g IN group_carrier G /\
          (!x. x IN group_carrier G ==> group_mul G g x = group_mul G x g)
          ==> hecke_indicator G u r0 g IN hecke_functions G u r0 /\
              (!f. f IN hecke_functions G u r0
                   ==> hecke_convolution G u r0 (hecke_indicator G u r0 g) f =
                       hecke_convolution G u r0 f (hecke_indicator G u r0 g)) /\
              hecke_convolution G u r0 (hecke_indicator G u r0 g)
                (hecke_indicator G u r0 (group_inv G g)) =
              hecke_indicator G u r0 (group_id G) /\
              hecke_convolution G u r0
                (hecke_indicator G u r0 (group_inv G g))
                (hecke_indicator G u r0 g) =
              hecke_indicator G u r0 (group_id G)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN `group_inv G g IN group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier G
          ==> group_mul G (group_inv G g) x = group_mul G x (group_inv G (g:A))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `group_mul G g (group_inv G x) = group_mul G (group_inv G x) (g:A)`
      MP_TAC THENL [ASM_MESON_TAC[GROUP_INV]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `group_inv (G:A group)`) THEN
      SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV;
               ASSUME `(g:A) IN group_carrier G`;
               ASSUME `(x:A) IN group_carrier G`] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `hecke_indicator G u (r0:R ring) (g:A) IN hecke_functions G u r0 /\
      hecke_indicator G u r0 (group_inv G g) IN hecke_functions G u r0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC o42_mem THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:R ring`; `g:A`] o42_ind) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:R ring`; `group_inv G g:A`]
      o42_ind) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:R ring`; `group_id G:A`]
      o42_ind) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID]; ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP LEFT_COSET_ID
     (ASSUME `(u:A->bool) SUBSET group_carrier G`)] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!f. f IN hecke_functions G u (r0:R ring)
          ==> hecke_convolution G u r0 (hecke_indicator G u r0 g) f =
              hecke_convolution G u r0 f (hecke_indicator G u r0 (g:A))`
    (LABEL_TAC "c2") THENL
     [X_GEN_TAC `f:A->R` THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
       [TRANS_TAC EQ_TRANS `(f:A->R)(group_mul G (group_inv G g) x)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC o42_lconv THEN ASM_REWRITE_TAC[];
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC o42_rconv THEN
          ASM_SIMP_TAC[GROUP_INV]];
        ASM_REWRITE_TAC[hecke_convolution]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `hecke_convolution G u (r0:R ring) (hecke_indicator G u r0 g)
        (hecke_indicator G u r0 (group_inv G g)) =
      hecke_indicator G u r0 (group_id G:A)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
       [TRANS_TAC EQ_TRANS
         `hecke_indicator G u (r0:R ring) (group_inv G g)
            (group_mul G (group_inv G g) (x:A))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC o42_lconv THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN BETA_TAC THEN
          AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
          SIMP_TAC[IN_LEFT_COSET; GROUP_INV_INV; GROUP_INV; GROUP_MUL;
                   GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID;
                   ASSUME `(g:A) IN group_carrier G`;
                   ASSUME `(x:A) IN group_carrier G`;
                   ASSUME `(u:A->bool) SUBSET group_carrier G`]];
        ASM_REWRITE_TAC[hecke_convolution] THEN COND_CASES_TAC THEN
        REWRITE_TAC[] THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRANS_TAC EQ_TRANS
     `hecke_convolution G u (r0:R ring) (hecke_indicator G u r0 g)
        (hecke_indicator G u r0 (group_inv G g:A))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "c2" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]);;

(* Helper (the core of GL2_HECKE_INDICATOR_DIAG_PI_MUL_SELF and              *)
(* GL2_HECKE_INDICATOR_DIAG_PI_MUL_REP_INF_POW): the GL2 local Hecke         *)
(* recursion T(diag(p,1)) * T(diag(1,p^N)) = T(diag(1,p^(N+1))) + (q + [N =  *)
(* 1]) T(diag(p,p^N)) for N >= 1, where T(g) is the indicator of the double  *)
(* coset u g u, u = GL2(r) inside GL2(k) for the DVR r with fraction field   *)
(* k, p irreducible and q = CARD(r/(p)).                                     *)
let GL2_HECKE_INDICATOR_DIAG_PI_MUL_DIAG_POW =
  let h2g_split = prove
   (`!(G:A group) u (r0:R ring) g s (reps:K->A) f x.
          u subgroup_of G /\ g IN group_carrier G /\
          hecke_coset_system G u g s reps /\ FINITE s /\
          (!x. x IN group_carrier G ==> f x IN ring_carrier r0) /\
          (!y x. y IN u /\ x IN group_carrier G ==> f(group_mul G y x) = f x) /\
          x IN group_carrier G
          ==> hecke_convolution G u r0 (hecke_indicator G u r0 g) f x =
              ring_sum r0 s (\i. f(group_mul G (group_inv G (reps i)) x))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coset_system] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    SUBGOAL_THEN
     `!x:A. x IN group_setmul G (right_coset G u g) u <=>
            ?a b. a IN u /\ b IN u /\ x = group_mul G (group_mul G a g) b`
    (LABEL_TAC "dc") THENL
     [REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN group_setmul G (right_coset G u g) u ==> x IN group_carrier G`
    ASSUME_TAC THENL
     [USE_THEN "dc" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x v:A. x IN group_setmul G (right_coset G u g) u /\ v IN u
              ==> group_mul G x v IN group_setmul G (right_coset G u g) u`
    ASSUME_TAC THENL
     [USE_THEN "dc" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G b (v:A)`] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN group_carrier G
            ==> ?b. b IN u /\ (@y. y IN left_coset G z u) = group_mul G z b`
    (LABEL_TAC "rep") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
      SUBGOAL_THEN
       `(@y. y IN IMAGE (group_mul G z) u) IN IMAGE (group_mul G (z:A)) u`
      MP_TAC THENL
       [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
        MAP_EVERY EXISTS_TAC [`z:A`; `group_id G:A`] THEN
        ASM_SIMP_TAC[GROUP_MUL_RID];
        REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z b:A. z IN group_carrier G /\ b IN u
              ==> left_coset G (group_mul G z b) u = left_coset G z u`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL; GROUP_INV_MUL; GROUP_INV] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    REWRITE_TAC[hecke_convolution; hecke_indicator] THEN BETA_TAC THEN
    REMOVE_THEN "dc" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r0 (IMAGE (\i. left_coset G ((reps:K->A) i) u) s)
        (\c. ring_mul r0
              (if (@y. y IN c) IN group_setmul G (right_coset G u g) u
               then ring_1 r0 else ring_0 r0)
              ((f:A->R)(group_mul G (group_inv G (@y:A. y IN c)) x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `c:A->bool` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
      REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `z:A` THEN
      DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
        THEN
      SUBGOAL_THEN
       `~(group_mul G z (b:A) IN group_setmul G (right_coset G u g) u)`
      (fun th -> REWRITE_TAC[th]) THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN
         `?i. i IN s /\
              left_coset G (group_mul G z b) u = left_coset G ((reps:K->A) i) u`
        MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
        EXISTS_TAC `i:K` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_MUL_LZERO THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        SUBGOAL_THEN `(b:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(reps:K->A) i IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "rep" (MP_TAC o SPEC `(reps:K->A) i`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN
     `group_mul G ((reps:K->A) i) b IN group_setmul G (right_coset G u g) u`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(b:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL; RING_MUL_LID] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
    MATCH_MP_TAC RING_MUL_LID THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]) in
  let h2g_trans = prove
   (`!(G:A group) u g s (reps:K->A) k.
          u subgroup_of G /\ g IN group_carrier G /\
          hecke_coset_system G u g s reps /\ k IN u
          ==> hecke_coset_system G u g s (\i. group_mul G k (reps i))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coset_system] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "c1")
        (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "c3"))) ASSUME_TAC))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    SUBGOAL_THEN
     `!x:A. x IN group_setmul G (right_coset G u g) u <=>
            ?a b. a IN u /\ b IN u /\ x = group_mul G (group_mul G a g) b`
    (LABEL_TAC "dc") THENL
     [REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x v:A. x IN group_setmul G (right_coset G u g) u /\ v IN u
              ==> group_mul G v x IN group_setmul G (right_coset G u g) u /\
                  x IN group_carrier G`
    ASSUME_TAC THENL
     [USE_THEN "dc" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THENL
       [MAP_EVERY EXISTS_TAC [`group_mul G v (a:A)`; `b:A`] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
        ASM_SIMP_TAC[GROUP_MUL]];
      ALL_TAC] THEN
    REMOVE_THEN "dc" (K ALL_TAC) THEN
    SUBGOAL_THEN `(k:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:A. y IN group_carrier G
            ==> group_mul G (group_inv G k) (group_mul G k y) = y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN BETA_TAC THEN ASM_MESON_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN
      USE_THEN "c2" (MP_TAC o SPEC `group_mul G (group_inv G k) (x:A)`) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:K` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G /\ (reps:K->A) i IN group_carrier
        G`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `left_coset G (group_mul G (group_inv G k) x) u =
        left_coset G ((reps:K->A) i) u` THEN
      ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL; GROUP_INV; GROUP_INV_MUL;
                   GROUP_INV_INV] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV];
      MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN BETA_TAC THEN STRIP_TAC THEN
      USE_THEN "c3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(reps:K->A) i IN group_carrier G /\ reps j IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `left_coset G (group_mul G k ((reps:K->A) i)) u =
        left_coset G (group_mul G k (reps j)) u` THEN
      ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL; GROUP_INV; GROUP_INV_MUL] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV]]) in
  let h2g_types = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (x:B^2^2).
       DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
       x IN group_carrier(general_linear_group k)
       ==> ?!md:int#num.
             x IN group_setmul (general_linear_group k)
               (right_coset (general_linear_group k)
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r)))
                 (group_mul (general_linear_group k)
                   (group_zpow (general_linear_group k)
                      (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) (FST md))
                   (group_pow (general_linear_group k)
                      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))
                      (SND md))))
               (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group r)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ring_unit k (h p)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k) IN
      group_carrier(general_linear_group k) /\
      ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p) IN
      group_carrier(general_linear_group k)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LZERO;
                   RING_MUL_RID; RING_MUL_LID; RING_SUB_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p) =
      group_mul (general_linear_group k)
        (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))
        (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))`
    (LABEL_TAC "sxy") THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN LOCALGL2_MAT2_MUL_TAC THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m d. group_mul (general_linear_group k)
              (group_zpow (general_linear_group k)
                 (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) m)
              (group_pow (general_linear_group k)
                 (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) d) =
            group_mul (general_linear_group k)
              (group_zpow (general_linear_group k)
                 (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) m)
              (group_zpow (general_linear_group k)
                 (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))
                 (m + &d))`
    (LABEL_TAC "rid") THENL
     [REPEAT GEN_TAC THEN USE_THEN "sxy" SUBST1_TAC THEN
      MP_TAC(ISPECL [`general_linear_group(k:B ring):(B^2^2)group`;
                     `ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)`;
                     `ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)`;
                     `m:int`] GROUP_MUL_ZPOW) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
        LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
        REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_POW] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW; GROUP_POW];
      ALL_TAC] THEN
    MP_TAC(SPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `x:B^2^2`]
      GL2_EXISTS_UNIQUE_MEM_DOUBLE_COSET_ZPOW) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
    REWRITE_TAC[FST; SND; PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC))
      (LABEL_TAC "uq")) THEN
    REMOVE_THEN "rid" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`m:int`; `num_of_int(n - m)`] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_SUB_LE;
                   INT_ARITH `m + (n - m):int = n`];
      MAP_EVERY X_GEN_TAC [`m1:int`; `d1:num`; `m2:int`; `d2:num`] THEN
      STRIP_TAC THEN
      REMOVE_THEN "uq" (MP_TAC o SPECL
       [`m1:int`; `m1 + &d1:int`; `m2:int`; `m2 + &d2:int`]) THEN
      ASM_REWRITE_TAC[INT_ARITH `!m:int d. m <= m + &d`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC]) in
  let h2g_binv = prove
   (`!(G:A group) u (r0:R ring) g s (reps:K->A) f y x.
       u subgroup_of G /\ g IN group_carrier G /\
       hecke_coset_system G u g s reps /\ FINITE s /\
       (!x. x IN group_carrier G ==> f x IN ring_carrier r0) /\
       (!y x. y IN u /\ x IN group_carrier G
              ==> f(group_mul G y x) = f x /\ f(group_mul G x y) = f x) /\
       y IN u /\ x IN group_carrier G
       ==> hecke_convolution G u r0 (hecke_indicator G u r0 g) f
             (group_mul G y x) =
           hecke_convolution G u r0 (hecke_indicator G u r0 g) f x /\
           hecke_convolution G u r0 (hecke_indicator G u r0 g) f
             (group_mul G x y) =
           hecke_convolution G u r0 (hecke_indicator G u r0 g) f x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN s ==> (reps:K->A) i IN group_carrier G`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `i:K` o CONJUNCT1 o
        GEN_REWRITE_RULE I [hecke_coset_system]) THEN
      ASM_REWRITE_TAC[IN_DOUBLE_COSET] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:R ring`; `g:A`; `s:K->bool`;
                   `reps:K->A`; `f:A->R`; `x:A`] h2g_split) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:R ring`; `g:A`;
                     `s:K->bool`; `\i. group_mul G (y:A) ((reps:K->A) i)`;
                     `f:A->R`; `group_mul G (y:A) x`] h2g_split) THEN
      ASM_SIMP_TAC[GROUP_MUL; h2g_trans] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      BETA_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
      AP_TERM_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:R ring`; `g:A`;
                     `s:K->bool`; `reps:K->A`; `f:A->R`;
                     `group_mul G (x:A) y`] h2g_split) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
      FIRST_ASSUM(fun th -> MP_TAC(SPECL
       [`y:A`; `group_mul G (group_inv G ((reps:K->A) i)) x`] th) THEN
       ANTS_TAC THENL
        [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
         DISCH_THEN(fun th' -> REWRITE_TAC[CONJUNCT2 th'])])]) in
  let h2g_rsys = prove
   (`!(r:A ring) p.
       ring_irreducible r p /\
       FINITE(ring_carrier(quotient_ring r (ideal_generated r {p})))
       ==> ?c. c SUBSET ring_carrier r /\ FINITE c /\
               CARD c =
               CARD(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
               (!x. x IN ring_carrier r
                    ==> ?!b. b IN c /\ ring_divides r p (ring_sub r x b))`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:A. x IN ring_carrier r /\ y IN ring_carrier r
              ==> (ring_divides r p (ring_sub r x y) <=>
                   ring_coset r (ideal_generated r {p}) x =
                   ring_coset r (ideal_generated r {p}) y)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED;
                   IDEAL_GENERATED_SING; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?rep:(A->bool)->A.
        !C. C IN {ring_coset r (ideal_generated r {p}) a | a |
                  a IN ring_carrier r}
            ==> rep C IN ring_carrier r /\
                ring_coset r (ideal_generated r {p}) (rep C) = C`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `IMAGE (rep:(A->bool)->A)
        {ring_coset r (ideal_generated r {p}) a | a | a IN ring_carrier r}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `(rep:(A->bool)->A)(ring_coset r (ideal_generated r {p}) x)`
      THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_coset r (ideal_generated r {p}) (x:A) IN
        {ring_coset r (ideal_generated r {p}) a | a | a IN ring_carrier r}`
      ASSUME_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
                        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `C1:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a1:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
       ASSUME_TAC)
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `C2:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a2:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
       ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!a b:A. a IN ring_carrier r /\
              b = (rep:(A->bool)->A)(ring_coset r (ideal_generated r {p}) a) /\
              ring_divides r p (ring_sub r x b)
              ==> ring_coset r (ideal_generated r {p}) a =
                  ring_coset r (ideal_generated r {p}) x`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
      REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `ring_coset r (ideal_generated r {p}) (a:A)`)
        THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
        STRIP_TAC] THEN
      FIRST_ASSUM(fun th -> MP_TAC(SPECL
        [`x:A`; `(rep:(A->bool)->A)(ring_coset r (ideal_generated r {p}) a)`]
        th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`a1:A`; `b1:A`] th) THEN
      MP_TAC(SPECL [`a2:A`; `b2:A`] th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]) in
  let h2g_ind = prove
   (`!(G:A group) u (r0:R ring) g y x.
       u subgroup_of G /\ g IN group_carrier G /\ y IN u /\
       x IN group_carrier G
       ==> hecke_indicator G u r0 g (group_mul G y x) =
           hecke_indicator G u r0 g x /\
           hecke_indicator G u r0 g (group_mul G x y) =
           hecke_indicator G u r0 g x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN `!z:A. z IN u ==> z IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[hecke_indicator; IN_DOUBLE_COSET] THEN BETA_TAC THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(MESON[]
     `(p <=> q) ==> (if p then a:R else b) = (if q then a else b)`) THEN
    EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))
    THENL
     [MAP_EVERY EXISTS_TAC [`group_mul G (group_inv G y) a:A`; `b:A`] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `group_mul G (group_inv G (y:A))`) THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_MUL;
                   GROUP_INV];
      MAP_EVERY EXISTS_TAC [`group_mul G y a:A`; `b:A`] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL];
      MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G b (group_inv G y):A`] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `group_inv G (y:A)` o
                    AP_TERM `group_mul (G:A group)`) THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
                   GROUP_MUL; GROUP_INV];
      MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G b y:A`] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL]]) in
  let h2g_evalx = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) (x:B^2^2) m d m' d'.
       DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
       x IN group_carrier(general_linear_group k) /\
       x IN (group_setmul (general_linear_group k) (right_coset
         (general_linear_group k) (IMAGE (ring_matrix_map h)
         (group_carrier(general_linear_group r))) (group_mul
         (general_linear_group k) (group_zpow (general_linear_group k)
         (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) m) (group_pow
         (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h
         p)) d))) (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group
         r))))
       ==> (hecke_indicator (general_linear_group k) (IMAGE (ring_matrix_map h)
         (group_carrier(general_linear_group r))) r0 (group_mul
         (general_linear_group k) (group_zpow (general_linear_group k)
         (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) m') (group_pow
         (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h
         p)) d')) x) =
           if m = m' /\ d = d' then ring_1 r0 else ring_0 r0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[hecke_indicator] THEN BETA_TAC THEN
    MATCH_MP_TAC(MESON[]
     `(p <=> q) ==> (if p then a:R else b) = (if q then a else b)`) THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `x:B^2^2`]
        h2g_types) THEN
      ASM_REWRITE_TAC[EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
      REWRITE_TAC[FST; SND; PAIR_EQ] THEN
      DISCH_THEN(MP_TAC o SPECL [`m:int`; `d:num`; `m':int`; `d':num`] o
        CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
      ASM_REWRITE_TAC[]]) in
  let h2g_umem = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (t:A).
       DVR r /\ field_of_fractions(r,k) h /\ t IN ring_carrier r
       ==> ring_mat2 (ring_1 k) (h t) (ring_0 k) (ring_1 k) IN (IMAGE
         (ring_matrix_map h) (group_carrier(general_linear_group r))) /\
           ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k) IN (IMAGE
             (ring_matrix_map h) (group_carrier(general_linear_group r)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(h:A->B)(ring_0 r) = ring_0 k /\ h(ring_1 r) = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
                     RING_HOMOMORPHISM_0;
                   ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
                     RING_HOMOMORPHISM_1];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
     [EXISTS_TAC `ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r):A^2^2`;
      EXISTS_TAC `ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r):A^2^2`]
    THEN ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_LZERO;
                 RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO; RING_SUB_LZERO;
                 RING_UNIT_NEG_EQ; RING_UNIT_1]) in
  let h2g_scal = prove
   (`!(k:B ring) t.
          field k /\ t IN ring_carrier k /\ ~(t = ring_0 k)
          ==> ring_mat2 t (ring_0 k) (ring_0 k) t IN
              group_carrier(general_linear_group k) /\
              (!x. x IN group_carrier(general_linear_group k)
                   ==> group_mul (general_linear_group k)
                         (ring_mat2 t (ring_0 k) (ring_0 k) t) x =
                       group_mul (general_linear_group k) x
                         (ring_mat2 t (ring_0 k) (ring_0 k) t))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit (k:B ring) t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0] THEN
      SUBGOAL_THEN
       `ring_sub k (ring_mul k t t) (ring_mul k (ring_0 k) (ring_0 k)) =
        ring_mul (k:B ring) t t`
      SUBST1_TAC THENL [LOCALGL2_RING_TAC; ASM_SIMP_TAC[RING_UNIT_MUL]];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[FORALL_RING_MAT2] THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:B`; `b:B`; `c:B`; `d:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC) in
  let h2g_ypow = prove
   (`!(k:B ring) x n.
       x IN ring_carrier k
       ==> group_pow (general_linear_group k)
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) n =
           ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k x n)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
                    ring_pow] THEN
    LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC) in
  let h2g_mats = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) m d (b:A).
       DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
       b IN ring_carrier r
       ==> group_mul (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k)
         (ring_0 k) (h p)) (group_mul (general_linear_group k) (group_zpow
         (general_linear_group k) (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))
         m) (group_pow (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k)
         (ring_0 k) (h p)) d)) = (group_mul (general_linear_group k) (group_zpow
         (general_linear_group k) (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))
         m) (group_pow (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k)
         (ring_0 k) (h p)) (d + 1))) /\
           group_mul (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k)
             (ring_0 k) (h p))
            (group_mul (general_linear_group k)
              (group_mul (general_linear_group k) (ring_mat2 (ring_0 k) (ring_1
                k) (ring_1 k) (ring_0 k))
                 (group_mul (general_linear_group k) (group_zpow
                   (general_linear_group k) (ring_mat2 (h p) (ring_0 k) (ring_0
                   k) (h p)) (m - &1)) (group_pow (general_linear_group k)
                   (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) 1)))
              (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k))) =
           (group_mul (general_linear_group k) (group_zpow (general_linear_group
             k) (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) m) (group_pow
             (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0
             k) (h p)) 0)) /\
           group_mul (general_linear_group k) (ring_mat2 (h p) (h b) (ring_0 k)
             (ring_1 k))
            (group_mul (general_linear_group k)
              (group_mul (general_linear_group k) (group_id
                (general_linear_group k)) (group_mul (general_linear_group k)
                (group_zpow (general_linear_group k) (ring_mat2 (h p) (ring_0 k)
                (ring_0 k) (h p)) (m - &1)) (group_pow (general_linear_group k)
                (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (d + 1))))
              (ring_mat2 (ring_1 k)
                 (h(ring_neg r (ring_mul r b (ring_pow r p d))))
                 (ring_0 k) (ring_1 k))) =
           (group_mul (general_linear_group k) (group_zpow (general_linear_group
             k) (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) m) (group_pow
             (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0
             k) (h p)) d))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) p IN ring_carrier k /\ h b IN ring_carrier k /\
      ~(h p = ring_0 k) /\ ring_unit k (h p)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_neg k (ring_mul k ((h:A->B) b) (ring_pow k (h p) d)) IN
      ring_carrier k /\
      ring_pow k (h p) d IN ring_carrier k /\
      ring_mul k (h p) (ring_pow k (h p) d) IN ring_carrier k /\
      h(ring_neg r (ring_mul r b (ring_pow r p d))) =
      ring_neg k (ring_mul k (h b) (ring_pow k (h p) d))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_POW;
        ISPECL [`r:A ring`; `k:B ring`; `h:A->B`] RING_HOMOMORPHISM_NEG;
        ISPECL [`r:A ring`; `k:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL;
        ISPECL [`r:A ring`; `k:B ring`; `h:A->B`] RING_HOMOMORPHISM_POW];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] h2g_scal) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) IN group_carrier
       (general_linear_group k) /\
      (ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k)) IN group_carrier
        (general_linear_group k) /\
      (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)) IN
      group_carrier (general_linear_group k) /\
      (ring_mat2 (ring_1 k) (ring_neg k (ring_mul k (h b) (ring_pow k (h p) d)))
         (ring_0 k) (ring_1 k)) IN group_carrier (general_linear_group k)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LZERO;
                   RING_MUL_RID; RING_MUL_LID; RING_SUB_RZERO; RING_SUB_LZERO;
                   RING_UNIT_NEG_EQ; RING_UNIT_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n z q. z IN group_carrier (general_linear_group (k:B ring)) /\ q IN
       group_carrier (general_linear_group k)
              ==> group_mul (general_linear_group k) z (group_mul
                (general_linear_group k) (group_zpow (general_linear_group k)
                (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) n) q) =
                  group_mul (general_linear_group k) (group_zpow
                    (general_linear_group k) (ring_mat2 (h p) (ring_0 k) (ring_0
                    k) (h p)) n) (group_mul (general_linear_group k) z q)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM ADD1; group_pow] THEN ASM_SIMP_TAC[GROUP_POW];
      SUBGOAL_THEN
       `group_zpow (general_linear_group (k:B ring)) (ring_mat2 ((h:A->B) p)
         (ring_0 k) (ring_0 k) (h p)) m =
        group_mul (general_linear_group k) (group_zpow (general_linear_group k)
          (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) (m - &1)) (ring_mat2 (h
          p) (ring_0 k) (ring_0 k) (h p))`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
          [INT_ARITH `m:int = (m - &1) + &1`] THEN
        ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_POW; GROUP_POW_1];
        ALL_TAC] THEN
      REWRITE_TAC[group_pow; GROUP_POW_1] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; GSYM GROUP_MUL_ASSOC; GROUP_ZPOW; GROUP_MUL;
                   GROUP_POW; GROUP_POW_1]
      THEN AP_TERM_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD;
                   RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
                   RING_ADD_LZERO; RING_ADD_RZERO] THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
      SUBGOAL_THEN
       `group_zpow (general_linear_group (k:B ring)) (ring_mat2 ((h:A->B) p)
         (ring_0 k) (ring_0 k) (h p)) m =
        group_mul (general_linear_group k) (group_zpow (general_linear_group k)
          (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) (m - &1)) (ring_mat2 (h
          p) (ring_0 k) (ring_0 k) (h p))`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
          [INT_ARITH `m:int = (m - &1) + &1`] THEN
        ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_POW; GROUP_POW_1];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GSYM GROUP_MUL_ASSOC; GROUP_ZPOW; GROUP_POW;
                   GROUP_MUL] THEN
      AP_TERM_TAC THEN ASM_SIMP_TAC[h2g_ypow] THEN
      REWRITE_TAC[GSYM ADD1; ring_pow] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD;
                   RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
                   RING_ADD_LZERO; RING_ADD_RZERO] THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC]) in
  let h2g_dc = prove
   (`!(G:A group) u g z a b x.
       u subgroup_of G /\ g IN group_carrier G /\ z IN group_carrier G /\
       a IN u /\ b IN u /\
       group_mul G g (group_mul G (group_mul G a z) b) = x
       ==> group_mul G (group_inv G g) x IN
           group_setmul G (right_coset G u z) u`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV;
                 GROUP_MUL] THEN
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[]) in
  let h2g_lhs = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) m d N.
       DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
       FINITE(ring_carrier(quotient_ring r (ideal_generated r {p})))
       ==> hecke_convolution (general_linear_group k) (IMAGE (ring_matrix_map h)
         (group_carrier(general_linear_group r))) r0 (hecke_indicator
         (general_linear_group k) (IMAGE (ring_matrix_map h)
         (group_carrier(general_linear_group r))) r0 (ring_mat2 (h p) (ring_0 k)
         (ring_0 k) (ring_1 k)))
             (hecke_indicator (general_linear_group k) (IMAGE (ring_matrix_map
               h) (group_carrier(general_linear_group r))) r0 (group_mul
               (general_linear_group k) (group_zpow (general_linear_group k)
               (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) (&0)) (group_pow
               (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0
               k) (h p)) N))) (group_mul (general_linear_group k) (group_zpow
               (general_linear_group k) (ring_mat2 (h p) (ring_0 k) (ring_0 k)
               (h p)) m) (group_pow (general_linear_group k) (ring_mat2 (ring_1
               k) (ring_0 k) (ring_0 k) (h p)) d)) =
           ring_of_num r0
            ((if 1 <= d then (if m = &0 /\ d - 1 = N then 1 else 0)
              else (if m = &1 /\ N = 1 then 1 else 0)) +
             CARD(ring_carrier(quotient_ring r (ideal_generated r {p}))) *
             (if m = &1 /\ d + 1 = N then 1 else 0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k) /\ ring_unit k (h p)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) p = ring_1 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `p:A = ring_1 r` SUBST_ALL_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [ring_monomorphism]) THEN
        ASM_SIMP_TAC[RING_1; ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
                     RING_HOMOMORPHISM_1];
        ASM_SMT_TAC[ring_irreducible; RING_UNIT_1]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`] h2g_rsys) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier(general_linear_group (r:A ring):(A^2^2)group))) subgroup_of
      (general_linear_group k)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier(general_linear_group (r:A ring):(A^2^2)group))) ==> x IN
      group_carrier (general_linear_group k)`
    ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_id (general_linear_group (k:B ring):(B^2^2)group) IN
      (IMAGE (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
      ring):(A^2^2)group)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] h2g_scal) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) IN group_carrier
       (general_linear_group k) /\ (ring_mat2 (h p) (ring_0 k) (ring_0 k)
       (ring_1 k)) IN group_carrier (general_linear_group k) /\
      (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)) IN
      group_carrier (general_linear_group k) /\
      (!b. b IN ring_carrier r
           ==> ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k) IN
               group_carrier (general_linear_group k))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LZERO;
                   RING_MUL_RID; RING_MUL_LID; RING_SUB_RZERO; RING_SUB_LZERO;
                   RING_UNIT_NEG_EQ; RING_UNIT_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m' d'. (group_mul (general_linear_group (k:B ring))
      (group_zpow (general_linear_group k) (ring_mat2 ((h:A->B) p) (ring_0 k)
      (ring_0 k) (h p)) m') (group_pow (general_linear_group k) (ring_mat2
      (ring_1 k) (ring_0 k) (ring_0 k) (h p)) d')) IN group_carrier
      (general_linear_group k)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!t. t IN ring_carrier r
           ==> ring_mat2 (ring_1 k) ((h:A->B) t) (ring_0 k) (ring_1 k) IN (IMAGE
             (ring_matrix_map h) (group_carrier(general_linear_group r)))) /\
      ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k) IN (IMAGE
        (ring_matrix_map h) (group_carrier(general_linear_group r)))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[h2g_umem; RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN `!g x. hecke_indicator (general_linear_group (k:B
      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier(general_linear_group (r:A ring):(A^2^2)group))) (r0:R ring)
      g x IN ring_carrier r0`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[hecke_indicator] THEN BETA_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    MP_TAC(SPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `c:A->bool`]
      GL2_LOCAL_HECKE_COSET_SYSTEM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `hecke_indicator (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
       (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
       ring):(A^2^2)group))) (r0:R ring) (group_mul (general_linear_group k)
       (group_zpow (general_linear_group k) (ring_mat2 (h p) (ring_0 k) (ring_0
       k) (h p)) (&0)) (group_pow (general_linear_group k) (ring_mat2 (ring_1 k)
       (ring_0 k) (ring_0 k) (h p)) N))
        (group_mul (general_linear_group k) (group_inv (general_linear_group k)
          (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))) (group_mul
          (general_linear_group k) (group_zpow (general_linear_group k)
          (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) m) (group_pow
          (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          (h p)) d))) =
      ring_of_num r0
       (if 1 <= d then (if m = &0 /\ d - 1 = N then 1 else 0)
        else (if m = &1 /\ N = 1 then 1 else 0))`
    ASSUME_TAC THENL
     [COND_CASES_TAC THENL
       [SUBGOAL_THEN `group_mul (general_linear_group k) (ring_mat2 (ring_1 k)
         (ring_0 k) (ring_0 k) ((h:A->B) p)) (group_mul (general_linear_group k)
         (group_zpow (general_linear_group k) (ring_mat2 (h p) (ring_0 k)
         (ring_0 k) (h p)) m) (group_pow (general_linear_group k) (ring_mat2
         (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (d - 1))) = (group_mul
         (general_linear_group k) (group_zpow (general_linear_group k)
         (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) m) (group_pow
         (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h
         p)) d))`
        ASSUME_TAC THENL
         [MP_TAC(SPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `m:int`;
                        `(d:num) - 1`; `ring_0(r:A ring)`] h2g_mats) THEN
          ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
          ASM_SIMP_TAC[SUB_ADD];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
          ring):(A^2^2)group)))`; `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p))`;
          `(group_mul (general_linear_group (k:B ring)) (group_zpow
            (general_linear_group k) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0
            k) (h p)) m) (group_pow (general_linear_group k) (ring_mat2 (ring_1
            k) (ring_0 k) (ring_0 k) (h p)) (d - 1)))`; `group_id
            (general_linear_group (k:B ring):(B^2^2)group)`; `group_id
            (general_linear_group (k:B ring):(B^2^2)group)`;
          `(group_mul (general_linear_group (k:B ring)) (group_zpow
            (general_linear_group k) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0
            k) (h p)) m) (group_pow (general_linear_group k) (ring_mat2 (ring_1
            k) (ring_0 k) (ring_0 k) (h p)) d))`] h2g_dc) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL];
          DISCH_TAC] THEN
        MP_TAC(SPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
          `group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_inv
            (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
            ((h:A->B) p))) (group_mul (general_linear_group k) (group_zpow
            (general_linear_group k) (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h
            p)) m) (group_pow (general_linear_group k) (ring_mat2 (ring_1 k)
            (ring_0 k) (ring_0 k) (h p)) d))`;
          `m:int`; `(d:num) - 1`; `&0:int`; `N:num`] h2g_evalx) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
        COND_CASES_TAC THEN REWRITE_TAC[RING_OF_NUM_0; RING_OF_NUM_1];
        SUBGOAL_THEN `(d:num) = 0` SUBST_ALL_TAC THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `m:int`;
                      `0`; `ring_0(r:A ring)`] h2g_mats) THEN
        ASM_REWRITE_TAC[RING_0] THEN
        DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
        MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
          ring):(A^2^2)group)))`; `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p))`;
          `(group_mul (general_linear_group (k:B ring)) (group_zpow
            (general_linear_group k) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0
            k) (h p)) (m - &1)) (group_pow (general_linear_group k) (ring_mat2
            (ring_1 k) (ring_0 k) (ring_0 k) (h p)) 1))`;
          `ring_mat2 (ring_0 (k:B ring)) (ring_1 k) (ring_1 k) (ring_0 k)`;
          `ring_mat2 (ring_0 (k:B ring)) (ring_1 k) (ring_1 k) (ring_0 k)`;
          `(group_mul (general_linear_group (k:B ring)) (group_zpow
            (general_linear_group k) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0
            k) (h p)) m) (group_pow (general_linear_group k) (ring_mat2 (ring_1
            k) (ring_0 k) (ring_0 k) (h p)) 0))`] h2g_dc) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
        MP_TAC(SPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
          `group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_inv
            (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
            ((h:A->B) p))) (group_mul (general_linear_group k) (group_zpow
            (general_linear_group k) (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h
            p)) m) (group_pow (general_linear_group k) (ring_mat2 (ring_1 k)
            (ring_0 k) (ring_0 k) (h p)) 0))`;
          `(m:int) - &1`; `1`; `&0:int`; `N:num`] h2g_evalx) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[INT_ARITH `!m:int. m - &1 = &0 <=> m = &1`;
                    ARITH_RULE `!N. 1 = N <=> N = 1`] THEN
        COND_CASES_TAC THEN REWRITE_TAC[RING_OF_NUM_0; RING_OF_NUM_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. b IN c
          ==> hecke_indicator (general_linear_group (k:B ring):(B^2^2)group)
            (IMAGE (ring_matrix_map (h:A->B))
            (group_carrier(general_linear_group (r:A ring):(A^2^2)group))) (r0:R
            ring) (group_mul (general_linear_group k) (group_zpow
            (general_linear_group k) (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h
            p)) (&0)) (group_pow (general_linear_group k) (ring_mat2 (ring_1 k)
            (ring_0 k) (ring_0 k) (h p)) N))
                (group_mul (general_linear_group k) (group_inv
                  (general_linear_group k)
                   (ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k)))
                   (group_mul (general_linear_group k) (group_zpow
                     (general_linear_group k) (ring_mat2 (h p) (ring_0 k)
                     (ring_0 k) (h p)) m) (group_pow (general_linear_group k)
                     (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) d))) =
              ring_of_num r0 (if m = &1 /\ d + 1 = N then 1 else 0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `m:int`;
                    `d:num`; `b:A`] h2g_mats) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
      SUBGOAL_THEN
       `ring_mat2 (ring_1 (k:B ring))
          ((h:A->B)(ring_neg r (ring_mul r b (ring_pow r p d))))
          (ring_0 k) (ring_1 k) IN (IMAGE (ring_matrix_map h)
            (group_carrier(general_linear_group r)))`
      ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_MUL;
         RING_POW];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
        ring):(A^2^2)group)))`;
        `ring_mat2 ((h:A->B) p) (h b) (ring_0 k) (ring_1 k)`;
        `(group_mul (general_linear_group (k:B ring)) (group_zpow
          (general_linear_group k) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (h p)) (m - &1)) (group_pow (general_linear_group k) (ring_mat2
          (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (d + 1)))`; `group_id
          (general_linear_group (k:B ring):(B^2^2)group)`;
        `ring_mat2 (ring_1 (k:B ring))
           ((h:A->B)(ring_neg r (ring_mul r b (ring_pow r p d))))
           (ring_0 k) (ring_1 k)`;
        `(group_mul (general_linear_group (k:B ring)) (group_zpow
          (general_linear_group k) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (h p)) m) (group_pow (general_linear_group k) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) (h p)) d))`] h2g_dc) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_POW]; DISCH_TAC] THEN
      MP_TAC(SPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
        `group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_inv
          (general_linear_group k)
           (ring_mat2 ((h:A->B) p) (h b) (ring_0 k) (ring_1 k))) (group_mul
             (general_linear_group k) (group_zpow (general_linear_group k)
             (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) m) (group_pow
             (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0
             k) (h p)) d))`;
        `(m:int) - &1`; `(d:num) + 1`; `&0:int`; `N:num`] h2g_evalx) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[INT_ARITH `!m:int. m - &1 = &0 <=> m = &1`] THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_OF_NUM_0; RING_OF_NUM_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
      (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
      ring):(A^2^2)group)))`; `r0:R ring`; `(ring_mat2 ((h:A->B) p) (ring_0 k)
      (ring_0 k) (ring_1 k))`;
      `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) INSERT
       IMAGE (\b:A. ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k)) c`;
      `\y:B^2^2. y`;
      `hecke_indicator (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
        ring):(A^2^2)group))) (r0:R ring) (group_mul (general_linear_group k)
        (group_zpow (general_linear_group k) (ring_mat2 (h p) (ring_0 k) (ring_0
        k) (h p)) (&0)) (group_pow (general_linear_group k) (ring_mat2 (ring_1
        k) (ring_0 k) (ring_0 k) (h p)) N))`;
      `(group_mul (general_linear_group (k:B ring)) (group_zpow
        (general_linear_group k) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
        (h p)) m) (group_pow (general_linear_group k) (ring_mat2 (ring_1 k)
        (ring_0 k) (ring_0 k) (h p)) d))`] h2g_split) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; h2g_ind];
      DISCH_THEN SUBST1_TAC THEN BETA_TAC] THEN
    SUBGOAL_THEN
     `~((ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) IN
        IMAGE (\b:A. ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k)) c)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN BETA_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_IMAGE; RING_OF_NUM] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o lhand o snd)
      THEN
    ANTS_TAC THENL
     [REPEAT GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      ASM_SMT_TAC[SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_sum (r0:R ring) (c:A->bool)
        (\b. ring_of_num r0
               (if (m:int) = &1 /\ (d:num) + 1 = N then 1 else 0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[o_THM];
      ASM_SIMP_TAC[RING_SUM_CONST; RING_OF_NUM]]) in
  let h2g_rhsm = prove
   (`!(k:B ring) x.
       field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
       ==> (!n. ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k x n) =
                group_mul (general_linear_group k)
                  (group_zpow (general_linear_group k)
                     (ring_mat2 x (ring_0 k) (ring_0 k) x) (&0))
                  (group_pow (general_linear_group k)
                     (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) n)) /\
           (!N. 1 <= N
                ==> ring_mat2 x (ring_0 k) (ring_0 k) (ring_pow k x N) =
                    group_mul (general_linear_group k)
                      (group_zpow (general_linear_group k)
                         (ring_mat2 x (ring_0 k) (ring_0 k) x) (&1))
                      (group_pow (general_linear_group k)
                         (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x)
                         (N - 1)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `x:B`] h2g_scal) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit k (x:B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (x:B) IN
      group_carrier(general_linear_group k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LZERO;
                   RING_MUL_RID; RING_MUL_LID; RING_SUB_RZERO; RING_SUB_LZERO];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[GSYM h2g_ypow] THEN
      REWRITE_TAC[GROUP_ZPOW_POW; group_pow] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_POW];
      ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `?n. N = n + 1` (CHOOSE_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `N - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_SUB] THEN ASM_SIMP_TAC[h2g_ypow] THEN
    REWRITE_TAC[GROUP_ZPOW_POW] THEN ASM_SIMP_TAC[GROUP_POW_1] THEN
    REWRITE_TAC[GSYM ADD1; ring_pow] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD;
                 RING_POW; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
                 RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC) in
  prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) N.
          DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
          FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
          1 <= N
          ==> hecke_convolution (general_linear_group k)
                (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group r))) r0
                (hecke_indicator (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0
                   (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)))
                (hecke_indicator (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0
                   (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                              (ring_pow k (h p) N))) =
              (\x:B^2^2.
                 ring_add r0
                  (hecke_indicator (general_linear_group k)
                     (IMAGE (ring_matrix_map h)
                            (group_carrier(general_linear_group r))) r0
                     (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                                (ring_pow k (h p) (N + 1))) x)
                  (ring_mul r0
                     (ring_of_num r0
                       (CARD(ring_carrier
                              (quotient_ring r (ideal_generated r {p}))) +
                        (if N = 1 then 1 else 0)))
                     (hecke_indicator (general_linear_group k)
                        (IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group r))) r0
                        (ring_mat2 (h p) (ring_0 k) (ring_0 k)
                                   (ring_pow k (h p) N)) x)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k) /\ ring_unit k (h p)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) p = ring_1 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `p:A = ring_1 r` SUBST_ALL_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [ring_monomorphism]) THEN
        ASM_SIMP_TAC[RING_1; ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
                     RING_HOMOMORPHISM_1];
        ASM_SMT_TAC[ring_irreducible; RING_UNIT_1]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`] h2g_rsys) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier(general_linear_group (r:A ring):(A^2^2)group))) subgroup_of
      (general_linear_group k)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier(general_linear_group (r:A ring):(A^2^2)group))) ==> x IN
      group_carrier (general_linear_group k)`
    ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_id (general_linear_group (k:B ring):(B^2^2)group) IN
      (IMAGE (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
      ring):(A^2^2)group)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] h2g_scal) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) IN group_carrier
       (general_linear_group k) /\ (ring_mat2 (h p) (ring_0 k) (ring_0 k)
       (ring_1 k)) IN group_carrier (general_linear_group k) /\
      (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)) IN
      group_carrier (general_linear_group k) /\
      (!b. b IN ring_carrier r
           ==> ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k) IN
               group_carrier (general_linear_group k))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LZERO;
                   RING_MUL_RID; RING_MUL_LID; RING_SUB_RZERO; RING_SUB_LZERO;
                   RING_UNIT_NEG_EQ; RING_UNIT_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m' d'. (group_mul (general_linear_group (k:B ring))
      (group_zpow (general_linear_group k) (ring_mat2 ((h:A->B) p) (ring_0 k)
      (ring_0 k) (h p)) m') (group_pow (general_linear_group k) (ring_mat2
      (ring_1 k) (ring_0 k) (ring_0 k) (h p)) d')) IN group_carrier
      (general_linear_group k)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!t. t IN ring_carrier r
           ==> ring_mat2 (ring_1 k) ((h:A->B) t) (ring_0 k) (ring_1 k) IN (IMAGE
             (ring_matrix_map h) (group_carrier(general_linear_group r)))) /\
      ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k) IN (IMAGE
        (ring_matrix_map h) (group_carrier(general_linear_group r)))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[h2g_umem; RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN `!g x. hecke_indicator (general_linear_group (k:B
      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier(general_linear_group (r:A ring):(A^2^2)group))) (r0:R ring)
      g x IN ring_carrier r0`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[hecke_indicator] THEN BETA_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    MP_TAC(SPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `c:A->bool`]
      GL2_LOCAL_HECKE_COSET_SYSTEM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] h2g_rhsm) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
      (MP_TAC o SPEC `N:num`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B^2^2` THEN BETA_TAC THEN
    ASM_CASES_TAC `(x:B^2^2) IN group_carrier (general_linear_group (k:B ring))`
      THENL
     [ALL_TAC;
      SUBGOAL_THEN `!z. z IN group_carrier (general_linear_group k) ==>
        ~((x:B^2^2) IN (group_setmul (general_linear_group (k:B ring))
        (right_coset (general_linear_group k) (IMAGE (ring_matrix_map h)
        (group_carrier(general_linear_group (r:A ring)))) z) (IMAGE
        (ring_matrix_map h) (group_carrier(general_linear_group r)))))`
        ASSUME_TAC THENL
       [REWRITE_TAC[IN_DOUBLE_COSET] THEN REPEAT STRIP_TAC THEN
        UNDISCH_TAC `~((x:B^2^2) IN group_carrier (general_linear_group (k:B
          ring)))` THEN
        ASM_SIMP_TAC[GROUP_MUL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[hecke_convolution; hecke_indicator; RING_MUL_RZERO;
                   RING_ADD_LZERO; RING_OF_NUM; RING_0]] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `x:B^2^2`]
      h2g_types) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
    REWRITE_TAC[EXISTS_PAIR_THM; FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_TAC `d:num`)) THEN
    SUBGOAL_THEN `hecke_convolution (general_linear_group (k:B
      ring):(B^2^2)group) (IMAGE (ring_matrix_map h)
      (group_carrier(general_linear_group (r:A ring)))) (r0:R ring)
      (hecke_indicator (general_linear_group k) (IMAGE (ring_matrix_map h)
      (group_carrier(general_linear_group r))) r0 (ring_mat2 (h p) (ring_0 k)
      (ring_0 k) (ring_1 k))) (hecke_indicator (general_linear_group k) (IMAGE
      (ring_matrix_map h) (group_carrier(general_linear_group r))) r0 (group_mul
      (general_linear_group k) (group_zpow (general_linear_group k) (ring_mat2
      (h p) (ring_0 k) (ring_0 k) (h p)) (&0)) (group_pow (general_linear_group
      k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) N))) x =
      hecke_convolution (general_linear_group k) (IMAGE (ring_matrix_map h)
      (group_carrier(general_linear_group r))) r0 (hecke_indicator
      (general_linear_group k) (IMAGE (ring_matrix_map h)
      (group_carrier(general_linear_group r))) r0 (ring_mat2 (h p) (ring_0 k)
      (ring_0 k) (ring_1 k))) (hecke_indicator (general_linear_group k) (IMAGE
      (ring_matrix_map h) (group_carrier(general_linear_group r))) r0 (group_mul
      (general_linear_group k) (group_zpow (general_linear_group k) (ring_mat2
      (h p) (ring_0 k) (ring_0 k) (h p)) (&0)) (group_pow (general_linear_group
      k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) N))) (group_mul
      (general_linear_group k) (group_zpow (general_linear_group k) (ring_mat2
      (h p) (ring_0 k) (ring_0 k) (h p)) m) (group_pow (general_linear_group k)
      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) d))` SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_DOUBLE_COSET]) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:B^2^2` (X_CHOOSE_THEN `b:B^2^2`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
          THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
        ring):(A^2^2)group)))`; `r0:R ring`; `(ring_mat2 ((h:A->B) p) (ring_0 k)
        (ring_0 k) (ring_1 k))`;
        `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) INSERT IMAGE
          (\b:A. ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k)) c`;
        `\y:B^2^2. y`; `hecke_indicator (general_linear_group (k:B
          ring):(B^2^2)group) (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group (r:A ring)))) (r0:R ring)
          (group_mul (general_linear_group k) (group_zpow (general_linear_group
          k) (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) (&0)) (group_pow
          (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          (h p)) N))`;
        `b:B^2^2`; `group_mul (general_linear_group (k:B ring)) a (group_mul
          (general_linear_group (k:B ring)) (group_zpow (general_linear_group k)
          (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) m) (group_pow
          (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          (h p)) d))`] h2g_binv) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; h2g_ind; GROUP_MUL];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
        ring):(A^2^2)group)))`; `r0:R ring`; `(ring_mat2 ((h:A->B) p) (ring_0 k)
        (ring_0 k) (ring_1 k))`;
        `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) INSERT IMAGE
          (\b:A. ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k)) c`;
        `\y:B^2^2. y`; `hecke_indicator (general_linear_group (k:B
          ring):(B^2^2)group) (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group (r:A ring)))) (r0:R ring)
          (group_mul (general_linear_group k) (group_zpow (general_linear_group
          k) (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) (&0)) (group_pow
          (general_linear_group k) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          (h p)) N))`;
        `a:B^2^2`; `(group_mul (general_linear_group (k:B ring)) (group_zpow
          (general_linear_group k) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (h p)) m) (group_pow (general_linear_group k) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) (h p)) d))`] h2g_binv) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; h2g_ind];
        DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REFL_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
      `m:int`; `d:num`; `N:num`] h2g_lhs) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
      `x:B^2^2`; `m:int`; `d:num`; `&0:int`; `N + 1`] h2g_evalx) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
      `x:B^2^2`; `m:int`; `d:num`; `&1:int`; `N - 1`] h2g_evalx) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `!b. (if b then ring_1 (r0:R ring) else ring_0 r0) =
                      ring_of_num r0 (if b then 1 else 0)`
      (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_OF_NUM_0;
       RING_OF_NUM_1];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_ADD; GSYM RING_OF_NUM_MUL] THEN AP_TERM_TAC
      THEN
    UNDISCH_TAC `1 <= N` THEN
    SPEC_TAC(`m:int = &1`,`b1:bool`) THEN SPEC_TAC(`m:int = &0`,`b0:bool`) THEN
    SPEC_TAC(`CARD(ring_carrier(quotient_ring (r:A ring)
                (ideal_generated r {p:A})))`,`n0:num`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT GEN_TAC THEN
    BOOL_CASES_TAC `b0:bool` THEN BOOL_CASES_TAC `b1:bool` THEN
    REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Characters of the local Hecke algebra: an r0-algebra hom chi from the     *)
(* Hecke functions to s is fixed by chi T_p and                              *)
(* chi T(scalar p), and both values can be prescribed (the second a unit).    *)
(* ------------------------------------------------------------------------- *)

(* Helper for the Weyl symmetry of GL2: T(diag(a,d)) = T(diag(d,a)).         *)
let GL2_HECKE_INDICATOR_DIAG_SWAP =
  let lemma = prove
   (`!G (u:A->bool) g w1 w2 x.
       u subgroup_of G /\ g IN group_carrier G /\ w1 IN u /\ w2 IN u /\
       x IN group_setmul G
              (right_coset G u (group_mul G (group_mul G w1 g) w2)) u
       ==> x IN group_setmul G (right_coset G u g) u`,
    REWRITE_TAC[IN_DOUBLE_COSET; subgroup_of; SUBSET] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:A) IN group_carrier G /\ (b:A) IN group_carrier G /\
      w1 IN group_carrier G /\ w2 IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`group_mul G a w1:A`; `group_mul G w2 b:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (r0:R ring) a d.
        DVR r /\ field_of_fractions(r,k) h /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        d IN ring_carrier k /\ ~(d = ring_0 k)
        ==> hecke_indicator (general_linear_group k)
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group r))) r0
              (ring_mat2 a (ring_0 k) (ring_0 k) d) =
            hecke_indicator (general_linear_group k)
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group r))) r0
              (ring_mat2 d (ring_0 k) (ring_0 k) a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(h:A->B)(ring_0 r) = ring_0 k /\ h(ring_1 r) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
                   RING_HOMOMORPHISM_0;
                 ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
                   RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_map (h:A->B))
      (group_carrier(general_linear_group r:(A^2^2)group))
    subgroup_of general_linear_group k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_MAP_GL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k) IN
    IMAGE (ring_matrix_map (h:A->B))
      (group_carrier(general_linear_group r))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r):A^2^2` THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2; GL2_SWAP_INVOLUTIONS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B. x IN ring_carrier k /\ ~(x = ring_0 k) /\
           y IN ring_carrier k /\ ~(y = ring_0 k)
           ==> ring_mat2 x (ring_0 k) (ring_0 k) y IN
               group_carrier(general_linear_group k) /\
               group_mul (general_linear_group k)
                (group_mul (general_linear_group k)
                  (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k))
                  (ring_mat2 x (ring_0 k) (ring_0 k) y))
                (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)) =
               ring_mat2 y (ring_0 k) (ring_0 k) x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; GENERAL_LINEAR_GROUP;
                 GL2_SWAP_MAT2; RING_0; RING_MUL_LZERO; RING_SUB_RZERO;
                 RING_MUL] THEN
    ASM_SMT_TAC[RING_UNIT_MUL; FIELD_UNIT];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_indicator; FUN_EQ_THM] THEN X_GEN_TAC `x:B^2^2` THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC lemma THEN
  EXISTS_TAC `ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 (k:B ring))`
      THEN
  EXISTS_TAC `ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 (k:B ring))`
      THEN
  ASM_SIMP_TAC[]);;

(* Unique existence is split as existence /\ uniqueness on the Hecke         *)
(* functions (chi is a plain function, so its values off them are            *)
(* unconstrained).                                                           *)
let GL2_EXISTS_UNIQUE_ALGHOM_HECKE_INDICATOR_EQ =
  let h5ext = prove
   (`!(H:(X->R)->bool) (r0:R ring) (s:C ring) (i:R->C) (B:K->X->R)
      (KS:K->bool) (phi1:(X->R)->C) (psi1:(X->R)->C).
      ring_homomorphism(r0,s) i /\
      (!f z. f IN H ==> f z IN ring_carrier r0) /\
      (!f g. f IN H /\ g IN H ==> (\z. ring_add r0 (f z) (g z)) IN H) /\
      (!c f. c IN ring_carrier r0 /\ f IN H
             ==> (\z. ring_mul r0 c (f z)) IN H) /\
      (!mn. B mn IN H) /\
      (!f. f IN H
           ==> ?c. (!mn. c mn IN ring_carrier r0) /\
                   FINITE {mn | ~(c mn = ring_0 r0)} /\
                   f = (\x. ring_sum r0 KS (\mn. ring_mul r0 (c mn) (B mn x))))
                       /\
      (!f. f IN H ==> phi1 f IN ring_carrier s /\ psi1 f IN ring_carrier s) /\
      (!f g. f IN H /\ g IN H
             ==> phi1(\z. ring_add r0 (f z) (g z)) = ring_add s (phi1 f) (phi1
                 g) /\
                 psi1(\z. ring_add r0 (f z) (g z)) = ring_add s (psi1 f) (psi1
                     g)) /\
      (!c f. c IN ring_carrier r0 /\ f IN H
             ==> phi1(\z. ring_mul r0 c (f z)) = ring_mul s (i c) (phi1 f) /\
                 psi1(\z. ring_mul r0 c (f z)) = ring_mul s (i c) (psi1 f)) /\
      (!mn. mn IN KS ==> phi1(B mn) = psi1(B mn))
      ==> !f. f IN H ==> phi1 f = psi1 f`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "hom val add mul bin basis car padd pmul pb" THEN
    SUBGOAL_THEN
     `(\z:X. ring_0 (r0:R ring)) IN (H:(X->R)->bool) /\
      (phi1:(X->R)->C) (\z:X. ring_0 r0) = ring_0 (s:C ring) /\
      (psi1:(X->R)->C) (\z:X. ring_0 r0) = ring_0 s`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\z:X. ring_0 (r0:R ring)) =
        (\z. ring_mul r0 (ring_0 r0) ((B:K->X->R) (ARB:K) z))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[RING_MUL_LZERO];
        ASM_SIMP_TAC[RING_0; ETA_AX] THEN
        USE_THEN "hom" (fun th ->
          REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
        ASM_SIMP_TAC[RING_MUL_LZERO]];
      ALL_TAC] THEN
    X_GEN_TAC `f:X->R` THEN DISCH_TAC THEN
    REMOVE_THEN "basis" (MP_TAC o SPEC `f:X->R`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:K->R` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!tt:K->bool. FINITE tt
        ==> tt SUBSET (KS:K->bool)
            ==> (\x:X. ring_sum (r0:R ring) tt
                   (\mn. ring_mul r0 ((c:K->R) mn) ((B:K->X->R) mn x)))
                IN (H:(X->R)->bool) /\
                (phi1:(X->R)->C)
                (\x:X. ring_sum r0 tt (\mn. ring_mul r0 (c mn) (B mn x))) =
                (psi1:(X->R)->C)
                (\x:X. ring_sum r0 tt (\mn. ring_mul r0 (c mn) (B mn x)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[RING_SUM_CLAUSES; EMPTY_SUBSET]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`a:K`; `tt:K->bool`] THEN
      REWRITE_TAC[INSERT_SUBSET] THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
      DISCH_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!x:X. ring_sum (r0:R ring) ((a:K) INSERT tt)
                (\mn. ring_mul r0 ((c:K->R) mn) ((B:K->X->R) mn x)) =
              ring_add r0 (ring_mul r0 (c a) (B a x))
                (ring_sum r0 tt (\mn. ring_mul r0 (c mn) (B mn x)))`
      (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL]; ALL_TAC] THEN
      USE_THEN "add" (MP_TAC o ISPECL
       [`\x:X. ring_mul (r0:R ring) ((c:K->R) a) ((B:K->X->R) a x)`;
        `\x:X. ring_sum (r0:R ring) (tt:K->bool)
                (\mn:K. ring_mul r0 ((c:K->R) mn) ((B:K->X->R) mn x))`]) THEN
      USE_THEN "padd" (MP_TAC o ISPECL
       [`\x:X. ring_mul (r0:R ring) ((c:K->R) a) ((B:K->X->R) a x)`;
        `\x:X. ring_sum (r0:R ring) (tt:K->bool)
                (\mn:K. ring_mul r0 ((c:K->R) mn) ((B:K->X->R) mn x))`]) THEN
      BETA_TAC THEN ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:X->R) =
      (\x:X. ring_sum (r0:R ring)
              {mn:K | mn IN (KS:K->bool) /\ ~((c:K->R) mn = ring_0 r0)}
              (\mn. ring_mul r0 (c mn) ((B:K->X->R) mn x)))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `x:X` THEN BETA_TAC THEN
      MATCH_MP_TAC RING_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [SIMP_TAC[]; ASM_SMT_TAC[RING_MUL_LZERO]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `{mn:K | mn IN (KS:K->bool) /\ ~((c:K->R) mn = ring_0 (r0:R ring))}`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
       `{mn:K | ~((c:K->R) mn = ring_0 (r0:R ring))}` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    ANTS_TAC THENL [SET_TAC[]; SIMP_TAC[]]) in
  let h5gl2ext = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) (s:C ring) (i:R->C)
     (phi1:(B^2^2->R)->C) (psi1:(B^2^2->R)->C).
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
     ring_homomorphism(r0,s) i /\
     (!f. f IN (hecke_functions (general_linear_group (k:B ring))
          (IMAGE (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group
              (r:A ring)))) (r0:R ring)) ==> phi1 f IN ring_carrier s /\ psi1 f
              IN ring_carrier s) /\
     (!f g. f IN (hecke_functions (general_linear_group (k:B ring))
          (IMAGE (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group
              (r:A ring)))) (r0:R ring)) /\ g IN (hecke_functions
              (general_linear_group (k:B ring))
          (IMAGE (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group
              (r:A ring)))) (r0:R ring))
        ==> phi1(\z. ring_add r0 (f z) (g z)) = ring_add s (phi1 f) (phi1 g) /\
            psi1(\z. ring_add r0 (f z) (g z)) = ring_add s (psi1 f) (psi1 g)) /\
     (!c f. c IN ring_carrier r0 /\ f IN (hecke_functions (general_linear_group
         (k:B ring))
          (IMAGE (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group
              (r:A ring)))) (r0:R ring))
        ==> phi1(\z. ring_mul r0 c (f z)) = ring_mul s (i c) (phi1 f) /\
            psi1(\z. ring_mul r0 c (f z)) = ring_mul s (i c) (psi1 f)) /\
     (!mn. FST mn <= SND mn ==> phi1(hecke_indicator (general_linear_group (k:B
         ring)) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier(general_linear_group (r:A ring)))) (r0:R ring)
     (group_mul (general_linear_group (k:B ring)) (group_zpow
         (general_linear_group (k:B ring)) (ring_mat2 (h(p:A)) (ring_0 k)
         (ring_0 k) (ring_1 k)) (FST mn))
       (group_zpow (general_linear_group (k:B ring)) (ring_mat2 (ring_1 k)
           (ring_0 k) (ring_0 k) (h p)) (SND mn)))) = psi1(hecke_indicator
           (general_linear_group (k:B ring)) (IMAGE (ring_matrix_map (h:A->B))
           (group_carrier(general_linear_group (r:A ring)))) (r0:R ring)
     (group_mul (general_linear_group (k:B ring)) (group_zpow
         (general_linear_group (k:B ring)) (ring_mat2 (h(p:A)) (ring_0 k)
         (ring_0 k) (ring_1 k)) (FST mn))
       (group_zpow (general_linear_group (k:B ring)) (ring_mat2 (ring_1 k)
           (ring_0 k) (ring_0 k) (h p)) (SND mn)))))
     ==> !f. f IN (hecke_functions (general_linear_group (k:B ring))
          (IMAGE (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group
              (r:A ring)))) (r0:R ring)) ==> phi1 f = psi1 f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`]
      GL2_EXISTS_BASIS_HECKE_INDICATOR_ZPOW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON THEN
      EXISTS_TAC `p:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`hecke_functions (general_linear_group (k:B
        ring):(B^2^2)group)
          (IMAGE (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group
              (r:A ring):(A^2^2)group))) (r0:R ring)`; `r0:R ring`; `s:C ring`;
              `i:R->C`; `(\mn:int#int. hecke_indicator (general_linear_group
              (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
              (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
              (r0:R ring)
     (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (h(p:A))
         (ring_0 k) (ring_0 k) (ring_1 k)) (FST mn))
       (group_zpow (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
           (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (SND mn))))`;
      `{mn:int#int | FST mn <= SND mn}`; `phi1:(B^2^2->R)->C`;
      `psi1:(B^2^2->R)->C`] h5ext) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THEN FIRST
     [SIMP_TAC[HECKE_FUNCTIONS_ADD] THEN NO_TAC;
      SIMP_TAC[HECKE_FUNCTIONS_MUL] THEN NO_TAC;
      X_GEN_TAC `f:B^2^2->R` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `f:B^2^2->R`) THEN
      ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN SMT_TAC[] THEN NO_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN SMT_TAC[RING_0]]) in
  let h5factor = prove
   (`!G (x:A) y m n.
       x IN group_carrier G /\ y IN group_carrier G /\
       group_mul G x y = group_mul G y x
       ==> group_mul G (group_zpow G x m) (group_zpow G y n) =
           group_mul G (group_zpow G (group_mul G x y) m)
                       (group_zpow G y (n - m))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ZPOW] THEN
    SUBGOAL_THEN
     `group_zpow G (y:A) n =
      group_mul G (group_zpow G y m) (group_zpow G y (n - m))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD; INT_ARITH `m + (n - m):int = n`];
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW]]) in
  let h5diag = prove
   (`!(k:B ring) a.
       field k /\ a IN ring_carrier k /\ ~(a = ring_0 k)
       ==> ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k) IN
             group_carrier(general_linear_group k) /\
           ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) a IN
             group_carrier(general_linear_group k) /\
           ring_mat2 a (ring_0 k) (ring_0 k) a IN
             group_carrier(general_linear_group k) /\
           group_mul (general_linear_group k)
             (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k))
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) a) =
           ring_mat2 a (ring_0 k) (ring_0 k) a /\
           group_mul (general_linear_group k)
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) a)
             (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)) =
           ring_mat2 a (ring_0 k) (ring_0 k) a /\
           (!N. group_pow (general_linear_group k)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) a) N =
                ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k a N)) /\
           (!N. group_mul (general_linear_group k)
                  (ring_mat2 a (ring_0 k) (ring_0 k) a)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                             (ring_pow k a N)) =
                ring_mat2 a (ring_0 k) (ring_0 k) (ring_pow k a (N + 1))) /\
           (!x. x IN group_carrier(general_linear_group k)
                ==> group_mul (general_linear_group k)
                      (ring_mat2 a (ring_0 k) (ring_0 k) a) x =
                    group_mul (general_linear_group k) x
                      (ring_mat2 a (ring_0 k) (ring_0 k) a))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit (k:B ring) a` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k a (ring_1 k) = a /\ ring_mul k (ring_1 k) a = a /\
      ring_mul k (ring_0 k) (ring_0 k) = ring_0 k /\
      ring_sub k a (ring_0 k) = a /\
      ring_sub k (ring_mul k a a) (ring_0 k) = ring_mul (k:B ring) a a`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LID; RING_MUL_LZERO; RING_0;
                   RING_SUB_RZERO; RING_MUL];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1];
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1];
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                   RING_UNIT_MUL];
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN LOCALGL2_MAT2_MUL_TAC THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN LOCALGL2_MAT2_MUL_TAC THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
      INDUCT_TAC THEN
      ASM_REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
                      ring_pow] THEN
      LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
      GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; GSYM ADD1; ring_pow] THEN
      LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
      ONCE_REWRITE_TAC[FORALL_RING_MAT2] THEN
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      MAP_EVERY X_GEN_TAC [`a1:B`; `b1:B`; `c1:B`; `d1:B`] THEN STRIP_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC]) in
  let h5zuniq = prove
   (`!(s:C ring) (H:X->bool) cv (W:int->X) chi1 chi2 ee.
       (!a. W a IN H) /\ (!a b. cv (W a) (W b) = W(a + b)) /\ W(&0) = ee /\
       (!f. f IN H ==> chi1 f IN ring_carrier s /\ chi2 f IN ring_carrier s) /\
       (!f g. f IN H /\ g IN H
              ==> chi1(cv f g) = ring_mul s (chi1 f) (chi1 g) /\
                  chi2(cv f g) = ring_mul s (chi2 f) (chi2 g)) /\
       chi1 ee = ring_1 s /\ chi2 ee = ring_1 s /\ chi1(W(&1)) = chi2(W(&1))
       ==> !a. chi1(W a) = chi2(W a)`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "WH Wadd W0 car mul e1 e2 w1" THEN
    SUBGOAL_THEN
     `!x1 x2 y1 y2. x1 IN ring_carrier s /\ x2 IN ring_carrier s /\
        y1 IN ring_carrier s /\ ring_mul s y1 x1 = ring_1 s /\
        ring_mul s y2 x2 = ring_1 s /\ y1 = y2 ==> x1 = (x2:C)`
    (LABEL_TAC "inv") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      MP_TAC(ISPECL [`s:C ring`; `x1:C`; `y1:C`; `x2:C`] RING_MUL_ASSOC) THEN
      MP_TAC(ISPECL [`s:C ring`; `x1:C`; `y1:C`] RING_MUL_SYM) THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b. chi1((W:int->X)(a + b)) = ring_mul (s:C ring) (chi1(W a)) (chi1(W
         b)) /\
            chi2(W(a + b)) = ring_mul s (chi2(W a)) (chi2(W b))`
    (LABEL_TAC "wmul") THENL
     [REPEAT GEN_TAC THEN USE_THEN "Wadd" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. chi1((W:int->X)(&n)):C = chi2(W(&n))` (LABEL_TAC "pos")
    THENL
     [INDUCT_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `&(SUC n):int = &1 + &n` SUBST1_TAC THENL
       [REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `chi1((W:int->X)(-- &1)):C = chi2(W(-- &1))` (LABEL_TAC "m1")
    THENL
     [USE_THEN "inv" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`chi1((W:int->X)(&1)):C`; `chi2((W:int->X)(&1)):C`] THEN
      USE_THEN "wmul" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[INT_ARITH `&1 + -- &1:int = &0`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. chi1((W:int->X)(-- &n)):C = chi2(W(-- &n))`
    (LABEL_TAC "neg") THENL
     [INDUCT_TAC THENL [ASM_REWRITE_TAC[INT_NEG_0]; ALL_TAC] THEN
      SUBGOAL_THEN `-- &(SUC n):int = -- &1 + -- &n` SUBST1_TAC THENL
       [REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_INT_CASES] THEN ASM_REWRITE_TAC[]) in
  let h5euniq = prove
   (`!(r0:R ring) (s:C ring) (i:R->C) (H:(Y->R)->bool) cv (E:num->Y->R) S c
      chi1 chi2.
       (!N. E N IN H) /\ S IN H /\ (!N. c N IN ring_carrier r0) /\
       (!a. a IN ring_carrier r0 ==> i a IN ring_carrier s) /\
       (!f g. f IN H /\ g IN H ==> cv f g IN H) /\
       (!a f. a IN ring_carrier r0 /\ f IN H
              ==> (\z. ring_mul r0 a (f z)) IN H) /\
       (!f. f IN H ==> chi1 f IN ring_carrier s /\ chi2 f IN ring_carrier s) /\
       (!f g. f IN H /\ g IN H
              ==> chi1(\z. ring_add r0 (f z) (g z)) =
                  ring_add s (chi1 f) (chi1 g) /\
                  chi2(\z. ring_add r0 (f z) (g z)) =
                  ring_add s (chi2 f) (chi2 g)) /\
       (!a f. a IN ring_carrier r0 /\ f IN H
              ==> chi1(\z. ring_mul r0 a (f z)) = ring_mul s (i a) (chi1 f) /\
                  chi2(\z. ring_mul r0 a (f z)) = ring_mul s (i a) (chi2 f)) /\
       (!f g. f IN H /\ g IN H
              ==> chi1(cv f g) = ring_mul s (chi1 f) (chi1 g) /\
                  chi2(cv f g) = ring_mul s (chi2 f) (chi2 g)) /\
       chi1(E 0) = chi2(E 0) /\ chi1(E 1) = chi2(E 1) /\ chi1 S = chi2 S /\
       (!N. cv (E 1) (E(N + 1)) =
            (\z. ring_add r0 (E(N + 2) z) (ring_mul r0 (c N) (cv S (E N) z))))
       ==> !N. chi1(E N) = chi2(E N)`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "EH SH ccar icar cvH smH car add smul mul e0 e1 sS rel" THEN
    SUBGOAL_THEN
     `!N. chi1((cv:(Y->R)->(Y->R)->Y->R) ((E:num->Y->R) 1) (E(N + 1))):C =
          ring_add s (chi1(E(N + 2)))
                   (ring_mul s (i((c:num->R) N)) (chi1(cv S (E N)))) /\
          chi2(cv (E 1) (E(N + 1))) =
          ring_add s (chi2(E(N + 2)))
                   (ring_mul s (i(c N)) (chi2(cv S (E N))))`
    (LABEL_TAC "step") THENL
     [GEN_TAC THEN USE_THEN "rel" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `(cv:(Y->R)->(Y->R)->Y->R) (S:Y->R) ((E:num->Y->R) N) IN
          (H:(Y->R)->bool)`
      (LABEL_TAC "cvSE") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(\z. ring_mul (r0:R ring) (c(N:num))
          ((cv:(Y->R)->(Y->R)->Y->R) (S:Y->R) ((E:num->Y->R) N) z)) IN
          (H:(Y->R)->bool)`
      (LABEL_TAC "lamH") THENL [USE_THEN "smH" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
      USE_THEN "add" (fun th -> USE_THEN "EH" (fun eh -> USE_THEN "lamH" (fun lh
          ->
        REWRITE_TAC[MATCH_MP (BETA_RULE(ISPECL
       [`(E:num->Y->R)(N + 2)`;
        `\z. ring_mul (r0:R ring) (c(N:num)) ((cv:(Y->R)->(Y->R)->Y->R) (S:Y->R)
            ((E:num->Y->R) N) z)`]
       th)) (CONJ (SPEC `N + 2` eh) lh)]))) THEN
      USE_THEN "smul" (fun th -> USE_THEN "ccar" (fun cc -> USE_THEN "cvSE" (fun
          cs ->
        REWRITE_TAC[MATCH_MP (ISPECL
       [`(c:num->R) N`; `(cv:(Y->R)->(Y->R)->Y->R) (S:Y->R) ((E:num->Y->R) N)`]
           th)
       (CONJ (SPEC `N:num` cc) cs)])));
      ALL_TAC] THEN
    REMOVE_THEN "rel" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `!N. chi1((E:num->Y->R) N):C = chi2(E N) /\ chi1(E(N + 1)) = chi2(E(N +
         1))`
    (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
    POP_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "ia") (LABEL_TAC "ib")) THEN
    ASM_REWRITE_TAC[ADD1; ARITH_RULE `(N + 1) + 1 = N + 2`] THEN
    USE_THEN "step" (MP_TAC o SPEC `N:num`) THEN
    USE_THEN "mul" (fun th -> USE_THEN "EH" (fun eh -> USE_THEN "SH" (fun sh ->
      REWRITE_TAC[MATCH_MP th (CONJ (SPEC `1` eh) (SPEC `N + 1` eh));
                  MATCH_MP th (CONJ sh (SPEC `N:num` eh))]))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (MESON[] `a = b /\ a = c ==> b = (c:C)`)) THEN
    USE_THEN "car" (fun car -> USE_THEN "EH" (fun eh -> USE_THEN "SH" (fun sh ->
    USE_THEN "icar" (fun ic -> USE_THEN "ccar" (fun cc ->
    let ca = MATCH_MP car (SPEC `N + 2` eh) in
    let z = MATCH_MP RING_MUL (CONJ (MATCH_MP ic (SPEC `N:num` cc))
              (MATCH_MP RING_MUL (CONJ (CONJUNCT2(MATCH_MP car sh))
                 (CONJUNCT2(MATCH_MP car (SPEC `N:num` eh)))))) in
    REWRITE_TAC[MATCH_MP RING_ADD_RCANCEL
      (CONJ (CONJUNCT1 ca) (CONJ (CONJUNCT2 ca) z))])))))) in
  let sG = "(general_linear_group (k:B ring):(B^2^2)group)" in
  let sU = "(IMAGE (ring_matrix_map (h:A->B)) " ^
    "(group_carrier(general_linear_group (r:A ring))):(B^2^2)->bool)" in
  let sHF = "hecke_functions (" ^ sG ^ ") (" ^ sU ^ ") (r0:R ring)" in
  let sCV = "hecke_convolution (" ^ sG ^ ") (" ^ sU ^ ") (r0:R ring)" in
  let hi x = "hecke_indicator (" ^ sG ^ ") (" ^ sU ^ ") (r0:R ring) (" ^ x ^ ")"
      in
  let sZ = "ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)" in
  let sD1 = "ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)" in
  let sD2 = "ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)" in
  let sEN n =
      "ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B) p) " ^ n
      ^ ")" in
  let zpa = "group_zpow (" ^ sG ^ ") (" ^ sZ ^ ") a" in
  let pt = parse_term in
  let h5u_tm =
   `!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) (s:C ring) (i:R->C)
     x y.
      DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
      FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
      ring_homomorphism(r0,s) i /\ x IN ring_carrier s /\ ring_unit s y
      ==> (!chi1 chi2:(B^2^2->R)->C.
            (!f. f IN hecke_functions (general_linear_group k)
                        (IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group r))) r0
                 ==> chi1 f IN ring_carrier s /\ chi2 f IN ring_carrier s) /\
            (!f g. f IN hecke_functions (general_linear_group k)
                          (IMAGE (ring_matrix_map h)
                                 (group_carrier(general_linear_group r))) r0 /\
                   g IN hecke_functions (general_linear_group k)
                          (IMAGE (ring_matrix_map h)
                                 (group_carrier(general_linear_group r))) r0
                   ==> chi1(\z. ring_add r0 (f z) (g z)) =
                       ring_add s (chi1 f) (chi1 g) /\
                       chi2(\z. ring_add r0 (f z) (g z)) =
                       ring_add s (chi2 f) (chi2 g) /\
                       chi1(hecke_convolution (general_linear_group k)
                              (IMAGE (ring_matrix_map h)
                                     (group_carrier(general_linear_group r)))
                              r0 f g) =
                       ring_mul s (chi1 f) (chi1 g) /\
                       chi2(hecke_convolution (general_linear_group k)
                              (IMAGE (ring_matrix_map h)
                                     (group_carrier(general_linear_group r)))
                              r0 f g) =
                       ring_mul s (chi2 f) (chi2 g)) /\
            (!c f. c IN ring_carrier r0 /\
                   f IN hecke_functions (general_linear_group k)
                          (IMAGE (ring_matrix_map h)
                                 (group_carrier(general_linear_group r))) r0
                   ==> chi1(\z. ring_mul r0 c (f z)) =
                       ring_mul s (i c) (chi1 f) /\
                       chi2(\z. ring_mul r0 c (f z)) =
                       ring_mul s (i c) (chi2 f)) /\
            chi1(hecke_indicator (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0
                   (group_id(general_linear_group k))) = ring_1 s /\
            chi2(hecke_indicator (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0
                   (group_id(general_linear_group k))) = ring_1 s /\
            chi1(hecke_indicator (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0
                   (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))) =
            chi2(hecke_indicator (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0
                   (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))) /\
            chi1(hecke_indicator (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0
                   (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))) =
            chi2(hecke_indicator (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0
                   (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)))
            ==> !f. f IN hecke_functions (general_linear_group k)
                           (IMAGE (ring_matrix_map h)
                                  (group_carrier(general_linear_group r))) r0
                    ==> chi1 f = chi2 f)` in
  let h5am = REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "am" (fun th -> FIRST_ASSUM(fun a -> REWRITE_TAC[MATCH_MP th a]))
        in
  let h5uniq = prove(h5u_tm,
    REPEAT GEN_TAC THEN INTRO_TAC "dvr fof irr fin hom xs yu" THEN
    USE_THEN "fof" (STRIP_ASSUME_TAC o MATCH_MP
        FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
     (CONJUNCTS_THEN2 (LABEL_TAC "hpk") (LABEL_TAC "hpnz")) THENL
     [USE_THEN "irr" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible])
         THEN
      MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism]
        (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`))) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN (pt(sU ^ " subgroup_of " ^ sG)) (LABEL_TAC "sub") THENL
     [ASM_SIMP_TAC[RING_MATRIX_MAP_GL_SUBGROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] h5diag) THEN ASM_REWRITE_TAC[] THEN
    INTRO_TAC "d1G d2G zG d12 d21 d2pow zmul zcen" THEN
    SUBGOAL_THEN (pt("!a x. x IN group_carrier(" ^ sG ^ ") ==> group_mul (" ^ sG
        ^ ") (" ^ zpa ^
      ") x = group_mul (" ^ sG ^ ") x (" ^ zpa ^ ")")) (LABEL_TAC "zac") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN
         ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN (pt("!a g. g IN group_carrier(" ^ sG ^ ") ==> " ^ hi
        ("group_mul (" ^ sG ^ ") (" ^ zpa ^ ") g") ^
      " = " ^ sCV ^ " (" ^ hi zpa ^ ") (" ^ hi "g" ^ ")")) (LABEL_TAC "zmulHI")
          THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC
         HECKE_INDICATOR_CENTRAL_MUL THEN
      ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
    SUBGOAL_THEN (pt("!a. " ^ hi zpa ^ " IN " ^ sHF)) (LABEL_TAC "zHF") THENL
     [GEN_TAC THEN MP_TAC(ISPECL [pt sG; pt sU; `r0:R ring`; pt zpa]
         HECKE_INDICATOR_CENTRAL_UNIT) THEN
      ASM_SIMP_TAC[GROUP_ZPOW] THEN MESON_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "zac" (K ALL_TAC) THEN
    SUBGOAL_THEN (pt("!N. " ^ sEN "N" ^ " IN group_carrier(" ^ sG ^ ")"))
        (LABEL_TAC "eG") THENL
     [GEN_TAC THEN USE_THEN "d2pow" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC GROUP_POW THEN USE_THEN "d2G" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (pt("!N. " ^ hi (sEN "N") ^ " IN " ^ sHF)) (LABEL_TAC "eHF")
        THENL
     [GEN_TAC THEN MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN
         ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON THEN
          EXISTS_TAC `p:A` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN (pt(hi (sEN "1") ^ " = " ^ hi sD1)) (LABEL_TAC "e1rw") THENL
     [USE_THEN "hpk" (fun th -> REWRITE_TAC[MATCH_MP RING_POW_1 th]) THEN
      MATCH_MP_TAC GL2_HECKE_INDICATOR_DIAG_SWAP THEN ASM_SIMP_TAC[RING_1;
          FIELD_NONTRIVIAL]; ALL_TAC] THEN
    X_GEN_TAC `chi1:(B^2^2->R)->C` THEN X_GEN_TAC `chi2:(B^2^2->R)->C` THEN
    INTRO_TAC "car am sm id1 id2 tp sp" THEN
    SUBGOAL_THEN (pt("!a. (chi1:(B^2^2->R)->C) (" ^ hi zpa ^ ") = chi2 (" ^ hi
        zpa ^ ")")) (LABEL_TAC "zu") THENL
     [MP_TAC(BETA_RULE(ISPECL [`s:C ring`; pt sHF; pt sCV; pt("\\a. " ^ hi zpa);
         `chi1:(B^2^2->R)->C`;
        `chi2:(B^2^2->R)->C`; pt(hi("group_id(" ^ sG ^ ")"))] h5zuniq)) THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "zHF" ACCEPT_TAC;
        REPEAT GEN_TAC THEN USE_THEN "zG" (fun zg -> REWRITE_TAC[MATCH_MP
            GROUP_ZPOW_ADD zg]) THEN
        USE_THEN "zmulHI" (fun th -> USE_THEN "zG" (fun zg ->
          REWRITE_TAC[MATCH_MP th (SPEC `b:int` (MATCH_MP GROUP_ZPOW zg))]));
        REWRITE_TAC[GROUP_ZPOW_0]; USE_THEN "car" ACCEPT_TAC; h5am;
        USE_THEN "id1" ACCEPT_TAC; USE_THEN "id2" ACCEPT_TAC;
        USE_THEN "zG" (fun zg -> REWRITE_TAC[MATCH_MP GROUP_ZPOW_1 zg]) THEN
            USE_THEN "sp" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN (pt("!N. (chi1:(B^2^2->R)->C) (" ^ hi (sEN "N") ^ ") = chi2 ("
        ^ hi (sEN "N") ^ ")"))
     (LABEL_TAC "eu") THENL
     [MP_TAC(BETA_RULE(ISPECL [`r0:R ring`; `s:C ring`; `i:R->C`; pt sHF; pt
         sCV; pt("\\N. " ^ hi (sEN "N"));
        pt(hi sZ); pt("\\N. ring_of_num (r0:R ring) " ^
        "(CARD(ring_carrier(quotient_ring (r:A ring) " ^
        "(ideal_generated r {p:A}))) + (if N + 1 = 1 then 1 else 0))");
        `chi1:(B^2^2->R)->C`; `chi2:(B^2^2->R)->C`] h5euniq)) THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "eHF" ACCEPT_TAC;
        MP_TAC(ISPECL [pt sG; pt sU; `r0:R ring`; pt sZ]
            HECKE_INDICATOR_CENTRAL_UNIT) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        REWRITE_TAC[RING_OF_NUM];
        USE_THEN "hom" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
            [ring_homomorphism]) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS
            THEN ASM_REWRITE_TAC[];
        SIMP_TAC[HECKE_FUNCTIONS_MUL]; USE_THEN "car" ACCEPT_TAC; h5am; USE_THEN
            "sm" ACCEPT_TAC; h5am;
        USE_THEN "d2pow" (fun th -> REWRITE_TAC[GSYM(SPEC `0` th); GROUP_POW_0])
            THEN ASM_REWRITE_TAC[];
        USE_THEN "e1rw" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "tp"
            ACCEPT_TAC;
        USE_THEN "sp" ACCEPT_TAC;
        GEN_TAC THEN USE_THEN "e1rw" (fun th -> REWRITE_TAC[th]) THEN
        MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`; `N
            + 1`]
          GL2_HECKE_INDICATOR_DIAG_PI_MUL_DIAG_POW) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_RULE `1 <= N + 1`]; DISCH_THEN
            SUBST1_TAC] THEN
        USE_THEN "zcen" (fun zc -> USE_THEN "zG" (fun zg -> USE_THEN "eG" (fun
            eg -> USE_THEN "sub" (fun sb ->
          REWRITE_TAC[MATCH_MP HECKE_INDICATOR_CENTRAL_MUL (CONJ sb (CONJ zg
              (CONJ (SPEC `N:num` eg) zc)))])))) THEN
        USE_THEN "zmul" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[ARITH_RULE
            `(N + 1) + 1 = N + 2`]];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
        `s:C ring`; `i:R->C`;
      `chi1:(B^2^2->R)->C`; `chi2:(B^2^2->R)->C`] h5gl2ext) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [h5am;
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN MAP_EVERY X_GEN_TAC [`m:int`;
          `n:int`] THEN DISCH_TAC THEN
      USE_THEN "d1G" (fun a -> USE_THEN "d2G" (fun b -> USE_THEN "d12" (fun c ->
          USE_THEN "d21" (fun d ->
        REWRITE_TAC[REWRITE_RULE[c] (MATCH_MP (ISPECL [pt sG; pt sD1; pt sD2;
            `m:int`; `n:int`] h5factor)
          (CONJ a (CONJ b (TRANS c (SYM d)))))])))) THEN
      SUBGOAL_THEN (pt("group_zpow (" ^ sG ^ ") (" ^ sD2 ^
          ") (n - m) = group_pow (" ^ sG ^ ") (" ^ sD2 ^
        ") (num_of_int(n - m))")) SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN AP_TERM_TAC THEN
           CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC INT_OF_NUM_OF_INT THEN UNDISCH_TAC `m:int <= n` THEN
            INT_ARITH_TAC; ALL_TAC] THEN
      USE_THEN "d2pow" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "zmulHI" (fun th -> USE_THEN "eG" (fun eg ->
        REWRITE_TAC[MATCH_MP th (SPEC `num_of_int(n - m)` eg)])) THEN
      USE_THEN "am" (fun th -> USE_THEN "zHF" (fun zh -> USE_THEN "eHF" (fun eh
          ->
        REWRITE_TAC[MATCH_MP th (CONJ (SPEC `m:int` zh) (SPEC `num_of_int(n -
            m)` eh))]))) THEN
      ASM_REWRITE_TAC[]]) in
  let h5sumadd = prove
   (`!(t:Z ring) (KS:K->bool) (a:K->Z) (b:K->Z).
       FINITE {mn | ~(a mn = ring_0 t)} /\ FINITE {mn | ~(b mn = ring_0 t)} /\
       (!mn. a mn IN ring_carrier t /\ b mn IN ring_carrier t)
       ==> ring_sum t KS (\mn. ring_add t (a mn) (b mn)) =
           ring_add t (ring_sum t KS a) (ring_sum t KS b)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `sp = (KS:K->bool) INTER ({mn | ~((a:K->Z) mn = ring_0 t)} UNION
                                       {mn | ~((b:K->Z) mn = ring_0 t)})` THEN
    SUBGOAL_THEN `!g:K->Z. (!mn. (a:K->Z) mn = ring_0 t /\ (b:K->Z) mn = ring_0
        t ==> g mn = ring_0 t)
                  ==> ring_sum t KS g = ring_sum t sp g` (LABEL_TAC "red") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN EXPAND_TAC "sp"
         THEN
      REWRITE_TAC[INTER_SUBSET; IN_INTER; IN_UNION; IN_ELIM_THM; DE_MORGAN_THM]
          THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "red" (fun th -> MP_TAC(SPEC `\mn. ring_add t ((a:K->Z) mn)
        ((b:K->Z) mn)` th) THEN
      MP_TAC(SPEC `a:K->Z` th) THEN MP_TAC(SPEC `b:K->Z` th)) THEN
    SIMP_TAC[RING_ADD_LZERO; RING_0] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC RING_SUM_ADD THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "sp" THEN
    ASM_SIMP_TAC[FINITE_INTER; FINITE_UNION]) in
  let h5sumlmul = prove
   (`!(t:Z ring) (KS:K->bool) (a:K->Z) c.
       c IN ring_carrier t /\ FINITE {mn | ~(a mn = ring_0 t)} /\ (!mn. a mn IN
           ring_carrier t)
       ==> ring_sum t KS (\mn. ring_mul t c (a mn)) = ring_mul t c (ring_sum t
           KS a)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `sp = (KS:K->bool) INTER {mn | ~((a:K->Z) mn = ring_0 t)}` THEN
    SUBGOAL_THEN `!g:K->Z. (!mn. (a:K->Z) mn = ring_0 t ==> g mn = ring_0 t)
                  ==> ring_sum t KS g = ring_sum t sp g` (LABEL_TAC "red") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN EXPAND_TAC "sp"
         THEN
      REWRITE_TAC[INTER_SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "red" (fun th -> MP_TAC(SPEC `\mn. ring_mul t c ((a:K->Z) mn)` th)
        THEN
      MP_TAC(SPEC `a:K->Z` th)) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "sp" THEN
    ASM_SIMP_TAC[FINITE_INTER]) in
  let h5lin = prove
   (`!(H:(X->R)->bool) (r0:R ring) (s:C ring) (i:R->C) (B:K->X->R) (KS:K->bool)
       (v:K->C).
      ring_homomorphism(r0,s) i /\
      (!f z. f IN H ==> f z IN ring_carrier r0) /\
      (!f g. f IN H /\ g IN H ==> (\z. ring_add r0 (f z) (g z)) IN H) /\
      (!c f. c IN ring_carrier r0 /\ f IN H ==> (\z. ring_mul r0 c (f z)) IN H)
          /\
      (!mn. B mn IN H) /\
      (!f. f IN H
           ==> ?!c. (!mn. c mn IN ring_carrier r0) /\
                    (!mn. ~(mn IN KS) ==> c mn = ring_0 r0) /\
                    FINITE {mn | ~(c mn = ring_0 r0)} /\
                    f = (\x. ring_sum r0 KS (\mn. ring_mul r0 (c mn) (B mn x))))
                        /\
      (!mn. v mn IN ring_carrier s)
      ==> ?phi:(X->R)->C.
            (!f. f IN H ==> phi f IN ring_carrier s) /\
            (!f g. f IN H /\ g IN H
                   ==> phi(\z. ring_add r0 (f z) (g z)) = ring_add s (phi f)
                       (phi g)) /\
            (!c f. c IN ring_carrier r0 /\ f IN H
                   ==> phi(\z. ring_mul r0 c (f z)) = ring_mul s (i c) (phi f))
                       /\
            (!mn. mn IN KS ==> phi(B mn) = v mn)`,
    REPEAT GEN_TAC THEN INTRO_TAC "hom fz add mul bh bas vs" THEN
    REMOVE_THEN "bas" (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `coef:(X->R)->K->R` (LABEL_TAC "cf") o
       GEN_REWRITE_RULE I [SKOLEM_THM] o GEN_REWRITE_RULE BINDER_CONV
           [RIGHT_IMP_EXISTS_THM])
      (LABEL_TAC "uq") o
      GEN_REWRITE_RULE I [FORALL_AND_THM] o
      GEN_REWRITE_RULE BINDER_CONV [TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==>
          r)`] o
      GEN_REWRITE_RULE (BINDER_CONV o RAND_CONV) [EXISTS_UNIQUE_THM]) THEN
    SUBGOAL_THEN `!f x. f IN H ==> f x = ring_sum r0 KS
       (\mn. ring_mul r0 ((coef:(X->R)->K->R) f mn) ((B:K->X->R) mn x))`
           (LABEL_TAC "rp") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "cf" (fun th -> MP_TAC(funpow 3 CONJUNCT2 (MATCH_MP th (ASSUME
          `(f:X->R) IN H`)))) THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [th]) THEN
          BETA_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(!f mn. f IN H ==> (coef:(X->R)->K->R) f mn IN ring_carrier
        r0) /\
                  (!f mn. f IN H /\ ~(mn IN KS) ==> coef f mn = ring_0 r0) /\
                  (!f. f IN H ==> FINITE {mn | ~(coef f mn = ring_0 r0)})`
                      STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
      USE_THEN "cf" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(f:X->R) IN H`)))
          THEN
      DISCH_THEN(fun th -> let a,b = CONJ_PAIR th in let b,c = CONJ_PAIR b in
        let c,_ = CONJ_PAIR c in REWRITE_TAC[a; c] THEN TRY(MATCH_MP_TAC b) THEN
            ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    SUBGOAL_THEN `!f c. f IN H /\ (!mn. c mn IN ring_carrier r0) /\
                  (!mn. ~(mn IN KS) ==> c mn = ring_0 r0) /\ FINITE {mn | ~(c mn
                      = ring_0 r0)} /\
                  (!x. f x = ring_sum r0 KS (\mn. ring_mul r0 (c mn)
                      ((B:K->X->R) mn x)))
                  ==> (coef:(X->R)->K->R) f = c` (LABEL_TAC "ch") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "uq" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(f:X->R) IN H`)))
          THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "cf" (fun th -> ACCEPT_TAC(MATCH_MP th (ASSUME `(f:X->R) IN
           H`)));
        ASM_REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "cf" (K ALL_TAC) THEN REMOVE_THEN "uq" (K ALL_TAC) THEN
    SUBGOAL_THEN `!a. a IN ring_carrier r0 ==> (i:R->C) a IN ring_carrier s`
        (LABEL_TAC "ic") THENL
     [USE_THEN "hom" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
         [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    USE_THEN "hom" (fun th -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN ASSUME_TAC(MATCH_MP
          RING_HOMOMORPHISM_ADD th) THEN
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    REMOVE_THEN "rp" (fun rp -> REMOVE_THEN "ch" (fun ch ->
    EXISTS_TAC `\f:X->R. ring_sum s KS (\mn. ring_mul s
        ((i:R->C)((coef:(X->R)->K->R) f mn)) ((v:K->C) mn))` THEN
    BETA_TAC THEN REWRITE_TAC[RING_SUM] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(coef:(X->R)->K->R) (\z. ring_add r0 (f z) (g z)) =
                    (\mn. ring_add r0 (coef f mn) (coef g mn))` SUBST1_TAC THENL
       [MATCH_MP_TAC ch THEN BETA_TAC THEN ASM_SIMP_TAC[RING_ADD;
           RING_ADD_LZERO; RING_0] THEN CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC `{mn | ~((coef:(X->R)->K->R) f mn = ring_0 r0)} UNION {mn |
              ~(coef g mn = ring_0 r0)}` THEN
          ASM_SIMP_TAC[FINITE_UNION] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM;
              IN_UNION] THEN
          ASM_SMT_TAC[RING_ADD_LZERO; RING_0];
          X_GEN_TAC `x:X` THEN MP_TAC(SPECL [`f:X->R`; `x:X`] rp) THEN
              MP_TAC(SPECL [`g:X->R`; `x:X`] rp) THEN
          ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
              ASM_SIMP_TAC[RING_ADD_RDISTRIB] THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC h5sumadd THEN
              ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THEN
          MATCH_MP_TAC FINITE_SUBSET THENL
           [EXISTS_TAC `{mn | ~((coef:(X->R)->K->R) f mn = ring_0 r0)}`;
            EXISTS_TAC `{mn | ~((coef:(X->R)->K->R) g mn = ring_0 r0)}`] THEN
          ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
              ASM_SMT_TAC[RING_MUL_LZERO]];
        ASM_SIMP_TAC[RING_ADD_RDISTRIB] THEN MATCH_MP_TAC h5sumadd THEN
            ASM_SIMP_TAC[RING_MUL] THEN
        CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THENL
         [EXISTS_TAC `{mn | ~((coef:(X->R)->K->R) f mn = ring_0 r0)}`;
          EXISTS_TAC `{mn | ~((coef:(X->R)->K->R) g mn = ring_0 r0)}`] THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
            ASM_SMT_TAC[RING_MUL_LZERO; RING_0]];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(coef:(X->R)->K->R) (\z. ring_mul r0 c (f z)) = (\mn.
          ring_mul r0 c (coef f mn))`
       SUBST1_TAC THENL
       [MATCH_MP_TAC ch THEN BETA_TAC THEN ASM_SIMP_TAC[RING_MUL;
           RING_MUL_RZERO] THEN CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{mn |
             ~((coef:(X->R)->K->R) f mn = ring_0 r0)}` THEN
          ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
              ASM_SMT_TAC[RING_MUL_RZERO];
          X_GEN_TAC `x:X` THEN MP_TAC(SPECL [`f:X->R`; `x:X`] rp) THEN
              ASM_REWRITE_TAC[] THEN
          DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN
              CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC h5sumlmul THEN ASM_SIMP_TAC[RING_MUL] THEN
          MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{mn |
              ~((coef:(X->R)->K->R) f mn = ring_0 r0)}` THEN
          ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
              ASM_SMT_TAC[RING_MUL_LZERO]];
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN MATCH_MP_TAC h5sumlmul THEN
            ASM_SIMP_TAC[RING_MUL] THEN
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{mn | ~((coef:(X->R)->K->R)
            f mn = ring_0 r0)}` THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
            ASM_SMT_TAC[RING_MUL_LZERO; RING_0]];
      X_GEN_TAC `mn:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(coef:(X->R)->K->R) ((B:K->X->R) mn) = (\j. if j = mn then
          ring_1 r0 else ring_0 r0)`
       SUBST1_TAC THENL
       [MATCH_MP_TAC ch THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT
           CONJ_TAC THENL
         [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
          ASM_SMT_TAC[];
          MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{mn:K}` THEN
              REWRITE_TAC[FINITE_SING] THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN MESON_TAC[];
          X_GEN_TAC `x:X` THEN CONV_TAC SYM_CONV THEN
          TRANS_TAC EQ_TRANS `ring_sum r0 KS (\j. if j = mn then (B:K->X->R) mn
              x else ring_0 r0)` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
               BETA_TAC THEN COND_CASES_TAC THEN
            ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
            ASM_SIMP_TAC[RING_SUM_DELTA]]];
        TRANS_TAC EQ_TRANS `ring_sum s KS (\j. if j = mn then (v:K->C) mn else
            ring_0 s)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
             BETA_TAC THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
          ASM_SIMP_TAC[RING_SUM_DELTA]]]]))) in
  let h5rec = prove
   (`!(s:C ring) (x:C) (y:C) (d:num->C).
       x IN ring_carrier s /\ y IN ring_carrier s /\ (!N. d N IN ring_carrier s)
       ==> ?P:num->C.
             P 0 = ring_1 s /\ P 1 = x /\
             (!N. P(N + 2) =
                  ring_sub s (ring_mul s x (P(N + 1)))
                             (ring_mul s (d N) (ring_mul s y (P N)))) /\
             (!N. P N IN ring_carrier s)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(ring_1 s:C),(x:C)`;
      `\(q:C#C) (N:num). SND q,
          ring_sub s (ring_mul s x (SND q))
                     (ring_mul s ((d:num->C) N) (ring_mul s y (FST q)))`]
      num_RECURSION) THEN
    BETA_TAC THEN DISCH_THEN(X_CHOOSE_THEN `Q:num->C#C` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\N. FST((Q:num->C#C) N)` THEN BETA_TAC THEN REPEAT CONJ_TAC
        THENL
     [ASM_REWRITE_TAC[FST; SND];
      ASM_REWRITE_TAC[num_CONV `1`; FST; SND];
      GEN_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `N + 2 = SUC(SUC N)`; GSYM ADD1; FST; SND];
      SUBGOAL_THEN `!N. FST((Q:num->C#C) N) IN ring_carrier s /\
                        SND(Q N) IN ring_carrier s`
        (fun th -> REWRITE_TAC[th]) THEN
      INDUCT_TAC THEN ASM_SIMP_TAC[FST; SND; RING_1; RING_SUB; RING_MUL]]) in
  let h5chi = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) (s:C ring) (i:R->C)
       (v:int#int->C).
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
     ring_homomorphism(r0,s) i /\ (!mn. v mn IN ring_carrier s)
     ==> ?phi:(B^2^2->R)->C.
       (!f. f IN (hecke_functions (general_linear_group (k:B ring)) (IMAGE
           (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
           ring)))) (r0:R ring)) ==> phi f IN ring_carrier s) /\
       (!f g. f IN (hecke_functions (general_linear_group (k:B ring)) (IMAGE
           (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group (r:A
           ring)))) (r0:R ring)) /\ g IN (hecke_functions (general_linear_group
           (k:B ring)) (IMAGE (ring_matrix_map (h:A->B))
           (group_carrier(general_linear_group (r:A ring)))) (r0:R ring))
          ==> phi(\z. ring_add r0 (f z) (g z)) = ring_add s (phi f) (phi g)) /\
       (!c f. c IN ring_carrier r0 /\ f IN (hecke_functions
           (general_linear_group (k:B ring)) (IMAGE (ring_matrix_map (h:A->B))
           (group_carrier(general_linear_group (r:A ring)))) (r0:R ring))
          ==> phi(\z. ring_mul r0 c (f z)) = ring_mul s (i c) (phi f)) /\
       (!mn. FST mn <= SND mn ==> phi(hecke_indicator (general_linear_group (k:B
           ring)) (IMAGE (ring_matrix_map (h:A->B))
           (group_carrier(general_linear_group (r:A ring)))) (r0:R ring)
     (group_mul (general_linear_group (k:B ring)) (group_zpow
         (general_linear_group (k:B ring)) (ring_mat2 (h(p:A)) (ring_0 k)
         (ring_0 k) (ring_1 k)) (FST mn))
       (group_zpow (general_linear_group (k:B ring)) (ring_mat2 (ring_1 k)
           (ring_0 k) (ring_0 k) (h p)) (SND mn)))) = v mn)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`]
      GL2_EXISTS_BASIS_HECKE_INDICATOR_ZPOW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON THEN
      EXISTS_TAC `p:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`hecke_functions (general_linear_group (k:B
        ring):(B^2^2)group)
          (IMAGE (ring_matrix_map (h:A->B)) (group_carrier(general_linear_group
              (r:A ring):(A^2^2)group))) (r0:R ring)`; `r0:R ring`; `s:C ring`;
              `i:R->C`; `(\mn:int#int. hecke_indicator (general_linear_group
              (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
              (group_carrier(general_linear_group (r:A ring):(A^2^2)group)))
              (r0:R ring)
     (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (h(p:A))
         (ring_0 k) (ring_0 k) (ring_1 k)) (FST mn))
       (group_zpow (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
           (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (SND mn))))`;
      `{mn:int#int | FST mn <= SND mn}`; `v:int#int->C`] h5lin) THEN
    BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [SIMP_TAC[HECKE_FUNCTIONS_ADD] THEN NO_TAC;
      SIMP_TAC[HECKE_FUNCTIONS_MUL] THEN NO_TAC;
      X_GEN_TAC `f:B^2^2->R` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `f:B^2^2->R`) THEN
      ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[] THEN NO_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN SMT_TAC[RING_0]]) in
  let h5y = prove
   (`!(s:C ring) (y:C).
       ring_unit s y
       ==> (!a. group_zpow (unit_group s) y a IN ring_carrier s) /\
           group_zpow (unit_group s) y (&0) = ring_1 s /\
           group_zpow (unit_group s) y (&1) = y /\
           (!a b. group_zpow (unit_group s) y (a + b) =
                  ring_mul s (group_zpow (unit_group s) y a)
                             (group_zpow (unit_group s) y b))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:C) IN group_carrier(unit_group s)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_ZPOW_1; GROUP_ZPOW_ADD] THEN
    REWRITE_TAC[UNIT_GROUP] THEN X_GEN_TAC `a:int` THEN
    MP_TAC(ISPECL [`unit_group(s:C ring)`; `y:C`; `a:int`] GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[ring_unit]) in
  let h5zb = prove
   (`!G (x:A) y a m n.
       x IN group_carrier G /\ y IN group_carrier G /\
       group_mul G x y = group_mul G y x
       ==> group_mul G (group_zpow G (group_mul G x y) a)
                       (group_mul G (group_zpow G x m) (group_zpow G y n)) =
           group_mul G (group_zpow G x (m + a)) (group_zpow G y (n + a))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `m:int`; `n:int`] h5factor) THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `m + a:int`; `n + a:int`]
      h5factor) THEN
    ASM_REWRITE_TAC[INT_ARITH `(n + a) - (m + a):int = n - m`] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    SUBGOAL_THEN `group_mul (G:A group) (x:A) y IN group_carrier G` ASSUME_TAC
        THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW; GROUP_MUL; GSYM GROUP_ZPOW_ADD]
        THEN
    REWRITE_TAC[INT_ADD_SYM]) in
  let h5tps = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring).
      DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
      ==> hecke_indicator (general_linear_group k)
            (IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group r))) r0
            (group_id(general_linear_group k)) =
          hecke_indicator (general_linear_group k)
            (IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group r))) r0
            (group_mul (general_linear_group k)
              (group_zpow (general_linear_group k)
                (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) (&0))
              (group_zpow (general_linear_group k)
                (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (&0))) /\
          hecke_indicator (general_linear_group k)
            (IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group r))) r0
            (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) =
          hecke_indicator (general_linear_group k)
            (IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group r))) r0
            (group_mul (general_linear_group k)
              (group_zpow (general_linear_group k)
                (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) (&0))
              (group_zpow (general_linear_group k)
                (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (&1))) /\
          hecke_indicator (general_linear_group k)
            (IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group r))) r0
            (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) =
          hecke_indicator (general_linear_group k)
            (IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group r))) r0
            (group_mul (general_linear_group k)
              (group_zpow (general_linear_group k)
                (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) (&1))
              (group_zpow (general_linear_group k)
                (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (&1)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SUBGOAL_THEN
     `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k) /\
      ~(ring_1 k = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
                    field];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k) IN
      group_carrier(general_linear_group k) /\
      ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p) IN
      group_carrier(general_linear_group k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RID;
                   RING_MUL_LID; RING_MUL_LZERO; RING_SUB_RZERO; FIELD_UNIT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_ZPOW_1; GROUP_MUL_LID; GROUP_MUL_RID;
                 GROUP_ID] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `r0:R ring`;
                     `(h:A->B) p`; `ring_1 k:B`]
                    GL2_HECKE_INDICATOR_DIAG_SWAP) THEN
      ASM_SIMP_TAC[RING_1];
      AP_TERM_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      LOCALGL2_MAT2_MUL_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
                   RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1]]) in
  let h5mulc1 = prove
   (`!(s:C ring) u v w.
       u IN ring_carrier s /\ v IN ring_carrier s /\ w IN ring_carrier s
       ==> ring_mul s (ring_mul s u v) w = ring_mul s v (ring_mul s u w)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[RING_MUL_SYM]) in
  let h5mulc2 = prove
   (`!(s:C ring) u v w.
       u IN ring_carrier s /\ v IN ring_carrier s /\ w IN ring_carrier s
       ==> ring_mul s u (ring_mul s v w) = ring_mul s v (ring_mul s u w)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[RING_MUL_SYM]) in
  let h5zstep = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) (s:C ring) (i:R->C)
      (chi:(B^2^2->R)->C) (Y:int->C) (P:num->C).
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
     ring_homomorphism(r0,s) i /\
     (!a. Y a IN ring_carrier s) /\ (!a b. Y(a + b) = ring_mul s (Y a) (Y b)) /\
     (!N. P N IN ring_carrier s) /\
     (!f. f IN hecke_functions (general_linear_group k)
            (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r)))
                r0
          ==> chi f IN ring_carrier s) /\
     (!f g. f IN hecke_functions (general_linear_group k)
              (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group
                  r))) r0 /\
            g IN hecke_functions (general_linear_group k)
              (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group
                  r))) r0
            ==> chi(\z. ring_add r0 (f z) (g z)) = ring_add s (chi f) (chi g))
                /\
     (!c f. c IN ring_carrier r0 /\
            f IN hecke_functions (general_linear_group k)
              (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group
                  r))) r0
            ==> chi(\z. ring_mul r0 c (f z)) = ring_mul s (i c) (chi f)) /\
     (!mn. FST mn <= SND mn
           ==> chi(hecke_indicator (general_linear_group k)
                    (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r))) r0
                    (group_mul (general_linear_group k)
                       (group_zpow (general_linear_group k)
                          (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))
                              (FST mn))
                       (group_zpow (general_linear_group k)
                          (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))
                              (SND mn)))) =
               ring_mul s (Y(FST mn)) (P(num_of_int(SND mn - FST mn))))
     ==> !a f. f IN hecke_functions (general_linear_group k)
                  (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group
                      r))) r0
               ==> chi(hecke_convolution (general_linear_group k)
                        (IMAGE (ring_matrix_map h)
                            (group_carrier(general_linear_group r))) r0
                        (hecke_indicator (general_linear_group k)
                           (IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group r))) r0
                           (group_zpow (general_linear_group k)
                              (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) a))
                        f) =
                   ring_mul s (Y a) (chi f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM)
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
         field];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] h5diag) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))
      subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
          THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
         THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier((general_linear_group (k:B ring):(B^2^2)group))
          ==> hecke_indicator (general_linear_group k)
                (IMAGE (ring_matrix_map (h:A->B))
                   (group_carrier((general_linear_group (r:A
                       ring):(A^2^2)group)))) (r0:R ring) g IN
              hecke_functions (general_linear_group k)
                (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group
                    r))) r0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON THEN
      EXISTS_TAC `p:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `a:int` THEN
    SUBGOAL_THEN
     `hecke_indicator ((general_linear_group (k:B ring):(B^2^2)group))
        (IMAGE (ring_matrix_map (h:A->B))
           (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
               (r0:R ring)
        (group_zpow (general_linear_group k)
           (ring_mat2 (h(p:A)) (ring_0 k) (ring_0 k) (h p)) a) IN
      hecke_functions (general_linear_group k)
        (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r))) r0`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_ZPOW THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
      `s:C ring`; `i:R->C`;
      `\f. (chi:(B^2^2->R)->C) (hecke_convolution ((general_linear_group (k:B
          ring):(B^2^2)group))
        (IMAGE (ring_matrix_map (h:A->B))
           (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
               (r0:R ring)
        (hecke_indicator (general_linear_group k)
           (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r)))
               r0
           (group_zpow (general_linear_group k)
              (ring_mat2 (h(p:A)) (ring_0 k) (ring_0 k) (h p)) (a:int))) f)`;
      `\f. ring_mul (s:C ring) ((Y:int->C) a) ((chi:(B^2^2->R)->C) f)`]
      h5gl2ext) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `f:B^2^2->R` THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`f:B^2^2->R`; `g:B^2^2->R`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) HECKE_CONVOLUTION_RADD
          (rand(lhand w)))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
        ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `(chi:(B^2^2->R)->C) (\z. ring_add (r0:R ring) ((f:B^2^2->R) z)
            ((g:B^2^2->R) z)) = ring_add (s:C ring) (chi f) (chi g)`
        SUBST1_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC RING_ADD_LDISTRIB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`c:R`; `f:B^2^2->R`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:R->C) c IN ring_carrier s /\
                    (chi:(B^2^2->R)->C) f IN ring_carrier s`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      CONJ_TAC THENL
       [W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) HECKE_CONVOLUTION_RMUL
          (rand(lhand w)))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
        ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `(chi:(B^2^2->R)->C) (\z. ring_mul (r0:R ring) (c:R) ((f:B^2^2->R) z))
             =
          ring_mul (s:C ring) ((i:R->C) c) (chi f)`
        SUBST1_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC h5mulc2 THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`;
        `IMAGE (ring_matrix_map (h:A->B))
           (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))`;
               `r0:R ring`;
        `group_zpow ((general_linear_group (k:B ring):(B^2^2)group))
           (ring_mat2 (h(p:A)) (ring_0 k) (ring_0 k) (h p)) (a:int)`;
        `group_mul ((general_linear_group (k:B ring):(B^2^2)group))
           (group_zpow (general_linear_group k)
              (ring_mat2 (h(p:A)) (ring_0 k) (ring_0 k) (ring_1 k)) (m:int))
           (group_zpow (general_linear_group k)
              (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (n:int))`]
        HECKE_INDICATOR_CENTRAL_MUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_ZPOW; GROUP_MUL] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`;
        `ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)`;
        `ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)`;
        `a:int`; `m:int`; `n:int`] h5zb) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th ->
        MP_TAC(SPEC `(m + a,n + a):int#int` th) THEN
        MP_TAC(SPEC `(m,n):int#int` th)) THEN
      REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[INT_LE_RADD] THEN
      REPEAT(DISCH_THEN SUBST1_TAC) THEN
      REWRITE_TAC[INT_ARITH `(n + a) - (m + a):int = n - m`] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC h5mulc1 THEN ASM_REWRITE_TAC[]]) in
  let h5tstep = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) (s:C ring) (i:R->C)
      (chi:(B^2^2->R)->C) (Y:int->C) (P:num->C) x y.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
     ring_homomorphism(r0,s) i /\
     (!a. Y a IN ring_carrier s) /\ (!a b. Y(a + b) = ring_mul s (Y a) (Y b)) /\
     (!N. P N IN ring_carrier s) /\
     (!f. f IN (hecke_functions (general_linear_group k) (IMAGE (ring_matrix_map
         h) (group_carrier(general_linear_group r))) r0) ==> chi f IN
         ring_carrier s) /\
     (!f g. f IN (hecke_functions (general_linear_group k) (IMAGE
         (ring_matrix_map h) (group_carrier(general_linear_group r))) r0) /\ g
         IN (hecke_functions (general_linear_group k) (IMAGE (ring_matrix_map h)
         (group_carrier(general_linear_group r))) r0)
            ==> chi(\z. ring_add r0 (f z) (g z)) = ring_add s (chi f) (chi g))
                /\
     (!c f. c IN ring_carrier r0 /\ f IN (hecke_functions (general_linear_group
         k) (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r)))
         r0)
            ==> chi(\z. ring_mul r0 c (f z)) = ring_mul s (i c) (chi f)) /\
     (!mn. FST mn <= SND mn
           ==> chi((hecke_indicator (general_linear_group k) (IMAGE
               (ring_matrix_map h) (group_carrier(general_linear_group r))) r0)
               (group_mul (general_linear_group k)
                    (group_zpow (general_linear_group k) (ring_mat2 (h p)
                        (ring_0 k) (ring_0 k) (ring_1 k)) (FST mn))
                    (group_zpow (general_linear_group k) (ring_mat2 (ring_1 k)
                        (ring_0 k) (ring_0 k) (h p)) (SND mn)))) =
               ring_mul s (Y(FST mn)) (P(num_of_int(SND mn - FST mn)))) /\
     x IN ring_carrier s /\ y IN ring_carrier s /\
     Y(&0) = ring_1 s /\ Y(&1) = y /\ P 0 = ring_1 s /\ P 1 = x /\
     (!N. P(N + 2) =
          ring_sub s (ring_mul s x (P(N + 1)))
            (ring_mul s (i(ring_of_num r0
               (CARD(ring_carrier(quotient_ring r (ideal_generated r {p}))) +
                (if N + 1 = 1 then 1 else 0)))) (ring_mul s y (P N))))
     ==> !f. f IN (hecke_functions (general_linear_group k) (IMAGE
         (ring_matrix_map h) (group_carrier(general_linear_group r))) r0)
             ==> chi((hecke_convolution (general_linear_group k) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group r)))
                 r0) ((hecke_indicator (general_linear_group k) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group r)))
                 r0) (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))) f) =
                 ring_mul s x (chi f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM)
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k) /\ ~(ring_1
        k = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
         field];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`; `s:C
        ring`;
      `i:R->C`; `chi:(B^2^2->R)->C`; `Y:int->C`; `P:num->C`] h5zstep) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] h5diag) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
        subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
        THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
         THEN
    SUBGOAL_THEN `!g. g IN group_carrier (general_linear_group (k:B
        ring):(B^2^2)group) ==> (hecke_indicator (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) g IN (hecke_functions (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring))` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON THEN
      EXISTS_TAC `p:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!N. (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
        ((h:A->B) p) N)) IN group_carrier (general_linear_group (k:B
        ring):(B^2^2)group)` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`(general_linear_group (k:B
         ring):(B^2^2)group)`; `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p))`; `N:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!N. ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_pow k
        (h p) (N + 1))
                  IN group_carrier (general_linear_group (k:B
                      ring):(B^2^2)group)` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`(general_linear_group (k:B
         ring):(B^2^2)group)`; `(ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h
         p))`; `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
         ((h:A->B) p) N))`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(hecke_indicator (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) IN
        (hecke_functions (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group)))) (r0:R ring))` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!m N. (chi:(B^2^2->R)->C) ((hecke_indicator
        (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
        (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group)))) (r0:R ring)) (group_mul (general_linear_group
        (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p))
        m) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B) p)
        N)))) =
                        ring_mul (s:C ring) ((Y:int->C) m) ((P:num->C) N)`
                            ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`m:int`; `N:num`] THEN
      FIRST_ASSUM(MP_TAC o SPEC `(m,m + &N):int#int`) THEN
      REWRITE_TAC[FST; SND; INT_LE_ADDR; INT_POS; NUM_OF_INT_OF_NUM;
                  INT_ARITH `(m + &N) - m:int = &N`] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`;
          `(ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))`;
          `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))`; `m:int`;
          `m + &N:int`] h5factor) THEN
      ASM_REWRITE_TAC[INT_ARITH `(m + &N) - m:int = &N`; GROUP_ZPOW_POW] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!N. (chi:(B^2^2->R)->C) ((hecke_indicator
        (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
        (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 (ring_1 k) (ring_0 k)
        (ring_0 k) (ring_pow k ((h:A->B) p) N))) = (P:num->C) N` ASSUME_TAC
        THENL
     [GEN_TAC THEN FIRST_ASSUM(MP_TAC o SPECL [`&0:int`; `N:num`]) THEN
      REWRITE_TAC[GROUP_ZPOW_0] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`;
          `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B) p)
          N))`] GROUP_MUL_LID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `ring_mul (s:C ring) (ring_1 s) ((P:num->C) N) = P N`
          SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_LID THEN ASM_REWRITE_TAC[]; REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!N. (chi:(B^2^2->R)->C) ((hecke_indicator
        (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
        (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B) p) (ring_0 k)
        (ring_0 k)
                       (ring_pow k (h p) (N + 1)))) = ring_mul (s:C ring) y
                           ((P:num->C) N)`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_ASSUM(MP_TAC o SPECL [`&1:int`; `N:num`]) THEN
      REWRITE_TAC[MATCH_MP GROUP_ZPOW_1 (ASSUME `(ring_mat2 ((h:A->B) p) (ring_0
          k) (ring_0 k) (h p)) IN group_carrier (general_linear_group (k:B
          ring):(B^2^2)group)`)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(chi:(B^2^2->R)->C) ((hecke_indicator (general_linear_group
        (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))) = x`
        ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `r0:R ring`; `(h:A->B)
         p`;
                     `ring_1 k:B`] GL2_HECKE_INDICATOR_DIAG_SWAP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] RING_POW_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ONCE_REWRITE_TAC[SYM th]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!N. (chi:(B^2^2->R)->C) ((hecke_convolution
        (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
        (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
        (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
        (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B) p) (ring_0 k)
        (ring_0 k) (ring_1 k))) ((hecke_indicator (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B)
        p) N)))) = ring_mul (s:C ring) x ((P:num->C) N)`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_CASES_TAC `N = 0` THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
            ((h:A->B) p) 0) =
                      group_id (general_linear_group (k:B ring):(B^2^2)group)`
                          SUBST1_TAC THENL
         [ASM_MESON_TAC[GROUP_POW_0]; ALL_TAC] THEN
        MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
            (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
            ring):(A^2^2)group))))`; `r0:R ring`; `(hecke_indicator
            (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
            (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
            ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B) p) (ring_0
            k) (ring_0 k) (ring_1 k))`] HECKE_CONVOLUTION_RID) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RID THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `?M. N = M + 1` (X_CHOOSE_THEN `M:num` SUBST1_TAC) THENL
       [EXISTS_TAC `N - 1` THEN UNDISCH_TAC `~(N = 0)` THEN ARITH_TAC; ALL_TAC]
           THEN
      MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`; `M +
          1`]
        GL2_HECKE_INDICATOR_DIAG_PI_MUL_DIAG_POW) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC]
          THEN
      W(fun (_,w) -> let t = rand(lhand w) in let v,bd = dest_abs t in
        FIRST_ASSUM(MP_TAC o SPECL [mk_abs(v,rand(rator bd)); mk_abs(v,rand
            bd)])) THEN
      REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC HECKE_FUNCTIONS_MUL THEN REWRITE_TAC[RING_OF_NUM; ETA_AX]
              THEN
          (FIRST_ASSUM MATCH_MP_TAC) THEN ASM_REWRITE_TAC[]];
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `!c (w:B^2^2). c IN ring_carrier (r0:R ring) /\ w IN
          group_carrier (general_linear_group (k:B ring):(B^2^2)group)
                    ==> (chi:(B^2^2->R)->C) (\z. ring_mul r0 c ((hecke_indicator
                        (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                        (ring_matrix_map (h:A->B))
                        (group_carrier((general_linear_group (r:A
                        ring):(A^2^2)group)))) (r0:R ring)) w z)) =
                        ring_mul (s:C ring) ((i:R->C) c) (chi((hecke_indicator
                            (general_linear_group (k:B ring):(B^2^2)group)
                            (IMAGE (ring_matrix_map (h:A->B))
                            (group_carrier((general_linear_group (r:A
                            ring):(A^2^2)group)))) (r0:R ring)) w))`
      (fun th -> W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) th (rand(lhand
          w))))) THENL
       [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
           ASM_REWRITE_TAC[ETA_AX] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ARITH_RULE `(M + 1) + 1 = M + 2`] THEN
      ASM_REWRITE_TAC[] THEN
      W(fun (_,w) -> let l = lhand w in
        MP_TAC(ISPECL [`s:C ring`; rand(rator l); rand w; rand l]
            RING_EQ_SUB_LADD)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[RING_MUL; RING_SUB; RING_OF_NUM;
          RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
      `s:C ring`; `i:R->C`; `\f. (chi:(B^2^2->R)->C) ((hecke_convolution
          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B) p) (ring_0 k)
          (ring_0 k) (ring_1 k))) f)`;
      `\f. ring_mul (s:C ring) x ((chi:(B^2^2->R)->C) f)`] h5gl2ext) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `f:B^2^2->R` THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
            ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`f:B^2^2->R`; `g:B^2^2->R`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) HECKE_CONVOLUTION_RADD
          (rand(lhand w)))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
            ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `(chi:(B^2^2->R)->C) (\z. ring_add (r0:R ring) ((f:B^2^2->R) z)
             ((g:B^2^2->R) z)) =
          ring_add (s:C ring) (chi f) (chi g)` SUBST1_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC RING_ADD_LDISTRIB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`c:R`; `f:B^2^2->R`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:R->C) c IN ring_carrier s /\ (chi:(B^2^2->R)->C) f IN
          ring_carrier s`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      CONJ_TAC THENL
       [W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) HECKE_CONVOLUTION_RMUL
          (rand(lhand w)))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        (FIRST_ASSUM MATCH_MP_TAC) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
            ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `(chi:(B^2^2->R)->C) (\z. ring_mul (r0:R ring) (c:R) ((f:B^2^2->R) z))
             =
          ring_mul (s:C ring) ((i:R->C) c) (chi f)` SUBST1_TAC THENL
         [(FIRST_ASSUM MATCH_MP_TAC) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC h5mulc2 THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN DISCH_TAC THEN
      SUBGOAL_THEN `?N. n:int = m + &N` (X_CHOOSE_THEN `N:num` SUBST_ALL_TAC)
          THENL
       [EXISTS_TAC `num_of_int(n - m)` THEN
        MP_TAC(SPEC `n - m:int` INT_OF_NUM_OF_INT) THEN
        ASM_REWRITE_TAC[INT_SUB_LE] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`;
          `(ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))`;
          `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))`; `m:int`;
          `m + &N:int`] h5factor) THEN
      ASM_REWRITE_TAC[INT_ARITH `(m + &N) - m:int = &N`; GROUP_ZPOW_POW] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group))))`; `r0:R ring`; `group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (h p)) (m:int)`; `(ring_mat2 (ring_1 k) (ring_0
          k) (ring_0 k) (ring_pow k ((h:A->B) p) N))`]
        HECKE_INDICATOR_CENTRAL_MUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_ZPOW THEN ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN
          ASM_REWRITE_TAC[] THEN (FIRST_X_ASSUM MATCH_MP_TAC) THEN
              ASM_REWRITE_TAC[]];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN `!f1 f2 f3. f1 IN (hecke_functions (general_linear_group (k:B
          ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
          ring)) /\ f2 IN (hecke_functions (general_linear_group (k:B
          ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
          ring)) /\ f3 IN (hecke_functions (general_linear_group (k:B
          ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
          ring))
                    ==> (hecke_convolution (general_linear_group (k:B
                        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                        (group_carrier((general_linear_group (r:A
                        ring):(A^2^2)group)))) (r0:R ring)) f1
                        ((hecke_convolution (general_linear_group (k:B
                        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                        (group_carrier((general_linear_group (r:A
                        ring):(A^2^2)group)))) (r0:R ring)) f2 f3) =
                        (hecke_convolution (general_linear_group (k:B
                        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                        (group_carrier((general_linear_group (r:A
                        ring):(A^2^2)group)))) (r0:R ring)) f2
                        ((hecke_convolution (general_linear_group (k:B
                        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                        (group_carrier((general_linear_group (r:A
                        ring):(A^2^2)group)))) (r0:R ring)) f1 f3)`
      (fun th -> W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) th (rand(lhand
          w))))) THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
            (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
            ring):(A^2^2)group))))`; `r0:R ring`; `f1:B^2^2->R`; `f2:B^2^2->R`;
                       `f3:B^2^2->R`] HECKE_CONVOLUTION_ASSOC) THEN
        MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
            (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
            ring):(A^2^2)group))))`; `r0:R ring`; `f2:B^2^2->R`; `f1:B^2^2->R`;
                       `f3:B^2^2->R`] HECKE_CONVOLUTION_ASSOC) THEN
        MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `r0:R ring`;
            `f1:B^2^2->R`;
                       `f2:B^2^2->R`] GL2_LOCAL_HECKE_MUL_COMM) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC;
        ALL_TAC] THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN (FIRST_ASSUM MATCH_MP_TAC) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_ZPOW THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      (W(fun (_,w) -> FIRST_ASSUM(fun th ->
        MP_TAC(PART_MATCH (lhand o rand) th (lhand w))))) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN ASM_REWRITE_TAC[]
           THEN
        (FIRST_ASSUM MATCH_MP_TAC) THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC h5mulc2 THEN ASM_REWRITE_TAC[]]) in
  let h5alg = REWRITE_RULE[IMP_IMP] (RING_RULE
   `!(s:C ring) a b c d g e X.
       a IN ring_carrier s /\ b IN ring_carrier s /\ c IN ring_carrier s /\
       d IN ring_carrier s /\ g IN ring_carrier s /\ e IN ring_carrier s /\
       X IN ring_carrier s
       ==> ring_mul s a (ring_mul s b e) =
           ring_add s X (ring_mul s c (ring_mul s d (ring_mul s g e)))
           ==> X = ring_mul s (ring_sub s (ring_mul s a b)
                                          (ring_mul s c (ring_mul s d g))) e`)
                                              in
  let h5estep = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) (s:C ring) (i:R->C)
      (chi:(B^2^2->R)->C) (Y:int->C) (P:num->C) x y.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
     ring_homomorphism(r0,s) i /\
     (!a. Y a IN ring_carrier s) /\ (!a b. Y(a + b) = ring_mul s (Y a) (Y b)) /\
     (!N. P N IN ring_carrier s) /\
     (!f. f IN (hecke_functions (general_linear_group k) (IMAGE (ring_matrix_map
         h) (group_carrier(general_linear_group r))) r0) ==> chi f IN
         ring_carrier s) /\
     (!f g. f IN (hecke_functions (general_linear_group k) (IMAGE
         (ring_matrix_map h) (group_carrier(general_linear_group r))) r0) /\ g
         IN (hecke_functions (general_linear_group k) (IMAGE (ring_matrix_map h)
         (group_carrier(general_linear_group r))) r0)
            ==> chi(\z. ring_add r0 (f z) (g z)) = ring_add s (chi f) (chi g))
                /\
     (!c f. c IN ring_carrier r0 /\ f IN (hecke_functions (general_linear_group
         k) (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r)))
         r0)
            ==> chi(\z. ring_mul r0 c (f z)) = ring_mul s (i c) (chi f)) /\
     (!mn. FST mn <= SND mn
           ==> chi((hecke_indicator (general_linear_group k) (IMAGE
               (ring_matrix_map h) (group_carrier(general_linear_group r))) r0)
               (group_mul (general_linear_group k)
                    (group_zpow (general_linear_group k) (ring_mat2 (h p)
                        (ring_0 k) (ring_0 k) (ring_1 k)) (FST mn))
                    (group_zpow (general_linear_group k) (ring_mat2 (ring_1 k)
                        (ring_0 k) (ring_0 k) (h p)) (SND mn)))) =
               ring_mul s (Y(FST mn)) (P(num_of_int(SND mn - FST mn)))) /\
     x IN ring_carrier s /\ y IN ring_carrier s /\
     Y(&0) = ring_1 s /\ Y(&1) = y /\ P 0 = ring_1 s /\ P 1 = x /\
     (!N. P(N + 2) =
          ring_sub s (ring_mul s x (P(N + 1)))
            (ring_mul s (i(ring_of_num r0
               (CARD(ring_carrier(quotient_ring r (ideal_generated r {p}))) +
                (if N + 1 = 1 then 1 else 0)))) (ring_mul s y (P N))))
     ==> !N f. f IN (hecke_functions (general_linear_group k) (IMAGE
         (ring_matrix_map h) (group_carrier(general_linear_group r))) r0)
               ==> chi((hecke_convolution (general_linear_group k) (IMAGE
                   (ring_matrix_map h) (group_carrier(general_linear_group r)))
                   r0) ((hecke_indicator (general_linear_group k) (IMAGE
                   (ring_matrix_map h) (group_carrier(general_linear_group r)))
                   r0) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
                   (h p) N))) f) =
                   ring_mul s (P N) (chi f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM(LABEL_TAC "rec") THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM)
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k) /\ ~(ring_1
        k = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
         field];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`; `s:C
        ring`;
      `i:R->C`; `chi:(B^2^2->R)->C`; `Y:int->C`; `P:num->C`] h5zstep) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "zstep") THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`; `s:C
        ring`;
      `i:R->C`; `chi:(B^2^2->R)->C`; `Y:int->C`; `P:num->C`; `x:C`; `y:C`]
          h5tstep) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tstep") THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] h5diag) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
        subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
        THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
         THEN
    SUBGOAL_THEN `!g. g IN group_carrier (general_linear_group (k:B
        ring):(B^2^2)group) ==> (hecke_indicator (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) g IN (hecke_functions (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring))` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON THEN
      EXISTS_TAC `p:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!N. (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
        ((h:A->B) p) N)) IN group_carrier (general_linear_group (k:B
        ring):(B^2^2)group)` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`(general_linear_group (k:B
         ring):(B^2^2)group)`; `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p))`; `N:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!N. ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_pow k
        (h p) (N + 1))
                  IN group_carrier (general_linear_group (k:B
                      ring):(B^2^2)group)` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`(general_linear_group (k:B
         ring):(B^2^2)group)`; `(ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h
         p))`; `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
         ((h:A->B) p) N))`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(hecke_indicator (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) IN
        (hecke_functions (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group)))) (r0:R ring))` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   
    SUBGOAL_THEN `!N. (!f. f IN (hecke_functions (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) ==> (chi:(B^2^2->R)->C) ((hecke_convolution (general_linear_group
        (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) ((hecke_indicator (general_linear_group (k:B ring):(B^2^2)group)
        (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
        (r:A ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 (ring_1 k) (ring_0
        k) (ring_0 k) (ring_pow k ((h:A->B) p) N))) f) = ring_mul (s:C ring)
        ((P:num->C) N) (chi f)) /\
                      (!f. f IN (hecke_functions (general_linear_group (k:B
                          ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                          (group_carrier((general_linear_group (r:A
                          ring):(A^2^2)group)))) (r0:R ring)) ==>
                          (chi:(B^2^2->R)->C) ((hecke_convolution
                          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                          (ring_matrix_map (h:A->B))
                          (group_carrier((general_linear_group (r:A
                          ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
                          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                          (ring_matrix_map (h:A->B))
                          (group_carrier((general_linear_group (r:A
                          ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 (ring_1
                          k) (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B) p) (N +
                          1)))) f) = ring_mul (s:C ring) ((P:num->C) (N + 1))
                          (chi f))`
    (fun th -> MESON_TAC[th]) THEN
    INDUCT_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `f:B^2^2->R` THEN DISCH_TAC THENL
       [SUBGOAL_THEN `ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
           ((h:A->B) p) 0) =
                      group_id (general_linear_group (k:B ring):(B^2^2)group)`
                          SUBST1_TAC THENL
         [ASM_SMT_TAC[GROUP_POW_0]; ALL_TAC] THEN
        MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
            (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
            ring):(A^2^2)group))))`; `r0:R ring`; `f:B^2^2->R`]
            HECKE_CONVOLUTION_LID) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[ADD_CLAUSES] THEN
        MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] RING_POW_1) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `r0:R ring`; `ring_1
            k:B`;
                       `(h:A->B) p`] GL2_HECKE_INDICATOR_DIAG_SWAP) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "tstep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    POP_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "ih0") (LABEL_TAC "ih1")) THEN
    REWRITE_TAC[ADD1; ARITH_RULE `(N + 1) + 1 = N + 2`] THEN
    CONJ_TAC THENL [USE_THEN "ih1" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `f:B^2^2->R` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ring_of_num (r0:R ring) (CARD(ring_carrier(quotient_ring (r:A
        ring) (ideal_generated r {p:A}))) + (if N + 1 = 1 then 1 else 0))) IN
        ring_carrier (r0:R ring) /\ (i:R->C) ((ring_of_num (r0:R ring)
        (CARD(ring_carrier(quotient_ring (r:A ring) (ideal_generated r {p:A})))
        + (if N + 1 = 1 then 1 else 0)))) IN ring_carrier s /\
                  (chi:(B^2^2->R)->C) f IN ring_carrier s /\
                  (hecke_convolution (general_linear_group (k:B
                      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
                      (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 (ring_1 k)
                      (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B) p) N))) f IN
                      (hecke_functions (general_linear_group (k:B
                      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) /\ (hecke_convolution
                      (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
                      (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 (ring_1 k)
                      (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B) p) (N + 1))))
                      f IN (hecke_functions (general_linear_group (k:B
                      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) /\
                  (hecke_convolution (general_linear_group (k:B
                      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
                      (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 (ring_1 k)
                      (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B) p) (N + 2))))
                      f IN (hecke_functions (general_linear_group (k:B
                      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) /\ (hecke_convolution
                      (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
                      (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B)
                      p) (ring_0 k) (ring_0 k) (ring_pow k (h p) (N + 1)))) f IN
                      (hecke_functions (general_linear_group (k:B
                      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) /\
                  (chi:(B^2^2->R)->C) ((hecke_convolution (general_linear_group
                      (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
                      (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 (ring_1 k)
                      (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B) p) (N + 2))))
                      f) IN ring_carrier s`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `!g. g IN group_carrier (general_linear_group (k:B
         ring):(B^2^2)group) ==> (hecke_convolution (general_linear_group (k:B
         ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
         ring)) ((hecke_indicator (general_linear_group (k:B ring):(B^2^2)group)
         (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
         (r:A ring):(A^2^2)group)))) (r0:R ring)) g) (f:B^2^2->R) IN
         (hecke_functions (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
         (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))) (r0:R ring))` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS
           THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[RING_OF_NUM];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_OF_NUM];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(chi:(B^2^2->R)->C) ((hecke_convolution (general_linear_group
        (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) ((hecke_indicator (general_linear_group (k:B ring):(B^2^2)group)
        (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
        (r:A ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B) p) (ring_0
        k) (ring_0 k) (ring_pow k (h p) (N + 1)))) f) =
                  ring_mul (s:C ring) y (ring_mul s ((P:num->C) N) (chi f))`
                      (LABEL_TAC "wf") THENL
     [SUBGOAL_THEN `(ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_pow k (h
         p) (N + 1))) = group_mul (general_linear_group (k:B ring):(B^2^2)group)
         (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) (ring_mat2 (ring_1
         k) (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B) p) N))` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group))))`; `r0:R ring`; `(ring_mat2 ((h:A->B) p) (ring_0
          k) (ring_0 k) (h p))`; `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          (ring_pow k ((h:A->B) p) N))`] HECKE_INDICATOR_CENTRAL_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group))))`; `r0:R ring`; `(hecke_indicator
          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B) p) (ring_0 k)
          (ring_0 k) (h p))`; `(hecke_indicator (general_linear_group (k:B
          ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
          ring)) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
          ((h:A->B) p) N))`; `f:B^2^2->R`]
        HECKE_CONVOLUTION_ASSOC) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
           ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN `(hecke_indicator (general_linear_group (k:B
          ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
          ring)) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) =
          (hecke_indicator (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) (r0:R ring)) (group_zpow (general_linear_group
          (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (h p)) (&1))` SUBST1_TAC THENL
       [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_ZPOW_1 THEN
           ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "zstep" (MP_TAC o SPECL [`&1:int`; `(hecke_convolution
          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 (ring_1 k) (ring_0 k)
          (ring_0 k) (ring_pow k ((h:A->B) p) N))) (f:B^2^2->R)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ih0" (MP_TAC o SPEC `f:B^2^2->R`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(chi:(B^2^2->R)->C) ((hecke_convolution (general_linear_group
        (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) ((hecke_convolution (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) ((hecke_indicator (general_linear_group (k:B ring):(B^2^2)group)
        (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
        (r:A ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B) p) (ring_0
        k) (ring_0 k) (ring_1 k))) ((hecke_indicator (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B)
        p) (N + 1))))) f) =
                  ring_mul (s:C ring) x (ring_mul s ((P:num->C) (N + 1)) (chi
                      f))` (LABEL_TAC "way1") THENL
     [MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
         (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group))))`; `r0:R ring`; `(hecke_indicator
         (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
         (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B) p) (ring_0 k)
         (ring_0 k) (ring_1 k))`; `(hecke_indicator (general_linear_group (k:B
         ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
         ring)) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
         ((h:A->B) p) (N + 1)))`; `f:B^2^2->R`]
        HECKE_CONVOLUTION_ASSOC) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "tstep" (MP_TAC o SPEC `(hecke_convolution (general_linear_group
          (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
          ring)) ((hecke_indicator (general_linear_group (k:B
          ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
          ring)) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
          ((h:A->B) p) (N + 1)))) (f:B^2^2->R)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ih1" (MP_TAC o SPEC `f:B^2^2->R`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN REFL_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`; `N +
        1`]
      GL2_HECKE_INDICATOR_DIAG_PI_MUL_DIAG_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `(N + 1) + 1 = N + 2`] THEN DISCH_THEN(LABEL_TAC
        "dp") THEN
    SUBGOAL_THEN `(chi:(B^2^2->R)->C) ((hecke_convolution (general_linear_group
        (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) ((hecke_convolution (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) ((hecke_indicator (general_linear_group (k:B ring):(B^2^2)group)
        (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
        (r:A ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B) p) (ring_0
        k) (ring_0 k) (ring_1 k))) ((hecke_indicator (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B)
        p) (N + 1))))) f) =
                  ring_add (s:C ring) (chi((hecke_convolution
                      (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
                      (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 (ring_1 k)
                      (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B) p) (N + 2))))
                      f))
                    (ring_mul s ((i:R->C) ((ring_of_num (r0:R ring)
                        (CARD(ring_carrier(quotient_ring (r:A ring)
                        (ideal_generated r {p:A}))) + (if N + 1 = 1 then 1 else
                        0))))) (ring_mul s y (ring_mul s ((P:num->C) N) (chi
                        f))))`
    (LABEL_TAC "way2") THENL
     [USE_THEN "dp" SUBST1_TAC THEN
      W(fun (_,w) -> let t = lhand(rand(lhand w)) in let v,bd = dest_abs t in
        MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
            (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
            ring):(A^2^2)group))))`; `r0:R ring`; mk_abs(v,rand(rator bd));
            mk_abs(v,rand bd);
                       `f:B^2^2->R`] HECKE_CONVOLUTION_LADD)) THEN
      REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC HECKE_FUNCTIONS_MUL THEN REWRITE_TAC[RING_OF_NUM; ETA_AX]
              THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group))))`; `r0:R ring`; `(ring_of_num (r0:R ring)
          (CARD(ring_carrier(quotient_ring (r:A ring) (ideal_generated r
          {p:A}))) + (if N + 1 = 1 then 1 else 0)))`; `(hecke_indicator
          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B) p) (ring_0 k)
          (ring_0 k) (ring_pow k (h p) (N + 1)))`; `f:B^2^2->R`]
        HECKE_CONVOLUTION_LMUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM] THEN FIRST_ASSUM MATCH_MP_TAC THEN
           ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN BETA_TAC] THEN
      W(fun (_,w) -> let t = rand(lhand w) in let v,bd = dest_abs t in
        FIRST_ASSUM(MP_TAC o SPECL [mk_abs(v,rand(rator bd)); mk_abs(v,rand
            bd)])) THEN
      REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          MATCH_MP_TAC HECKE_FUNCTIONS_MUL THEN ASM_REWRITE_TAC[RING_OF_NUM;
              ETA_AX]];
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `(chi:(B^2^2->R)->C) (\x. ring_mul (r0:R ring) ((ring_of_num
          (r0:R ring) (CARD(ring_carrier(quotient_ring (r:A ring)
          (ideal_generated r {p:A}))) + (if N + 1 = 1 then 1 else 0))))
          ((hecke_convolution (general_linear_group (k:B ring):(B^2^2)group)
          (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
          (r:A ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B) p) (ring_0 k)
          (ring_0 k) (ring_pow k (h p) (N + 1)))) f x)) =
                    ring_mul (s:C ring) ((i:R->C) ((ring_of_num (r0:R ring)
                        (CARD(ring_carrier(quotient_ring (r:A ring)
                        (ideal_generated r {p:A}))) + (if N + 1 = 1 then 1 else
                        0))))) (chi((hecke_convolution (general_linear_group
                        (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
                        (h:A->B)) (group_carrier((general_linear_group (r:A
                        ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
                        (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                        (ring_matrix_map (h:A->B))
                        (group_carrier((general_linear_group (r:A
                        ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B)
                        p) (ring_0 k) (ring_0 k) (ring_pow k (h p) (N + 1))))
                        f))` SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM]; ALL_TAC]
           THEN
      USE_THEN "wf" SUBST1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    USE_THEN "rec" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC h5alg THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    REMOVE_THEN "way1" (fun th1 -> REMOVE_THEN "way2" (fun th2 ->
      ACCEPT_TAC(TRANS (SYM th1) th2)))) in
  let h5mstep = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) (s:C ring) (i:R->C)
      (chi:(B^2^2->R)->C) (Y:int->C) (P:num->C) x y.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
     ring_homomorphism(r0,s) i /\
     (!a. Y a IN ring_carrier s) /\ (!a b. Y(a + b) = ring_mul s (Y a) (Y b)) /\
     (!N. P N IN ring_carrier s) /\
     (!f. f IN (hecke_functions (general_linear_group k) (IMAGE (ring_matrix_map
         h) (group_carrier(general_linear_group r))) r0) ==> chi f IN
         ring_carrier s) /\
     (!f g. f IN (hecke_functions (general_linear_group k) (IMAGE
         (ring_matrix_map h) (group_carrier(general_linear_group r))) r0) /\ g
         IN (hecke_functions (general_linear_group k) (IMAGE (ring_matrix_map h)
         (group_carrier(general_linear_group r))) r0)
            ==> chi(\z. ring_add r0 (f z) (g z)) = ring_add s (chi f) (chi g))
                /\
     (!c f. c IN ring_carrier r0 /\ f IN (hecke_functions (general_linear_group
         k) (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r)))
         r0)
            ==> chi(\z. ring_mul r0 c (f z)) = ring_mul s (i c) (chi f)) /\
     (!mn. FST mn <= SND mn
           ==> chi((hecke_indicator (general_linear_group k) (IMAGE
               (ring_matrix_map h) (group_carrier(general_linear_group r))) r0)
               (group_mul (general_linear_group k)
                    (group_zpow (general_linear_group k) (ring_mat2 (h p)
                        (ring_0 k) (ring_0 k) (ring_1 k)) (FST mn))
                    (group_zpow (general_linear_group k) (ring_mat2 (ring_1 k)
                        (ring_0 k) (ring_0 k) (h p)) (SND mn)))) =
               ring_mul s (Y(FST mn)) (P(num_of_int(SND mn - FST mn)))) /\
     x IN ring_carrier s /\ y IN ring_carrier s /\
     Y(&0) = ring_1 s /\ Y(&1) = y /\ P 0 = ring_1 s /\ P 1 = x /\
     (!N. P(N + 2) =
          ring_sub s (ring_mul s x (P(N + 1)))
            (ring_mul s (i(ring_of_num r0
               (CARD(ring_carrier(quotient_ring r (ideal_generated r {p}))) +
                (if N + 1 = 1 then 1 else 0)))) (ring_mul s y (P N))))
     ==> !g. g IN (hecke_functions (general_linear_group k) (IMAGE
         (ring_matrix_map h) (group_carrier(general_linear_group r))) r0)
             ==> !f. f IN (hecke_functions (general_linear_group k) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group r)))
                 r0) ==> chi((hecke_convolution (general_linear_group k) (IMAGE
                 (ring_matrix_map h) (group_carrier(general_linear_group r)))
                 r0) f g) = ring_mul s (chi f) (chi g)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM)
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k) /\ ~(ring_1
        k = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
         field];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`; `s:C
        ring`;
      `i:R->C`; `chi:(B^2^2->R)->C`; `Y:int->C`; `P:num->C`] h5zstep) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "zstep") THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`; `s:C
        ring`;
      `i:R->C`; `chi:(B^2^2->R)->C`; `Y:int->C`; `P:num->C`; `x:C`; `y:C`]
          h5estep) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "estep") THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] h5diag) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
        subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
        THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
         THEN
    SUBGOAL_THEN `!g. g IN group_carrier (general_linear_group (k:B
        ring):(B^2^2)group) ==> (hecke_indicator (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) g IN (hecke_functions (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring))` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON THEN
      EXISTS_TAC `p:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!N. (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
        ((h:A->B) p) N)) IN group_carrier (general_linear_group (k:B
        ring):(B^2^2)group)` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`(general_linear_group (k:B
         ring):(B^2^2)group)`; `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p))`; `N:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!N. ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_pow k
        (h p) (N + 1))
                  IN group_carrier (general_linear_group (k:B
                      ring):(B^2^2)group)` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`(general_linear_group (k:B
         ring):(B^2^2)group)`; `(ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h
         p))`; `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
         ((h:A->B) p) N))`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(hecke_indicator (general_linear_group (k:B
        ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) IN
        (hecke_functions (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group)))) (r0:R ring))` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!m N. (chi:(B^2^2->R)->C) ((hecke_indicator
        (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
        (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group)))) (r0:R ring)) (group_mul (general_linear_group
        (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p))
        m) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k ((h:A->B) p)
        N)))) =
                        ring_mul (s:C ring) ((Y:int->C) m) ((P:num->C) N)`
                            ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`m:int`; `N:num`] THEN
      FIRST_ASSUM(MP_TAC o SPEC `(m,m + &N):int#int`) THEN
      REWRITE_TAC[FST; SND; INT_LE_ADDR; INT_POS; NUM_OF_INT_OF_NUM;
                  INT_ARITH `(m + &N) - m:int = &N`] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`;
          `(ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))`;
          `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))`; `m:int`;
          `m + &N:int`] h5factor) THEN
      ASM_REWRITE_TAC[INT_ARITH `(m + &N) - m:int = &N`; GROUP_ZPOW_POW] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `g:B^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
      `s:C ring`; `i:R->C`; `\f. (chi:(B^2^2->R)->C) ((hecke_convolution
          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) (r0:R ring)) f (g:B^2^2->R))`;
      `\f. ring_mul (s:C ring) ((chi:(B^2^2->R)->C) f) (chi (g:B^2^2->R))`]
          h5gl2ext) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `f:B^2^2->R` THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
            ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`f1:B^2^2->R`; `f2:B^2^2->R`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
           (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
           ring):(A^2^2)group))))`; `r0:R ring`; `f1:B^2^2->R`; `f2:B^2^2->R`;
           `g:B^2^2->R`]
          HECKE_CONVOLUTION_LADD) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
            ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `(chi:(B^2^2->R)->C) (\z. ring_add (r0:R ring) ((f1:B^2^2->R) z)
             ((f2:B^2^2->R) z)) =
          ring_add (s:C ring) (chi f1) (chi f2)` SUBST1_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC RING_ADD_RDISTRIB THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`c:R`; `f1:B^2^2->R`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:R->C) c IN ring_carrier s /\ (chi:(B^2^2->R)->C) f1 IN
          ring_carrier s /\
                    chi (g:B^2^2->R) IN ring_carrier s` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
           (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
           ring):(A^2^2)group))))`; `r0:R ring`; `c:R`; `f1:B^2^2->R`;
           `g:B^2^2->R`]
          HECKE_CONVOLUTION_LMUL) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
            ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `(chi:(B^2^2->R)->C) (\z. ring_mul (r0:R ring) (c:R) ((f1:B^2^2->R) z))
             =
          ring_mul (s:C ring) ((i:R->C) c) (chi f1)` SUBST1_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
            ASM_REWRITE_TAC[]];
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN DISCH_TAC THEN
      SUBGOAL_THEN `?N. n:int = m + &N` (X_CHOOSE_THEN `N:num` SUBST_ALL_TAC)
          THENL
       [EXISTS_TAC `num_of_int(n - m)` THEN
        MP_TAC(SPEC `n - m:int` INT_OF_NUM_OF_INT) THEN
        ASM_REWRITE_TAC[INT_SUB_LE] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`;
          `(ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))`;
          `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))`; `m:int`;
          `m + &N:int`] h5factor) THEN
      ASM_REWRITE_TAC[INT_ARITH `(m + &N) - m:int = &N`; GROUP_ZPOW_POW] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group))))`; `r0:R ring`; `group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (h p)) (m:int)`; `(ring_mat2 (ring_1 k) (ring_0
          k) (ring_0 k) (ring_pow k ((h:A->B) p) N))`]
        HECKE_INDICATOR_CENTRAL_MUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_ZPOW THEN ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN
          ASM_REWRITE_TAC[] THEN (FIRST_X_ASSUM MATCH_MP_TAC) THEN
              ASM_REWRITE_TAC[]];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group))))`; `r0:R ring`; `(hecke_indicator
          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) (r0:R ring)) (group_zpow (general_linear_group
          (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (h p)) (m:int))`; `(hecke_indicator (general_linear_group (k:B
          ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
          ring)) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k
          ((h:A->B) p) N))`;
                     `g:B^2^2->R`] HECKE_CONVOLUTION_ASSOC) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
           ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC GROUP_ZPOW THEN ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "zstep" (MP_TAC o SPECL [`m:int`; `(hecke_convolution
          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) (r0:R ring)) ((hecke_indicator
          (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 (ring_1 k) (ring_0 k)
          (ring_0 k) (ring_pow k ((h:A->B) p) N))) (g:B^2^2->R)`]) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN ASM_REWRITE_TAC[]
           THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "estep" (MP_TAC o SPECL [`N:num`; `g:B^2^2->R`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) (s:C ring) (i:R->C)
   x y.
    DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
    FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
    ring_homomorphism(r0,s) i /\ x IN ring_carrier s /\ ring_unit s y
    ==> (?chi:(B^2^2->R)->C.
          (!f. f IN hecke_functions (general_linear_group k)
                      (IMAGE (ring_matrix_map h)
                             (group_carrier(general_linear_group r))) r0
               ==> chi f IN ring_carrier s) /\
          (!f g. f IN hecke_functions (general_linear_group k)
                        (IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group r))) r0 /\
                 g IN hecke_functions (general_linear_group k)
                        (IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group r))) r0
                 ==> chi(\z. ring_add r0 (f z) (g z)) =
                     ring_add s (chi f) (chi g) /\
                     chi(hecke_convolution (general_linear_group k)
                           (IMAGE (ring_matrix_map h)
                                  (group_carrier(general_linear_group r)))
                           r0 f g) =
                     ring_mul s (chi f) (chi g)) /\
          (!c f. c IN ring_carrier r0 /\
                 f IN hecke_functions (general_linear_group k)
                        (IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group r))) r0
                 ==> chi(\z. ring_mul r0 c (f z)) =
                     ring_mul s (i c) (chi f)) /\
          chi(hecke_indicator (general_linear_group k)
                (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group r))) r0
                (group_id(general_linear_group k))) = ring_1 s /\
          chi(hecke_indicator (general_linear_group k)
                (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group r))) r0
                (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))) = x /\
          chi(hecke_indicator (general_linear_group k)
                (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group r))) r0
                (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))) = y) /\
        (!chi1 chi2:(B^2^2->R)->C.
          (!f. f IN hecke_functions (general_linear_group k)
                      (IMAGE (ring_matrix_map h)
                             (group_carrier(general_linear_group r))) r0
               ==> chi1 f IN ring_carrier s /\ chi2 f IN ring_carrier s) /\
          (!f g. f IN hecke_functions (general_linear_group k)
                        (IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group r))) r0 /\
                 g IN hecke_functions (general_linear_group k)
                        (IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group r))) r0
                 ==> chi1(\z. ring_add r0 (f z) (g z)) =
                     ring_add s (chi1 f) (chi1 g) /\
                     chi2(\z. ring_add r0 (f z) (g z)) =
                     ring_add s (chi2 f) (chi2 g) /\
                     chi1(hecke_convolution (general_linear_group k)
                            (IMAGE (ring_matrix_map h)
                                   (group_carrier(general_linear_group r)))
                            r0 f g) =
                     ring_mul s (chi1 f) (chi1 g) /\
                     chi2(hecke_convolution (general_linear_group k)
                            (IMAGE (ring_matrix_map h)
                                   (group_carrier(general_linear_group r)))
                            r0 f g) =
                     ring_mul s (chi2 f) (chi2 g)) /\
          (!c f. c IN ring_carrier r0 /\
                 f IN hecke_functions (general_linear_group k)
                        (IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group r))) r0
                 ==> chi1(\z. ring_mul r0 c (f z)) =
                     ring_mul s (i c) (chi1 f) /\
                     chi2(\z. ring_mul r0 c (f z)) =
                     ring_mul s (i c) (chi2 f)) /\
          chi1(hecke_indicator (general_linear_group k)
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r))) r0
                 (group_id(general_linear_group k))) = ring_1 s /\
          chi2(hecke_indicator (general_linear_group k)
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r))) r0
                 (group_id(general_linear_group k))) = ring_1 s /\
          chi1(hecke_indicator (general_linear_group k)
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r))) r0
                 (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))) =
          chi2(hecke_indicator (general_linear_group k)
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r))) r0
                 (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))) /\
          chi1(hecke_indicator (general_linear_group k)
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r))) r0
                 (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))) =
          chi2(hecke_indicator (general_linear_group k)
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r))) r0
                 (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)))
          ==> !f. f IN hecke_functions (general_linear_group k)
                         (IMAGE (ring_matrix_map h)
                                (group_carrier(general_linear_group r))) r0
                  ==> chi1 f = chi2 f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ALL_TAC; MP_TAC(SPEC_ALL h5uniq) THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`s:C ring`; `y:C`] h5y) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`s:C ring`; `x:C`; `y:C`;
      `\N. (i:R->C) (ring_of_num (r0:R ring) (CARD(ring_carrier(quotient_ring
          (r:A ring) (ideal_generated r {p:A}))) + (if N + 1 = 1 then 1 else
          0)))`] h5rec)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
         ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_OF_NUM];
      DISCH_THEN(X_CHOOSE_THEN `P:num->C` STRIP_ASSUME_TAC)] THEN
    MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R
        ring`; `s:C ring`; `i:R->C`;
      `\mn:int#int. ring_mul (s:C ring) (group_zpow (unit_group s) (y:C) (FST
          mn))
                     ((P:num->C) (num_of_int(SND mn - FST mn)))`] h5chi)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC RING_MUL THEN
         ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `chi:(B^2^2->R)->C` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`; `s:C
        ring`; `i:R->C`;
      `chi:(B^2^2->R)->C`; `group_zpow (unit_group (s:C ring)) (y:C)`;
          `P:num->C`; `x:C`; `y:C`]
      h5mstep) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mstep") THEN
    SUBGOAL_THEN `(chi:(B^2^2->R)->C) ((hecke_indicator (general_linear_group
        (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
        ring)) (group_id (general_linear_group (k:B ring):(B^2^2)group))) =
        ring_1 (s:C ring) /\
                  (chi:(B^2^2->R)->C) ((hecke_indicator (general_linear_group
                      (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B)
                      p) (ring_0 k) (ring_0 k) (ring_1 k))) = (x:C) /\
                      (chi:(B^2^2->R)->C) ((hecke_indicator
                      (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))) (r0:R ring)) (ring_mat2 ((h:A->B)
                      p) (ring_0 k) (ring_0 k) (h p))) = (y:C)` STRIP_ASSUME_TAC
                      THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`]
         h5tps) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM(fun th -> MP_TAC(SPEC `(&0,&0):int#int` th) THEN
        MP_TAC(SPEC `(&0,&1):int#int` th) THEN MP_TAC(SPEC `(&1,&1):int#int`
            th)) THEN
      REWRITE_TAC[FST; SND; INT_LE_REFL; INT_POS; INT_SUB_REFL; INT_SUB_RZERO;
                  NUM_OF_INT_OF_NUM] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul (s:C ring) (ring_1 s) (ring_1 s) = ring_1 s /\
                    ring_mul s (ring_1 s) x = x /\ ring_mul s y (ring_1 s) = y`
      (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC RING_MUL_LID) THEN
        TRY(MATCH_MP_TAC RING_MUL_RID) THEN ASM_REWRITE_TAC[RING_1];
        ALL_TAC] THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `chi:(B^2^2->R)->C` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM
        ACCEPT_TAC) THEN
   
    MAP_EVERY X_GEN_TAC [`f:B^2^2->R`; `g:B^2^2->R`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "mstep" (MP_TAC o SPEC `g:B^2^2->R`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `f:B^2^2->R`)]
          THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The Satake transform of the local Hecke algebra.                          *)
(* ------------------------------------------------------------------------- *)

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_DIAG_FACTS = prove
 (`!(k:B ring) a.
     field k /\ a IN ring_carrier k /\ ~(a = ring_0 k)
     ==> ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k) /\
         ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) a IN
           group_carrier(general_linear_group k) /\
         ring_mat2 a (ring_0 k) (ring_0 k) a IN
           group_carrier(general_linear_group k) /\
         group_mul (general_linear_group k)
           (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k))
           (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) a) =
         ring_mat2 a (ring_0 k) (ring_0 k) a /\
         group_mul (general_linear_group k)
           (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) a)
           (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)) =
         ring_mat2 a (ring_0 k) (ring_0 k) a /\
         (!N. group_pow (general_linear_group k)
                (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) a) N =
              ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_pow k a N)) /\
         (!N. group_mul (general_linear_group k)
                (ring_mat2 a (ring_0 k) (ring_0 k) a)
                (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                           (ring_pow k a N)) =
              ring_mat2 a (ring_0 k) (ring_0 k) (ring_pow k a (N + 1))) /\
         (!x. x IN group_carrier(general_linear_group k)
              ==> group_mul (general_linear_group k)
                    (ring_mat2 a (ring_0 k) (ring_0 k) a) x =
                  group_mul (general_linear_group k) x
                    (ring_mat2 a (ring_0 k) (ring_0 k) a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (k:B ring) a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k a (ring_1 k) = a /\ ring_mul k (ring_1 k) a = a /\
    ring_mul k (ring_0 k) (ring_0 k) = ring_0 k /\
    ring_sub k a (ring_0 k) = a /\
    ring_sub k (ring_mul k a a) (ring_0 k) = ring_mul (k:B ring) a a`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LID; RING_MUL_LZERO; RING_0;
                 RING_SUB_RZERO; RING_MUL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1];
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1];
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                 RING_UNIT_MUL];
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN LOCALGL2_MAT2_MUL_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN LOCALGL2_MAT2_MUL_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
    INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
                    ring_pow] THEN
    LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
    GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; GSYM ADD1; ring_pow] THEN
    LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
    ONCE_REWRITE_TAC[FORALL_RING_MAT2] THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a1:B`; `b1:B`; `c1:B`; `d1:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC]);;

(* A helper for the Satake transform.                                        *)
let GL2_LEFT_COSET_SELECT = prove
 (`!(G:A group) u c.
        u subgroup_of G /\
        c IN {left_coset G y u | y | y IN group_carrier G}
        ==> (@y. y IN c) IN group_carrier G /\
            c = left_coset G (@y. y IN c) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(@z:A. z IN left_coset G y u) IN left_coset G y u`
  MP_TAC THENL
   [CONV_TAC SELECT_CONV THEN EXISTS_TAC `y:A` THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  SPEC_TAC(`@z:A. z IN left_coset G y u`,`z:A`) THEN
  X_GEN_TAC `z:A` THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM LEFT_COSET_AS_IMAGE] THEN
  ASM_SIMP_TAC[GROUP_MUL; LEFT_COSET_EQ; GROUP_INV; GROUP_MUL_ASSOC;
               GROUP_MUL_LINV; GROUP_MUL_LID]);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_DIAG_POW_NAT =
  let xpow_mat = prove
   (`!(k:B ring) x n.
       x IN ring_carrier k
       ==> group_pow (general_linear_group k)
             (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) n =
           ring_mat2 (ring_pow k x n) (ring_0 k) (ring_0 k) (ring_1 k)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
                    ring_pow] THEN
    LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC) in
  prove
  (`!(k:B ring) x.
     field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
     ==> (!a b. group_mul (general_linear_group k)
                 (group_zpow (general_linear_group k)
                   (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) (&a))
                 (group_zpow (general_linear_group k)
                   (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) (&b)) =
                ring_mat2 (ring_pow k x a) (ring_0 k) (ring_0 k)
                          (ring_pow k x b)) /\
         (!m n N.
            group_mul (general_linear_group k)
             (group_zpow (general_linear_group k)
               (ring_mat2 x (ring_0 k) (ring_0 k) x) (&N))
             (group_mul (general_linear_group k)
               (group_zpow (general_linear_group k)
                 (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) m)
               (group_zpow (general_linear_group k)
                 (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) n)) =
            group_mul (general_linear_group k)
             (group_zpow (general_linear_group k)
               (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) (m + &N))
             (group_zpow (general_linear_group k)
               (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) (n + &N)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `x:B`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ZPOW_POW] THEN
    ASM_SIMP_TAC[xpow_mat] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `n + &N:int = &N + n` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group (k:B ring):(B^2^2)group)
     (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (x:B) (ring_0
         k) (ring_0 k) (ring_1 k)) m) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (x:B) (ring_0 k) (ring_0 k) (ring_1 k))
         (&N)))
     (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
         (ring_0 k) (ring_0 k) (x:B)) (&N)) (group_zpow (general_linear_group
         (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         (x:B)) n)) =
    group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (x:B) (ring_0
        k) (ring_0 k) (ring_1 k)) m)
     (group_mul (general_linear_group (k:B ring):(B^2^2)group)
       (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
           (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (x:B)
           (ring_0 k) (ring_0 k) (ring_1 k)) (&N)) (group_zpow
           (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
           (ring_0 k) (ring_0 k) (x:B)) (&N)))
       (group_zpow (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
           (ring_1 k) (ring_0 k) (ring_0 k) (x:B)) n))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (x:B) (ring_0
       k) (ring_0 k) (ring_1 k)) (&N)) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (x:B))
       (&N)) =
    group_zpow (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (x:B)
        (ring_0 k) (ring_0 k) x) (&N)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(ring_mat2 (x:B) (ring_0 k) (ring_0 k) x) = group_mul
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (x:B) (ring_0
       k) (ring_0 k) (ring_1 k)) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
       (x:B))` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ZPOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `x:B`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (x:B) (ring_0
       k) (ring_0 k) x) (&N)) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 (x:B) (ring_0 k) (ring_0 k) (ring_1 k)) m)
       =
    group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (x:B) (ring_0
        k) (ring_0 k) (ring_1 k)) m) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 (x:B) (ring_0 k) (ring_0 k) x) (&N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW]);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_IWASAWA_UNIQUE =
  let nzG = prove
   (`!(k:B ring) z. z IN ring_carrier k
       ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RZERO;
             RING_SUB_RZERO; RING_MUL_LID; RING_UNIT_1]) in
  let nat_uniq = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) w w' a b a' b' v11 v12 v21 v22.
       DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
       w IN ring_carrier k /\ w' IN ring_carrier k /\
       ring_mat2 v11 v12 v21 v22 IN group_carrier(general_linear_group r) /\
       ring_matrix_mul k
        (ring_matrix_mul k (ring_mat2 (ring_1 k) w (ring_0 k) (ring_1 k))
          (ring_mat2 (ring_pow k (h p) a) (ring_0 k) (ring_0 k)
                     (ring_pow k (h p) b)))
        (ring_matrix_map h (ring_mat2 v11 v12 v21 v22)) =
       ring_matrix_mul k (ring_mat2 (ring_1 k) w' (ring_0 k) (ring_1 k))
        (ring_mat2 (ring_pow k (h p) a') (ring_0 k) (ring_0 k)
                   (ring_pow k (h p) b'))
       ==> a = a' /\ b = b'`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MATRIX_MAP_MAT2; IMP_CONJ]
        THEN
    REPLICATE_TAC 10 DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism])
        THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ring_unit k (h p)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    LOCALGL2_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_MUL_LID; RING_MUL_RID; RING_POW;
                 RING_MUL; RING_ADD; RING_0; RING_1] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_pow k ((h:A->B) p) b = ring_0 k)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`; `b:num`] RING_UNIT_POW) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) v21 = ring_0 k` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `ring_pow k ((h:A->B) p) b`; `(h:A->B) v21`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `v21:A = ring_0 r` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `v21:A`]
        RING_MONOMORPHISM_EQ_0) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `(h:A->B) (ring_0 r) = ring_0 k`]) THEN
    RULE_ASSUM_TAC(fun th -> if is_eq(concl th) || is_comb(concl th) &&
        fst(strip_comb(concl th)) = `ring_unit:A ring->A->bool` then
        SIMP_RULE[RING_MUL_RZERO; RING_SUB_RZERO; RING_ADD_RZERO;
      RING_MUL; RING_POW; ASSUME `(w:B) IN ring_carrier k`; ASSUME `(w':B) IN
          ring_carrier k`;
      ASSUME `(h:A->B) p IN ring_carrier k`; ASSUME `(v12:A) IN ring_carrier r`;
      ASSUME `(v11:A) IN ring_carrier r`; ASSUME `(v22:A) IN ring_carrier r`;
      ASSUME `!x:A. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`] th
          else th) THEN
    SUBGOAL_THEN `ring_unit r (v11:A) /\ ring_unit r (v22:A)` STRIP_ASSUME_TAC
        THENL
     [MP_TAC(ISPECL [`r:A ring`; `v11:A`; `v22:A`] RING_UNIT_MUL_EQ) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r (ring_pow r p a) (v11:A) = ring_pow r p a' /\
      ring_mul r (ring_pow r p b) (v22:A) = ring_pow r p b'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_MUL; ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_POW];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM LE_ANTISYM] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `p:A`; `a:num`; `a':num`; `v11:A`; `ring_1
         r:A`;
                     `ring_1 r:A`] RING_IRREDUCIBLE_POW_UNIT_LE);
      MP_TAC(ISPECL [`r:A ring`; `p:A`; `a':num`; `a:num`; `ring_1 r:A`;
          `v11:A`;
                     `ring_1 r:A`] RING_IRREDUCIBLE_POW_UNIT_LE);
      MP_TAC(ISPECL [`r:A ring`; `p:A`; `b:num`; `b':num`; `v22:A`; `ring_1
          r:A`;
                     `ring_1 r:A`] RING_IRREDUCIBLE_POW_UNIT_LE);
      MP_TAC(ISPECL [`r:A ring`; `p:A`; `b':num`; `b:num`; `ring_1 r:A`;
          `v22:A`;
                     `ring_1 r:A`] RING_IRREDUCIBLE_POW_UNIT_LE)] THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_1; RING_MUL_RID; RING_MUL; RING_POW]) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) z z' m n m' n'.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     z IN ring_carrier k /\ z' IN ring_carrier k /\
     (left_coset (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
         (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
         (z) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
         ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (n)))))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))) =
         (left_coset (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
         (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
         (z') (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
         ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (m')) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (n')))))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))))
     ==> m = m' /\ n = n'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM)
      THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ring_unit k (h p) /\ ~(h p =
      ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
      subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
      THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  ABBREV_TAC `N = num_of_int(abs m + abs n + abs m' + abs n')` THEN
  SUBGOAL_THEN `&N:int = abs m + abs n + abs m' + abs n'` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `a = num_of_int(m + &N)` THEN ABBREV_TAC `b = num_of_int(n + &N)`
      THEN
  ABBREV_TAC `a' = num_of_int(m' + &N)` THEN ABBREV_TAC `b' = num_of_int(n' +
      &N)` THEN
  SUBGOAL_THEN `m + &N:int = &a /\ n + &N:int = &b /\ m' + &N:int = &a' /\
                n' + &N:int = &b'` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"; "a'"; "b'"] THEN REPEAT CONJ_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
        ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `&N:int = abs m + abs n + abs m' + abs n'`)) THEN
  SUBGOAL_THEN
   `(group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (h p)) (&N)) ((group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
       k)) (m)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n))))) =
    (ring_mat2 (ring_pow k ((h:A->B) p) a) (ring_0 k) (ring_0 k) (ring_pow k (h
        p) b)) /\
    (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
        (ring_0 k) (ring_0 k) (h p)) (&N)) ((group_mul (general_linear_group
        (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
        (ring_1 k)) (m')) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (n'))))) =
    (ring_mat2 (ring_pow k ((h:A->B) p) a') (ring_0 k) (ring_0 k) (ring_pow k (h
        p) b'))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_POW_NAT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(left_coset (general_linear_group (k:B ring):(B^2^2)group)
      ((group_mul (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
      (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group
      (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
      ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
      k)) (m)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))))) (IMAGE
      (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
      ring):(A^2^2)group))))) = (left_coset (general_linear_group (k:B
      ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
      ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
      ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
      (ring_0 k) (ring_0 k) (ring_1 k)) (m')) (group_zpow (general_linear_group
      (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
      ((h:A->B) p)) (n')))))) (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))))` THEN
  SUBGOAL_THEN `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
      ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
      (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
      (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow (general_linear_group
      (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
      ((h:A->B) p)) (n))))) IN group_carrier (general_linear_group (k:B
      ring):(B^2^2)group) /\
                (group_mul (general_linear_group (k:B ring):(B^2^2)group)
                    ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                    ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                    (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                    (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                    (m')) (group_zpow (general_linear_group (k:B
                    ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0
                    k) ((h:A->B) p)) (n'))))) IN group_carrier
                    (general_linear_group (k:B ring):(B^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[nzG] THEN
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN MATCH_MP_TAC GROUP_ZPOW THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LEFT_COSET_EQ_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B^2^2` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
      "ueq"))) THEN
  SUBGOAL_THEN `?v:A^2^2. v IN group_carrier(general_linear_group r) /\
                          (u:B^2^2) = ring_matrix_map (h:A->B) v`
                              STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(u:B^2^2) IN (IMAGE (ring_matrix_map (h:A->B))
       (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))` THEN
       REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v:A^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier k
        ==> (group_mul (general_linear_group (k:B ring):(B^2^2)group)
            (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
            (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) (&N))
            ((ring_mat2 (ring_1 k) (w) (ring_0 k) (ring_1 k)))) =
            (group_mul (general_linear_group (k:B ring):(B^2^2)group)
                ((ring_mat2 (ring_1 k) (w) (ring_0 k) (ring_1 k))) (group_zpow
                (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) (&N)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN
    ASM_SIMP_TAC[nzG] THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
        ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_SIMP_TAC[nzG];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:B^2^2) IN group_carrier (general_linear_group (k:B
      ring):(B^2^2)group)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (h p)) (&N)) ((group_mul (general_linear_group (k:B
       ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
       ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (ring_1 k)) (m')) (group_zpow (general_linear_group
       (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
       ((h:A->B) p)) (n'))))))) =
    (group_mul (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
        (ring_1 k) (z') (ring_0 k) (ring_1 k))) ((group_mul
        (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
        (ring_0 k) (ring_0 k) (h p)) (&N)) ((group_mul (general_linear_group
        (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
        (ring_1 k)) (m')) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (n'))))))) /\
    (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
        (ring_0 k) (ring_0 k) (h p)) (&N)) ((group_mul (general_linear_group
        (k:B ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
        ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k)))
        ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
        (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow (general_linear_group
        (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (n)))))) (u)))) =
    (group_mul (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
        (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
        (z) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
        ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p))
        (&N)) ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
        (group_zpow (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
        ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
        (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))))))) (u))`
  MP_TAC THENL
   [CONJ_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_ZPOW; nzG] THEN
    REPEAT AP_THM_TAC THEN REPEAT AP_TERM_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ueq" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> MP_TAC(TRANS (SYM(CONJUNCT1 th)) (CONJUNCT2 th))) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `z:B`; `z':B`;
                 `a:num`; `b:num`; `a':num`; `b':num`; `(v:A^2^2)$1$1`;
                 `(v:A^2^2)$1$2`; `(v:A^2^2)$2$1`; `(v:A^2^2)$2$2`] nat_uniq)
                     THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o AP_TERM `int_of_num`)) THEN
  ASM_INT_ARITH_TAC);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_IWASAWA_EXISTS =
  let nzG = prove
   (`!(k:B ring) z. z IN ring_carrier k
       ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RZERO;
             RING_SUB_RZERO; RING_MUL_LID; RING_UNIT_1]) in
  let grp = prove
   (`!G (y:A) t w12 w3 c.
       y IN group_carrier G /\ t IN group_carrier G /\
       w12 IN group_carrier G /\ w3 IN group_carrier G /\
       c IN group_carrier G /\ group_mul G y c = group_mul G c y /\
       group_mul G y (group_mul G c w3) = group_mul G (group_mul G c t) w12
       ==> y = group_mul G t (group_mul G w12 (group_inv G w3))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `y = group_mul G (group_mul G y w3) (group_inv G (w3:A))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G y w3 = group_mul G t (w12:A)` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `c:A`; `group_mul G y w3:A`;
                     `group_mul G t w12:A`] GROUP_MUL_LCANCEL) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `group_mul G (group_mul G c t) (w12:A)`)) THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC];
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]]) in
  let dgmul = prove
   (`!(k:B ring) a b c d.
       a IN ring_carrier k /\ b IN ring_carrier k /\
       c IN ring_carrier k /\ d IN ring_carrier k
       ==> ring_matrix_mul k ((ring_mat2 (a) (ring_0 k) (ring_0 k) (b)))
           ((ring_mat2 (c) (ring_0 k) (ring_0 k) (d))) =
           (ring_mat2 (ring_mul k a c) (ring_0 k) (ring_0 k) (ring_mul k b d))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
                 RING_MUL; RING_0]) in
  let diagU = prove
   (`!(r:A ring) (k:B ring) (h:A->B) e1 e2.
       ring_homomorphism(r,k) h /\ ring_unit r e1 /\ ring_unit r e2
       ==> (ring_mat2 (h e1) (ring_0 k) (ring_0 k) (h e2)) IN (IMAGE
           (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
           ring):(A^2^2)group))))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_mat2 (e1:A) (ring_0 r) (ring_0 r) e2` THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2; RING_0;
                 RING_UNIT_IN_CARRIER; RING_MUL_RZERO; RING_SUB_RZERO;
                 RING_UNIT_MUL; RING_MUL]) in
  let frac = prove
   (`!(r:A ring) (k:B ring) (h:A->B) a.
       field_of_fractions(r,k) h /\ a IN ring_carrier k /\ ~(a = ring_0 k)
       ==> ?c d. c IN ring_carrier r /\ d IN ring_carrier r /\
                 ~(c = ring_0 r) /\ ~(d = ring_0 r) /\
                 ring_mul k (h d) a = h c`,
    (* ANT/dedekind_valuation.ml *)
    ACCEPT_TAC FIELD_FRACTION_NONZERO) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) x.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     x IN group_carrier (general_linear_group (k:B ring):(B^2^2)group)
     ==> ?z m n. z IN ring_carrier k /\
                 (left_coset (general_linear_group (k:B ring):(B^2^2)group) (x)
                     (IMAGE (ring_matrix_map (h:A->B))
                     (group_carrier((general_linear_group (r:A
                     ring):(A^2^2)group))))) = (left_coset (general_linear_group
                     (k:B ring):(B^2^2)group) ((group_mul (general_linear_group
                     (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z) (ring_0
                     k) (ring_1 k))) ((group_mul (general_linear_group (k:B
                     ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
                     ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k)
                     (ring_0 k) (ring_1 k)) (m)) (group_zpow
                     (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                     (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n))))))
                     (IMAGE (ring_matrix_map (h:A->B))
                     (group_carrier((general_linear_group (r:A
                     ring):(A^2^2)group)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [field_of_fractions])
      THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
      subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
      THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  SUBGOAL_THEN `!y:B^2^2. y IN (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) ==> y IN
      group_carrier (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
      THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs]) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `x:B^2^2`]
    GL2_IWASAWA_DECOMPOSITION_DIAG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `a1:B` (X_CHOOSE_THEN `a2:B`
    (X_CHOOSE_THEN `u:B^2^2` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(a1:B) IN ring_carrier k /\ ~(a1 = ring_0 k) /\
                a2 IN ring_carrier k /\ ~(a2 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit k (a1:B)` THEN UNDISCH_TAC `ring_unit k (a2:B)` THEN
    ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `a1:B`] frac) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `d1:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "f1"))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `a2:B`] frac) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `d2:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "f2"))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_mul r c1 d2:A`]
    DVR_IRREDUCIBLE_UNIT_POW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0]; ALL_TAC]
      THEN
  DISCH_THEN(X_CHOOSE_THEN `i1:num` (X_CHOOSE_THEN `e1:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1")))) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_mul r c2 d1:A`]
    DVR_IRREDUCIBLE_UNIT_POW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0]; ALL_TAC]
      THEN
  DISCH_THEN(X_CHOOSE_THEN `i2:num` (X_CHOOSE_THEN `e2:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2")))) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_mul r d1 d2:A`]
    DVR_IRREDUCIBLE_UNIT_POW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0]; ALL_TAC]
      THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `e3:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q3")))) THEN
  SUBGOAL_THEN `(e1:A) IN ring_carrier r /\ (e2:A) IN ring_carrier r /\
                (e3:A) IN ring_carrier r` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k ((h:A->B) c1) (h d2) = ring_mul k (ring_pow k (h p) i1) (h e1)`
  (LABEL_TAC "k1") THENL
   [REMOVE_THEN "q1" (MP_TAC o AP_TERM `h:A->B`) THEN
    ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k ((h:A->B) c2) (h d1) = ring_mul k (ring_pow k (h p) i2) (h e2)`
  (LABEL_TAC "k2") THENL
   [REMOVE_THEN "q2" (MP_TAC o AP_TERM `h:A->B`) THEN
    ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k ((h:A->B) d1) (h d2) = ring_mul k (ring_pow k (h p) j) (h e3)`
  (LABEL_TAC "k3") THENL
   [REMOVE_THEN "q3" (MP_TAC o AP_TERM `h:A->B`) THEN
    ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) d1 IN ring_carrier k /\ (h:A->B) d2 IN ring_carrier k
      /\
                (h:A->B) e1 IN ring_carrier k /\ (h:A->B) e2 IN ring_carrier k
                    /\
                (h:A->B) e3 IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mat2 (a1) (ring_0 k) (ring_0 k) (a2)) =
    (group_mul (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
        (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
        (ring_0 k) (ring_0 k) (ring_1 k)) (&i1 - &j)) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
        (ring_0 k) (ring_0 k) ((h:A->B) p)) (&i2 - &j)))) ((group_mul
        (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 ((h:A->B) e1)
        (ring_0 k) (ring_0 k) (h e2))) ((group_inv (general_linear_group (k:B
        ring):(B^2^2)group) ((ring_mat2 ((h:A->B) e3) (ring_0 k) (ring_0 k) (h
        e3))))))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC grp THEN
    EXISTS_TAC `group_zpow (general_linear_group (k:B ring):(B^2^2)group)
        (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) (&j)` THEN
    SUBGOAL_THEN `(ring_mat2 (a1) (ring_0 k) (ring_0 k) (a2)) IN group_carrier
        (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_MUL_RZERO;
                   RING_SUB_RZERO; RING_UNIT_MUL; RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_INV; diagU] THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
          ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_zpow (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
         ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) (&j) =
      (ring_mat2 (ring_pow k ((h:A->B) p) j) (ring_0 k) (ring_0 k) (ring_pow k
          (h p) j))`
    (LABEL_TAC "tz") THENL
     [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_POW_NAT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
        MP_TAC(SPECL [`&0:int`; `&0:int`; `j:num`] (CONJUNCT2 th))) THEN
      REWRITE_TAC[GROUP_ZPOW_0; INT_ADD_LID] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID; GROUP_ZPOW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
         (ring_0 k) (ring_0 k) (h p)) (&j)) ((group_mul (general_linear_group
         (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (&i1 - &j)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (&i2 - &j))))) =
      (ring_mat2 (ring_pow k ((h:A->B) p) i1) (ring_0 k) (ring_0 k) (ring_pow k
          (h p) i2))`
    (LABEL_TAC "tt") THENL
     [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_POW_NAT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
        MP_TAC(SPECL [`&i1 - &j:int`; `&i2 - &j:int`; `j:num`] (CONJUNCT2 th)))
            THEN
      REWRITE_TAC[INT_ARITH `(a - b) + b:int = a`] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "tz" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[dgmul; RING_POW; RING_MUL] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN CONJ_TAC THENL
     [USE_THEN "k3" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "k1" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "f1" (fun th -> REWRITE_TAC[GSYM th]) THEN LOCALGL2_RING_TAC;
      USE_THEN "k3" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "k2" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "f2" (fun th -> REWRITE_TAC[GSYM th]) THEN LOCALGL2_RING_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `w = (group_mul (general_linear_group (k:B ring):(B^2^2)group)
      ((ring_mat2 ((h:A->B) e1) (ring_0 k) (ring_0 k) (h e2))) ((group_inv
      (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 ((h:A->B) e3)
      (ring_0 k) (ring_0 k) (h e3))))))` THEN
  SUBGOAL_THEN `(w:B^2^2) IN (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))`
      ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; diagU];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B^2^2) IN group_carrier (general_linear_group (k:B
      ring):(B^2^2)group) /\ (u:B^2^2) IN group_carrier (general_linear_group
      (k:B ring):(B^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`z:B`; `&i1 - &j:int`; `&i2 - &j:int`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
      (group_zpow (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
      ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (&i1 - &j)) (group_zpow
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
      (ring_0 k) (ring_0 k) ((h:A->B) p)) (&i2 - &j))) IN group_carrier
      (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
  REWRITE_TAC[GSYM(last(CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  CONV_TAC SYM_CONV THEN
  W(fun (asl,w) -> let l,r = dest_eq w in
     MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
         (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group))))`; rand(rator l); rand(rator r)]
       LEFT_COSET_EQ_EXISTS)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG]; DISCH_THEN
      SUBST1_TAC] THEN
  EXISTS_TAC `(group_mul (general_linear_group (k:B ring):(B^2^2)group) (w)
      (u))` THEN ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_ZPOW; nzG]);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_TRANSFORM_FINITE_SUPPORT =
  let nzG = prove
   (`!(k:B ring) z. z IN ring_carrier k
       ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RZERO;
             RING_SUB_RZERO; RING_MUL_LID; RING_UNIT_1]) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) f.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     f IN (hecke_functions (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
         (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))) (r0:R ring))
     ==> (!mn. ring_sum r0 {left_coset (general_linear_group (k:B
         ring):(B^2^2)group) (group_mul (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
         (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
         (ring_0 k) (ring_0 k) (ring_1 k)) (FST mn)) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
         (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND mn)))) (IMAGE (ring_matrix_map
         (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))) | z | z IN ring_carrier k} (\c. f((@y:B^2^2. y
         IN (c)))) IN
               ring_carrier r0) /\
         FINITE {mn | ~(ring_sum r0 {left_coset (general_linear_group (k:B
             ring):(B^2^2)group) (group_mul (general_linear_group (k:B
             ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
             (group_mul (general_linear_group (k:B ring):(B^2^2)group)
             (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
             (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST mn))
             (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
             mn)))) (IMAGE (ring_matrix_map (h:A->B))
             (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) |
             z | z IN ring_carrier k} (\c. f((@y:B^2^2. y IN (c)))) =
                        ring_0 r0)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RING_SUM] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [field_of_fractions])
      THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
      subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
      THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs]) THEN
  UNDISCH_TAC `f IN (hecke_functions (general_linear_group (k:B
      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
      ring))` THEN REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\c. @q:int#int. ?z. z IN ring_carrier k /\
                 c = (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                     ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                     ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k)))
                     ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                     (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                     (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                     (FST q)) (group_zpow (general_linear_group (k:B
                     ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k)
                     (ring_0 k) ((h:A->B) p)) (SND q)))))) (IMAGE
                     (ring_matrix_map (h:A->B))
                     (group_carrier((general_linear_group (r:A
                     ring):(A^2^2)group))))))
          {left_coset (general_linear_group (k:B ring):(B^2^2)group) x (IMAGE
              (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
              (r:A ring):(A^2^2)group)))) | x |
           x IN group_carrier (general_linear_group (k:B ring):(B^2^2)group) /\
               ~((f:B^2^2->R) x = ring_0 r0)}` THEN
  CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `mn:int#int` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?c z. z IN ring_carrier k /\
          c = (left_coset (general_linear_group (k:B ring):(B^2^2)group)
              ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
              ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
              (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
              (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
              ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST mn))
              (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
              (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
              mn)))))) (IMAGE (ring_matrix_map (h:A->B))
              (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))))
              /\
          ~((f:B^2^2->R) ((@y:B^2^2. y IN (c))) = ring_0 r0)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `c:B^2^2->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)
      ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:B^2^2->bool`; `z:B`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B^2^2->bool` (X_CHOOSE_THEN `z:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cz")
      ASSUME_TAC)))) THEN
  EXISTS_TAC `c:B^2^2->bool` THEN CONJ_TAC THENL
   [ABBREV_TAC
     `ij = @q:int#int. ?z. z IN ring_carrier k /\
             c = (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                 ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                 ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                 (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                 (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST q))
                 (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                 (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                 q)))))) (IMAGE (ring_matrix_map (h:A->B))
                 (group_carrier((general_linear_group (r:A
                 ring):(A^2^2)group)))))` THEN
    SUBGOAL_THEN
     `?z'. z' IN ring_carrier k /\
           c = (left_coset (general_linear_group (k:B ring):(B^2^2)group)
               ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
               ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k))) ((group_mul
               (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
               (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
               ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST ij))
               (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
               (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
               ij)))))) (IMAGE (ring_matrix_map (h:A->B))
               (group_carrier((general_linear_group (r:A
               ring):(A^2^2)group)))))`
    MP_TAC THENL
     [EXPAND_TAC "ij" THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `mn:int#int` THEN EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z':B` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "cz2"))) THEN
    USE_THEN "cz" (fun th1 -> USE_THEN "cz2" (fun th2 ->
      ASSUME_TAC(TRANS (SYM th1) th2))) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `z:B`; `z':B`;
                   `FST(mn:int#int)`; `SND(mn:int#int)`; `FST(ij:int#int)`;
                   `SND(ij:int#int)`] GL2_SATAKE_IWASAWA_UNIQUE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM PAIR] THEN ASM_REWRITE_TAC[PAIR_EQ];
    EXISTS_TAC `(@y:B^2^2. y IN (c))` THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group))))`; `c:B^2^2->bool`] GL2_LEFT_COSET_SELECT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
          ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (FST mn)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND mn)))))` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG];
      ALL_TAC] THEN
    REMOVE_THEN "cz" (K ALL_TAC) THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_TRANSFORM_LINEAR =
  let h5sumadd = prove
   (`!(t:Z ring) (KS:K->bool) (a:K->Z) (b:K->Z).
       FINITE {mn | ~(a mn = ring_0 t)} /\ FINITE {mn | ~(b mn = ring_0 t)} /\
       (!mn. a mn IN ring_carrier t /\ b mn IN ring_carrier t)
       ==> ring_sum t KS (\mn. ring_add t (a mn) (b mn)) =
           ring_add t (ring_sum t KS a) (ring_sum t KS b)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `sp = (KS:K->bool) INTER ({mn | ~((a:K->Z) mn = ring_0 t)} UNION
                                       {mn | ~((b:K->Z) mn = ring_0 t)})` THEN
    SUBGOAL_THEN `!g:K->Z. (!mn. (a:K->Z) mn = ring_0 t /\ (b:K->Z) mn = ring_0
        t ==> g mn = ring_0 t)
                  ==> ring_sum t KS g = ring_sum t sp g` (LABEL_TAC "red") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN EXPAND_TAC "sp"
         THEN
      REWRITE_TAC[INTER_SUBSET; IN_INTER; IN_UNION; IN_ELIM_THM; DE_MORGAN_THM]
          THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "red" (fun th -> MP_TAC(SPEC `\mn. ring_add t ((a:K->Z) mn)
        ((b:K->Z) mn)` th) THEN
      MP_TAC(SPEC `a:K->Z` th) THEN MP_TAC(SPEC `b:K->Z` th)) THEN
    SIMP_TAC[RING_ADD_LZERO; RING_0] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC RING_SUM_ADD THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "sp" THEN
    ASM_SIMP_TAC[FINITE_INTER; FINITE_UNION]) in
  let h5sumlmul = prove
   (`!(t:Z ring) (KS:K->bool) (a:K->Z) c.
       c IN ring_carrier t /\ FINITE {mn | ~(a mn = ring_0 t)} /\ (!mn. a mn IN
           ring_carrier t)
       ==> ring_sum t KS (\mn. ring_mul t c (a mn)) = ring_mul t c (ring_sum t
           KS a)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `sp = (KS:K->bool) INTER {mn | ~((a:K->Z) mn = ring_0 t)}` THEN
    SUBGOAL_THEN `!g:K->Z. (!mn. (a:K->Z) mn = ring_0 t ==> g mn = ring_0 t)
                  ==> ring_sum t KS g = ring_sum t sp g` (LABEL_TAC "red") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN EXPAND_TAC "sp"
         THEN
      REWRITE_TAC[INTER_SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "red" (fun th -> MP_TAC(SPEC `\mn. ring_mul t c ((a:K->Z) mn)` th)
        THEN
      MP_TAC(SPEC `a:K->Z` th)) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "sp" THEN
    ASM_SIMP_TAC[FINITE_INTER]) in
  let nzG = prove
   (`!(k:B ring) z. z IN ring_carrier k
       ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RZERO;
             RING_SUB_RZERO; RING_MUL_LID; RING_UNIT_1]) in
  let lfin = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) f m n.
      DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
      f IN (hecke_functions (general_linear_group (k:B ring):(B^2^2)group)
          (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
          (r:A ring):(A^2^2)group)))) (r0:R ring))
      ==> FINITE {c | ~((if c IN {left_coset (general_linear_group (k:B
          ring):(B^2^2)group) (group_mul (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
          (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) | z | z IN ring_carrier k} then f((@y:B^2^2. y
          IN (c))) else ring_0 r0) =
                        ring_0 r0)} /\
          (!c. (if c IN {left_coset (general_linear_group (k:B
              ring):(B^2^2)group) (group_mul (general_linear_group (k:B
              ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
              (group_mul (general_linear_group (k:B ring):(B^2^2)group)
              (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
              (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (m))
              (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
              (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n))))
              (IMAGE (ring_matrix_map (h:A->B))
              (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) |
              z | z IN ring_carrier k} then f((@y:B^2^2. y IN (c))) else ring_0
              r0) IN
               ring_carrier r0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [field_of_fractions])
      THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
      subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
      THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs]) THEN
  UNDISCH_TAC `f IN (hecke_functions (general_linear_group (k:B
      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
      ring))` THEN REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{left_coset (general_linear_group (k:B ring):(B^2^2)group) x
        (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
        (r:A ring):(A^2^2)group)))) | x |
                 x IN group_carrier (general_linear_group (k:B
                     ring):(B^2^2)group) /\ ~((f:B^2^2->R) x = ring_0 r0)}` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `c:B^2^2->bool` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group))))`; `c:B^2^2->bool`] GL2_LEFT_COSET_SELECT) THEN
        ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC o
        check (is_exists o concl)) THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
          ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))))` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG];
      ALL_TAC] THEN
    STRIP_TAC THEN EXISTS_TAC `(@y:B^2^2. y IN (c))` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `c:B^2^2->bool` THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
    ASM_CASES_TAC `(@y:B^2^2. y IN (c)) IN group_carrier (general_linear_group
        (k:B ring):(B^2^2)group)` THEN ASM_SIMP_TAC[RING_0]]) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) f g c0 m n.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     f IN (hecke_functions (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
         (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))) (r0:R ring)) /\ g IN (hecke_functions
         (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
         (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))) (r0:R ring)) /\ c0 IN ring_carrier r0
     ==> ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
         (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
         (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
         (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
         z IN ring_carrier k} (\c. ring_add r0 (f((@y:B^2^2. y IN (c))))
         (g((@y:B^2^2. y IN (c))))) =
         ring_add r0 (ring_sum r0 {left_coset (general_linear_group (k:B
             ring):(B^2^2)group) (group_mul (general_linear_group (k:B
             ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
             (group_mul (general_linear_group (k:B ring):(B^2^2)group)
             (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
             (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (m))
             (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n))))
             (IMAGE (ring_matrix_map (h:A->B))
             (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) |
             z | z IN ring_carrier k} (\c. f((@y:B^2^2. y IN (c)))))
                     (ring_sum r0 {left_coset (general_linear_group (k:B
                         ring):(B^2^2)group) (group_mul (general_linear_group
                         (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) z
                         (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
                         (k:B ring):(B^2^2)group) (group_zpow
                         (general_linear_group (k:B ring):(B^2^2)group)
                         (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
                         k)) (m)) (group_zpow (general_linear_group (k:B
                         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k)
                         (ring_0 k) ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map
                         (h:A->B)) (group_carrier((general_linear_group (r:A
                         ring):(A^2^2)group)))) | z | z IN ring_carrier k} (\c.
                         g((@y:B^2^2. y IN (c))))) /\
         ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
             (group_mul (general_linear_group (k:B ring):(B^2^2)group)
             (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul
             (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
             (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B)
             p) (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow
             (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1
             k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))) (IMAGE
             (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
             (r:A ring):(A^2^2)group)))) | z | z IN ring_carrier k} (\c.
             ring_mul r0 c0 (f((@y:B^2^2. y IN (c))))) =
         ring_mul r0 c0 (ring_sum r0 {left_coset (general_linear_group (k:B
             ring):(B^2^2)group) (group_mul (general_linear_group (k:B
             ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
             (group_mul (general_linear_group (k:B ring):(B^2^2)group)
             (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
             (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (m))
             (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n))))
             (IMAGE (ring_matrix_map (h:A->B))
             (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) |
             z | z IN ring_carrier k} (\c. f((@y:B^2^2. y IN (c)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
                 `f:B^2^2->R`; `m:int`; `n:int`] lfin) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
                 `g:B^2^2->R`; `m:int`; `n:int`] lfin) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!phi:(B^2^2->bool)->R.
      ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
          (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
          (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
          (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
          z IN ring_carrier k} (\c. if c IN {left_coset (general_linear_group
          (k:B ring):(B^2^2)group) (group_mul (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
          (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) | z | z IN ring_carrier k} then phi c else
          ring_0 r0) =
      ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
          (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
          (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
          (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
          z IN ring_carrier k} phi`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r0:R ring`; `{left_coset (general_linear_group (k:B
       ring):(B^2^2)group) (group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
       (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow (general_linear_group
       (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
       ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
       (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z | z
       IN ring_carrier k}`;
      `\c. if c IN {left_coset (general_linear_group (k:B ring):(B^2^2)group)
          (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
          (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
          (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
          z IN ring_carrier k} then (f:B^2^2->R)((@y:B^2^2. y IN (c))) else
          ring_0 r0`;
      `\c. if c IN {left_coset (general_linear_group (k:B ring):(B^2^2)group)
          (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
          (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
          (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
          z IN ring_carrier k} then (g:B^2^2->R)((@y:B^2^2. y IN (c))) else
          ring_0 r0`]
      h5sumadd);
    MP_TAC(ISPECL [`r0:R ring`; `{left_coset (general_linear_group (k:B
        ring):(B^2^2)group) (group_mul (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
        (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
        (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow (general_linear_group
        (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z | z
        IN ring_carrier k}`;
      `\c. if c IN {left_coset (general_linear_group (k:B ring):(B^2^2)group)
          (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
          (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
          (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
          z IN ring_carrier k} then (f:B^2^2->R)((@y:B^2^2. y IN (c))) else
          ring_0 r0`;
      `c0:R`] h5sumlmul)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[]);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_TRANSFORM_UNIT =
  let h4sumind = prove
   (`!(r0:R ring) (s:K->bool) C.
       FINITE C
       ==> ring_sum r0 s (\c. if c IN C then ring_1 r0 else ring_0 r0) =
           ring_of_num r0 (CARD(s INTER C))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\c:K. c IN C`; `r0:R ring`; `s:K->bool`; `\c:K. ring_1 (r0:R
        ring)`]
      RING_SUM_RESTRICT_SET) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SET_RULE `{x:K | x IN s /\ x IN t} = s INTER t`] THEN
    ASM_SIMP_TAC[RING_SUM_CONST; FINITE_INTER; RING_1; RING_MUL_RID;
        RING_OF_NUM]) in
  let h4sumind = prove
   (`!(r0:R ring) (s:K->bool) C.
       FINITE C
       ==> ring_sum r0 s (\c. if c IN C then ring_1 r0 else ring_0 r0) =
           ring_of_num r0 (CARD(s INTER C))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\c:K. c IN C`; `r0:R ring`; `s:K->bool`; `\c:K. ring_1 (r0:R
        ring)`]
      RING_SUM_RESTRICT_SET) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SET_RULE `{x:K | x IN s /\ x IN t} = s INTER t`] THEN
    ASM_SIMP_TAC[RING_SUM_CONST; FINITE_INTER; RING_1; RING_MUL_RID;
        RING_OF_NUM]) in
  let nzG = prove
   (`!(k:B ring) z. z IN ring_carrier k
       ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RZERO;
             RING_SUB_RZERO; RING_MUL_LID; RING_UNIT_1]) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) m n.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
     ==> ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
         (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
         (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
         (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
         z IN ring_carrier k} (\c. (hecke_indicator (general_linear_group (k:B
         ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
         ring)) (group_id (general_linear_group (k:B ring):(B^2^2)group))
         ((@y:B^2^2. y IN (c)))) =
         if m = &0 /\ n = &0 then ring_1 r0 else ring_0 r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [field_of_fractions])
      THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
      subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
      THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(left_coset (general_linear_group (k:B ring):(B^2^2)group)
      ((group_mul (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
      (ring_1 k) (ring_0 k) (ring_0 k) (ring_1 k))) ((group_mul
      (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
      (ring_0 k) (ring_0 k) (ring_1 k)) (&0)) (group_zpow (general_linear_group
      (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
      ((h:A->B) p)) (&0)))))) (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))) = (IMAGE
      (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
      ring):(A^2^2)group))))` (LABEL_TAC "e0")
  THENL
   [REWRITE_TAC[GROUP_ZPOW_0] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID; nzG; RING_0;
                 LEFT_COSET_EQ_SUBGROUP] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r):A^2^2`
        THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2; RING_0;
                 RING_1; RING_MUL_RZERO; RING_MUL_LID; RING_SUB_RZERO;
                 RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) IN
      {left_coset (general_linear_group (k:B ring):(B^2^2)group) (group_mul
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) z
      (ring_0 k) (ring_1 k)) (group_mul (general_linear_group (k:B
      ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
      ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
      k)) (m)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))) (IMAGE
      (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
      ring):(A^2^2)group)))) | z | z IN ring_carrier k} <=> m = &0 /\ n = &0`
      ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      DISCH_THEN(fun th ->
        MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `z:B`;
                       `ring_0 k:B`; `m:int`; `n:int`; `&0:int`; `&0:int`]
               GL2_SATAKE_IWASAWA_UNIQUE) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0] THEN ACCEPT_TAC(SYM th);
                        SIMP_TAC[]]);
      STRIP_TAC THEN EXISTS_TAC `ring_0 k:B` THEN ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_indicator] THEN
  ASM_SIMP_TAC[RIGHT_COSET_ID; GROUP_SETMUL_SUBGROUP] THEN
  SUBGOAL_THEN
   `ring_sum (r0:R ring) {left_coset (general_linear_group (k:B
       ring):(B^2^2)group) (group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
       (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow (general_linear_group
       (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
       ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
       (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z | z
       IN ring_carrier k}
      (\c. if (@y:B^2^2. y IN (c)) IN (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) then
          ring_1 r0 else ring_0 r0) =
    ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
        (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
        (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
        (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
        (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z | z
        IN ring_carrier k} (\c. if c IN {(IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))} then
        ring_1 r0 else ring_0 r0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:B^2^2->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group))))`; `c:B^2^2->bool`] GL2_LEFT_COSET_SELECT) THEN
        ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
          ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))))` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG];
      ALL_TAC] THEN
    STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group))))`; `(@y:B^2^2. y IN (c))`] LEFT_COSET_EQ_SUBGROUP)
        THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[h4sumind; FINITE_SING] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_iff o concl)) THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[SET_RULE `(x:B^2^2->bool) IN s ==> s INTER {x} = {x}`;
               SET_RULE `~((x:B^2^2->bool) IN s) ==> s INTER {x} = {}`;
               CARD_SING; CARD_CLAUSES; RING_OF_NUM_1; RING_OF_NUM_0]);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_TRANSFORM_SCALAR =
  let h4sumind = prove
   (`!(r0:R ring) (s:K->bool) C.
       FINITE C
       ==> ring_sum r0 s (\c. if c IN C then ring_1 r0 else ring_0 r0) =
           ring_of_num r0 (CARD(s INTER C))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\c:K. c IN C`; `r0:R ring`; `s:K->bool`; `\c:K. ring_1 (r0:R
        ring)`]
      RING_SUM_RESTRICT_SET) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SET_RULE `{x:K | x IN s /\ x IN t} = s INTER t`] THEN
    ASM_SIMP_TAC[RING_SUM_CONST; FINITE_INTER; RING_1; RING_MUL_RID;
        RING_OF_NUM]) in
  let h4sumind = prove
   (`!(r0:R ring) (s:K->bool) C.
       FINITE C
       ==> ring_sum r0 s (\c. if c IN C then ring_1 r0 else ring_0 r0) =
           ring_of_num r0 (CARD(s INTER C))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\c:K. c IN C`; `r0:R ring`; `s:K->bool`; `\c:K. ring_1 (r0:R
        ring)`]
      RING_SUM_RESTRICT_SET) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SET_RULE `{x:K | x IN s /\ x IN t} = s INTER t`] THEN
    ASM_SIMP_TAC[RING_SUM_CONST; FINITE_INTER; RING_1; RING_MUL_RID;
        RING_OF_NUM]) in
  let dgmul = prove
   (`!(k:B ring) a b c d.
       a IN ring_carrier k /\ b IN ring_carrier k /\
       c IN ring_carrier k /\ d IN ring_carrier k
       ==> ring_matrix_mul k ((ring_mat2 (a) (ring_0 k) (ring_0 k) (b)))
           ((ring_mat2 (c) (ring_0 k) (ring_0 k) (d))) =
           (ring_mat2 (ring_mul k a c) (ring_0 k) (ring_0 k) (ring_mul k b d))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
                 RING_MUL; RING_0]) in
  let nzG = prove
   (`!(k:B ring) z. z IN ring_carrier k
       ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RZERO;
             RING_SUB_RZERO; RING_MUL_LID; RING_UNIT_1]) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) m n.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
     ==> ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
         (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
         (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
         (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
         z IN ring_carrier k} (\c. (hecke_indicator (general_linear_group (k:B
         ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
         ring)) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) ((@y:B^2^2.
         y IN (c)))) =
         if m = &1 /\ n = &1 then ring_1 r0 else ring_0 r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [field_of_fractions])
      THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
      subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
      THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 7 cs]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
      ((ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_1 k))) ((group_mul
      (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
      (ring_0 k) (ring_0 k) (ring_1 k)) (&1)) (group_zpow (general_linear_group
      (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
      ((h:A->B) p)) (&1))))) = (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h
      p))` (LABEL_TAC "zt") THENL
   [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_POW_NAT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`1`; `1`] o CONJUNCT1) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_POW_1; dgmul; RING_0; RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(left_coset (general_linear_group (k:B ring):(B^2^2)group)
      ((ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p))) (IMAGE
      (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
      ring):(A^2^2)group))))) IN {left_coset (general_linear_group (k:B
      ring):(B^2^2)group) (group_mul (general_linear_group (k:B
      ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
      (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
      (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow (general_linear_group
      (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
      ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z | z
      IN ring_carrier k} <=> m = &1 /\ n = &1` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      DISCH_THEN(fun th ->
        MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `z:B`;
                       `ring_0 k:B`; `m:int`; `n:int`; `&1:int`; `&1:int`]
               GL2_SATAKE_IWASAWA_UNIQUE) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0] THEN ACCEPT_TAC(SYM th);
                        SIMP_TAC[]]);
      STRIP_TAC THEN EXISTS_TAC `ring_0 k:B` THEN ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_indicator] THEN
  SUBGOAL_THEN `group_setmul (general_linear_group (k:B ring):(B^2^2)group)
      (right_coset (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
      (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
      ring):(A^2^2)group)))) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h
      p))) (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) =
      (left_coset (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
      ((h:A->B) p) (ring_0 k) (ring_0 k) (h p))) (IMAGE (ring_matrix_map
      (h:A->B)) (group_carrier((general_linear_group (r:A
      ring):(A^2^2)group)))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[right_coset; left_coset] THEN
    SUBGOAL_THEN `group_setmul (general_linear_group (k:B ring):(B^2^2)group)
        (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
        (r:A ring):(A^2^2)group)))) {(ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0
        k) (h p))} = group_setmul (general_linear_group (k:B ring):(B^2^2)group)
        {(ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p))} (IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_setmul; EXTENSION; IN_ELIM_THM; IN_SING] THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`;
        `{(ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p))}`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group))))`; `(IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))`]
        GROUP_SETMUL_ASSOC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SING_SUBSET]; DISCH_THEN(SUBST1_TAC o SYM)]
        THEN
    ASM_SIMP_TAC[GROUP_SETMUL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (r0:R ring) {left_coset (general_linear_group (k:B
       ring):(B^2^2)group) (group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
       (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow (general_linear_group
       (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
       ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
       (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z | z
       IN ring_carrier k}
      (\c. if (@y:B^2^2. y IN (c)) IN (left_coset (general_linear_group (k:B
          ring):(B^2^2)group) ((ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h
          p))) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))) then
          ring_1 r0 else ring_0 r0) =
    ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
        (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
        (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
        (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
        (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z | z
        IN ring_carrier k}
      (\c. if c IN {(left_coset (general_linear_group (k:B ring):(B^2^2)group)
          ((ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p))) (IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))))} then ring_1 r0 else ring_0 r0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:B^2^2->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group))))`; `c:B^2^2->bool`] GL2_LEFT_COSET_SELECT) THEN
        ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
          ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))))` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG];
      ALL_TAC] THEN
    STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THEN
    MATCH_MP_TAC(SET_RULE
     `!(x:B^2^2) s t. x IN s /\ (s = t <=> ~DISJOINT s t) ==> (x IN t <=> s =
         t)`)
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_LEFT_COSET_SELF; MATCH_MP_TAC LEFT_COSETS_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[h4sumind; FINITE_SING] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_iff o concl)) THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[SET_RULE `(x:B^2^2->bool) IN s ==> s INTER {x} = {x}`;
               SET_RULE `~((x:B^2^2->bool) IN s) ==> s INTER {x} = {}`;
               CARD_SING; CARD_CLAUSES; RING_OF_NUM_1; RING_OF_NUM_0]);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_TRANSFORM_TP =
  let h4sumind = prove
   (`!(r0:R ring) (s:K->bool) C.
       FINITE C
       ==> ring_sum r0 s (\c. if c IN C then ring_1 r0 else ring_0 r0) =
           ring_of_num r0 (CARD(s INTER C))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\c:K. c IN C`; `r0:R ring`; `s:K->bool`; `\c:K. ring_1 (r0:R
        ring)`]
      RING_SUM_RESTRICT_SET) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SET_RULE `{x:K | x IN s /\ x IN t} = s INTER t`] THEN
    ASM_SIMP_TAC[RING_SUM_CONST; FINITE_INTER; RING_1; RING_MUL_RID;
        RING_OF_NUM]) in
  let h4sumind = prove
   (`!(r0:R ring) (s:K->bool) C.
       FINITE C
       ==> ring_sum r0 s (\c. if c IN C then ring_1 r0 else ring_0 r0) =
           ring_of_num r0 (CARD(s INTER C))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\c:K. c IN C`; `r0:R ring`; `s:K->bool`; `\c:K. ring_1 (r0:R
        ring)`]
      RING_SUM_RESTRICT_SET) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SET_RULE `{x:K | x IN s /\ x IN t} = s INTER t`] THEN
    ASM_SIMP_TAC[RING_SUM_CONST; FINITE_INTER; RING_1; RING_MUL_RID;
        RING_OF_NUM]) in
  let h4csys = prove
   (`!(G:A group) u g (s:K->bool) reps x.
       u subgroup_of G /\ g IN group_carrier G /\
       hecke_coset_system G u g s reps /\ x IN group_carrier G
       ==> (x IN group_setmul G (right_coset G u g) u <=>
            ?i. i IN s /\ left_coset G x u = left_coset G (reps i) u)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coset_system] THEN STRIP_TAC THEN
    EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(x:A) IN left_coset G x u` MP_TAC THENL
     [ASM_MESON_TAC[IN_LEFT_COSET_SELF]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(reps:K->A) i IN group_setmul G (right_coset G u g) u` MP_TAC
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[IN_DOUBLE_COSET; left_coset; group_setmul; IN_ELIM_THM;
                IN_SING] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G (b:A) w`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G /\
                  w IN group_carrier G` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]) in
  let h4csys = prove
   (`!(G:A group) u g (s:K->bool) reps x.
       u subgroup_of G /\ g IN group_carrier G /\
       hecke_coset_system G u g s reps /\ x IN group_carrier G
       ==> (x IN group_setmul G (right_coset G u g) u <=>
            ?i. i IN s /\ left_coset G x u = left_coset G (reps i) u)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coset_system] THEN STRIP_TAC THEN
    EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(x:A) IN left_coset G x u` MP_TAC THENL
     [ASM_MESON_TAC[IN_LEFT_COSET_SELF]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(reps:K->A) i IN group_setmul G (right_coset G u g) u` MP_TAC
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[IN_DOUBLE_COSET; left_coset; group_setmul; IN_ELIM_THM;
                IN_SING] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G (b:A) w`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G /\
                  w IN group_carrier G` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]) in
  let h2g_rsys = prove
   (`!(r:A ring) p.
       ring_irreducible r p /\
       FINITE(ring_carrier(quotient_ring r (ideal_generated r {p})))
       ==> ?c. c SUBSET ring_carrier r /\ FINITE c /\
               CARD c =
               CARD(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
               (!x. x IN ring_carrier r
                    ==> ?!b. b IN c /\ ring_divides r p (ring_sub r x b))`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:A. x IN ring_carrier r /\ y IN ring_carrier r
              ==> (ring_divides r p (ring_sub r x y) <=>
                   ring_coset r (ideal_generated r {p}) x =
                   ring_coset r (ideal_generated r {p}) y)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED;
                   IDEAL_GENERATED_SING; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?rep:(A->bool)->A.
        !C. C IN {ring_coset r (ideal_generated r {p}) a | a |
                  a IN ring_carrier r}
            ==> rep C IN ring_carrier r /\
                ring_coset r (ideal_generated r {p}) (rep C) = C`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `IMAGE (rep:(A->bool)->A)
        {ring_coset r (ideal_generated r {p}) a | a | a IN ring_carrier r}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `(rep:(A->bool)->A)(ring_coset r (ideal_generated r {p}) x)`
      THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_coset r (ideal_generated r {p}) (x:A) IN
        {ring_coset r (ideal_generated r {p}) a | a | a IN ring_carrier r}`
      ASSUME_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
                        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `C1:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a1:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
       ASSUME_TAC)
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `C2:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a2:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
       ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!a b:A. a IN ring_carrier r /\
              b = (rep:(A->bool)->A)(ring_coset r (ideal_generated r {p}) a) /\
              ring_divides r p (ring_sub r x b)
              ==> ring_coset r (ideal_generated r {p}) a =
                  ring_coset r (ideal_generated r {p}) x`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
      REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `ring_coset r (ideal_generated r {p}) (a:A)`)
        THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
        STRIP_TAC] THEN
      FIRST_ASSUM(fun th -> MP_TAC(SPECL
        [`x:A`; `(rep:(A->bool)->A)(ring_coset r (ideal_generated r {p}) a)`]
        th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`a1:A`; `b1:A`] th) THEN
      MP_TAC(SPECL [`a2:A`; `b2:A`] th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]) in
  let dgmul = prove
   (`!(k:B ring) a b c d.
       a IN ring_carrier k /\ b IN ring_carrier k /\
       c IN ring_carrier k /\ d IN ring_carrier k
       ==> ring_matrix_mul k ((ring_mat2 (a) (ring_0 k) (ring_0 k) (b)))
           ((ring_mat2 (c) (ring_0 k) (ring_0 k) (d))) =
           (ring_mat2 (ring_mul k a c) (ring_0 k) (ring_0 k) (ring_mul k b d))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
                 RING_MUL; RING_0]) in
  let nzG = prove
   (`!(k:B ring) z. z IN ring_carrier k
       ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RZERO;
             RING_SUB_RZERO; RING_MUL_LID; RING_UNIT_1]) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) m n.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     FINITE(ring_carrier(quotient_ring r (ideal_generated r {p})))
     ==> ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
         (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
         (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
         (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
         z IN ring_carrier k} (\c. (hecke_indicator (general_linear_group (k:B
         ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
         ring)) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
         ((@y:B^2^2. y IN (c)))) =
         if m = &1 /\ n = &0
         then ring_of_num r0
                (CARD(ring_carrier(quotient_ring r (ideal_generated r {p}))))
         else if m = &0 /\ n = &1 then ring_1 r0 else ring_0 r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [field_of_fractions])
      THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "hin" o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
      subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
      THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`] h2g_rsys) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cr:A->bool` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC
   `CARD(cr:A->bool) =
    CARD(ring_carrier(quotient_ring r (ideal_generated r {p:A})))` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `cr:A->bool`]
    GL2_LOCAL_HECKE_COSET_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
      ((ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_1 k))) ((group_mul
      (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
      (ring_0 k) (ring_0 k) (ring_1 k)) (&0)) (group_zpow (general_linear_group
      (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
      ((h:A->B) p)) (&1))))) = (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
      ((h:A->B) p))` (LABEL_TAC "d2t") THENL
   [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_POW_NAT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`0`; `1`] o CONJUNCT1) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_POW_1; RING_POW_0; dgmul; RING_0; RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier r
        ==> (group_mul (general_linear_group (k:B ring):(B^2^2)group)
            ((ring_mat2 (ring_1 k) ((h:A->B) b) (ring_0 k) (ring_1 k)))
            ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
            (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
            (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (&1))
            (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
            (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (&0))))) =
            ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k)`
  (LABEL_TAC "rept") THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) b IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_POW_NAT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`1`; `0`] o CONJUNCT1) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_POW_1; RING_POW_0; RING_MATRIX_MUL_MAT2; RING_0; RING_1]
        THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
                 RING_MUL_LID; RING_MUL_RID; RING_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z m1 n1. z IN ring_carrier k
      ==> ((left_coset (general_linear_group (k:B ring):(B^2^2)group)
          ((group_mul (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
          (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (m1)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (n1)))))) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group))))) IN {left_coset (general_linear_group (k:B
          ring):(B^2^2)group) (group_mul (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
          (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map
          (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))) | z | z IN ring_carrier k} <=> m = m1 /\ n =
          n1)`
  (LABEL_TAC "inL") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC
       THENL
     [DISCH_THEN(X_CHOOSE_THEN `z1:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      DISCH_THEN(fun th ->
        MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `z1:B`;
                       `z:B`; `m:int`; `n:int`; `m1:int`; `n1:int`]
               GL2_SATAKE_IWASAWA_UNIQUE) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ACCEPT_TAC(SYM th);
                        SIMP_TAC[]]);
      STRIP_TAC THEN EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(left_coset (general_linear_group (k:B ring):(B^2^2)group)
      ((ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))) (IMAGE
      (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
      ring):(A^2^2)group))))) IN {left_coset (general_linear_group (k:B
      ring):(B^2^2)group) (group_mul (general_linear_group (k:B
      ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
      (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
      (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow (general_linear_group
      (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
      ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z | z
      IN ring_carrier k} <=> m = &0 /\ n = &1` ASSUME_TAC THENL
   [REMOVE_THEN "d2t" (fun th -> USE_THEN "inL"
      (MP_TAC o REWRITE_RULE[th] o SPECL [`ring_0 k:B`; `&0:int`; `&1:int`]))
          THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN cr
        ==> ((left_coset (general_linear_group (k:B ring):(B^2^2)group)
            (ring_mat2 ((h:A->B) p) (h b) (ring_0 k) (ring_1 k)) (IMAGE
            (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
            ring):(A^2^2)group))))) IN {left_coset (general_linear_group (k:B
            ring):(B^2^2)group) (group_mul (general_linear_group (k:B
            ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
            (group_mul (general_linear_group (k:B ring):(B^2^2)group)
            (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
            (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (m))
            (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
            (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n))))
            (IMAGE (ring_matrix_map (h:A->B))
            (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z
            | z IN ring_carrier k}
             <=> m = &1 /\ n = &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "rept" (MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "inL" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b1 b2. b1 IN cr /\ b2 IN cr /\
            (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                (ring_mat2 ((h:A->B) p) (h b1) (ring_0 k) (ring_1 k)) (IMAGE
                (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
                (r:A ring):(A^2^2)group))))) =
            (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                (ring_mat2 (h p) (h b2) (ring_0 k) (ring_1 k)) (IMAGE
                (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
                (r:A ring):(A^2^2)group)))))
            ==> b1 = b2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`ring_mat2 ((h:A->B) p) (h b1) (ring_0 k) (ring_1 k)`;
       `ring_mat2 ((h:A->B) p) (h b2) (ring_0 k) (ring_1 k)`] o
      CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [hecke_coset_system]) THEN
    ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
        [ring_monomorphism])
    THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_indicator] THEN
  SUBGOAL_THEN
   `ring_sum (r0:R ring) {left_coset (general_linear_group (k:B
       ring):(B^2^2)group) (group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
       (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow (general_linear_group
       (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
       ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
       (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z | z
       IN ring_carrier k}
      (\c. if (@y:B^2^2. y IN (c)) IN group_setmul (general_linear_group (k:B
          ring):(B^2^2)group) (right_coset (general_linear_group (k:B
          ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
          (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))) (IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group))))
           then ring_1 r0 else ring_0 r0) =
    ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
        (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
        (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
        (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
        (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z | z
        IN ring_carrier k}
      (\c. if c IN IMAGE (\y. (left_coset (general_linear_group (k:B
          ring):(B^2^2)group) (y) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))))
                     ((ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                         INSERT
                      IMAGE (\b. ring_mat2 ((h:A->B) p) (h b) (ring_0 k) (ring_1
                          k))
                            cr)
           then ring_1 r0 else ring_0 r0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:B^2^2->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group))))`; `c:B^2^2->bool`] GL2_LEFT_COSET_SELECT) THEN
        ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
          ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))))` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG];
      ALL_TAC] THEN
    STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THEN
    MP_TAC(ISPECL
     [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE (ring_matrix_map
         (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group))))`; `(ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k))`;
      `(ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) INSERT
       IMAGE (\b. ring_mat2 ((h:A->B) p) (h b) (ring_0 k) (ring_1 k)) cr`;
      `\y:B^2^2. y`; `(@y:B^2^2. y IN (c))`] h4csys) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[h4sumind; FINITE_IMAGE; FINITE_INSERT] THEN
  REWRITE_TAC[IMAGE_CLAUSES; GSYM IMAGE_o; o_DEF] THEN
  COND_CASES_TAC THENL
   [AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `CARD(IMAGE (\b. (left_coset (general_linear_group (k:B ring):(B^2^2)group)
         (ring_mat2 ((h:A->B) p) (h b) (ring_0 k) (ring_1 k)) (IMAGE
         (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group))))))
                 (cr:A->bool))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `!(l:(B^2^2->bool)->bool) a (g:A->B^2^2->bool) c.
          ~(a IN l) /\ (!b. b IN c ==> g b IN l)
          ==> l INTER (a INSERT IMAGE g c) = IMAGE g c`) THEN
      REWRITE_TAC[] THEN ASM_SMT_TAC[INT_ARITH `~(&1:int = &0)`];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `{left_coset (general_linear_group (k:B ring):(B^2^2)group) (group_mul
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) z
         (ring_0 k) (ring_1 k)) (group_mul (general_linear_group (k:B
         ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
         z IN ring_carrier k} INTER
      ((left_coset (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
          (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))) (IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group))))) INSERT
       IMAGE (\b. (left_coset (general_linear_group (k:B ring):(B^2^2)group)
           (ring_mat2 ((h:A->B) p) (h b) (ring_0 k) (ring_1 k)) (IMAGE
           (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
           ring):(A^2^2)group)))))) cr) =
      {(left_coset (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
          (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))) (IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))))}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!(l:(B^2^2->bool)->bool) a (g:A->B^2^2->bool) c.
          a IN l /\ (!b. b IN c ==> ~(g b IN l))
          ==> l INTER (a INSERT IMAGE g c) = {a}`) THEN
      REWRITE_TAC[] THEN ASM_SMT_TAC[INT_ARITH `~(&1:int = &0)`];
      REWRITE_TAC[CARD_SING; RING_OF_NUM_1]];
    SUBGOAL_THEN
     `{left_coset (general_linear_group (k:B ring):(B^2^2)group) (group_mul
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) z
         (ring_0 k) (ring_1 k)) (group_mul (general_linear_group (k:B
         ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
         z IN ring_carrier k} INTER
      ((left_coset (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
          (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))) (IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group))))) INSERT
       IMAGE (\b. (left_coset (general_linear_group (k:B ring):(B^2^2)group)
           (ring_mat2 ((h:A->B) p) (h b) (ring_0 k) (ring_1 k)) (IMAGE
           (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
           ring):(A^2^2)group)))))) cr) =
      {}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!(l:(B^2^2->bool)->bool) a (g:A->B^2^2->bool) c.
          ~(a IN l) /\ (!b. b IN c ==> ~(g b IN l))
          ==> l INTER (a INSERT IMAGE g c) = {}`) THEN
      REWRITE_TAC[] THEN ASM_SMT_TAC[];
      REWRITE_TAC[CARD_CLAUSES; RING_OF_NUM_0]]]);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_DIAG_NORMALIZES_UPPER =
  let nzG = prove
   (`!(k:B ring) z. z IN ring_carrier k
       ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RZERO;
             RING_SUB_RZERO; RING_MUL_LID; RING_UNIT_1]) in
  let dnz = prove
   (`!(k:B ring) x s.
       field k /\ x IN ring_carrier k /\ ~(x = ring_0 k) /\ s IN ring_carrier k
       ==> group_mul (general_linear_group k)
             (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) ((ring_mat2 (ring_1
                 k) (s) (ring_0 k) (ring_1 k))) =
           group_mul (general_linear_group k) ((ring_mat2 (ring_1 k) (ring_mul k
               x s) (ring_0 k) (ring_1 k)))
             (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) /\
           group_mul (general_linear_group k) ((ring_mat2 (ring_1 k) (s) (ring_0
               k) (ring_1 k)))
             (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k)) =
           group_mul (general_linear_group k)
             (ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k))
             ((ring_mat2 (ring_1 k) (ring_mul k (ring_inv k x) s) (ring_0 k)
                 (ring_1 k))) /\
           group_mul (general_linear_group k)
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) ((ring_mat2 (ring_1
                 k) (s) (ring_0 k) (ring_1 k))) =
           group_mul (general_linear_group k)
             ((ring_mat2 (ring_1 k) (ring_mul k s (ring_inv k x)) (ring_0 k)
                 (ring_1 k)))
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) /\
           group_mul (general_linear_group k) ((ring_mat2 (ring_1 k) (s) (ring_0
               k) (ring_1 k)))
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x) =
           group_mul (general_linear_group k)
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) x)
             ((ring_mat2 (ring_1 k) (ring_mul k s x) (ring_0 k) (ring_1 k)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit (k:B ring) x` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MUL; RING_INV; RING_0; RING_1] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_MUL_LID; RING_MUL_RID; RING_MUL;
                 RING_INV; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LINV; RING_INV;
                 RING_MUL_LID] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_INV; RING_MUL_RID]
        THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL; RING_INV; RING_0]) in
  let normq = prove
   (`!(G:C group) n x.
       n SUBSET group_carrier G
       ==> (x IN group_normalizer G n <=>
            x IN group_carrier G /\
            (!a. a IN n ==> ?b. b IN n /\ group_mul G x a = group_mul G b x) /\
            (!a. a IN n ==> ?b. b IN n /\ group_mul G a x = group_mul G x b))`,
    SIMP_TAC[GROUP_NORMALIZER; IN_ELIM_THM; group_setmul; EXTENSION;
             IN_SING] THEN
    SMT_TAC[]) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) i j.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
     ==> (!s. s IN ring_carrier k
              ==> ?s'. s' IN ring_carrier k /\
                       (group_mul (general_linear_group (k:B ring):(B^2^2)group)
                           ((group_mul (general_linear_group (k:B
                           ring):(B^2^2)group) (group_zpow (general_linear_group
                           (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
                           (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow
                           (general_linear_group (k:B ring):(B^2^2)group)
                           (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B)
                           p)) (j)))) ((ring_mat2 (ring_1 k) (s) (ring_0 k)
                           (ring_1 k)))) = (group_mul (general_linear_group (k:B
                           ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (s')
                           (ring_0 k) (ring_1 k))) ((group_mul
                           (general_linear_group (k:B ring):(B^2^2)group)
                           (group_zpow (general_linear_group (k:B
                           ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0
                           k) (ring_0 k) (ring_1 k)) (i)) (group_zpow
                           (general_linear_group (k:B ring):(B^2^2)group)
                           (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B)
                           p)) (j)))))) /\
         (!s. s IN ring_carrier k
              ==> ?s'. s' IN ring_carrier k /\
                       (group_mul (general_linear_group (k:B ring):(B^2^2)group)
                           ((ring_mat2 (ring_1 k) (s) (ring_0 k) (ring_1 k)))
                           ((group_mul (general_linear_group (k:B
                           ring):(B^2^2)group) (group_zpow (general_linear_group
                           (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
                           (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow
                           (general_linear_group (k:B ring):(B^2^2)group)
                           (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B)
                           p)) (j))))) = (group_mul (general_linear_group (k:B
                           ring):(B^2^2)group) ((group_mul (general_linear_group
                           (k:B ring):(B^2^2)group) (group_zpow
                           (general_linear_group (k:B ring):(B^2^2)group)
                           (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
                           k)) (i)) (group_zpow (general_linear_group (k:B
                           ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k)
                           (ring_0 k) ((h:A->B) p)) (j)))) ((ring_mat2 (ring_1
                           k) (s') (ring_0 k) (ring_1 k)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [field_of_fractions])
      THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "hin" o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs]) THEN
  SUBGOAL_THEN `{(ring_mat2 (ring_1 k) (s) (ring_0 k) (ring_1 k)) | s | s IN
      ring_carrier k} SUBSET group_carrier (general_linear_group (k:B
      ring):(B^2^2)group)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN SIMP_TAC[nzG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow (general_linear_group
       (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
       ((h:A->B) p)) (j))) IN group_normalizer (general_linear_group (k:B
       ring):(B^2^2)group) {(ring_mat2 (ring_1 k) (s) (ring_0 k) (ring_1 k)) | s
       | s IN ring_carrier k}`
  MP_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN REWRITE_TAC[SUBGROUP_GROUP_NORMALIZER]
       THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN
    REWRITE_TAC[SUBGROUP_GROUP_NORMALIZER] THEN
    ASM_SIMP_TAC[normq] THEN REWRITE_TAC[FORALL_IN_GSPEC; EXISTS_IN_GSPEC] THEN
    CONJ_TAC THEN X_GEN_TAC `s:B` THEN DISCH_TAC THEN
    FIRST(map (fun t -> EXISTS_TAC t THEN
                 ASM_SIMP_TAC[dnz; RING_MUL; RING_INV; FIELD_UNIT] THEN NO_TAC)
      [`ring_mul k ((h:A->B) p) s`;
       `ring_mul k (ring_inv k ((h:A->B) p)) s`;
       `ring_mul k s (ring_inv k ((h:A->B) p))`; `ring_mul k s ((h:A->B) p)`]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[normq] THEN REWRITE_TAC[FORALL_IN_GSPEC; EXISTS_IN_GSPEC] THEN
  SIMP_TAC[]);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_COSET_TRANSLATE =
  let nzG = prove
   (`!(k:B ring) z. z IN ring_carrier k
       ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RZERO;
             RING_SUB_RZERO; RING_MUL_LID; RING_UNIT_1]) in
  let mul4 = prove
   (`!(G:C group) a b c d s.
       a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G /\
       d IN group_carrier G /\ s IN group_carrier G /\
       group_mul G b c = group_mul G s b
       ==> group_mul G (group_mul G a b) (group_mul G c d) =
           group_mul G (group_mul G a s) (group_mul G b d)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC]) in
  let subadd = RING_RULE
   `!(k:B ring) z w. z IN ring_carrier k /\ w IN ring_carrier k
       ==> ring_add k (ring_sub k z w) w = z` in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) w i j m n.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     w IN ring_carrier k
     ==> IMAGE (\c. left_coset (general_linear_group (k:B ring):(B^2^2)group)
         ((group_mul (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
         (ring_1 k) (w) (ring_0 k) (ring_1 k))) ((group_mul
         (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
         (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
         (ring_0 k) (ring_0 k) ((h:A->B) p)) (j)))))) c) {left_coset
         (general_linear_group (k:B ring):(B^2^2)group) (group_mul
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) z
         (ring_0 k) (ring_1 k)) (group_mul (general_linear_group (k:B
         ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (m - i)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (n - j)))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
         z IN ring_carrier k} =
         {left_coset (general_linear_group (k:B ring):(B^2^2)group) (group_mul
             (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1
             k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group (k:B
             ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
             ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
             (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
             ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
             ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
             (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) |
             z | z IN ring_carrier k}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [field_of_fractions])
      THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "hin" o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
      subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
      THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 3 cs; el 4 cs]) THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier k /\ b IN ring_carrier k
          ==> (group_mul (general_linear_group (k:B ring):(B^2^2)group)
              ((ring_mat2 (ring_1 k) (a) (ring_0 k) (ring_1 k))) ((ring_mat2
              (ring_1 k) (b) (ring_0 k) (ring_1 k)))) = (ring_mat2 (ring_1 k)
              (ring_add k b a) (ring_0 k) (ring_1 k))`
  (LABEL_TAC "nzadd") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_MUL_LID; RING_MUL_RID; RING_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
      ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
      (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow (general_linear_group
      (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
      ((h:A->B) p)) (j)))) ((group_mul (general_linear_group (k:B
      ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
      ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
      k)) (m - i)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n - j))))) =
      (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
      (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow (general_linear_group
      (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
      ((h:A->B) p)) (n)))` (LABEL_TAC "tadd")
  THENL
   [SUBGOAL_THEN `group_mul (general_linear_group (k:B ring):(B^2^2)group)
       (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (ring_mat2
       (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) = group_mul
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
       (ring_0 k) (ring_0 k) ((h:A->B) p)) (ring_mat2 ((h:A->B) p) (ring_0 k)
       (ring_0 k) (ring_1 k))` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
         (ring_0 k) (ring_0 k) ((h:A->B) p)) j) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
         (ring_0 k) (ring_0 k) (ring_1 k)) (m - i)) =
      group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (m - i)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) j)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN ASM_SIMP_TAC[GROUP_ZPOW] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
        (ring_0 k) (ring_0 k) (ring_1 k)) i`; `group_zpow (general_linear_group
        (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) j`;
                   `group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                       (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                       (m - i)`; `group_zpow (general_linear_group (k:B
                       ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k)
                       (ring_0 k) ((h:A->B) p)) (n - j)`;
                   `group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                       (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                       (m - i)`] mul4) THEN
    ASM_SIMP_TAC[GROUP_ZPOW] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD] THEN
    REWRITE_TAC[INT_ARITH `i + (m - i):int = m`];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B^2^2->bool` THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:B^2^2->bool` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `i:int`; `j:int`]
      GL2_SATAKE_DIAG_NORMALIZES_UPPER) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `z:B` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_add k (s1:B) w` THEN ASM_SIMP_TAC[RING_ADD] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) LEFT_COSET_LEFT_COSET
      (lhand w))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(ring_mat2
        (ring_1 k) (w:B) (ring_0 k) (ring_1 k))`; `(group_mul
        (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
        (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow (general_linear_group
        (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (j)))`; `(ring_mat2 (ring_1 k) (z:B) (ring_0 k) (ring_1
        k))`; `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
        (group_zpow (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
        ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (m - i)) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
        (ring_0 k) (ring_0 k) ((h:A->B) p)) (n - j)))`;
                   `(ring_mat2 (ring_1 k) (s1:B) (ring_0 k) (ring_1 k))`] mul4)
                       THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `i:int`; `j:int`]
      GL2_SATAKE_DIAG_NORMALIZES_UPPER) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_sub k z w:B` o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(left_coset (general_linear_group (k:B ring):(B^2^2)group)
        ((group_mul (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
        (ring_1 k) (s1) (ring_0 k) (ring_1 k))) ((group_mul
        (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
        (ring_0 k) (ring_0 k) (ring_1 k)) (m - i)) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
        (ring_0 k) (ring_0 k) ((h:A->B) p)) (n - j)))))) (IMAGE (ring_matrix_map
        (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group)))))` THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `s1:B` THEN ASM_REWRITE_TAC[]] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) LEFT_COSET_LEFT_COSET
      (rand w))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(ring_mat2
        (ring_1 k) (w:B) (ring_0 k) (ring_1 k))`; `(group_mul
        (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
        (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow (general_linear_group
        (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (j)))`; `(ring_mat2 (ring_1 k) (s1:B) (ring_0 k) (ring_1
        k))`; `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
        (group_zpow (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
        ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (m - i)) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
        (ring_0 k) (ring_0 k) ((h:A->B) p)) (n - j)))`;
                   `(ring_mat2 (ring_1 k) (ring_sub k (z:B) w) (ring_0 k)
                       (ring_1 k))`] mul4) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG; RING_SUB]; ALL_TAC]
        THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_SUB; subadd]]);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_INNER_SUM =
  let nzG = prove
   (`!(k:B ring) z. z IN ring_carrier k
       ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RZERO;
             RING_SUB_RZERO; RING_MUL_LID; RING_UNIT_1]) in
  let cancel = prove
   (`!(G:C group) a s. a IN group_carrier G /\ s SUBSET group_carrier G
       ==> left_coset G (group_inv G a) (left_coset G a s) = s`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`group_inv G (a:C)`; `a:C`; `s:C->bool`]
        LEFT_COSET_LEFT_COSET)
    THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV; LEFT_COSET_ID]) in
  let cosub = prove
   (`!(G:C group) x u. x IN group_carrier G /\ u SUBSET group_carrier G
       ==> left_coset G x u SUBSET group_carrier G`,
    REWRITE_TAC[left_coset; group_setmul; SUBSET; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[GROUP_MUL]) in
  let lmulinv = prove
   (`!(G:C group) a z. a IN group_carrier G /\ z IN group_carrier G
       ==> group_mul G a (group_mul G (group_inv G a) z) = z`,
    SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]) in
  let coinj = prove
   (`!(G:C group) a s t. a IN group_carrier G /\ s SUBSET group_carrier G /\
       t SUBSET group_carrier G
       ==> (left_coset G a s = left_coset G a t <=> s = t)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:C group`; `a:C`; `s:C->bool`] cancel) THEN
    MP_TAC(ISPECL [`G:C group`; `a:C`; `t:C->bool`] cancel) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) g y w i j m n.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     g IN (hecke_functions (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
         (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))) (r0:R ring)) /\ w IN ring_carrier k /\ y IN
         group_carrier (general_linear_group (k:B ring):(B^2^2)group) /\
     (left_coset (general_linear_group (k:B ring):(B^2^2)group) (y) (IMAGE
         (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group))))) = (left_coset (general_linear_group (k:B
         ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
         ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (w) (ring_0 k) (ring_1 k)))
         ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
         (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
         (ring_0 k) (ring_0 k) ((h:A->B) p)) (j)))))) (IMAGE (ring_matrix_map
         (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))))
     ==> ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
         (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
         (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
         (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
         z IN ring_carrier k} (\c. g((group_mul (general_linear_group (k:B
         ring):(B^2^2)group) ((group_inv (general_linear_group (k:B
         ring):(B^2^2)group) (y))) ((@y:B^2^2. y IN (c)))))) =
         ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
             (group_mul (general_linear_group (k:B ring):(B^2^2)group)
             (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul
             (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
             (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B)
             p) (ring_0 k) (ring_0 k) (ring_1 k)) (m - i)) (group_zpow
             (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1
             k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n - j)))) (IMAGE
             (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
             (r:A ring):(A^2^2)group)))) | z | z IN ring_carrier k} (\c.
             g((@y:B^2^2. y IN (c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [field_of_fractions])
      THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "hin" o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
      subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
      THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs]) THEN
  UNDISCH_TAC `(g:B^2^2->R) IN (hecke_functions (general_linear_group (k:B
      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
      ring))` THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ginv") ASSUME_TAC))) THEN
  SUBGOAL_THEN `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
      ((ring_mat2 (ring_1 k) (w) (ring_0 k) (ring_1 k))) ((group_mul
      (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
      (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow (general_linear_group
      (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
      ((h:A->B) p)) (j))))) IN group_carrier (general_linear_group (k:B
      ring):(B^2^2)group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group (k:B ring):(B^2^2)group) ((group_inv
       (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
       (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (w)
       (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
       k)) (i)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (j)))))))) y IN
       (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
       (r:A ring):(A^2^2)group))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
       (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
       ring):(A^2^2)group))))`; `(group_mul (general_linear_group (k:B
       ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (w) (ring_0 k) (ring_1 k)))
       ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow (general_linear_group
       (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
       ((h:A->B) p)) (j)))))`; `y:B^2^2`]
      LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (r0:R ring) {left_coset (general_linear_group (k:B
       ring):(B^2^2)group) (group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
       (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow (general_linear_group
       (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
       ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
       (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z | z
       IN ring_carrier k} (\c. g((group_mul (general_linear_group (k:B
       ring):(B^2^2)group) ((group_inv (general_linear_group (k:B
       ring):(B^2^2)group) (y))) ((@y:B^2^2. y IN (c)))))) =
    ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
        (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
        (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
        (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
        (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z | z
        IN ring_carrier k}
      (\c. g((group_mul (general_linear_group (k:B ring):(B^2^2)group)
          ((group_inv (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
          (w) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
          ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (i)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (j)))))))) ((@y:B^2^2. y IN (c))))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:B^2^2->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o
        SYM))) THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group))))`; `c:B^2^2->bool`] GL2_LEFT_COSET_SELECT) THEN
        ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
          ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))))` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN
     `(group_mul (general_linear_group (k:B ring):(B^2^2)group) ((group_inv
         (general_linear_group (k:B ring):(B^2^2)group) (y))) ((@y:B^2^2. y IN
         (c)))) =
      (group_mul (general_linear_group (k:B ring):(B^2^2)group) ((group_inv
          (general_linear_group (k:B ring):(B^2^2)group) (group_mul
          (general_linear_group (k:B ring):(B^2^2)group) ((group_inv
          (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
          (w) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
          ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (i)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (j)))))))) y))) ((group_mul (general_linear_group (k:B
          ring):(B^2^2)group) ((group_inv (general_linear_group (k:B
          ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
          ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (w) (ring_0 k) (ring_1 k)))
          ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (j)))))))) ((@y:B^2^2. y IN
          (c))))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_MUL;
                   GSYM GROUP_MUL_ASSOC; lmulinv];
      ALL_TAC] THEN
    USE_THEN "ginv" (MP_TAC o SPECL
     [`(group_inv (general_linear_group (k:B ring):(B^2^2)group) (group_mul
         (general_linear_group (k:B ring):(B^2^2)group) ((group_inv
         (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
         (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
         (w:B) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
         ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (i)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (j)))))))) y))`;
      `(group_mul (general_linear_group (k:B ring):(B^2^2)group) ((group_inv
          (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
          (w:B) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
          ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (i)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (j)))))))) ((@y:B^2^2. y IN (c))))`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_INV; GROUP_MUL; GROUP_INV];
        SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `w:B`; `i:int`;
      `j:int`;
                 `m:int`; `n:int`] GL2_SATAKE_COSET_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_SUM_IMAGE (lhand w)))
      THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x1:B^2^2->bool`; `x2:B^2^2->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `z1:B` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z2:B` STRIP_ASSUME_TAC) MP_TAC)) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC coinj THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG] THEN
    (CONJ_TAC THEN MATCH_MP_TAC cosub THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW;
        nzG]);
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `c:B^2^2->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o
      SYM))) THEN
  MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
      (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
      ring):(A^2^2)group))))`; `c:B^2^2->bool`] GL2_LEFT_COSET_SELECT) THEN
      ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
        ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
        (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
        (ring_0 k) (ring_0 k) (ring_1 k)) (m - i)) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
        (ring_0 k) (ring_0 k) ((h:A->B) p)) (n - j)))))` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `left_coset (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
       (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (w)
       (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
       k)) (i)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (j)))))) c =
    (left_coset (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
        (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
        (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
        (w) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
        ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
        (ring_1 k)) (i)) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (j)))))) ((@y:B^2^2. y IN (c))))) (IMAGE (ring_matrix_map
        (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group)))))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) LEFT_COSET_LEFT_COSET
      (lhand w))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
      (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
      ring):(A^2^2)group))))`;
    `(left_coset (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
        (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
        (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
        (w) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
        ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
        (ring_1 k)) (i)) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (j)))))) ((@y:B^2^2. y IN (c))))) (IMAGE (ring_matrix_map
        (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group)))))`] GL2_LEFT_COSET_SELECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
        ((group_mul (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
        (ring_1 k) (w) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group
        (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
        (ring_1 k)) (i)) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (j)))))) ((@y:B^2^2. y IN (c))))` THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `d = (@y:B^2^2. y IN ((left_coset (general_linear_group (k:B
      ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
      ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
      ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (w) (ring_0 k) (ring_1 k)))
      ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
      (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow (general_linear_group
      (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
      ((h:A->B) p)) (j)))))) ((@y:B^2^2. y IN (c))))) (IMAGE (ring_matrix_map
      (h:A->B)) (group_carrier((general_linear_group (r:A
      ring):(A^2^2)group)))))))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group (k:B ring):(B^2^2)group) ((group_inv
       (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
       (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
       (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (w)
       (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
       k)) (i)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (j))))))
       ((@y:B^2^2. y IN (c))))))) d IN (IMAGE (ring_matrix_map (h:A->B))
       (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
       (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
       ring):(A^2^2)group))))`; `(group_mul (general_linear_group (k:B
       ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
       ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (w) (ring_0 k) (ring_1 k)))
       ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (ring_1 k)) (i)) (group_zpow (general_linear_group
       (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
       ((h:A->B) p)) (j)))))) ((@y:B^2^2. y IN (c))))`;
                   `d:B^2^2`] LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(ACCEPT_TAC o check (is_eq o concl));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_mul (general_linear_group (k:B ring):(B^2^2)group) ((group_inv
       (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
       (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (w)
       (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
       k)) (i)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (j)))))))) (d))
       =
    (group_mul (general_linear_group (k:B ring):(B^2^2)group) ((@y:B^2^2. y IN
        (c))) (group_mul (general_linear_group (k:B ring):(B^2^2)group)
      ((group_inv (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
          (w) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
          ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (i)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (j)))))) ((@y:B^2^2. y IN (c))))))) d))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL; GSYM GROUP_MUL_ASSOC;
                 lmulinv];
    ALL_TAC] THEN
  USE_THEN "ginv" (MP_TAC o SPECL
   [`group_mul (general_linear_group (k:B ring):(B^2^2)group) ((group_inv
       (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
       (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
       (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
       (w:B) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
       k)) (i)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (j))))))
       ((@y:B^2^2. y IN (c))))))) d`;
    `(@y:B^2^2. y IN (c))`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_REGROUP_SUM =
  let h4exp = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) z i j.
       DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
       z IN ring_carrier k
       ==> (@q:int#int. ?z'. z' IN ring_carrier k /\
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                  (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                  (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                  ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (i))
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                  (j)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group))))) =
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
                  q)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                  q)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group)))))) = (i,j)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `ij = @q:int#int. ?z'. z' IN ring_carrier k /\
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                  (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                  (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                  ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (i))
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                  (j)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group))))) =
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
                  q)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                  q)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group)))))` THEN
    SUBGOAL_THEN `?z'. z' IN ring_carrier k /\
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                  (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                  (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                  ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (i))
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                  (j)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group))))) =
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
                  ij)) (group_zpow (general_linear_group (k:B
                  ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0
                  k) ((h:A->B) p)) (SND ij)))))) (IMAGE (ring_matrix_map
                  (h:A->B)) (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group)))))`
    MP_TAC THENL
     [EXPAND_TAC "ij" THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `(i:int,j:int)` THEN EXISTS_TAC `z:B` THEN
      REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z':B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `z:B`; `z':B`;
                   `i:int`; `j:int`; `FST(ij:int#int)`; `SND(ij:int#int)`]
                  GL2_SATAKE_IWASAWA_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN ASM_REWRITE_TAC[PAIR_EQ]) in
  let h4exp = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) z i j.
       DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
       z IN ring_carrier k
       ==> (@q:int#int. ?z'. z' IN ring_carrier k /\
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                  (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                  (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                  ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (i))
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                  (j)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group))))) =
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
                  q)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                  q)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group)))))) = (i,j)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `ij = @q:int#int. ?z'. z' IN ring_carrier k /\
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                  (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                  (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                  ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (i))
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                  (j)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group))))) =
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
                  q)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                  q)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group)))))` THEN
    SUBGOAL_THEN `?z'. z' IN ring_carrier k /\
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                  (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                  (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                  ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (i))
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                  (j)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group))))) =
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
                  ij)) (group_zpow (general_linear_group (k:B
                  ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0
                  k) ((h:A->B) p)) (SND ij)))))) (IMAGE (ring_matrix_map
                  (h:A->B)) (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group)))))`
    MP_TAC THENL
     [EXPAND_TAC "ij" THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `(i:int,j:int)` THEN EXISTS_TAC `z:B` THEN
      REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z':B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `z:B`; `z':B`;
                   `i:int`; `j:int`; `FST(ij:int#int)`; `SND(ij:int#int)`]
                  GL2_SATAKE_IWASAWA_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN ASM_REWRITE_TAC[PAIR_EQ]) in
  let nzG = prove
   (`!(k:B ring) z. z IN ring_carrier k
       ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RZERO;
             RING_SUB_RZERO; RING_MUL_LID; RING_UNIT_1]) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) f (w:int#int->R).
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     f IN (hecke_functions (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
         (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))) (r0:R ring)) /\ (!ij. w ij IN ring_carrier r0)
     ==> ring_sum r0 (:int#int) (\ij. ring_mul r0 (ring_sum (r0:R ring)
         {left_coset (general_linear_group (k:B ring):(B^2^2)group) (group_mul
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) z
         (ring_0 k) (ring_1 k)) (group_mul (general_linear_group (k:B
         ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (FST ij)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (SND ij)))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
         z IN ring_carrier k} (\c. f((@y:B^2^2. y IN (c))))) (w ij)) =
         ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
             x (IMAGE (ring_matrix_map (h:A->B))
             (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) |
             x | x IN group_carrier (general_linear_group (k:B
             ring):(B^2^2)group) /\ ~((f:B^2^2->R) x = ring_0 r0)} (\c. ring_mul
             r0 (f((@y:B^2^2. y IN (c)))) (w (@q:int#int. ?z. z IN ring_carrier
             k /\ (c) = (left_coset (general_linear_group (k:B
             ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
             ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1
             k))) ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
             (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
             (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST q))
             (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
             q)))))) (IMAGE (ring_matrix_map (h:A->B))
             (group_carrier((general_linear_group (r:A
             ring):(A^2^2)group))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [field_of_fractions])
      THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
      subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
      THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs]) THEN
  UNDISCH_TAC `f IN (hecke_functions (general_linear_group (k:B
      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
      ring))` THEN REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x. (f:B^2^2->R) x IN ring_carrier r0` (LABEL_TAC "fcar") THENL
   [GEN_TAC THEN ASM_CASES_TAC `x IN group_carrier (general_linear_group (k:B
       ring):(B^2^2)group)` THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  ABBREV_TAC `Fs = {left_coset (general_linear_group (k:B ring):(B^2^2)group) x
      (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
      (r:A ring):(A^2^2)group)))) | x | x IN group_carrier (general_linear_group
      (k:B ring):(B^2^2)group) /\ ~((f:B^2^2->R) x = ring_0 r0)}` THEN
  SUBGOAL_THEN `FINITE (Fs:(B^2^2->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Fs" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN Fs ==> ?x. (x IN group_carrier (general_linear_group
      (k:B ring):(B^2^2)group) /\
                  ~((f:B^2^2->R) x = ring_0 r0)) /\ c = (left_coset
                      (general_linear_group (k:B ring):(B^2^2)group) (x) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))))`
  (LABEL_TAC "inF1") THENL
   [EXPAND_TAC "Fs" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier (general_linear_group (k:B
      ring):(B^2^2)group) /\ ~((f:B^2^2->R) x = ring_0 r0)
                  ==> (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                      (x) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group))))) IN Fs`
  (LABEL_TAC "inF2") THENL
   [EXPAND_TAC "Fs" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC]
       THEN
  SUBGOAL_THEN `!c z m n. z IN ring_carrier k /\
                  c = (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                      ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                      ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k)))
                      ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                      (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                      (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                      (m)) (group_zpow (general_linear_group (k:B
                      ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k)
                      (ring_0 k) ((h:A->B) p)) (n)))))) (IMAGE (ring_matrix_map
                      (h:A->B)) (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group))))) ==> (@q:int#int. ?z. z IN
                      ring_carrier k /\ (c) = (left_coset (general_linear_group
                      (k:B ring):(B^2^2)group) ((group_mul (general_linear_group
                      (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z)
                      (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group
                      (k:B ring):(B^2^2)group) (group_zpow (general_linear_group
                      (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0
                      k) (ring_0 k) (ring_1 k)) (FST q)) (group_zpow
                      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                      (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                      q)))))) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))))) = (m,n)`
  (LABEL_TAC "expf") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MATCH_MP_TAC h4exp THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN Fs ==> ?z. z IN ring_carrier k /\
                  c = (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                      ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                      ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k)))
                      ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                      (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                      (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                      (FST (@q:int#int. ?z. z IN ring_carrier k /\ (c) =
                      (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                      ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                      ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k)))
                      ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                      (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                      (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                      (FST q)) (group_zpow (general_linear_group (k:B
                      ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k)
                      (ring_0 k) ((h:A->B) p)) (SND q)))))) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))))))) (group_zpow
                      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                      (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                      (@q:int#int. ?z. z IN ring_carrier k /\ (c) = (left_coset
                      (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
                      (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
                      (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                      (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                      ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST q))
                      (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                      (SND q)))))) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))))))))))) (IMAGE (ring_matrix_map
                      (h:A->B)) (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))))`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `c:B^2^2->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "inF1" (MP_TAC o SPEC `c:B^2^2->bool`) THEN ASM_REWRITE_TAC[]
        THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B^2^2` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `x:B^2^2`]
      GL2_SATAKE_IWASAWA_EXISTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `m:int`
      (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC))) THEN
    REMOVE_THEN "expf" (MP_TAC o SPECL [`(left_coset (general_linear_group (k:B
        ring):(B^2^2)group) (x) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))))`;
        `z:B`; `m:int`; `n:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th; FST; SND]) THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ij. ring_mul r0 (ring_sum (r0:R ring) {left_coset (general_linear_group
       (k:B ring):(B^2^2)group) (group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
       (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (ring_1 k)) (FST ij)) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
       (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND ij)))) (IMAGE (ring_matrix_map
       (h:A->B)) (group_carrier((general_linear_group (r:A
       ring):(A^2^2)group)))) | z | z IN ring_carrier k} (\c. f((@y:B^2^2. y IN
       (c))))) (w ij) =
         ring_sum r0 {c | c IN Fs /\ (@q:int#int. ?z. z IN ring_carrier k /\ (c)
             = (left_coset (general_linear_group (k:B ring):(B^2^2)group)
             ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
             ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
             (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
             (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B)
             p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST q)) (group_zpow
             (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1
             k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND q)))))) (IMAGE
             (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
             (r:A ring):(A^2^2)group)))))) = ij}
           (\c. ring_mul r0 (f((@y:B^2^2. y IN (c)))) (w (@q:int#int. ?z. z IN
               ring_carrier k /\ (c) = (left_coset (general_linear_group (k:B
               ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
               ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1
               k))) ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
               (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
               (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
               q)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
               (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
               q)))))) (IMAGE (ring_matrix_map (h:A->B))
               (group_carrier((general_linear_group (r:A
               ring):(A^2^2)group))))))))`
  (LABEL_TAC "per") THENL
   [X_GEN_TAC `ij:int#int` THEN
    SUBGOAL_THEN
     `(ring_sum (r0:R ring) {left_coset (general_linear_group (k:B
         ring):(B^2^2)group) (group_mul (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
         (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
         (ring_0 k) (ring_0 k) (ring_1 k)) (FST ij)) (group_zpow
         (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
         (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND ij)))) (IMAGE (ring_matrix_map
         (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))) | z | z IN ring_carrier k} (\c. f((@y:B^2^2. y
         IN (c))))) =
      ring_sum r0 {c | c IN Fs /\ (@q:int#int. ?z. z IN ring_carrier k /\ (c) =
          (left_coset (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
          (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
          (z) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
          ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (FST q)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (SND q)))))) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))))) =
          ij} (\c. f((@y:B^2^2. y IN (c))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_SUPERSET THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `c:B^2^2->bool` THEN STRIP_TAC THEN
        REMOVE_THEN "key" (MP_TAC o SPEC `c:B^2^2->bool`) THEN
            ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `c:B^2^2->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:B`
        (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) ASSUME_TAC) THEN
      REMOVE_THEN "expf" (MP_TAC o SPECL [`c:B^2^2->bool`; `z:B`;
          `FST(ij:int#int)`;
        `SND(ij:int#int)`]) THEN ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group))))`; `c:B^2^2->bool`] GL2_LEFT_COSET_SELECT) THEN
          ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
            ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
            (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
            (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B)
            p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST ij)) (group_zpow
            (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
            (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND ij)))))` THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG];
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))] THEN
      ASM_CASES_TAC `(c:B^2^2->bool) IN Fs` THENL [ASM_SMT_TAC[]; ALL_TAC]
          THEN
      REMOVE_THEN "inF2" (MP_TAC o SPEC `(@y:B^2^2. y IN (c))`) THEN
          ASM_REWRITE_TAC[] THEN
      CONV_TAC TAUT;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r0 {c | c IN Fs /\ (@q:int#int. ?z. z IN ring_carrier k /\ (c) =
         (left_coset (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
         (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
         (z) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
         ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (FST q)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (SND q)))))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))))) =
         ij}
        (\c. ring_mul r0 (f((@y:B^2^2. y IN (c)))) ((w:int#int->R) ij))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN ASM_REWRITE_TAC[]
         THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Fs:(B^2^2->bool)->bool` THEN
      ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
      MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r0 (:int#int) (\ij. ring_sum r0 {c | c IN Fs /\ (@q:int#int. ?z. z
       IN ring_carrier k /\ (c) = (left_coset (general_linear_group (k:B
       ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
       ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k)))
       ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
       (ring_0 k) (ring_0 k) (ring_1 k)) (FST q)) (group_zpow
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
       (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND q)))))) (IMAGE (ring_matrix_map
       (h:A->B)) (group_carrier((general_linear_group (r:A
       ring):(A^2^2)group)))))) = ij}
      (\c. ring_mul r0 (f((@y:B^2^2. y IN (c)))) ((w:int#int->R) (@q:int#int.
          ?z. z IN ring_carrier k /\ (c) = (left_coset (general_linear_group
          (k:B ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
          ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k)))
          ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (FST q)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND q)))))) (IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r0 (IMAGE (\c. (@q:int#int. ?z. z IN ring_carrier k /\ (c) =
       (left_coset (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
       (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z)
       (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
       k)) (FST q)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND q))))))
       (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
       (r:A ring):(A^2^2)group))))))) Fs) (\ij. ring_sum r0 {c | c IN Fs /\
       (@q:int#int. ?z. z IN ring_carrier k /\ (c) = (left_coset
       (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
       (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z)
       (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
       k)) (FST q)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND q))))))
       (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
       (r:A ring):(A^2^2)group)))))) = ij}
      (\c. ring_mul r0 (f((@y:B^2^2. y IN (c)))) ((w:int#int->R) (@q:int#int.
          ?z. z IN ring_carrier k /\ (c) = (left_coset (general_linear_group
          (k:B ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
          ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k)))
          ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
          (ring_0 k) (ring_0 k) (ring_1 k)) (FST q)) (group_zpow
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
          (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND q)))))) (IMAGE
          (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
          ring):(A^2^2)group)))))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN REWRITE_TAC[SUBSET_UNIV; IN_UNIV] THEN
    X_GEN_TAC `ij:int#int` THEN REWRITE_TAC[IN_IMAGE] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_IMAGE_GEN THEN
      ASM_REWRITE_TAC[]);;

(* A helper for the Satake transform.                                        *)
let GL2_SATAKE_CONVOLUTION_SUM =
  let h4exp = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) z i j.
       DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
       z IN ring_carrier k
       ==> (@q:int#int. ?z'. z' IN ring_carrier k /\
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                  (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                  (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                  ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (i))
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                  (j)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group))))) =
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
                  q)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                  q)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group)))))) = (i,j)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `ij = @q:int#int. ?z'. z' IN ring_carrier k /\
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                  (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                  (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                  ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (i))
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                  (j)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group))))) =
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
                  q)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                  q)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group)))))` THEN
    SUBGOAL_THEN `?z'. z' IN ring_carrier k /\
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                  (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                  (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                  ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (i))
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                  (j)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group))))) =
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
                  ij)) (group_zpow (general_linear_group (k:B
                  ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0
                  k) ((h:A->B) p)) (SND ij)))))) (IMAGE (ring_matrix_map
                  (h:A->B)) (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group)))))`
    MP_TAC THENL
     [EXPAND_TAC "ij" THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `(i:int,j:int)` THEN EXISTS_TAC `z:B` THEN
      REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z':B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `z:B`; `z':B`;
                   `i:int`; `j:int`; `FST(ij:int#int)`; `SND(ij:int#int)`]
                  GL2_SATAKE_IWASAWA_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN ASM_REWRITE_TAC[PAIR_EQ]) in
  let h4exp = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) z i j.
       DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
       z IN ring_carrier k
       ==> (@q:int#int. ?z'. z' IN ring_carrier k /\
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                  (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                  (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                  ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (i))
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                  (j)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group))))) =
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
                  q)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                  q)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group)))))) = (i,j)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `ij = @q:int#int. ?z'. z' IN ring_carrier k /\
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                  (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                  (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                  ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (i))
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                  (j)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group))))) =
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
                  q)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                  q)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group)))))` THEN
    SUBGOAL_THEN `?z'. z' IN ring_carrier k /\
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                  (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                  (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                  ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (i))
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                  (j)))))) (IMAGE (ring_matrix_map (h:A->B))
                  (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group))))) =
              (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  ((ring_mat2 (ring_1 k) (z') (ring_0 k) (ring_1 k)))
                  ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                  (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                  (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST
                  ij)) (group_zpow (general_linear_group (k:B
                  ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0
                  k) ((h:A->B) p)) (SND ij)))))) (IMAGE (ring_matrix_map
                  (h:A->B)) (group_carrier((general_linear_group (r:A
                  ring):(A^2^2)group)))))`
    MP_TAC THENL
     [EXPAND_TAC "ij" THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `(i:int,j:int)` THEN EXISTS_TAC `z:B` THEN
      REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z':B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `z:B`; `z':B`;
                   `i:int`; `j:int`; `FST(ij:int#int)`; `SND(ij:int#int)`]
                  GL2_SATAKE_IWASAWA_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN ASM_REWRITE_TAC[PAIR_EQ]) in
  let fubini = prove
   (`!(r:R ring) (s:K->bool) (t:L->bool) s1 t1 p q w.
       FINITE s1 /\ s1 SUBSET s /\ FINITE t1 /\ t1 SUBSET t /\
       (!i. p i IN ring_carrier r) /\ (!i j. q i j IN ring_carrier r) /\
       (!j. w j IN ring_carrier r) /\
       (!i. i IN s /\ ~(i IN s1) ==> p i = ring_0 r) /\
       (!i j. i IN s1 /\ j IN t /\ ~(j IN t1) ==> q i j = ring_0 r)
       ==> ring_sum r s (\i. ring_mul r (p i)
                          (ring_sum r t (\j. ring_mul r (q i j) (w j)))) =
           ring_sum r t (\j. ring_mul r
                          (ring_sum r s (\i. ring_mul r (p i) (q i j))) (w j))`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (s1:K->bool) (\i. ring_mul r ((p:K->R) i)
        (ring_sum r (t1:L->bool)
           (\j. ring_mul r ((q:K->L->R) i j) ((w:L->R) j))))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum r (s1:K->bool) (\i. ring_mul r ((p:K->R) i)
          (ring_sum r (t:L->bool)
             (\j. ring_mul r ((q:K->L->R) i j) ((w:L->R) j))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_SUPERSET THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUM];
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        BETA_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
        ASM_SIMP_TAC[RING_MUL_LZERO]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (s1:K->bool) (\i. ring_sum r (t1:L->bool)
        (\j. ring_mul r ((p:K->R) i)
               (ring_mul r ((q:K->L->R) i j) ((w:L->R) j))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (t1:L->bool) (\j. ring_sum r (s1:K->bool)
        (\i. ring_mul r ((p:K->R) i)
               (ring_mul r ((q:K->L->R) i j) ((w:L->R) j))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:R ring`;
        `\i j. ring_mul r ((p:K->R) i)
                 (ring_mul r ((q:K->L->R) i j) ((w:L->R) j))`;
        `s1:K->bool`; `t1:L->bool`] RING_SUM_SWAP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o BETA_RULE);
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (t1:L->bool) (\j. ring_sum r (s1:K->bool)
        (\i. ring_mul r (ring_mul r ((p:K->R) i) ((q:K->L->R) i j))
                        ((w:L->R) j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN
      DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (t1:L->bool) (\j. ring_mul r
        (ring_sum r (s1:K->bool)
          (\i. ring_mul r ((p:K->R) i) ((q:K->L->R) i j)))
        ((w:L->R) j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_SUM_RMUL THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (t:L->bool) (\j. ring_mul r
        (ring_sum r (s1:K->bool)
          (\i. ring_mul r ((p:K->R) i) ((q:K->L->R) i j)))
        ((w:L->R) j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
      BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_SIMP_TAC[RING_MUL_LZERO];
      MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:L` THEN STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN
       `ring_sum r (s1:K->bool)
          (\i. ring_mul r ((p:K->R) i) ((q:K->L->R) i j)) = ring_0 r`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[RING_MUL_RZERO];
        ASM_SIMP_TAC[RING_MUL_LZERO]]]) in
  let nzG = prove
   (`!(k:B ring) z. z IN ring_carrier k
       ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
           group_carrier(general_linear_group k)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RZERO;
             RING_SUB_RZERO; RING_MUL_LID; RING_UNIT_1]) in
  let lmulinv = prove
   (`!(G:C group) a z. a IN group_carrier G /\ z IN group_carrier G
       ==> group_mul G a (group_mul G (group_inv G a) z) = z`,
    SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) f g m n.
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     f IN (hecke_functions (general_linear_group (k:B ring):(B^2^2)group) (IMAGE
         (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))) (r0:R ring)) /\ g IN (hecke_functions
         (general_linear_group (k:B ring):(B^2^2)group) (IMAGE (ring_matrix_map
         (h:A->B)) (group_carrier((general_linear_group (r:A
         ring):(A^2^2)group)))) (r0:R ring))
     ==> ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
         (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
         (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
         (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
         z IN ring_carrier k} (\c. (hecke_convolution (general_linear_group (k:B
         ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
         (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
         ring)) f g ((@y:B^2^2. y IN (c)))) =
         ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
             x (IMAGE (ring_matrix_map (h:A->B))
             (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) |
             x | x IN group_carrier (general_linear_group (k:B
             ring):(B^2^2)group) /\ ~((f:B^2^2->R) x = ring_0 r0)}
           (\c. ring_mul r0 (f((@y:B^2^2. y IN (c)))) (ring_sum (r0:R ring)
               {left_coset (general_linear_group (k:B ring):(B^2^2)group)
               (group_mul (general_linear_group (k:B ring):(B^2^2)group)
               (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul
               (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
               (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
               ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (m - FST
               (@q:int#int. ?z. z IN ring_carrier k /\ (c) = (left_coset
               (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
               (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
               (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
               (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
               (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
               ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST q))
               (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
               (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
               q)))))) (IMAGE (ring_matrix_map (h:A->B))
               (group_carrier((general_linear_group (r:A
               ring):(A^2^2)group)))))))) (group_zpow (general_linear_group (k:B
               ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
               ((h:A->B) p)) (n - SND (@q:int#int. ?z. z IN ring_carrier k /\
               (c) = (left_coset (general_linear_group (k:B ring):(B^2^2)group)
               ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
               ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
               (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
               (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
               ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST q))
               (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
               (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
               q)))))) (IMAGE (ring_matrix_map (h:A->B))
               (group_carrier((general_linear_group (r:A
               ring):(A^2^2)group)))))))))) (IMAGE (ring_matrix_map (h:A->B))
               (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
               | z | z IN ring_carrier k} (\c. g((@y:B^2^2. y IN (c))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [field_of_fractions])
      THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
      subgroup_of (general_linear_group (k:B ring):(B^2^2)group)` ASSUME_TAC
      THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs]) THEN
  SUBGOAL_THEN `!x. (g:B^2^2->R) x IN ring_carrier r0` (LABEL_TAC "gcar") THENL
   [GEN_TAC THEN UNDISCH_TAC `g IN (hecke_functions (general_linear_group (k:B
       ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
       (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
       ring))` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `x IN group_carrier (general_linear_group (k:B
        ring):(B^2^2)group)` THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {left_coset (general_linear_group (k:B
      ring):(B^2^2)group) x (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | x | x
      IN group_carrier (general_linear_group (k:B ring):(B^2^2)group) /\
      ~((g:B^2^2->R) x = ring_0 r0)}` ASSUME_TAC THENL
   [UNDISCH_TAC `g IN (hecke_functions (general_linear_group (k:B
       ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
       (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
       ring))` THEN REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `f IN (hecke_functions (general_linear_group (k:B
      ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
      (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) (r0:R
      ring))` THEN REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x. (f:B^2^2->R) x IN ring_carrier r0` (LABEL_TAC "fcar") THENL
   [GEN_TAC THEN ASM_CASES_TAC `x IN group_carrier (general_linear_group (k:B
       ring):(B^2^2)group)` THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  ABBREV_TAC `Fs = {left_coset (general_linear_group (k:B ring):(B^2^2)group) x
      (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
      (r:A ring):(A^2^2)group)))) | x | x IN group_carrier (general_linear_group
      (k:B ring):(B^2^2)group) /\ ~((f:B^2^2->R) x = ring_0 r0)}` THEN
  SUBGOAL_THEN `FINITE (Fs:(B^2^2->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Fs" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN Fs ==> ?x. (x IN group_carrier (general_linear_group
      (k:B ring):(B^2^2)group) /\
                  ~((f:B^2^2->R) x = ring_0 r0)) /\ c = (left_coset
                      (general_linear_group (k:B ring):(B^2^2)group) (x) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))))`
  (LABEL_TAC "inF1") THENL
   [EXPAND_TAC "Fs" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier (general_linear_group (k:B
      ring):(B^2^2)group) /\ ~((f:B^2^2->R) x = ring_0 r0)
                  ==> (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                      (x) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group))))) IN Fs`
  (LABEL_TAC "inF2") THENL
   [EXPAND_TAC "Fs" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC]
       THEN
  SUBGOAL_THEN `!c z m n. z IN ring_carrier k /\
                  c = (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                      ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                      ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k)))
                      ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                      (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                      (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                      (m)) (group_zpow (general_linear_group (k:B
                      ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k)
                      (ring_0 k) ((h:A->B) p)) (n)))))) (IMAGE (ring_matrix_map
                      (h:A->B)) (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group))))) ==> (@q:int#int. ?z. z IN
                      ring_carrier k /\ (c) = (left_coset (general_linear_group
                      (k:B ring):(B^2^2)group) ((group_mul (general_linear_group
                      (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z)
                      (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group
                      (k:B ring):(B^2^2)group) (group_zpow (general_linear_group
                      (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0
                      k) (ring_0 k) (ring_1 k)) (FST q)) (group_zpow
                      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                      (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                      q)))))) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))))) = (m,n)`
  (LABEL_TAC "expf") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MATCH_MP_TAC h4exp THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN Fs ==> ?z. z IN ring_carrier k /\
                  c = (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                      ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                      ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k)))
                      ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                      (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                      (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                      (FST (@q:int#int. ?z. z IN ring_carrier k /\ (c) =
                      (left_coset (general_linear_group (k:B ring):(B^2^2)group)
                      ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                      ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k)))
                      ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
                      (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                      (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                      (FST q)) (group_zpow (general_linear_group (k:B
                      ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k)
                      (ring_0 k) ((h:A->B) p)) (SND q)))))) (IMAGE
                      (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))))))) (group_zpow
                      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                      (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                      (@q:int#int. ?z. z IN ring_carrier k /\ (c) = (left_coset
                      (general_linear_group (k:B ring):(B^2^2)group) ((group_mul
                      (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
                      (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul
                      (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                      ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST q))
                      (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p))
                      (SND q)))))) (IMAGE (ring_matrix_map (h:A->B))
                      (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))))))))))) (IMAGE (ring_matrix_map
                      (h:A->B)) (group_carrier((general_linear_group (r:A
                      ring):(A^2^2)group)))))`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `c:B^2^2->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "inF1" (MP_TAC o SPEC `c:B^2^2->bool`) THEN ASM_REWRITE_TAC[]
        THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B^2^2` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `x:B^2^2`]
      GL2_SATAKE_IWASAWA_EXISTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `m:int`
      (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC))) THEN
    REMOVE_THEN "expf" (MP_TAC o SPECL [`(left_coset (general_linear_group (k:B
        ring):(B^2^2)group) (x) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))))`;
        `z:B`; `m:int`; `n:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th; FST; SND]) THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
       (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
       (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
       k)) (m)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))) (IMAGE
       (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
       ring):(A^2^2)group)))) | z | z IN ring_carrier k} (\d. ring_mul r0
      (ring_sum r0 Fs (\c. ring_mul r0 (f((@y:B^2^2. y IN (c))))
         ((g:B^2^2->R)((group_mul (general_linear_group (k:B ring):(B^2^2)group)
             ((group_inv (general_linear_group (k:B ring):(B^2^2)group)
             ((@y:B^2^2. y IN (c))))) ((@y:B^2^2. y IN (d))))))))
      (ring_1 r0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d:B^2^2->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o
        SYM))) THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group))))`; `d:B^2^2->bool`] GL2_LEFT_COSET_SELECT) THEN
        ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `(group_mul
         (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1 k)
         (z) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group (k:B
         ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
         (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
         ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
         ((h:A->B) p)) (n)))))` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[hecke_convolution] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_SUM] THEN
    MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [EXPAND_TAC "Fs" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `c:B^2^2->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:B^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) ASSUME_TAC) THEN
    MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
        (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group))))`; `c:B^2^2->bool`] GL2_LEFT_COSET_SELECT) THEN
        ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `y:B^2^2` THEN
         ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))] THEN
    ASM_CASES_TAC `(f:B^2^2->R)((@y:B^2^2. y IN (c))) = ring_0 r0` THENL
     [ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
    REMOVE_THEN "inF2" (MP_TAC o SPEC `(@y:B^2^2. y IN (c))`) THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r0 Fs (\c. ring_mul r0 (f((@y:B^2^2. y IN (c))))
      (ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
          (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
          (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
          (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
          z IN ring_carrier k} (\d. ring_mul r0
         ((g:B^2^2->R)((group_mul (general_linear_group (k:B ring):(B^2^2)group)
             ((group_inv (general_linear_group (k:B ring):(B^2^2)group)
             ((@y:B^2^2. y IN (c))))) ((@y:B^2^2. y IN (d)))))) (ring_1 r0))))`
             THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r0:R ring`; `Fs:(B^2^2->bool)->bool`; `{left_coset
       (general_linear_group (k:B ring):(B^2^2)group) (group_mul
       (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) z
       (ring_0 k) (ring_1 k)) (group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
       k)) (m)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))) (IMAGE
       (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
       ring):(A^2^2)group)))) | z | z IN ring_carrier k}`;
      `Fs:(B^2^2->bool)->bool`;
      `{d | d IN {left_coset (general_linear_group (k:B ring):(B^2^2)group)
          (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
          (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group
          (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
          z IN ring_carrier k} /\ ?c. c IN Fs /\
            ~((g:B^2^2->R)((group_mul (general_linear_group (k:B
                ring):(B^2^2)group) ((group_inv (general_linear_group (k:B
                ring):(B^2^2)group) ((@y:B^2^2. y IN (c))))) ((@y:B^2^2. y IN
                (d))))) = ring_0 r0)}`;
      `\c:B^2^2->bool. (f:B^2^2->R)((@y:B^2^2. y IN (c)))`;
      `\c d:B^2^2->bool. (g:B^2^2->R)((group_mul (general_linear_group (k:B
          ring):(B^2^2)group) ((group_inv (general_linear_group (k:B
          ring):(B^2^2)group) ((@y:B^2^2. y IN (c))))) ((@y:B^2^2. y IN
          (d)))))`;
      `\d:B^2^2->bool. ring_1(r0:R ring)`] fubini) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET_REFL];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `IMAGE (\cd. left_coset (general_linear_group (k:B
            ring):(B^2^2)group) ((@y:B^2^2. y IN (FST cd))) (SND cd))
                      ((Fs:(B^2^2->bool)->bool) CROSS {left_coset
                          (general_linear_group (k:B ring):(B^2^2)group) x
                          (IMAGE (ring_matrix_map (h:A->B))
                          (group_carrier((general_linear_group (r:A
                          ring):(A^2^2)group)))) | x | x IN group_carrier
                          (general_linear_group (k:B ring):(B^2^2)group) /\
                          ~((g:B^2^2->R) x = ring_0 r0)})` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_CROSS THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
                    FST; SND] THEN
        X_GEN_TAC `d:B^2^2->bool` THEN
        DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2
          ASSUME_TAC (ASSUME_TAC o SYM))) (X_CHOOSE_THEN `c:B^2^2->bool`
          STRIP_ASSUME_TAC)) THEN
        USE_THEN "inF1" (MP_TAC o SPEC `c:B^2^2->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `x0:B^2^2` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
          (ASSUME_TAC o SYM))) THEN
        MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
            (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
            ring):(A^2^2)group))))`; `c:B^2^2->bool`] GL2_LEFT_COSET_SELECT)
            THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x0:B^2^2` THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
        MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
            (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
            ring):(A^2^2)group))))`; `d:B^2^2->bool`] GL2_LEFT_COSET_SELECT)
            THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `(group_mul
             (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2 (ring_1
             k) (z) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group
             (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
             ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
             (ring_1 k)) (m)) (group_zpow (general_linear_group (k:B
             ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
             ((h:A->B) p)) (n)))))` THEN
          ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; nzG];
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))] THEN
        EXISTS_TAC `c:B^2^2->bool` THEN
        EXISTS_TAC `(left_coset (general_linear_group (k:B ring):(B^2^2)group)
            ((group_mul (general_linear_group (k:B ring):(B^2^2)group)
            ((group_inv (general_linear_group (k:B ring):(B^2^2)group)
            ((@y:B^2^2. y IN (c))))) ((@y:B^2^2. y IN (d))))) (IMAGE
            (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
            ring):(A^2^2)group)))))` THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN
          W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
              LEFT_COSET_LEFT_COSET
            (lhand w))) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN
              SUBST1_TAC] THEN
          ASM_SIMP_TAC[lmulinv];
          EXISTS_TAC `(group_mul (general_linear_group (k:B ring):(B^2^2)group)
              ((group_inv (general_linear_group (k:B ring):(B^2^2)group)
              ((@y:B^2^2. y IN (c))))) ((@y:B^2^2. y IN (d))))` THEN
          ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
        SIMP_TAC[SUBSET; IN_ELIM_THM];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_1];
        MESON_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN SMT_TAC[]];
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:B^2^2->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r0 {left_coset (general_linear_group (k:B ring):(B^2^2)group)
       (group_mul (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
       (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul (general_linear_group (k:B
       ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
       ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
       k)) (m)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
       (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))) (IMAGE
       (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
       ring):(A^2^2)group)))) | z | z IN ring_carrier k} (\d.
       (g:B^2^2->R)((group_mul (general_linear_group (k:B ring):(B^2^2)group)
       ((group_inv (general_linear_group (k:B ring):(B^2^2)group) ((@y:B^2^2. y
       IN (c))))) ((@y:B^2^2. y IN (d))))))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_RID];
      ALL_TAC] THEN
  USE_THEN "inF1" (MP_TAC o SPEC `c:B^2^2->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B^2^2` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o SYM))) THEN
  MP_TAC(ISPECL [`(general_linear_group (k:B ring):(B^2^2)group)`; `(IMAGE
      (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group (r:A
      ring):(A^2^2)group))))`; `c:B^2^2->bool`] GL2_LEFT_COSET_SELECT) THEN
      ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x0:B^2^2` THEN
       ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))] THEN
  USE_THEN "key" (MP_TAC o SPEC `c:B^2^2->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o
      SYM))) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
    `g:B^2^2->R`; `(@y:B^2^2. y IN (c))`; `z:B`; `FST (@q:int#int. ?z. z IN
        ring_carrier k /\ (c) = (left_coset (general_linear_group (k:B
        ring):(B^2^2)group) ((group_mul (general_linear_group (k:B
        ring):(B^2^2)group) ((ring_mat2 (ring_1 k) (z) (ring_0 k) (ring_1 k)))
        ((group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B) p)
        (ring_0 k) (ring_0 k) (ring_1 k)) (FST q)) (group_zpow
        (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
        (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND q)))))) (IMAGE (ring_matrix_map
        (h:A->B)) (group_carrier((general_linear_group (r:A
        ring):(A^2^2)group))))))`; `SND (@q:int#int. ?z. z IN ring_carrier k /\
        (c) = (left_coset (general_linear_group (k:B ring):(B^2^2)group)
        ((group_mul (general_linear_group (k:B ring):(B^2^2)group) ((ring_mat2
        (ring_1 k) (z) (ring_0 k) (ring_1 k))) ((group_mul (general_linear_group
        (k:B ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
        (ring_1 k)) (FST q)) (group_zpow (general_linear_group (k:B
        ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
        ((h:A->B) p)) (SND q)))))) (IMAGE (ring_matrix_map (h:A->B))
        (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))))`;
        `m:int`; `n:int`]
    GL2_SATAKE_INNER_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* S f (m,n) sums f over the left cosets n(z) diag(p^m,p^n) U, z in k; S     *)
(* is additive, r0-linear and multiplicative into finitely supported         *)
(* int#int->R (convolution), with S 1 = X^(0,0),                             *)
(* S T_p = q X^(1,0) + X^(0,1) and S T(scalar p) = X^(1,1).                   *)
let GL2_EXISTS_HECKE_SATAKE_ALGHOM =
  let h4mul = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) f g m n.
       DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
       f IN (hecke_functions (general_linear_group (k:B ring):(B^2^2)group)
           (IMAGE (ring_matrix_map (h:A->B))
           (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
           (r0:R ring)) /\ g IN (hecke_functions (general_linear_group (k:B
           ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
           (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
           (r0:R ring))
       ==> ring_sum r0 {left_coset (general_linear_group (k:B
           ring):(B^2^2)group) (group_mul (general_linear_group (k:B
           ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
           (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
           (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B)
           p) (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow
           (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
           (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map
           (h:A->B)) (group_carrier((general_linear_group (r:A
           ring):(A^2^2)group)))) | z | z IN ring_carrier k} (\c.
           (hecke_convolution (general_linear_group (k:B ring):(B^2^2)group)
           (IMAGE (ring_matrix_map (h:A->B))
           (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
           (r0:R ring)) f g ((@y:B^2^2. y IN (c)))) =
           ring_sum r0 (:int#int)
            (\ij. ring_mul r0 (ring_sum (r0:R ring) {left_coset
                (general_linear_group (k:B ring):(B^2^2)group) (group_mul
                (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul
                (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST ij))
                (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                ij)))) (IMAGE (ring_matrix_map (h:A->B))
                (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
                | z | z IN ring_carrier k} (\c. f((@y:B^2^2. y IN (c)))))
                (ring_sum (r0:R ring) {left_coset (general_linear_group (k:B
                ring):(B^2^2)group) (group_mul (general_linear_group (k:B
                ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1
                k)) (group_mul (general_linear_group (k:B ring):(B^2^2)group)
                (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (m -
                FST ij)) (group_zpow (general_linear_group (k:B
                ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                ((h:A->B) p)) (n - SND ij)))) (IMAGE (ring_matrix_map (h:A->B))
                (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
                | z | z IN ring_carrier k} (\c. g((@y:B^2^2. y IN (c))))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
      `f:B^2^2->R`; `g:B^2^2->R`; `m:int`; `n:int`] GL2_SATAKE_CONVOLUTION_SUM)
          THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
      `f:B^2^2->R`; `\ij:int#int. (ring_sum (r0:R ring) {left_coset
          (general_linear_group (k:B ring):(B^2^2)group) (group_mul
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) z
          (ring_0 k) (ring_1 k)) (group_mul (general_linear_group (k:B
          ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (m - FST ij)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (n - SND ij)))) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
          z IN ring_carrier k} (\c. g((@y:B^2^2. y IN (c)))))`]
          GL2_SATAKE_REGROUP_SUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM]; DISCH_THEN(ACCEPT_TAC o SYM)]) in
  let h4mul = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) f g m n.
       DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
       f IN (hecke_functions (general_linear_group (k:B ring):(B^2^2)group)
           (IMAGE (ring_matrix_map (h:A->B))
           (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
           (r0:R ring)) /\ g IN (hecke_functions (general_linear_group (k:B
           ring):(B^2^2)group) (IMAGE (ring_matrix_map (h:A->B))
           (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
           (r0:R ring))
       ==> ring_sum r0 {left_coset (general_linear_group (k:B
           ring):(B^2^2)group) (group_mul (general_linear_group (k:B
           ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
           (group_mul (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
           (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 ((h:A->B)
           p) (ring_0 k) (ring_0 k) (ring_1 k)) (m)) (group_zpow
           (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k)
           (ring_0 k) (ring_0 k) ((h:A->B) p)) (n)))) (IMAGE (ring_matrix_map
           (h:A->B)) (group_carrier((general_linear_group (r:A
           ring):(A^2^2)group)))) | z | z IN ring_carrier k} (\c.
           (hecke_convolution (general_linear_group (k:B ring):(B^2^2)group)
           (IMAGE (ring_matrix_map (h:A->B))
           (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
           (r0:R ring)) f g ((@y:B^2^2. y IN (c)))) =
           ring_sum r0 (:int#int)
            (\ij. ring_mul r0 (ring_sum (r0:R ring) {left_coset
                (general_linear_group (k:B ring):(B^2^2)group) (group_mul
                (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                (ring_1 k) z (ring_0 k) (ring_1 k)) (group_mul
                (general_linear_group (k:B ring):(B^2^2)group) (group_zpow
                (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2
                ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (FST ij))
                (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND
                ij)))) (IMAGE (ring_matrix_map (h:A->B))
                (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
                | z | z IN ring_carrier k} (\c. f((@y:B^2^2. y IN (c)))))
                (ring_sum (r0:R ring) {left_coset (general_linear_group (k:B
                ring):(B^2^2)group) (group_mul (general_linear_group (k:B
                ring):(B^2^2)group) (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1
                k)) (group_mul (general_linear_group (k:B ring):(B^2^2)group)
                (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
                (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (m -
                FST ij)) (group_zpow (general_linear_group (k:B
                ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                ((h:A->B) p)) (n - SND ij)))) (IMAGE (ring_matrix_map (h:A->B))
                (group_carrier((general_linear_group (r:A ring):(A^2^2)group))))
                | z | z IN ring_carrier k} (\c. g((@y:B^2^2. y IN (c))))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
      `f:B^2^2->R`; `g:B^2^2->R`; `m:int`; `n:int`] GL2_SATAKE_CONVOLUTION_SUM)
          THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
      `f:B^2^2->R`; `\ij:int#int. (ring_sum (r0:R ring) {left_coset
          (general_linear_group (k:B ring):(B^2^2)group) (group_mul
          (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) z
          (ring_0 k) (ring_1 k)) (group_mul (general_linear_group (k:B
          ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k)
          (ring_1 k)) (m - FST ij)) (group_zpow (general_linear_group (k:B
          ring):(B^2^2)group) (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
          ((h:A->B) p)) (n - SND ij)))) (IMAGE (ring_matrix_map (h:A->B))
          (group_carrier((general_linear_group (r:A ring):(A^2^2)group)))) | z |
          z IN ring_carrier k} (\c. g((@y:B^2^2. y IN (c)))))`]
          GL2_SATAKE_REGROUP_SUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM]; DISCH_THEN(ACCEPT_TAC o SYM)]) in
  prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring).
    DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
    FINITE(ring_carrier(quotient_ring r (ideal_generated r {p})))
    ==> ?S:(B^2^2->R)->int#int->R.
         (!f m n.
            f IN hecke_functions (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0
            ==> S f (m,n) =
                ring_sum r0
                 {left_coset (general_linear_group k)
                   (group_mul (general_linear_group k)
                     (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
                     (group_mul (general_linear_group k)
                       (group_zpow (general_linear_group k)
                         (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) m)
                       (group_zpow (general_linear_group k)
                         (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))
                         n)))
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) | z |
                  z IN ring_carrier k}
                 (\c. f(@y. y IN c))) /\
         (!f. f IN hecke_functions (general_linear_group k)
                     (IMAGE (ring_matrix_map h)
                            (group_carrier(general_linear_group r))) r0
              ==> (!mn. S f mn IN ring_carrier r0) /\
                  FINITE {mn | ~(S f mn = ring_0 r0)}) /\
         (!f g.
            f IN hecke_functions (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0 /\
            g IN hecke_functions (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0
            ==> S(\z. ring_add r0 (f z) (g z)) =
                (\mn. ring_add r0 (S f mn) (S g mn)) /\
                S(hecke_convolution (general_linear_group k)
                    (IMAGE (ring_matrix_map h)
                           (group_carrier(general_linear_group r))) r0 f g) =
                (\mn. ring_sum r0 (:int#int)
                        (\ij. ring_mul r0 (S f ij)
                                (S g (FST mn - FST ij,SND mn - SND ij))))) /\
         (!c f.
            c IN ring_carrier r0 /\
            f IN hecke_functions (general_linear_group k)
                   (IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))) r0
            ==> S(\z. ring_mul r0 c (f z)) = (\mn. ring_mul r0 c (S f mn))) /\
         S(hecke_indicator (general_linear_group k)
             (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group r))) r0
             (group_id(general_linear_group k))) =
         (\mn. if mn = (&0,&0) then ring_1 r0 else ring_0 r0) /\
         S(hecke_indicator (general_linear_group k)
             (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group r))) r0
             (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))) =
         (\mn. if mn = (&1,&0)
               then ring_of_num r0
                     (CARD(ring_carrier
                            (quotient_ring r (ideal_generated r {p}))))
               else if mn = (&0,&1) then ring_1 r0 else ring_0 r0) /\
         S(hecke_indicator (general_linear_group k)
             (IMAGE (ring_matrix_map h)
                    (group_carrier(general_linear_group r))) r0
             (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))) =
         (\mn. if mn = (&1,&1) then ring_1 r0 else ring_0 r0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `\(f:B^2^2->R) (mn:int#int). (ring_sum (r0:R ring) {left_coset
      (general_linear_group (k:B ring):(B^2^2)group) (group_mul
      (general_linear_group (k:B ring):(B^2^2)group) (ring_mat2 (ring_1 k) z
      (ring_0 k) (ring_1 k)) (group_mul (general_linear_group (k:B
      ring):(B^2^2)group) (group_zpow (general_linear_group (k:B
      ring):(B^2^2)group) (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1
      k)) (FST mn)) (group_zpow (general_linear_group (k:B ring):(B^2^2)group)
      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)) (SND mn))))
      (IMAGE (ring_matrix_map (h:A->B)) (group_carrier((general_linear_group
      (r:A ring):(A^2^2)group)))) | z | z IN ring_carrier k} (\c. f((@y:B^2^2. y
      IN (c)))))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC GL2_SATAKE_TRANSFORM_FINITE_SUPPORT
       THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN REWRITE_TAC[FUN_EQ_THM]
        THEN
    X_GEN_TAC `mn:int#int` THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
        `f:B^2^2->R`; `g:B^2^2->R`; `ring_1(r0:R ring)`; `FST(mn:int#int)`;
        `SND(mn:int#int)`] GL2_SATAKE_TRANSFORM_LINEAR) THEN
      ASM_REWRITE_TAC[RING_1] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FST; SND] THEN MATCH_MP_TAC h4mul THEN ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `mn:int#int` THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `r0:R ring`;
      `f:B^2^2->R`; `f:B^2^2->R`; `c:R`; `FST(mn:int#int)`;
      `SND(mn:int#int)`] GL2_SATAKE_TRANSFORM_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC GL2_SATAKE_TRANSFORM_UNIT THEN
        ASM_REWRITE_TAC[];
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC GL2_SATAKE_TRANSFORM_TP THEN
        ASM_REWRITE_TAC[];
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC GL2_SATAKE_TRANSFORM_SCALAR THEN
        ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Congruence subgroups K_0(p^n), K_1(p^n) of GL2(k), k the fraction field   *)
(* of r (h:r->k, p a uniformizer), the conductor exponent and newvectors,    *)
(* the normalized principal series (nv the absolute value) and the           *)
(* psi-Whittaker functions.                                                  *)
(* ------------------------------------------------------------------------- *)

let local_congruence_subgroup_0 = new_definition
 `local_congruence_subgroup_0 (r:A ring) (h:A->B) (p:A) (n:num) =
        IMAGE (ring_matrix_map h)
         {y:A^2^2 | y IN group_carrier(general_linear_group r) /\
                    y$2$1 IN ideal_generated r {ring_pow r p n}}`;;

let local_congruence_subgroup_1 = new_definition
 `local_congruence_subgroup_1 (r:A ring) (h:A->B) (p:A) (n:num) =
        IMAGE (ring_matrix_map h)
         {y:A^2^2 | y IN group_carrier(general_linear_group r) /\
                    y$2$1 IN ideal_generated r {ring_pow r p n} /\
                    ring_sub r (y$2$2) (ring_1 r) IN
                    ideal_generated r {ring_pow r p n}}`;;

let GL2_LOWER_IDEAL_SUBGROUP_0 = prove
 (`!(r:A ring) j.
        ring_ideal r j
        ==> {y:A^2^2 | y IN group_carrier(general_linear_group r) /\
                       y$2$1 IN j}
            subgroup_of general_linear_group r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FORALL_RING_MAT2;
              RING_MATRIX_MAT2; RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_0] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_MAT2_COMPONENT] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[IN_RING_IDEAL_NEG] THEN
    MATCH_MP_TAC RING_INV THEN ASM_SIMP_TAC[RING_SUB; RING_MUL];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`;
                         `a':A`; `b':A`; `c':A`; `d':A`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_LMUL; IN_RING_IDEAL_RMUL]]);;

let LOCAL_CONGRUENCE_SUBGROUP_0 = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) n.
        ring_homomorphism(r,k) h
        ==> local_congruence_subgroup_0 r h p n subgroup_of
            general_linear_group k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[local_congruence_subgroup_0] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `general_linear_group r:(A^2^2)group` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC GL2_LOWER_IDEAL_SUBGROUP_0 THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]);;

let LOCAL_CONGRUENCE_SUBGROUPS_SUBSET = prove
 (`!(r:A ring) (h:A->B) (p:A) n.
        local_congruence_subgroup_1 r h p n SUBSET
        local_congruence_subgroup_0 r h p n /\
        local_congruence_subgroup_0 r h p n SUBSET
        IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[local_congruence_subgroup_0; local_congruence_subgroup_1] THEN
  CONJ_TAC THEN MATCH_MP_TAC IMAGE_SUBSET THEN SET_TAC[]);;
