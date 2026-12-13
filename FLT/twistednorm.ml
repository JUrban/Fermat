(* ========================================================================= *)
(* Twisted conjugacy of diagonal matrices in GL_2 over a cyclic Galois       *)
(* extension: a twisted Hilbert 90 form for the norm, the twisted conjugates *)
(* of a diagonal matrix, the twisted centralizer of a diagonal matrix whose  *)
(* entries have quotient of norm different from 1, and Hilbert 90 for GL_2:  *)
(* matrices whose twisted norms of length [l:k] agree are twisted            *)
(* conjugates. The twisted norm is sigma_norm_pow of                         *)
(* lattice_twisted_count.ml.                                                 *)
(* Library/vectorspaces.ml is loaded for                                     *)
(* MODULE_ENDOMORPHISM_INJECTIVE_IMP_SURJECTIVE (an injective k-linear map   *)
(* from l to itself is onto), which the unipotent twisted conjugation        *)
(* statement uses.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 19 theorems of this file are kept.   *)

needs "Library/galois.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/vectorspaces.ml";;
needs "FLT/lattice_twisted_count.ml";;

(* ------------------------------------------------------------------------- *)
(* Norms in a cyclic Galois extension, and invertible 2 x 2 matrices.        *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_NORM_DIV_EQ_1 =
  let twn_finv1 =
  prove
   (`!f x y:A.
          field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
          ~(y = ring_0 f)
          ==> (ring_mul f x (ring_inv f y) = ring_1 f <=> y = x)`,
    FIELD_TAC) in
  prove
   (`!(h:A->B) k l a d.
          finite_extension(k,l) h /\
          a IN ring_carrier l /\ d IN ring_carrier l /\ ~(d = ring_0 l)
          ==> (algebra_norm(k,l) h (ring_div l a d) = ring_1 k <=>
               algebra_norm(k,l) h d = algebra_norm(k,l) h a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring) /\ ring_monomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    ASM_SIMP_TAC[ring_div; ALGEBRA_NORM_MUL; RING_INV; ALGEBRA_NORM_INV] THEN
    MATCH_MP_TAC twn_finv1 THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; ALGEBRA_NORM_EQ_0]);;

let HILBERT_90_CYCLIC_NORM_EQ =
  let twn_fdiv =
  prove(`!f a b y z:A.
          field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
          y IN ring_carrier f /\ z IN ring_carrier f /\
          ~(b = ring_0 f) /\ ~(z = ring_0 f)
          ==> (ring_div f a b = ring_div f y z <=>
               ring_mul f y b = ring_mul f a z)`,
    REWRITE_TAC[ring_div] THEN FIELD_TAC) in
  prove
   (`!(h:A->B) k l g a b.
          finite_extension(k,l) h /\ galois_extension(k,l) h /\
          g IN group_carrier(galois_group(k,l) h) /\
          subgroup_generated (galois_group(k,l) h) {g} = galois_group(k,l) h /\
          a IN ring_carrier l /\ ~(a = ring_0 l) /\
          b IN ring_carrier l /\ ~(b = ring_0 l)
          ==> ((?x. x IN ring_carrier l /\ ~(x = ring_0 l) /\
                    ring_mul l x b = ring_mul l a (g x)) <=>
               algebra_norm(k,l) h b = algebra_norm(k,l) h a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\
                  ring_monomorphism(k,l) (h:A->B)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier l
          ==> (g:B->B) y IN ring_carrier l /\ (g y = ring_0 l <=> y = ring_0 l)`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER];
        MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN
        ASM_MESON_TAC[GALOIS_GROUP_RING_MONOMORPHISM]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `algebra_norm(k,l) (h:A->B) (ring_div l a b) = ring_1 k` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC ALGEBRA_NORM_DIV_EQ_1 THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `algebra_norm(k,l) (h:A->B) (ring_div l a b) = ring_1 k <=>
      h(algebra_norm(k,l) h (ring_div l a b)) = ring_1 l`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[SYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `algebra_norm(k,l) (h:A->B) (ring_div l a b)`;
                     `ring_1 k:A`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_1] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_div l a b:B`]
      ALGEBRA_TRACE_NORM_GALOIS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_DIV];
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `g:B->B`;
                   `ring_div l a b:B`] HILBERT_90_CYCLIC_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_DIV];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `a:B`; `b:B`; `y:B`; `(g:B->B) y`]
      twn_fdiv) THEN
    ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert 90 for GL_2 over a cyclic Galois extension: if sg generates the   *)
(* Galois group and the twisted norms of d1 and d2 of length [l:k] agree,    *)
(* then d2 = m^-1 d1 sg(m) for some m in GL_2.                               *)
(* The proof uses a dual family th, cf for the Galois group: the sum of cf   *)
(* i * f(th i) is 1 if f = I, else 0.                                        *)
(* For [l:k] = 2: if N(d) has nonzero discriminant and N(e) has the same     *)
(* trace and determinant as N(d), then e = x^-1 d sg(x) for some x in GL_2.  *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_SUM_MUL_EXCHANGE = prove
 (`!(r:A ring) (u:K->bool) (v:L->bool) (p:K->L->A) (c:L->A) (d:K->A)
    (q:K->L->A).
        FINITE u /\ FINITE v /\
        (!j. j IN v ==> c j IN ring_carrier r) /\
        (!s. s IN u ==> d s IN ring_carrier r) /\
        (!s j. s IN u /\ j IN v
               ==> p s j IN ring_carrier r /\ q s j IN ring_carrier r /\
                   ring_mul r (p s j) (c j) = ring_mul r (d s) (q s j))
        ==> ring_sum r v (\j. ring_mul r (ring_sum r u (\s. p s j)) (c j)) =
            ring_sum r u (\s. ring_mul r (d s) (ring_sum r v (\j. q s j)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum r v (\j:L. ring_sum r u (\s:K. ring_mul r (p s j)
                                                   ((c:L->A) j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
    BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:K` THEN DISCH_TAC THEN
  BETA_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum r v (\j:L. ring_mul r ((d:K->A) s) (q s j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[]]);;

let GALOIS_GROUP_DUAL_FAMILY =
  let twn_s6a = prove
   (`!(h:A->B) (k:A ring) (l:B ring) (n:num) (w:num->B) (w':num->B) (x:B).
          ring_homomorphism(k,l) h /\ free_basis (k,l) h n w /\
          (!j:num. w' j IN ring_carrier l) /\
          (!i j:num. i < n /\ j < n
                     ==> algebra_trace (k,l) h (ring_mul l (w i) (w' j)) =
                         if i = j then ring_1 k else ring_0 k) /\
          x IN ring_carrier l
          ==> x = ring_sum l {j:num | j < n}
                    (\j. ring_mul l
                          (h(algebra_trace (k,l) h (ring_mul l x (w' j))))
                          (w j))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [free_basis]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPEC `x:B` o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!j:num. j < n
              ==> algebra_trace (k,l) (h:A->B) (ring_mul l x (w' j)) = c j`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
      ASM_SIMP_TAC[ALGEBRA_TRACE_LINCOMB_MUL; FINITE_NUMSEG_LT;
                   IN_ELIM_THM] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_sum k {i:num | i < n}
                    (\i. if i = j then (c:num->A) j else ring_0 k)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
        ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM]];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum l {j:num | j < n}
                  (\j. ring_mul l ((h:A->B)((c:num->A) j)) (w j))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]]) in
  let twn_s6b = prove
   (`!(h:A->B) (k:A ring) (l:B ring) (n:num) (w:num->B) (w':num->B)
      (g:B->B) (x:B).
          finite_extension(k,l) h /\ galois_extension(k,l) h /\
          free_basis (k,l) h n w /\
          (!j:num. w' j IN ring_carrier l) /\
          (!i j:num. i < n /\ j < n
                     ==> algebra_trace (k,l) h (ring_mul l (w i) (w' j)) =
                         if i = j then ring_1 k else ring_0 k) /\
          g IN group_carrier(galois_group(k,l) h) /\ x IN ring_carrier l
          ==> g x = ring_sum l (group_carrier(galois_group(k,l) h))
                      (\s. ring_mul l (s x)
                            (ring_sum l {j:num | j < n}
                               (\j. ring_mul l (s (w' j)) (g (w j)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `!j:num. j < n ==> (w:num->B) j IN ring_carrier l`
    ASSUME_TAC THENL [ASM_SMT_TAC[free_basis]; ALL_TAC] THEN
    SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:B->B. f IN group_carrier(galois_group(k,l) (h:A->B))
               ==> ring_homomorphism(l,l) f /\
                   (!y. y IN ring_carrier l ==> f y IN ring_carrier l) /\
                   (!c. c IN ring_carrier k ==> f(h c) = h c)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; PERMUTES_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `w:num->B`;
                   `w':num->B`; `x:B`] twn_s6a) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_sum l {j:num | j < n}
       (\j. ring_mul l
             (ring_sum l (group_carrier(galois_group(k,l) (h:A->B)))
                (\s. s(ring_mul l x ((w':num->B) j))))
             ((g:B->B)(w j)))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `ring_homomorphism(l,l) (g:B->B)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o ISPECL
       [`\j:num. ring_mul l ((h:A->B)(algebra_trace (k,l) h
                    (ring_mul l x ((w':num->B) j)))) (w j)`;
        `{j:num | j < n}`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL;
                     ALGEBRA_TRACE_NORM_IN_CARRIER];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                     `ring_mul l x ((w':num->B) j)`]
        ALGEBRA_TRACE_NORM_GALOIS) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      ASM_SIMP_TAC[ISPECL [`l:B ring`; `l:B ring`] RING_HOMOMORPHISM_MUL;
                   ALGEBRA_TRACE_NORM_IN_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_SUM_MUL_EXCHANGE THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL;
                 ISPECL [`l:B ring`; `l:B ring`] RING_HOMOMORPHISM_MUL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN
    ASM_SIMP_TAC[]) in
  let twn_ar6a = RING_RULE
   `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
              ==> ring_mul r (ring_sub r a (ring_1 r)) b =
                  ring_sub r (ring_mul r b a) b` in
  let twn_ar6b = RING_RULE
   `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
              ==> ring_mul r (ring_sub r a (ring_0 r)) b =
                  ring_sub r (ring_mul r b a) (ring_0 r)` in
  prove
   (`!(h:A->B) (k:A ring) (l:B ring).
        finite_extension(k,l) h /\ galois_extension(k,l) h
        ==> ?r (th:num->B) (cf:num->B).
              (!i:num. i < r
                       ==> th i IN ring_carrier l /\ cf i IN ring_carrier l) /\
              !f. f IN group_carrier(galois_group(k,l) h)
                  ==> ring_sum l {i:num | i < r}
                        (\i. ring_mul l (cf i) (f(th i))) =
                      if f = I then ring_1 l else ring_0 l`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `field(k:A ring) /\ field(l:B ring) /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:B->B. f IN group_carrier(galois_group(k,l) (h:A->B))
               ==> ring_homomorphism(l,l) f /\
                   (!y. y IN ring_carrier l ==> f y IN ring_carrier l)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; PERMUTES_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(I:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
    ASSUME_TAC THENL [SMT_TAC[GROUP_ID; GALOIS_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. (if p then ring_1 l else ring_0 l) IN ring_carrier (l:B ring)`
    ASSUME_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
    SPEC_TAC(`extension_degree(k,l) (h:A->B)`, `n:num`) THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_TAC `w:num->B`) THEN
    SUBGOAL_THEN `!j:num. j < n ==> (w:num->B) j IN ring_carrier l`
    ASSUME_TAC THENL [ASM_SMT_TAC[free_basis]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit k (basis_discriminant (k,l) (h:A->B) n w)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT] THEN CONJ_TAC THENL
       [REWRITE_TAC[basis_discriminant; RING_DET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `w:num->B`]
        BASIS_DISCRIMINANT_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `x:B` THEN
      REWRITE_TAC[TAUT `~(p /\ q /\ r) <=> p /\ q ==> ~r`] THEN
      STRIP_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `\s:B->B. s x`]
        GALOIS_GROUP_INDEPENDENT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                       `ring_mul (l:B ring) (x:B) y`]
          ALGEBRA_TRACE_NORM_GALOIS) THEN
        ASM_SIMP_TAC[RING_MUL;
                     ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                       RING_HOMOMORPHISM_0] THEN
        DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC RING_SUM_EQ THEN
        ASM_SIMP_TAC[ISPECL [`l:B ring`; `l:B ring`] RING_HOMOMORPHISM_MUL];
        DISCH_THEN(MP_TAC o SPEC `I:B->B`) THEN ASM_SIMP_TAC[I_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `w:num->B`]
      ALGEBRA_TRACE_DUAL_BASIS_EXISTS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w':num->B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `w:num->B`; `w':num->B`] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
      `\s:B->B. ring_sub l
                 (ring_sum l {j:num | j < n}
                    (\j. ring_mul l (s((w':num->B) j)) ((g:B->B)(w j))))
                 (if s = g then ring_1 l else ring_0 l)`]
      GALOIS_GROUP_INDEPENDENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC RING_SUB THEN
        ASM_REWRITE_TAC[RING_SUM];
        ALL_TAC] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `ring_sub l
         (ring_sum l (group_carrier(galois_group(k,l) (h:A->B)))
            (\f. ring_mul l (f (y:B))
                  (ring_sum l {j:num | j < n}
                     (\j. ring_mul l (f((w':num->B) j)) ((g:B->B)(w j))))))
         (ring_sum l (group_carrier(galois_group(k,l) h))
            (\f. if f = g then g y else ring_0 l))` THEN
      CONJ_TAC THENL
       [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
          BETA_TAC THEN CONJ_TAC THENL
           [ASM_SIMP_TAC[RING_MUL; RING_SUM];
            COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
        BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC twn_ar6a THEN
          ASM_SIMP_TAC[RING_SUM];
          MATCH_MP_TAC twn_ar6b THEN ASM_SIMP_TAC[RING_SUM]];
        MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `w:num->B`;
                       `w':num->B`; `g:B->B`; `y:B`] twn_s6b) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[RING_SUM_DELTA; RING_SUB_REFL]];
      DISCH_THEN(MP_TAC o SPEC `I:B->B`) THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUM; I_THM;
                   ISPEC `I:B->B` EQ_SYM_EQ]]);;

let GENERAL_LINEAR_GROUP_2_SIGMA_NORM_POW_EQ_TWISTED_CONJ =
  let twn_ar4 = RING_RULE
   `!r a b c d e:A.
      a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
      d IN ring_carrier r /\ e IN ring_carrier r /\
      ring_add r a b = ring_add r c d
      ==> ring_add r a (ring_add r e b) = ring_add r (ring_add r d c) e` in
  let twn_ar5 = RING_RULE
   `!r a x y:A.
      a IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
      ring_add r a x = ring_add r y a
      ==> x = y` in
  let twn_s4 = prove
   (`!(r:A ring) (f:num->A) (n:num).
          (!j:num. f j IN ring_carrier r) /\ f n = f 0
          ==> ring_sum r {j:num | j < n} (\j. f(SUC j)) =
              ring_sum r {j:num | j < n} f`,
    (* Library/ringtheory.ml *)
    MATCH_ACCEPT_TAC RING_SUM_LT_ROTATE) in
  let twn_ar7 = RING_RULE
   `!r c x1 x2 u1 u2:A.
      c IN ring_carrier r /\ x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
      u1 IN ring_carrier r /\ u2 IN ring_carrier r
      ==> ring_add r (ring_mul r (ring_mul r c x1) u1)
                     (ring_mul r (ring_mul r c x2) u2) =
          ring_mul r c (ring_add r (ring_mul r x1 u1) (ring_mul r x2 u2))` in
  let twn_ar7b = RING_RULE
   `!r c x1 x2 u1 u2:A.
      c IN ring_carrier r /\ x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
      u1 IN ring_carrier r /\ u2 IN ring_carrier r
      ==> ring_add r (ring_mul r u1 (ring_mul r c x1))
                     (ring_mul r u2 (ring_mul r c x2)) =
          ring_mul r c (ring_add r (ring_mul r u1 x1) (ring_mul r u2 x2))` in
  let twn_linr = prove
   (`!(r:A ring) (s:num->bool) (c:num->A) (x1:num->A) (x2:num->A) (u1:A) (u2:A).
       FINITE s /\ (!j. c j IN ring_carrier r) /\
       (!j. x1 j IN ring_carrier r) /\ (!j. x2 j IN ring_carrier r) /\
       u1 IN ring_carrier r /\ u2 IN ring_carrier r
       ==> ring_add r
            (ring_mul r (ring_sum r s (\j. ring_mul r (c j) (x1 j))) u1)
            (ring_mul r (ring_sum r s (\j. ring_mul r (c j) (x2 j))) u2) =
           ring_sum r s (\j. ring_mul r (c j)
                (ring_add r (ring_mul r (x1 j) u1) (ring_mul r (x2 j) u2)))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_MUL] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_ADD; RING_MUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC twn_ar7 THEN ASM_REWRITE_TAC[]) in
  let twn_linl = prove
   (`!(r:A ring) (s:num->bool) (c:num->A) (x1:num->A) (x2:num->A) (u1:A) (u2:A).
       FINITE s /\ (!j. c j IN ring_carrier r) /\
       (!j. x1 j IN ring_carrier r) /\ (!j. x2 j IN ring_carrier r) /\
       u1 IN ring_carrier r /\ u2 IN ring_carrier r
       ==> ring_add r
            (ring_mul r u1 (ring_sum r s (\j. ring_mul r (c j) (x1 j))))
            (ring_mul r u2 (ring_sum r s (\j. ring_mul r (c j) (x2 j)))) =
           ring_sum r s (\j. ring_mul r (c j)
                (ring_add r (ring_mul r u1 (x1 j)) (ring_mul r u2 (x2 j))))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_ADD; RING_MUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC twn_ar7b THEN ASM_REWRITE_TAC[]) in
  let twn_sc = prove
   (`!(l:B ring) (sg:B->B) (c:num->B) (x1:num->B) (x2:num->B) (y1:num->B)
      (y2:num->B) (u1:B) (u2:B) (v1:B) (v2:B) (n:num).
       ring_homomorphism(l,l) sg /\
       (!j. c j IN ring_carrier l) /\ (!j. x1 j IN ring_carrier l) /\
       (!j. x2 j IN ring_carrier l) /\ (!j. y1 j IN ring_carrier l) /\
       (!j. y2 j IN ring_carrier l) /\
       u1 IN ring_carrier l /\ u2 IN ring_carrier l /\
       v1 IN ring_carrier l /\ v2 IN ring_carrier l /\
       (!j. sg(c j) = c(SUC j)) /\
       (!j. ring_add l (ring_mul l (x1(SUC j)) u1) (ring_mul l (x2(SUC j)) u2) =
            ring_add l (ring_mul l v1 (sg(y1 j))) (ring_mul l v2 (sg(y2 j)))) /\
       c n = c 0 /\ x1 n = x1 0 /\ x2 n = x2 0
       ==> ring_add l
            (ring_mul l
              (ring_sum l {j | j < n} (\j. ring_mul l (c j) (x1 j))) u1)
            (ring_mul l
              (ring_sum l {j | j < n} (\j. ring_mul l (c j) (x2 j))) u2) =
           ring_add l
            (ring_mul l v1
              (sg(ring_sum l {j | j < n} (\j. ring_mul l (c j) (y1 j)))))
            (ring_mul l v2
              (sg(ring_sum l {j | j < n} (\j. ring_mul l (c j) (y2 j)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `FINITE {j:num | j < n}` ASSUME_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN ring_carrier l ==> (sg:B->B) x IN ring_carrier l`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:num->B. (!j. y j IN ring_carrier l)
        ==> (sg:B->B)(ring_sum l {j | j < n} (\j. ring_mul l (c j) (y j))) =
            ring_sum l {j | j < n} (\j. ring_mul l (c(SUC j)) (sg(y j)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o ISPECL
       [`\j:num. ring_mul l ((c:num->B) j) (y j)`; `{j:num | j < n}`] o
       MATCH_MP RING_HOMOMORPHISM_SUM) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN BETA_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[twn_linr] THEN ASM_SIMP_TAC[twn_linl] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`;
      `\j. ring_mul l ((c:num->B) j)
             (ring_add l (ring_mul l ((x1:num->B) j) (u1:B))
                         (ring_mul l ((x2:num->B) j) (u2:B)))`;
      `n:num`] twn_s4)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_ADD]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[]) in
  let twn_scm = REWRITE_RULE[IMP_IMP]
   (UNDISCH(SPEC_ALL(REWRITE_RULE[IMP_CONJ] twn_sc))) in
  let twn_ent = prove
   (`!(a:A^2^2) (b:A^2^2). a = b
       ==> a$1$1 = b$1$1 /\ a$1$2 = b$1$2 /\ a$2$1 = b$2$1 /\ a$2$2 = b$2$2`,
    SIMP_TAC[]) in
  let twn_s5 = prove
   (`!(l:B ring) (sg:B->B) (c:num->B) (mq:num->B^2^2) (d1:B^2^2) (d2:B^2^2)
      (n:num) (w:num->num->B).
       ring_homomorphism(l,l) sg /\
       (!j. c j IN ring_carrier l) /\ (!j. ring_matrix l (mq j)) /\
       ring_matrix l d1 /\ ring_matrix l d2 /\
       (!j. sg(c j) = c(SUC j)) /\
       (!j. ring_matrix_mul l (mq(SUC j)) d2 =
            ring_matrix_mul l d1 (ring_matrix_map sg (mq j))) /\
       c n = c 0 /\ mq n = mq 0 /\
       (!p q. w p q =
              ring_sum l {j | j < n} (\j. ring_mul l (c j) ((mq j)$p$q)))
       ==> ring_matrix_mul l (ring_mat2 (w 1 1) (w 1 2) (w 2 1) (w 2 2)) d2 =
           ring_matrix_mul l d1
            (ring_matrix_map sg (ring_mat2 (w 1 1) (w 1 2) (w 2 1) (w 2 2)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!x:B. x IN ring_carrier l ==> (sg:B->B) x IN ring_carrier l`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!j. ((mq:num->B^2^2) j)$1$1 IN ring_carrier l /\
           (mq j)$1$2 IN ring_carrier l /\
           (mq j)$2$1 IN ring_carrier l /\ (mq j)$2$2 IN ring_carrier l) /\
      ((d1:B^2^2)$1$1 IN ring_carrier l /\ d1$1$2 IN ring_carrier l /\
       d1$2$1 IN ring_carrier l /\ d1$2$2 IN ring_carrier l) /\
      ((d2:B^2^2)$1$1 IN ring_carrier l /\ d2$1$2 IN ring_carrier l /\
       d2$2$1 IN ring_carrier l /\ d2$2$2 IN ring_carrier l)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM RING_MATRIX_2_COMPONENTS]; ALL_TAC] THEN
    SUBGOAL_THEN `!p q. (w:num->num->B) p q IN ring_carrier l` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix l (ring_mat2 ((w:num->num->B) 1 1) (w 1 2) (w 2 1) (w 2 2)) /\
      ring_matrix l (ring_matrix_map (sg:B->B)
                      (ring_mat2 (w 1 1) (w 1 2) (w 2 1) (w 2 2))) /\
      (!j. ring_matrix l (ring_matrix_map sg ((mq:num->B^2^2) j)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_2_COMPONENTS; RING_MATRIX_MAT2;
                   RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH;
                   RING_MAT2_COMPONENT; RING_SUM];
      ALL_TAC] THEN
    UNDISCH_TAC
     `!j. ring_matrix_mul l ((mq:num->B^2^2)(SUC j)) (d2:B^2^2) =
          ring_matrix_mul l d1 (ring_matrix_map (sg:B->B) (mq j))` THEN
    DISCH_THEN(MP_TAC o GEN `j:num` o MATCH_MP twn_ent o SPEC `j:num`) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_2; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2;
                 ARITH; RING_MAT2_COMPONENT; RING_SUM; RING_MATRIX_MAT2;
                 RING_MATRIX_2_COMPONENTS] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC twn_scm THEN
    BETA_TAC THEN ASM_REWRITE_TAC[]) in
  let twn_ar1 = RING_RULE
   `!r a x11 x12 x21 x22 y11 y12 y21 y22:A.
        a IN ring_carrier r /\ x11 IN ring_carrier r /\
        x12 IN ring_carrier r /\ x21 IN ring_carrier r /\
        x22 IN ring_carrier r /\ y11 IN ring_carrier r /\
        y12 IN ring_carrier r /\ y21 IN ring_carrier r /\
        y22 IN ring_carrier r /\
        ring_mul r x11 x22 = ring_mul r x12 x21 /\
        ring_mul r y11 y22 = ring_mul r y12 y21 /\
        ring_add r (ring_mul r y11 x22) (ring_mul r x11 y22) =
        ring_add r (ring_mul r y12 x21) (ring_mul r x12 y21)
        ==> ring_mul r (ring_add r (ring_mul r a x11) y11)
                       (ring_add r (ring_mul r a x22) y22) =
            ring_mul r (ring_add r (ring_mul r a x12) y12)
                       (ring_add r (ring_mul r a x21) y21)` in
  let twn_ar2 = RING_RULE
   `!r a x11 x12 x21 x22 y11 y12 y21 y22 z11 z12 z21 z22:A.
        a IN ring_carrier r /\ x11 IN ring_carrier r /\
        x12 IN ring_carrier r /\ x21 IN ring_carrier r /\
        x22 IN ring_carrier r /\ y11 IN ring_carrier r /\
        y12 IN ring_carrier r /\ y21 IN ring_carrier r /\
        y22 IN ring_carrier r /\ z11 IN ring_carrier r /\
        z12 IN ring_carrier r /\ z21 IN ring_carrier r /\
        z22 IN ring_carrier r /\
        ring_add r (ring_mul r x11 z22) (ring_mul r z11 x22) =
        ring_add r (ring_mul r x12 z21) (ring_mul r z12 x21) /\
        ring_add r (ring_mul r y11 z22) (ring_mul r z11 y22) =
        ring_add r (ring_mul r y12 z21) (ring_mul r z12 y21)
        ==> ring_add r (ring_mul r (ring_add r (ring_mul r a x11) y11) z22)
                       (ring_mul r z11 (ring_add r (ring_mul r a x22) y22)) =
            ring_add r (ring_mul r (ring_add r (ring_mul r a x12) y12) z21)
                       (ring_mul r z12 (ring_add r (ring_mul r a x21) y21))` in
  let twn_s7 = prove
   (`!(r:A ring) (s:K->bool) (a:K->A) (x11:K->A) (x12:K->A) (x21:K->A)
      (x22:K->A).
        FINITE s /\
        (!i. i IN s
             ==> a i IN ring_carrier r /\ x11 i IN ring_carrier r /\
                 x12 i IN ring_carrier r /\ x21 i IN ring_carrier r /\
                 x22 i IN ring_carrier r) /\
        (!i. i IN s
             ==> ring_mul r (x11 i) (x22 i) = ring_mul r (x12 i) (x21 i)) /\
        (!i j. i IN s /\ j IN s
               ==> ring_add r (ring_mul r (x11 i) (x22 j))
                              (ring_mul r (x11 j) (x22 i)) =
                   ring_add r (ring_mul r (x12 i) (x21 j))
                              (ring_mul r (x12 j) (x21 i)))
        ==> ring_mul r (ring_sum r s (\i. ring_mul r (a i) (x11 i)))
                       (ring_sum r s (\i. ring_mul r (a i) (x22 i))) =
            ring_mul r (ring_sum r s (\i. ring_mul r (a i) (x12 i)))
                       (ring_sum r s (\i. ring_mul r (a i) (x21 i)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!t:K->bool. FINITE t
          ==> t SUBSET (s:K->bool)
              ==> ring_mul (r:A ring)
                   (ring_sum r t (\i. ring_mul r ((a:K->A) i) ((x11:K->A) i)))
                   (ring_sum r t (\i. ring_mul r (a i) ((x22:K->A) i))) =
                  ring_mul r
                   (ring_sum r t (\i. ring_mul r (a i) ((x12:K->A) i)))
                   (ring_sum r t (\i. ring_mul r (a i) ((x21:K->A) i))) /\
                  !j:K. j IN s
                        ==> ring_add r
                             (ring_mul r
                               (ring_sum r t (\i. ring_mul r (a i) (x11 i)))
                               (x22 j))
                             (ring_mul r (x11 j)
                               (ring_sum r t (\i. ring_mul r (a i) (x22 i)))) =
                            ring_add r
                             (ring_mul r
                               (ring_sum r t (\i. ring_mul r (a i) (x12 i)))
                               (x21 j))
                             (ring_mul r (x12 j)
                               (ring_sum r t (\i. ring_mul r (a i) (x21 i))))`
    (fun th -> ASM_MESON_TAC[th; SUBSET_REFL]) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL_LZERO; RING_MUL_RZERO;
                   RING_0; RING_ADD_LZERO];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:K`; `t:K->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC twn_ar1 THEN ASM_SIMP_TAC[RING_SUM];
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN MATCH_MP_TAC twn_ar2 THEN
      ASM_SIMP_TAC[RING_SUM]]) in
  let twn_ar9 = RING_RULE
   `!r p q s t p' q' s' t':A.
      p IN ring_carrier r /\ q IN ring_carrier r /\ s IN ring_carrier r /\
      t IN ring_carrier r /\ p' IN ring_carrier r /\ q' IN ring_carrier r /\
      s' IN ring_carrier r /\ t' IN ring_carrier r /\
      ring_mul r p q = ring_mul r s t /\ ring_mul r p' q' = ring_mul r s' t' /\
      ring_mul r (ring_add r p p') (ring_add r q q') =
      ring_mul r (ring_add r s s') (ring_add r t t')
      ==> ring_add r (ring_mul r p q') (ring_mul r p' q) =
          ring_add r (ring_mul r s t') (ring_mul r s' t)` in
  let twn_s8a = prove
   (`!(l:B ring) (r:num) (th:num->B) (cf:num->B) (a11:B->B) (a12:B->B)
      (a21:B->B) (a22:B->B).
       field l /\
       (!i. i < r ==> th i IN ring_carrier l /\ cf i IN ring_carrier l) /\
       (!x. x IN ring_carrier l
            ==> a11 x IN ring_carrier l /\ a12 x IN ring_carrier l /\
                a21 x IN ring_carrier l /\ a22 x IN ring_carrier l) /\
       (!x y. x IN ring_carrier l /\ y IN ring_carrier l
              ==> a11(ring_add l x y) = ring_add l (a11 x) (a11 y) /\
                  a12(ring_add l x y) = ring_add l (a12 x) (a12 y) /\
                  a21(ring_add l x y) = ring_add l (a21 x) (a21 y) /\
                  a22(ring_add l x y) = ring_add l (a22 x) (a22 y)) /\
       ring_sum l {i | i < r} (\i. ring_mul l (cf i) (a11(th i))) = ring_1 l /\
       ring_sum l {i | i < r} (\i. ring_mul l (cf i) (a22(th i))) = ring_1 l /\
       ring_sum l {i | i < r} (\i. ring_mul l (cf i) (a12(th i))) = ring_0 l /\
       ring_sum l {i | i < r} (\i. ring_mul l (cf i) (a21(th i))) = ring_0 l
       ==> ?x. x IN ring_carrier l /\
               ~(ring_mul l (a11 x) (a22 x) = ring_mul l (a12 x) (a21 x))`,
    REPEAT STRIP_TAC THEN
    REFUTE_THEN(LABEL_TAC "det" o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    SUBGOAL_THEN
     `!x y. x IN ring_carrier l /\ y IN ring_carrier l
            ==> ring_add l (ring_mul l ((a11:B->B) x) ((a22:B->B) y))
                           (ring_mul l (a11 y) (a22 x)) =
                ring_add l (ring_mul l ((a12:B->B) x) ((a21:B->B) y))
                           (ring_mul l (a12 y) (a21 x))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC twn_ar9 THEN
      REMOVE_THEN "det" (fun th ->
        MP_TAC(SPEC `ring_add l (x:B) y` th) THEN MP_TAC(SPEC `y:B` th) THEN
        MP_TAC(SPEC `x:B` th)) THEN
      ASM_SIMP_TAC[RING_ADD];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `{i:num | i < r}`; `cf:num->B`;
      `\i:num. (a11:B->B)((th:num->B) i)`; `\i:num. (a12:B->B)((th:num->B) i)`;
      `\i:num. (a21:B->B)((th:num->B) i)`; `\i:num. (a22:B->B)((th:num->B) i)`]
     twn_s7)) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL_LID; RING_MUL_LZERO;
                 RING_1; RING_0; FIELD_NONTRIVIAL]) in
  let twn_s8b = prove
   (`!(l:B ring) (r:num) (n:num) (cf:num->B) (th:num->B) (f:num->B->B)
      (e:num->B).
       0 < n /\
       (!i. i < r ==> cf i IN ring_carrier l /\ th i IN ring_carrier l) /\
       (!j x. x IN ring_carrier l ==> f j x IN ring_carrier l) /\
       (!j. e j IN ring_carrier l) /\
       (!j. j < n
            ==> ring_sum l {i | i < r} (\i. ring_mul l (cf i) (f j (th i))) =
                if j = 0 then ring_1 l else ring_0 l)
       ==> ring_sum l {i | i < r}
            (\i. ring_mul l (cf i)
                  (ring_sum l {j | j < n}
                    (\j. ring_mul l (f j (th i)) (e j)))) =
           e 0`,
    REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `{i:num | i < r}`; `{j:num | j < n}`;
      `\i j. ring_mul l ((cf:num->B) i) ((f:num->B->B) j ((th:num->B) i))`;
      `e:num->B`; `cf:num->B`;
      `\i j. ring_mul l ((f:num->B->B) j ((th:num->B) i)) ((e:num->B) j)`]
     RING_SUM_SUM_MUL_EXCHANGE)) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l {j:num | j < n} (\j. if j = 0 then (e:num->B) 0 else ring_0 l)`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM]]) in
  let twn_s8c = prove
   (`!(l:B ring) (n:num) (f:num->B->B) (e:num->B) (x:B) (y:B).
       (!j x. x IN ring_carrier l ==> f j x IN ring_carrier l) /\
       (!j x y. x IN ring_carrier l /\ y IN ring_carrier l
                ==> f j (ring_add l x y) = ring_add l (f j x) (f j y)) /\
       (!j. e j IN ring_carrier l) /\ x IN ring_carrier l /\ y IN ring_carrier l
       ==> ring_sum l {j | j < n}
             (\j. ring_mul l (f j (ring_add l x y)) (e j)) =
           ring_add l (ring_sum l {j | j < n} (\j. ring_mul l (f j x) (e j)))
                      (ring_sum l {j | j < n} (\j. ring_mul l (f j y) (e j)))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUM_ADD; RING_MUL; FINITE_NUMSEG_LT;
                 RING_ADD_RDISTRIB] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB]) in
  let twn_s2 = prove
   (`!(h:A->B) (k:A ring) (l:B ring) (sg:B->B).
          finite_extension(k,l) h /\ galois_extension(k,l) h /\
          sg IN group_carrier(galois_group(k,l) h) /\
          subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h
          ==> group_element_order (galois_group(k,l) h) sg =
              extension_degree(k,l) h /\
              ITER (extension_degree(k,l) h) sg = I /\
              (!j:num. ITER j sg IN group_carrier(galois_group(k,l) h)) /\
              (!j:num. j < extension_degree(k,l) h /\ ITER j sg = I ==> j = 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `extension_degree(k,l) (h:A->B) =
      group_element_order (galois_group(k,l) h) (sg:B->B)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `sg:B->B`]
        CARD_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_MESON_TAC[GALOIS_EXTENSION_EQ_CARD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j:num. ITER j (sg:B->B) = group_pow (galois_group(k,l) (h:A->B)) sg j`
    (fun th -> REWRITE_TAC[th]) THENL
     [SIMP_TAC[GALOIS_GROUP_POW_EQ_ITER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      (CONJUNCT1(CONJUNCT2 GALOIS_GROUP))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_POW_ELEMENT_ORDER; GROUP_POW_EQ_ID;
                 DIVIDES_REFL] THEN
    MESON_TAC[DIVIDES_LE; NOT_LT]) in
  let twn_grp1 = prove
   (`!G x u v y:A.
        x IN group_carrier G /\ u IN group_carrier G /\
        v IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G
             (group_mul G (group_mul G x u)
                          (group_mul G (group_inv G v) (group_inv G y))) y =
            group_mul G x (group_mul G u (group_inv G v))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL;
                 GROUP_MUL_LINV; GROUP_MUL_RID]) in
  let twn_s3 = prove
   (`!(G:A group) (s:A->A) (x:A) (y:A) (j:num).
        group_homomorphism(G,G) s /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G
             (group_mul G (sigma_norm_pow G s (SUC j) x)
                          (group_inv G (sigma_norm_pow G s (SUC j) y))) y =
            group_mul G x
             (s (group_mul G (sigma_norm_pow G s j x)
                             (group_inv G (sigma_norm_pow G s j y))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!z:A. z IN group_carrier G ==> s z IN group_carrier G`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    REWRITE_TAC[sigma_norm_pow] THEN
    ABBREV_TAC `a = sigma_norm_pow G s j (x:A)` THEN
    ABBREV_TAC `b = sigma_norm_pow G s j (y:A)` THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ (b:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      ASM_SIMP_TAC[SIGMA_NORM_POW_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL] THEN
    MATCH_MP_TAC twn_grp1 THEN ASM_SIMP_TAC[]) in
  let twn_core = prove
   (`!(h:A->B) (k:A ring) (l:B ring) (sg:B->B) (d1:B^2^2) (d2:B^2^2)
      (P:num->B^2^2).
       finite_extension(k,l) h /\ galois_extension(k,l) h /\
       sg IN group_carrier(galois_group(k,l) h) /\
       subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
       d1 IN group_carrier(general_linear_group l) /\
       d2 IN group_carrier(general_linear_group l) /\
       (!j. P j IN group_carrier(general_linear_group l)) /\
       P 0 = group_id(general_linear_group l) /\
       P(extension_degree(k,l) h) = group_id(general_linear_group l) /\
       (!j. group_mul (general_linear_group l) (P(SUC j)) d2 =
            group_mul (general_linear_group l) d1 (ring_matrix_map sg (P j)))
       ==> ?m. m IN group_carrier(general_linear_group l) /\
               group_mul (general_linear_group l) m d2 =
               group_mul (general_linear_group l) d1 (ring_matrix_map sg m)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `n = extension_degree(k,l) (h:A->B)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `field(k:A ring) /\ field(l:B ring) /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:B->B. f IN group_carrier(galois_group(k,l) (h:A->B))
               ==> ring_homomorphism(l,l) f /\
                   (!y. y IN ring_carrier l ==> f y IN ring_carrier l)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; PERMUTES_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`] twn_s2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `0 < n` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_GROUP_ELEMENT_ORDER_NONZERO; FINITE_GALOIS_GROUP;
                    LT_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (sg:B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j x. x IN ring_carrier l ==> ITER j (sg:B->B) x IN ring_carrier l`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j x y. x IN ring_carrier l /\ y IN ring_carrier l
              ==> ITER j (sg:B->B) (ring_add l x y) =
                  ring_add l (ITER j sg x) (ITER j sg y)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `ITER j (sg:B->B)`]
        RING_HOMOMORPHISM_ADD) THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      GALOIS_GROUP_DUAL_FAMILY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `th:num->B`
      (X_CHOOSE_THEN `cf:num->B`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dual"))))) THEN
    SUBGOAL_THEN
     `!j. j < n
          ==> ring_sum l {i | i < r}
                (\i. ring_mul l ((cf:num->B) i)
                       (ITER j (sg:B->B) ((th:num->B) i))) =
              if j = 0 then ring_1 l else ring_0 l`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "dual" (MP_TAC o SPEC `ITER j (sg:B->B)`) THEN
      SUBGOAL_THEN `ITER j (sg:B->B) = I <=> j = 0` SUBST1_TAC THENL
       [EQ_TAC THENL
         [ASM_SMT_TAC[];
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ITER_POINTLESS]];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ((P:num->B^2^2) j)$1$1 IN ring_carrier l /\
          (P j)$1$2 IN ring_carrier l /\
          (P j)$2$1 IN ring_carrier l /\ (P j)$2$2 IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM RING_MATRIX_2_COMPONENTS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!(e:num->B) x y.
        (!j. e j IN ring_carrier l) /\
        x IN ring_carrier l /\ y IN ring_carrier l
        ==> ring_sum l {j | j < n}
              (\j. ring_mul l (ITER j (sg:B->B) (ring_add l x y)) (e j)) =
            ring_add l
              (ring_sum l {j | j < n} (\j. ring_mul l (ITER j sg x) (e j)))
              (ring_sum l {j | j < n} (\j. ring_mul l (ITER j sg y) (e j)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(BETA_RULE(ISPECL
        [`l:B ring`; `n:num`; `\j. ITER j (sg:B->B)`] twn_s8c)) THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!e:num->B. (!j. e j IN ring_carrier l)
        ==> ring_sum l {i | i < r}
             (\i. ring_mul l ((cf:num->B) i)
               (ring_sum l {j | j < n}
                 (\j. ring_mul l (ITER j (sg:B->B) ((th:num->B) i)) (e j)))) =
            e 0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(BETA_RULE(ISPECL
        [`l:B ring`; `r:num`; `n:num`; `cf:num->B`; `th:num->B`;
         `\j. ITER j (sg:B->B)`] twn_s8b)) THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `r:num`; `th:num->B`; `cf:num->B`;
      `\x. ring_sum l {j | j < n}
             (\j. ring_mul l (ITER j (sg:B->B) x) (((P:num->B^2^2) j)$1$1))`;
      `\x. ring_sum l {j | j < n}
             (\j. ring_mul l (ITER j (sg:B->B) x) (((P:num->B^2^2) j)$1$2))`;
      `\x. ring_sum l {j | j < n}
             (\j. ring_mul l (ITER j (sg:B->B) x) (((P:num->B^2^2) j)$2$1))`;
      `\x. ring_sum l {j | j < n}
             (\j. ring_mul l (ITER j (sg:B->B) x) (((P:num->B^2^2) j)$2$2))`]
     twn_s8a)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUM; RING_MATRIX_1_COMPONENT; DIMINDEX_2; ARITH];
      DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC
     `ring_mat2
       (ring_sum l {j | j < n}
         (\j. ring_mul l (ITER j (sg:B->B) x0) (((P:num->B^2^2) j)$1$1)))
       (ring_sum l {j | j < n} (\j. ring_mul l (ITER j sg x0) ((P j)$1$2)))
       (ring_sum l {j | j < n} (\j. ring_mul l (ITER j sg x0) ((P j)$2$1)))
       (ring_sum l {j | j < n} (\j. ring_mul l (ITER j sg x0) ((P j)$2$2)))`
    THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_SUM; RING_MATRIX_DET_MAT2;
                   FIELD_UNIT; RING_SUB; RING_SUB_EQ_0; RING_MUL];
      MATCH_MP_TAC(BETA_RULE(ISPECL
       [`l:B ring`; `sg:B->B`; `\j. ITER j (sg:B->B) x0`; `P:num->B^2^2`;
        `d1:B^2^2`; `d2:B^2^2`; `n:num`;
        `\p q. ring_sum l {j | j < n}
                 (\j. ring_mul l (ITER j (sg:B->B) x0)
                        (((P:num->B^2^2) j)$p$q))`]
       twn_s5)) THEN
      ASM_SIMP_TAC[ITER; I_THM]]) in
  prove
   (`!(h:A->B) (k:A ring) (l:B ring) (sg:B->B) (d1:B^2^2) (d2:B^2^2).
        finite_extension(k,l) h /\ galois_extension(k,l) h /\
        sg IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
        d1 IN group_carrier(general_linear_group l) /\
        d2 IN group_carrier(general_linear_group l) /\
        sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
                       (extension_degree(k,l) h) d1 =
        sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
                       (extension_degree(k,l) h) d2
        ==> ?m:B^2^2.
               m IN group_carrier(general_linear_group l) /\
               d2 = ring_matrix_mul l
                     (ring_matrix_mul l (ring_matrix_inv l m) d1)
                     (ring_matrix_map sg m)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (sg:B->B)` ASSUME_TAC THENL
     [UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
      REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism
       (general_linear_group l:(B^2^2)group, general_linear_group l)
       (ring_matrix_map (sg:B->B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:B^2^2. y IN group_carrier(general_linear_group l)
                ==> ring_matrix_map (sg:B->B) y IN
                    group_carrier(general_linear_group l)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j (x:B^2^2). x IN group_carrier(general_linear_group l)
         ==> sigma_norm_pow (general_linear_group l) (ring_matrix_map (sg:B->B))
               j x IN group_carrier(general_linear_group l)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`; `d1:B^2^2`; `d2:B^2^2`;
      `\j. group_mul (general_linear_group l)
            (sigma_norm_pow (general_linear_group l) (ring_matrix_map (sg:B->B))
                            j (d1:B^2^2))
            (group_inv (general_linear_group l)
              (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
                              j (d2:B^2^2)))`] twn_core)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        SIMP_TAC[sigma_norm_pow; GROUP_INV_ID; GROUP_ID; GROUP_MUL_LID];
        ASM_SIMP_TAC[GROUP_MUL_RINV];
        GEN_TAC THEN MATCH_MP_TAC twn_s3 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:B^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m:B^2^2` THEN ASM_REWRITE_TAC[GSYM GENERAL_LINEAR_GROUP] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM
     `group_mul (general_linear_group l)
        (group_inv (general_linear_group l) (m:B^2^2))`) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);;

let GENERAL_LINEAR_GROUP_2_NORM_FIBRE_TWISTED_CONJ =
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
                     (ring_neg l (ring_sub l (ring_mul l a d) (ring_mul l b c)))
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
                (group_mul G (group_inv G (group_mul G p (group_inv G q))) m)
                (group_mul G p (group_inv G q))`,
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
                     (ring_neg l (ring_sub l (ring_mul l a d) (ring_mul l b c)))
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
  let nf_sim = prove
   (`!(l:B ring) (m:B^2^2) (n:B^2^2).
        field l /\ m IN group_carrier(general_linear_group l) /\
        n IN group_carrier(general_linear_group l) /\
        ring_matrix_trace l n = ring_matrix_trace l m /\
        ring_matrix_det l n = ring_matrix_det l m /\
        ~(ring_sub l (ring_pow l (ring_matrix_trace l m) 2)
            (ring_mul l (ring_of_num l 4) (ring_matrix_det l m)) = ring_0 l)
        ==> ?x. x IN group_carrier(general_linear_group l) /\
                n = ring_matrix_mul l
                      (ring_matrix_mul l (ring_matrix_inv l x) m) x`,
    REPEAT STRIP_TAC THEN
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
    MP_TAC(ISPECL [`general_linear_group l:(B^2^2)group`; `m:B^2^2`;
                   `n:B^2^2`; `p:B^2^2`; `q:B^2^2`] nf_grp) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_REWRITE_TAC[]) in
  let nf_iterid = prove
     (`!(h:A->B) (k:A ring) (l:B ring) (sg:B->B).
          finite_extension(k,l) h /\ galois_extension(k,l) h /\
          sg IN group_carrier(galois_group(k,l) h)
          ==> ITER (extension_degree(k,l) h) sg = I`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
        (CONJUNCT1(CONJUNCT2 GALOIS_GROUP))) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM(BETA_RULE(AP_THM (ISPECL [`h:A->B`; `k:A ring`;
        `l:B ring`; `sg:B->B`] GALOIS_GROUP_POW_EQ_ITER)
        `extension_degree(k,l) (h:A->B)`))] THEN
      ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
      SUBGOAL_THEN
       `extension_degree(k,l) (h:A->B) =
        CARD(group_carrier(galois_group(k,l) h))`
      SUBST1_TAC THENL [ASM_MESON_TAC[GALOIS_EXTENSION_EQ_CARD]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER THEN
      ASM_SIMP_TAC[FINITE_GALOIS_GROUP]) in
  prove
   (`!(h:A->B) (k:A ring) (l:B ring) (sg:B->B) (d:B^2^2) (e:B^2^2).
      finite_extension(k,l) h /\ galois_extension(k,l) h /\
      extension_degree(k,l) h = 2 /\ ring_char k = 0 /\ sg IN
      group_carrier(galois_group(k,l) h) /\ subgroup_generated
      (galois_group(k,l) h) {sg} = galois_group(k,l) h /\ d IN
      group_carrier(general_linear_group l) /\ e IN
      group_carrier(general_linear_group l) /\ ~(ring_sub l (ring_pow l
      (ring_matrix_trace l (sigma_norm_pow (general_linear_group l)
      (ring_matrix_map sg) 2 d)) 2) (ring_mul l (ring_of_num l 4)
      (ring_matrix_det l (sigma_norm_pow (general_linear_group l)
      (ring_matrix_map sg) 2 d))) = ring_0 l) /\ ring_matrix_trace l
      (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) 2 e) =
      ring_matrix_trace l (sigma_norm_pow (general_linear_group l)
      (ring_matrix_map sg) 2 d) /\ ring_matrix_det l (sigma_norm_pow
      (general_linear_group l) (ring_matrix_map sg) 2 e) = ring_matrix_det l
      (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) 2 d) ==>
      ?x:B^2^2. x IN group_carrier(general_linear_group l) /\ e =
      ring_matrix_mul l (ring_matrix_mul l (ring_matrix_inv l x) d)
      (ring_matrix_map sg x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[finite_extension; field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (sg:B->B)` ASSUME_TAC THENL
     [UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
      REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism
       (general_linear_group l:(B^2^2)group, general_linear_group l)
       (ring_matrix_map (sg:B->B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:B^2^2. y IN group_carrier(general_linear_group l)
                ==> ring_matrix_map (sg:B->B) y IN
                    group_carrier(general_linear_group l)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. sg(sg x) = x` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`]
               nf_iterid) THEN
      ASM_REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`; ITER; FUN_EQ_THM; I_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y:B^2^2. ITER 2 (ring_matrix_map (sg:B->B)) y = y`
    ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`; ITER] THEN
      ASM_SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA]; ALL_TAC] THEN
    SUBGOAL_THEN
     `sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) 2 (d:B^2^2)
        IN group_carrier(general_linear_group l) /\
      sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) 2 (e:B^2^2)
        IN group_carrier(general_linear_group l)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`;
      `sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) 2
         (d:B^2^2)`;
      `sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) 2
         (e:B^2^2)`]
      nf_sim) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:B^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
      (ASSUME_TAC o REWRITE_RULE[GSYM GENERAL_LINEAR_GROUP]))) THEN
    SUBGOAL_THEN
     `ring_matrix_map (sg:B->B) (p:B^2^2) IN
      group_carrier(general_linear_group l)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`;
      `group_mul (general_linear_group l)
        (group_inv (general_linear_group (l:B ring)) (p:B^2^2))
        (group_mul (general_linear_group l) (d:B^2^2)
          (ring_matrix_map (sg:B->B) p))`;
      `e:B^2^2`] GENERAL_LINEAR_GROUP_2_SIGMA_NORM_POW_EQ_TWISTED_CONJ) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; SIGMA_NORM_POW_SIGMA_CONJ;
                 GROUP_MUL_ASSOC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:B^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o REWRITE_RULE[GSYM GENERAL_LINEAR_GROUP]))) THEN
    EXISTS_TAC `group_mul (general_linear_group l) p (m:B^2^2)` THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    REWRITE_TAC[GSYM GENERAL_LINEAR_GROUP] THEN
    SUBGOAL_THEN
     `ring_matrix_map (sg:B->B) (m:B^2^2) IN
        group_carrier(general_linear_group l) /\
      ring_matrix_map sg (group_mul (general_linear_group l) p m) =
      group_mul (general_linear_group l) (ring_matrix_map sg p)
        (ring_matrix_map sg m)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN GROUP_TAC);;


(* ------------------------------------------------------------------------- *)
(* Twisted norm classes of unipotent-type and elliptic elements of GL_2 over *)
(* a cyclic Galois extension. With sg generating the Galois group and N(d)   *)
(* the twisted norm of d of length [l:k], let N(d) be conjugate to gm in     *)
(* GL_2(k). If gm is not central with a double eigenvalue in k: for d upper  *)
(* triangular, a twisted conjugate m^-1 d sg(m) is upper triangular only if  *)
(* m is; and such a gm occurs iff some twisted conjugate of d is a nonzero   *)
(* scalar times the transvection with entry b, where the trace of b is       *)
(* nonzero. If gm has no eigenvalue in k (elliptic), the twisted conjugacy   *)
(* class of d is determined.                                                 *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_2_ELLIPTIC_NORM_CLASS_TWISTED_CONJ = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (sg:B->B) (gm:A^2^2) (d1:B^2^2)
    (d2:B^2^2).
      finite_extension(k,l) h /\ galois_extension(k,l) h /\
      sg IN group_carrier(galois_group(k,l) h) /\
      subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
      gm IN group_carrier(general_linear_group k) /\
      ~(?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
              ring_matrix_trace k gm = ring_add k a b /\
              ring_matrix_det k gm = ring_mul k a b) /\
      d1 IN group_carrier(general_linear_group l) /\
      d2 IN group_carrier(general_linear_group l) /\
      (?p:B^2^2.
         p IN group_carrier(general_linear_group l) /\
         ring_matrix_mul l
          (ring_matrix_mul l (ring_matrix_inv l p)
            (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
              (extension_degree(k,l) h) d1)) p =
         ring_matrix_map h gm) /\
      (?q:B^2^2.
         q IN group_carrier(general_linear_group l) /\
         ring_matrix_mul l
          (ring_matrix_mul l (ring_matrix_inv l q)
            (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
              (extension_degree(k,l) h) d2)) q =
         ring_matrix_map h gm)
      ==> ?m:B^2^2.
           m IN group_carrier(general_linear_group l) /\
           d2 = ring_matrix_mul l (ring_matrix_mul l (ring_matrix_inv l m) d1)
                                  (ring_matrix_map sg m)`,
  let tu3_gl_rm = prove
   (`!l (m:B^2^2). m IN group_carrier(general_linear_group l) ==> ring_matrix l
       m`,
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) in
  let tu3_iter_id = prove
   (`!(s:B->B) n (P:B^2^2). ITER n s = I ==> ITER n (ring_matrix_map s) P = P`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!k. ITER k (ring_matrix_map (s:B->B)) (P:B^2^2) =
          ring_matrix_map (ITER k s) P`
    (fun th -> REWRITE_TAC[th]) THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN
      REWRITE_TAC[ring_matrix_map; ITER] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA];
      ASM_REWRITE_TAC[ring_matrix_map; I_THM] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA]]) in
  let tu3_twn_s2 = prove
   (`!(h:A->B) (k:A ring) (l:B ring) (sg:B->B).
          finite_extension(k,l) h /\ galois_extension(k,l) h /\
          sg IN group_carrier(galois_group(k,l) h) /\
          subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h
          ==> group_element_order (galois_group(k,l) h) sg =
              extension_degree(k,l) h /\
              ITER (extension_degree(k,l) h) sg = I /\
              (!j:num. ITER j sg IN group_carrier(galois_group(k,l) h)) /\
              (!j:num. j < extension_degree(k,l) h /\ ITER j sg = I ==> j = 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `extension_degree(k,l) (h:A->B) =
      group_element_order (galois_group(k,l) h) (sg:B->B)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `sg:B->B`]
        CARD_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_MESON_TAC[GALOIS_EXTENSION_EQ_CARD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j:num. ITER j (sg:B->B) = group_pow (galois_group(k,l) (h:A->B)) sg j`
    (fun th -> REWRITE_TAC[th]) THENL
     [SIMP_TAC[GALOIS_GROUP_POW_EQ_ITER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      (CONJUNCT1(CONJUNCT2 GALOIS_GROUP))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_POW_ELEMENT_ORDER; GROUP_POW_EQ_ID;
                 DIVIDES_REFL] THEN
    MESON_TAC[DIVIDES_LE; NOT_LT]) in
  let tu3_snp_conj = prove
   (`!(l:B ring) (sg:B->B) n (Q:B^2^2) (d:B^2^2).
        ring_homomorphism(l,l) sg /\
        Q IN group_carrier(general_linear_group l) /\
        d IN group_carrier(general_linear_group l) /\
        ITER n (ring_matrix_map sg) Q = Q
        ==> sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) n
              (ring_matrix_mul l (ring_matrix_mul l (ring_matrix_inv l Q) d)
                (ring_matrix_map sg Q)) =
            ring_matrix_mul l (ring_matrix_mul l (ring_matrix_inv l Q)
              (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) n
                  d))
             Q`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix l (ring_matrix_inv l (Q:B^2^2)) /\ ring_matrix l (Q:B^2^2) /\
      ring_matrix l (d:B^2^2) /\ ring_matrix l (ring_matrix_map sg (Q:B^2^2)) /\
      ring_matrix l (sigma_norm_pow (general_linear_group l)
                      (ring_matrix_map sg) n (d:B^2^2))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC tu3_gl_rm THENL
       [MP_TAC(ISPECL [`general_linear_group l:(B^2^2)group`; `Q:B^2^2`]
          GROUP_INV) THEN ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_MESON_TAC[RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV];
        MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
        ASM_MESON_TAC[RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul l (ring_matrix_mul l (ring_matrix_inv l Q) d)
        (ring_matrix_map sg Q) =
      ring_matrix_mul l (ring_matrix_inv l Q)
        (ring_matrix_mul l d (ring_matrix_map (sg:B->B) (Q:B^2^2)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC]; ALL_TAC] THEN
    MP_TAC(ISPECL [`general_linear_group l:(B^2^2)group`;
                   `ring_matrix_map (sg:B->B):B^2^2->B^2^2`; `n:num`; `Q:B^2^2`;
                       `d:B^2^2`]
      SIGMA_NORM_POW_SIGMA_CONJ) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC]) in
  let tu3_grp = prove
   (`!(G:A group) p q x y.
        p IN group_carrier G /\ q IN group_carrier G /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> (group_mul G (group_mul G (group_inv G q) y) q =
             group_mul G (group_mul G (group_inv G p) x) p <=>
             y = group_mul G
                  (group_mul G (group_inv G (group_mul G p (group_inv G q))) x)
                  (group_mul G p (group_inv G q)))`,
    GROUP_TAC) in
  let tu3_grp2 = prove
   (`!(G:A group) a b x s t.
        a IN group_carrier G /\ b IN group_carrier G /\
        x IN group_carrier G /\ s IN group_carrier G /\ t IN group_carrier G
        ==> group_mul G
              (group_mul G (group_inv G b)
                (group_mul G (group_mul G (group_inv G a) x) s)) t =
            group_mul G (group_mul G (group_inv G (group_mul G a b)) x)
              (group_mul G s t)`,
    GROUP_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (sg:B->B)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`]
    tu3_twn_s2) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e:B^2^2. e IN group_carrier(general_linear_group l)
      ==> ring_matrix_map (sg:B->B) e IN group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`; `e:B^2^2`]
      RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e:B^2^2. e IN group_carrier(general_linear_group l)
         ==> sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
               (extension_degree(k,l) (h:A->B)) e
             IN group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `m0 = ring_matrix_mul l (p:B^2^2) (ring_matrix_inv l q)` THEN
  SUBGOAL_THEN `(m0:B^2^2) IN group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "m0" THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
      (extension_degree(k,l) (h:A->B)) (d2:B^2^2) =
    ring_matrix_mul l (ring_matrix_mul l (ring_matrix_inv l m0)
      (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
        (extension_degree(k,l) h) d1)) m0`
  ASSUME_TAC THENL
   [EXPAND_TAC "m0" THEN
    MP_TAC(ISPECL [`general_linear_group(l:B ring):(B^2^2)group`;
      `p:B^2^2`; `q:B^2^2`;
      `sigma_norm_pow (general_linear_group l) (ring_matrix_map (sg:B->B))
        (extension_degree(k,l) (h:A->B)) (d1:B^2^2)`;
      `sigma_norm_pow (general_linear_group l) (ring_matrix_map (sg:B->B))
        (extension_degree(k,l) (h:A->B)) (d2:B^2^2)`] tu3_grp) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP));
                CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:B->B`; `extension_degree(k,l) (h:A->B)`;
    `m0:B^2^2`; `d1:B^2^2`] tu3_snp_conj) THEN
  ASM_SIMP_TAC[tu3_iter_id] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`;
    `ring_matrix_mul (l:B ring)
      (ring_matrix_mul l (ring_matrix_inv l (m0:B^2^2)) (d1:B^2^2))
      (ring_matrix_map (sg:B->B) m0)`; `d2:B^2^2`]
    GENERAL_LINEAR_GROUP_2_SIGMA_NORM_POW_EQ_TWISTED_CONJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:B^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  EXISTS_TAC `ring_matrix_mul (l:B ring) (m0:B^2^2) (m1:B^2^2)` THEN CONJ_TAC
      THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`; `m0:B^2^2`; `m1:B^2^2`]
    RING_MATRIX_MAP_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[tu3_gl_rm]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group(l:B ring):(B^2^2)group`;
    `m0:B^2^2`; `m1:B^2^2`; `d1:B^2^2`; `ring_matrix_map (sg:B->B) (m0:B^2^2)`;
    `ring_matrix_map (sg:B->B) (m1:B^2^2)`] tu3_grp2) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP));
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Norm strings in GL_N over a Galois extension. For sg in the Galois group  *)
(* of l/k and N(d) the twisted norm of d of length [l:k]: in GL_2, if N(d)   *)
(* is the image of diag(a,b) with a, b and a - b units of k, then d is       *)
(* diagonal. Say gm in GL_N(k) is a norm of d if some conjugate p^-1 N(d) p  *)
(* in GL_N(l) is the image of gm. If N(d) is the image of gm, then gm is a   *)
(* norm of d; and being a norm (for any length n) is preserved by a ring     *)
(* homomorphism f compatible with the maps from k and with sg, sg'.          *)
(* If some conjugate y^-1 N(d) y is diag(a,b) with a, b distinct units of k, *)
(* then a twisted conjugate x^-1 d sg(x) is diag(u,v) with u, v units of l   *)
(* whose norm strings are a and b.                                           *)
(* ------------------------------------------------------------------------- *)

let SIGMA_NORM_POW_NORM_CONJUGATE_RING_MATRIX_MAP = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (sg:B->B) (u:A->C) (h':C->D)
    (l':D ring) (sg':D->D) (f:B->D) (n:num) (gm:A^N^N) (d:B^N^N).
      ring_homomorphism(l,l) sg /\ ring_homomorphism(l,l') f /\
      (!x. x IN ring_carrier k ==> f(h x) = h'(u x)) /\
      (!y. y IN ring_carrier l ==> f(sg y) = sg'(f y)) /\
      gm IN group_carrier(general_linear_group k) /\
      d IN group_carrier(general_linear_group l) /\
      (?p:B^N^N.
         p IN group_carrier(general_linear_group l) /\
         ring_matrix_mul l
          (ring_matrix_mul l (ring_matrix_inv l p)
            (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
               n d)) p =
         ring_matrix_map h gm)
      ==> (?p:D^N^N.
             p IN group_carrier(general_linear_group l') /\
             ring_matrix_mul l'
              (ring_matrix_mul l' (ring_matrix_inv l' p)
                (sigma_norm_pow (general_linear_group l')
                   (ring_matrix_map sg') n (ring_matrix_map f d))) p =
             ring_matrix_map h' (ring_matrix_map u gm))`,
  let alt1_glhom = prove
   (`!(l:B ring) (l':D ring) (f:B->D).
        ring_homomorphism(l,l') f
        ==> group_homomorphism
             ((general_linear_group l):(B^N^N)group,general_linear_group l')
             (ring_matrix_map f)`,
    (* Library/matrix_groups.ml *)
    MATCH_ACCEPT_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `ring_matrix_map (f:B->D) (p:B^N^N)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     ((general_linear_group l):(B^N^N)group,general_linear_group l')
     (ring_matrix_map (f:B->D))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[alt1_glhom]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B^N^N. y IN group_carrier(general_linear_group l)
              ==> ring_matrix_map (sg:B->B) y IN
                  group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B^N^N. y IN group_carrier(general_linear_group l)
              ==> ring_matrix_map (f:B->D) (ring_matrix_map sg y) =
                  ring_matrix_map (sg':D->D) (ring_matrix_map f y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `ring_matrix_map (\x. (f:B->D) (sg x)) (y:B^N^N)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (l:B ring):(B^N^N)group`;
    `general_linear_group (l':D ring):(D^N^N)group`;
    `ring_matrix_map (f:B->D):B^N^N->D^N^N`;
    `ring_matrix_map (sg:B->B):B^N^N->B^N^N`;
    `ring_matrix_map (sg':D->D):D^N^N->D^N^N`; `n:num`; `d:B^N^N`]
   SIGMA_NORM_POW_HOM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ring_matrix (k:A ring) (gm:A^N^N)` ASSUME_TAC THENL
   [UNDISCH_TAC `(gm:A^N^N) IN group_carrier(general_linear_group (k:A ring))`
    THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h':C->D) (ring_matrix_map (u:A->C) (gm:A^N^N)) =
    ring_matrix_map (f:B->D) (ring_matrix_map (h:A->B) gm)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_matrix_map (\x. (h':C->D) (u x)) (gm:A^N^N)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`general_linear_group (l:B ring):(B^N^N)group`;
    `ring_matrix_map (sg:B->B):B^N^N->B^N^N`; `n:num`; `d:B^N^N`]
   SIGMA_NORM_POW_IN_CARRIER) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
              GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;
