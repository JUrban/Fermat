(* ========================================================================= *)
(* Adeles under base change. Let h : k -> l be a homomorphism of number      *)
(* fields and p a nonzero prime of the ring of integers O_k. The completion  *)
(* fibre of l over p is the product of the completed fields L_P over the     *)
(* primes P of O_l above p (completion_fibre).                               *)
(* It is a K_p-algebra through the completions K_p -> L_P of h               *)
(* (adic_completion_field_hom, completion_fibre_hom), and l embeds           *)
(* diagonally in it (completion_fibre_map). Its dimension over K_p is [l:k]  *)
(* (EXTENSION_DEGREE_COMPLETION_FIBRE, from the local degrees), and every    *)
(* k-basis of l is a K_p-basis of it (FREE_BASIS_COMPLETION_FIBRE), the form *)
(* taken here of K_p (x)_k l = prod_{P|p} L_P. Consequently the trace and    *)
(* norm of l over k are, at p, the sum and product of the local traces and   *)
(* norms (NUMBER_FIELD_TRACE_NORM_COMPLETIONS). At each prime of l the norm  *)
(* scales valuations by the residue degree: v_p(N y) = f v_P(y) for y in L_P *)
(* (NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION). Section 5 defines the      *)
(* idelic norm componentwise (idelic_norm), a homomorphism of idele groups   *)
(* that preserves the content |x| and takes the divisor of a finite idele to *)
(* its norm (FINITE_IDELE_CONTENT_NORM, with divisor_norm).                  *)
(* Section 6 shows that an idele that is a local norm at every place, with   *)
(* the usual sign condition at the real places, is an idelic norm            *)
(* (IDELIC_NORM_LOCAL_NORMS).                                                *)
(*                                                                           *)
(* Section 1 has general tools: Artin's independence of homomorphisms into   *)
(* the units of an integral domain, free bases, trace and norm of finite     *)
(* product rings, subtraction in product rings and continuity of finite sums *)
(* in a topological ring. Section 2 treats the completions of an extension:  *)
(* the map K_p -> L_P is continuous, and for number fields it is compatible  *)
(* with the embeddings of k and l; a Dedekind domain is dense in the product *)
(* of finitely many of its completed rings of integers. Section 3 is the     *)
(* completion fibre; spanning is proved by compactness, without the trace    *)
(* form. Section 4 has norms and valuations in the completions of an         *)
(* extension of Dedekind domains. The completed extension has ramification   *)
(* index e and is free of rank e f; with v_Q(H a) = e v_P(a) this gives the  *)
(* norm formula. Section 5 is the idelic norm, and section 6 its image on    *)
(* ideles that are local norms.                                              *)
(*                                                                           *)
(* The file loads FLT/ideles.ml first, before the libraries that end in      *)
(* prioritize_num(), so that its Multivariate files load under real          *)
(* priority, and FLT/idele_content.ml (the divisors of ideles) last.         *)
(* ========================================================================= *)
(* Pruned for this repository: 42 of the 45 theorems of this file are kept.  *)

needs "FLT/ideles.ml";;
needs "ANT/relative_split.ml";;
needs "FLT/adeles_topology.ml";;
needs "FLT/localfield_ext.ml";;
needs "FLT/localfield_absgal.ml";;
needs "FLT/idele_content.ml";;

(* ------------------------------------------------------------------------- *)
(* Tools. Distinct homomorphisms from a group into the units of an integral  *)
(* domain are linearly independent over it                                   *)
(* (GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT, and                               *)
(* GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT_SET for a set of homomorphisms), by *)
(* the argument of RING_HOMOMORPHISMS_INDEPENDENT in Library/fieldtheory.ml: *)
(* a relation sum_i c_i f_i = 0 gives the shorter one with coefficients c_i  *)
(* (f_i y - f_a y) (GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT_LEMMA). Free bases *)
(* of the factors of a finite product ring give a free basis of the product, *)
(* of size the sum of their sizes (FREE_BASIS_PRODUCT_RING), indexed through *)
(* an enumeration of the pairs (i,j) with j < n i. Subtraction in a product  *)
(* ring is componentwise (RING_SUB_PRODUCT_RING). A product over i INSERT s  *)
(* is isomorphic to the binary product of the factor at i with the product   *)
(* over s (RING_ISOMORPHISM_PRODUCT_RING_INSERT), so by induction from       *)
(* ALGEBRA_TRACE_NORM_PROD_RING of Library/ring_det.ml the trace and norm of *)
(* a finite product of free algebras are the sum and product of those of the *)
(* factors (ALGEBRA_TRACE_NORM_PRODUCT_RING). A finite sum of continuous     *)
(* maps into a topological ring is continuous (CONTINUOUS_MAP_RING_SUM). For *)
(* the idelic norm (section 5): x zpow (isum s f) is the product of the x    *)
(* zpow (f i) (REAL_ZPOW_ISUM); the valuation of a finite product of nonzero *)
(* elements is the sum of their valuations                                   *)
(* (DEDEKIND_VALUATION_RING_PRODUCT); the contraction of a nonzero prime of  *)
(* O_l is a nonzero prime of O_k below it, since it contains the ideal norm  *)
(* (NUMBER_FIELD_PRIME_IDEAL_CONTRACTION); and conjugation maps the          *)
(* extensions to l of an embedding of k onto the extensions of its conjugate *)
(* (COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ).                               *)
(* ------------------------------------------------------------------------- *)

let FREE_BASIS_PRODUCT_RING = prove
 (`!k (l:K->B ring) (h:K->A->B) s n g.
        FINITE s /\
        (!i. i IN s ==> ring_homomorphism(k,l i) (h i) /\
                        free_basis (k,l i) (h i) (n i) (g i))
        ==> ?b. free_basis (k,product_ring s l)
                 (\a. RESTRICTION s (\i. h i a)) (nsum s n) b`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th) in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `N = nsum s (n:K->num)` THEN
  SUBGOAL_THEN `{(i:K,j:num) | i IN s /\ j < n i} HAS_SIZE N` MP_TAC THENL
   [EXPAND_TAC "N" THEN
    SUBGOAL_THEN
     `{(i:K,j:num) | i IN s /\ j < n i} =
      UNIONS(IMAGE (\i. IMAGE (\j. (i,j)) {j | j < n i}) s)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_UNIONS;
                  EXISTS_IN_IMAGE; IN_IMAGE; IN_ELIM_THM; PAIR_EQ] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[HAS_SIZE] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE;
                   FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNIONS_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY; PAIR_EQ;
                  FORALL_PAIR_THM] THEN
      MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN TRANS_TAC EQ_TRANS `CARD {j:num | j < n(i:K)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; PAIR_EQ] THEN MESON_TAC[];
      REWRITE_TAC[CARD_NUMSEG_LT]];
    DISCH_THEN(X_CHOOSE_THEN `f:num->K#num` STRIP_ASSUME_TAC o
      MATCH_MP HAS_SIZE_INDEX)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_PAIR_THM; IN_ELIM_PAIR_THM]) THEN
  SUBGOAL_THEN
   `!m. m < N ==> FST((f:num->K#num) m) IN s /\ SND(f m) < n(FST(f m))`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBST1_TAC(ISPEC `(f:num->K#num) m` (GSYM PAIR)) THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?fi:K#num->num. !i j. i IN s /\ j < n i
                          ==> fi(i,j) < N /\ (f:num->K#num)(fi(i,j)) = (i,j)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!x:K#num. ?m. FST x IN s /\ SND x < n(FST x)
                    ==> m < N /\ (f:num->K#num) m = x`
    MP_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
      ASM_MESON_TAC[EXISTS_UNIQUE_THM];
      REWRITE_TAC[SKOLEM_THM; FORALL_PAIR_THM; FST; SND]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. m < N ==> (fi:K#num->num)((f:num->K#num) m) = m`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `FST((f:num->K#num) m) IN s /\ SND(f m) < n(FST(f m))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`FST((f:num->K#num) m)`; `SND((f:num->K#num) m)`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "?!"))
            (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`FST((f:num->K#num) m)`; `SND((f:num->K#num) m)`] o
      check (fun th -> is_forall(concl th) &&
        has_var "fi" th)) THEN
    ASM_REWRITE_TAC[PAIR; EXISTS_UNIQUE_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `b = \m. RESTRICTION s
             (\i. if i = FST((f:num->K#num) m)
                  then (g:K->num->B) i (SND(f m))
                  else ring_0((l:K->B ring) i))` THEN
  EXISTS_TAC `b:num->K->B` THEN
  SUBGOAL_THEN
   `!m. m < N ==> (b:num->K->B) m IN ring_carrier(product_ring s l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_0] THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SMT_TAC[free_basis];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!D. (!m. m < N ==> D m IN ring_carrier k)
        ==> ring_sum (product_ring s l) {m | m < N}
             (\m. ring_mul (product_ring s l)
                   (RESTRICTION s (\i. (h:K->A->B) i (D m))) (b m)) =
            RESTRICTION s
             (\i. ring_sum (l i) {j | j < n i}
                   (\j. ring_mul (l i) (h i (D((fi:K#num->num)(i,j))))
                                  ((g:K->num->B) i j)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `D:num->A` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_RING o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum ((l:K->B ring) i) {m | m < N}
       (\m. if i = FST((f:num->K#num) m)
            then ring_mul (l i) ((h:K->A->B) i (D m))
                          ((g:K->num->B) i (SND(f m)))
            else ring_0 (l i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      EXPAND_TAC "b" THEN ASM_REWRITE_TAC[PRODUCT_RING; RESTRICTION] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
    SUBGOAL_THEN
     `{j | j < n i} =
      IMAGE (\m. SND((f:num->K#num) m))
            {m | m IN {m | m < N} /\ (i:K) = FST(f m)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN EQ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `(fi:K#num->num)(i,j)` THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`i:K`; `j:num`] o check (fun th ->
          is_forall(concl th) && is_forall(snd(dest_forall(concl th))) &&
          has_var "fi" th)) THEN
        ASM_SIMP_TAC[FST; SND];
        STRIP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`m1:num`; `m2:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(f:num->K#num) m1 = f m2` (fun th -> ASM_SMT_TAC[th]) THEN
      ONCE_REWRITE_TAC[GSYM PAIR] THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
      ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)))) THEN
    ASM_SIMP_TAC[PAIR];
    ALL_TAC] THEN
  REWRITE_TAC[free_basis] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `x:K->B` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      REWRITE_RULE[PRODUCT_RING; IN_CARTESIAN_PRODUCT]) THEN
    SUBGOAL_THEN
     `!i. i IN s
          ==> ?c. (!j. j < n i ==> c j IN ring_carrier k) /\
                  (x:K->B) i =
                  ring_sum (l i) {j | j < n i}
                   (\j. ring_mul (l i) ((h:K->A->B) i (c j))
                                       ((g:K->num->B) i j))`
    MP_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `free_basis (k,(l:K->B ring) i) ((h:K->A->B) i) (n i)
                     ((g:K->num->B) i)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[free_basis] THEN
      DISCH_THEN(MP_TAC o SPEC `(x:K->B) i` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `c:K->num->A` o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
    SUBGOAL_THEN
     `!m. m < N
          ==> (c:K->num->A) (FST((f:num->K#num) m)) (SND(f m)) IN
              ring_carrier k`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `FST((f:num->K#num) m)` o check (fun th ->
        is_forall(concl th) &&
        has_var "c" th)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `\m. (c:K->num->A) (FST((f:num->K#num) m)) (SND(f m))` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\m. (c:K->num->A) (FST((f:num->K#num) m)) (SND(f m))` o
     check (fun th -> is_forall(concl th) &&
       has_var "D" th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[BETA_RULE th]) THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
      is_forall(concl th) &&
      has_var "c" th &&
      has_var "x" th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[FST; SND];
    X_GEN_TAC `D:num->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `D:num->A` o
     check (fun th -> is_forall(concl th) &&
       has_var "D" th)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i j. i IN s /\ j < n i ==> (D:num->A)((fi:K#num->num)(i,j)) = ring_0
       (k:A ring)`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:K`; `j:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
        is_forall(concl th) &&
        has_var "D" th &&
        has_var "fi" th)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`(h:K->A->B) i`; `k:A ring`; `(l:K->B ring) i`;
                     `(n:K->num) i`; `(g:K->num->B) i`;
                     `\j. (D:num->A)((fi:K#num->num)(i,j))`]
        FREE_BASIS_INDEPENDENT) THEN
      ASM_SIMP_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) &&
          has_var "D" th)) THEN
        REWRITE_TAC[];
        DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`FST((f:num->K#num) m)`;
                                    `SND((f:num->K#num) m)`] o
        check (fun th -> is_forall(concl th) &&
          has_var "D" th)) THEN
      ASM_SIMP_TAC[PAIR]]]);;

let RING_SUB_PRODUCT_RING = prove
 (`!k (r:K->A ring) x y.
        ring_sub (product_ring k r) x y =
        RESTRICTION k (\i. ring_sub (r i) (x i) (y i))`,
  REWRITE_TAC[ring_sub; PRODUCT_RING; RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION]);;

let ALGEBRA_TRACE_NORM_PRODUCT_RING = prove
 (`!k (l:K->B ring) (h:K->A->B) s x.
        FINITE s /\
        (!i. i IN s ==> ring_homomorphism(k,l i) (h i) /\
                        ?n g. free_basis (k,l i) (h i) n g) /\
        x IN ring_carrier(product_ring s l)
        ==> algebra_trace (k,product_ring s l)
             (\a. RESTRICTION s (\i. h i a)) x =
            ring_sum k s (\i. algebra_trace (k,l i) (h i) (x i)) /\
            algebra_norm (k,product_ring s l)
             (\a. RESTRICTION s (\i. h i a)) x =
            ring_product k s (\i. algebra_norm (k,l i) (h i) (x i))`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; RING_SUM_CLAUSES; RING_PRODUCT_CLAUSES] THEN
  X_GEN_TAC `x:K->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:K->B ring`; `h:K->A->B`; `{}:K->bool`;
                 `\i:K. 0`; `\i:K. (ARB:num->B)`] FREE_BASIS_PRODUCT_RING) THEN
  REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; NSUM_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num->K->B`) THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,product_ring {} (l:K->B ring))
     (\a. RESTRICTION {} (\i. (h:K->A->B) i a))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; NOT_IN_EMPTY; SUBSET;
                FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP FREE_BASIS_PROJECTIVE o
    CONJ th)) THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[ALGEBRA_TRACE_PROJECTIVE_BASIS; ALGEBRA_NORM_PROJECTIVE_BASIS]
    THEN
  REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES; RING_DET_EMPTY] THEN
    MP_TAC(ISPECL
   [`\a. RESTRICTION {} (\i. (h:K->A->B) i a)`; `k:A ring`;
    `product_ring {} (l:K->B ring)`; `0`; `b:num->K->B`;
    `\i x. basis_coordinates (k,product_ring {} (l:K->B ring))
             (\a. RESTRICTION {} (\i. (h:K->A->B) i a)) 0 b x i`;
    `x:K->B`] ALGEBRA_TRACE_PROJECTIVE_BASIS) THEN
  MP_TAC(ISPECL
   [`\a. RESTRICTION {} (\i. (h:K->A->B) i a)`; `k:A ring`;
    `product_ring {} (l:K->B ring)`; `0`; `b:num->K->B`;
    `\i x. basis_coordinates (k,product_ring {} (l:K->B ring))
             (\a. RESTRICTION {} (\i. (h:K->A->B) i a)) 0 b x i`;
    `x:K->B`] ALGEBRA_NORM_PROJECTIVE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES; RING_DET_EMPTY] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`i:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN X_GEN_TAC `x:K->B` THEN DISCH_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `RESTRICTION s (x:K->B)`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(x:K->B) IN ring_carrier(product_ring (i INSERT s) l)` THEN
    REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN s ==> RESTRICTION s (x:K->B) j = x j` ASSUME_TAC THENL
   [SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k s (\j. algebra_trace (k,(l:K->B ring) j) ((h:K->A->B) j)
                       (RESTRICTION s (x:K->B) j)) =
    ring_sum k s (\j. algebra_trace (k,l j) (h j) (x j)) /\
    ring_product k s (\j. algebra_norm (k,(l:K->B ring) j) ((h:K->A->B) j)
                       (RESTRICTION s (x:K->B) j)) =
    ring_product k s (\j. algebra_norm (k,l j) (h j) (x j))`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ; MATCH_MP_TAC RING_PRODUCT_EQ] THEN
    ASM_SIMP_TAC[];
    STRIP_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM;
      SKOLEM_THM;
    TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM] o
    check (fun th -> is_forall(concl th) &&
      has_const "free_basis" th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:K->B ring`; `h:K->A->B`; `(i:K) INSERT s`;
                 `n:K->num`; `g:K->num->B`] FREE_BASIS_PRODUCT_RING) THEN
  ASM_SIMP_TAC[FINITE_INSERT] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num->K->B`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:K->B ring`; `h:K->A->B`; `s:K->bool`;
                 `n:K->num`; `g:K->num->B`] FREE_BASIS_PRODUCT_RING) THEN
  ASM_SIMP_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_TAC `b':num->K->B`) THEN
    SUBGOAL_THEN
   `ring_isomorphism
     (product_ring (i INSERT s) l,prod_ring ((l:K->B ring) i)
       (product_ring s l))
     (\x:K->B. x i,RESTRICTION s x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_PRODUCT_RING_INSERT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,product_ring s (l:K->B ring))
     (\a. RESTRICTION s (\i. (h:K->A->B) i a)) /\
    ring_homomorphism(k,product_ring (i INSERT s) l)
     (\a. RESTRICTION (i INSERT s) (\i. h i a))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION; ETA_AX] THEN ASM_SIMP_TAC[IN_INSERT; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:K->B. x i,RESTRICTION s x) o
    (\a. RESTRICTION (i INSERT s) (\i. (h:K->A->B) i a)) =
    (\a. h i a,RESTRICTION s (\i. h i a))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; PAIR_EQ] THEN GEN_TAC THEN
    REWRITE_TAC[RESTRICTION; IN_INSERT; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; IN_INSERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\a. RESTRICTION (i INSERT s) (\i. (h:K->A->B) i a)`;
    `\a. (h:K->A->B) i a,RESTRICTION s (\i. h i a)`;
    `I:A->A`; `\x:K->B. x i,RESTRICTION s x`;
    `k:A ring`; `product_ring (i INSERT s) (l:K->B ring)`;
    `k:A ring`; `prod_ring ((l:K->B ring) i) (product_ring s l)`;
    `nsum ((i:K) INSERT s) n`; `b:num->K->B`; `x:K->B`]
   ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_PAIRWISE; o_DEF; ETA_AX] THEN
      ASM_SIMP_TAC[IN_INSERT; ETA_AX];
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `a:A` o check (fun th ->
        is_eq(concl th) && is_abs(rhs(concl th)))) THEN
      REWRITE_TAC[o_THM];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_abs(rhs(concl th)))) THEN
      MATCH_MP_TAC FREE_BASIS_ISOMORPHIC_IMAGE THEN
      EXISTS_TAC `product_ring ((i:K) INSERT s) (l:K->B ring)` THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[I_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM))] THEN
    MP_TAC(ISPECL
   [`(h:K->A->B) i`; `\a. RESTRICTION s (\i. (h:K->A->B) i a)`;
    `k:A ring`; `(l:K->B ring) i`; `product_ring s (l:K->B ring)`;
    `(x:K->B) i`; `RESTRICTION s (x:K->B)`] ALGEBRA_TRACE_NORM_PROD_RING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_INSERT] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`(n:K->num) i`; `(g:K->num->B) i`;
        `\j y. basis_coordinates (k,(l:K->B ring) i) ((h:K->A->B) i)
                 ((n:K->num) i) ((g:K->num->B) i) y j`] THEN
      MATCH_MP_TAC FREE_BASIS_PROJECTIVE THEN ASM_SIMP_TAC[IN_INSERT];
      MAP_EVERY EXISTS_TAC
       [`nsum s (n:K->num)`; `b':num->K->B`;
        `\j y. basis_coordinates (k,product_ring s (l:K->B ring))
                 (\a. RESTRICTION s (\i. (h:K->A->B) i a))
                 (nsum s (n:K->num)) (b':num->K->B) y j`] THEN
      MATCH_MP_TAC FREE_BASIS_PROJECTIVE THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(x:K->B) IN ring_carrier(product_ring (i INSERT s) l)` THEN
      REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN SIMP_TAC[IN_INSERT];
      UNDISCH_TAC `(x:K->B) IN ring_carrier(product_ring (i INSERT s) l)` THEN
      REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      SIMP_TAC[IN_INSERT]];
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o BETA_RULE))] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_PRODUCT_CLAUSES;
               ALGEBRA_TRACE_NORM_IN_CARRIER]]);;

let CONTINUOUS_MAP_RING_SUM = prove
 (`!r (top:A topology) (top':B topology) (f:K->B->A) s.
        topological_ring r top /\ FINITE s /\
        (!i. i IN s ==> continuous_map (top',top) (f i))
        ==> continuous_map (top',top) (\x. ring_sum r s (\i. f i x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES; CONTINUOUS_MAP_CONST; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN ASM_MESON_TAC[topological_ring; RING_0]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\x. ring_add r ((f:K->B->A) j x) (ring_sum r s (\i. f i x))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
    SUBGOAL_THEN `(f:K->B->A) j x IN ring_carrier r`
     (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `continuous_map (top',top) ((f:K->B->A) j)` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[continuous_map] THEN
    ASM_SMT_TAC[topological_ring];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN ASM_SIMP_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of finite products and determinants of continuous functions    *)
(* into a topological ring, as for CONTINUOUS_MAP_RING_SUM.                  *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_RING_PRODUCT = prove
 (`!r (top:A topology) (top':B topology) (f:K->B->A) s.
        topological_ring r top /\ FINITE s /\
        (!i. i IN s ==> continuous_map (top',top) (f i))
        ==> continuous_map (top',top) (\x. ring_product r s (\i. f i x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_PRODUCT_CLAUSES; CONTINUOUS_MAP_CONST; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN ASM_MESON_TAC[topological_ring; RING_1]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\x. ring_mul r ((f:K->B->A) j x) (ring_product r s (\i. f i x))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
    SUBGOAL_THEN `(f:K->B->A) j x IN ring_carrier r`
     (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `continuous_map (top',top) ((f:K->B->A) j)` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[continuous_map] THEN
    ASM_SMT_TAC[topological_ring];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN ASM_SIMP_TAC[ETA_AX]]);;

let CONTINUOUS_MAP_RING_DET = prove
 (`!r (top:A topology) (top':B topology) (f:K->K->B->A) s.
        topological_ring r top /\ FINITE s /\
        (!i j. i IN s /\ j IN s ==> continuous_map (top',top) (f i j))
        ==> continuous_map (top',top) (\x. ring_det r s (\i j. f i j x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_det] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_SUM THEN
  ASM_SIMP_TAC[FINITE_PERMUTATIONS; IN_ELIM_THM] THEN
  X_GEN_TAC `p:K->K` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN CONJ_TAC THENL
   [DISJ2_TAC THEN ASM_MESON_TAC[topological_ring; RING_SIGN]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_PRODUCT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC[ETA_AX] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[PERMUTES_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* A map f of restricted products is continuous when it is fibred over a map *)
(* p of the index sets with finite fibres: its components are continuous,    *)
(* and the component f x j lies in u' j whenever x i lies in u i for all i   *)
(* in the fibre of j.                                                        *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_RESTRICTED_PRODUCT_FIBRED = prove
 (`!k (tops:K->A topology) u k' (tops':L->B topology) u' (p:K->L) f.
        (!i. i IN k ==> p i IN k') /\
        (!i. i IN k ==> open_in (tops i) (u i)) /\
        (!j. j IN k' ==> FINITE {i | i IN k /\ p i = j}) /\
        (!j. j IN k'
             ==> continuous_map (restricted_product_topology k tops u,tops' j)
                                (\x. f x j)) /\
        (!x. x IN topspace(restricted_product_topology k tops u)
             ==> f x IN EXTENSIONAL k') /\
        (!x j. x IN topspace(restricted_product_topology k tops u) /\
               j IN k' /\ (!i. i IN k /\ p i = j ==> x i IN u i)
               ==> f x j IN u' j)
        ==> continuous_map (restricted_product_topology k tops u,
                            restricted_product_topology k' tops' u') f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x j. x IN topspace(restricted_product_topology k (tops:K->A topology) u) /\
          j IN k'
          ==> (f:(K->A)->L->B) x j IN topspace((tops':L->B topology) j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `continuous_map (restricted_product_topology k (tops:K->A topology) u,
                      (tops':L->B topology) j) (\x. (f:(K->A)->L->B) x j)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[continuous_map] THEN
    DISCH_THEN(MP_TAC o SPEC `x:K->A` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INTO_TOPOLOGY_SUBBASE THEN
  EXISTS_TAC
   `{cartesian_product k' v | v |
     (!j. j IN k' ==> open_in ((tops':L->B topology) j) (v j)) /\
     FINITE {j | j IN k' /\ ~(v j = (u':L->B->bool) j)}}` THEN
  EXISTS_TAC
   `{y | y IN cartesian_product k' (\j. topspace((tops':L->B topology) j)) /\
         FINITE {j | j IN k' /\ ~((y:L->B) j IN (u':L->B->bool) j)}}` THEN
  CONJ_TAC THENL [REWRITE_TAC[restricted_product_topology]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
    REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[GSYM IN] THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (p:K->L) {i | i IN k /\ ~((x:K->A) i IN u i)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      UNDISCH_TAC
       `(x:K->A) IN topspace(restricted_product_topology k tops u)` THEN
      SIMP_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `v:L->B->bool` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `a:K->A` THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM;
                       cartesian_product] (ASSUME
   `(a:K->A) IN topspace(restricted_product_topology k tops u)`)) THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `jset = {j | j IN k' /\ ~((v:L->B->bool) j = u' j)} UNION
           IMAGE (p:K->L) {i | i IN k /\ ~((a:K->A) i IN u i)}` THEN
  SUBGOAL_THEN `FINITE(jset:L->bool) /\ jset SUBSET k'` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "jset" THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; UNION_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_in (restricted_product_topology k (tops:K->A topology) u)
     (cartesian_product k
       (\i. if (p:K->L) i IN jset then topspace(tops i) else u i))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[OPEN_IN_TOPSPACE];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{i | i IN k /\ (p:K->L) i IN jset}` THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_FINITE_PREIMAGE_GENERAL THEN ASM_SMT_TAC[SUBSET];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC
   `INTERS
     (cartesian_product k
       (\i. if (p:K->L) i IN jset then topspace((tops:K->A topology) i)
            else u i) INSERT
      IMAGE (\j. {x | x IN topspace(restricted_product_topology k tops u) /\
                      (f:(K->A)->L->B) x j IN (v:L->B->bool) j}) jset)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_INTERS THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY] THEN
    REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:L) IN k'` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `(tops':L->B topology) j` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~((p:K->L) i IN jset)` THEN EXPAND_TAC "jset" THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      X_GEN_TAC `j:L` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(f:(K->A)->L->B) a IN cartesian_product k' v` THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
      ASM_SMT_TAC[SUBSET]];
    REWRITE_TAC[SUBSET; IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:K->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:K->A) IN topspace(restricted_product_topology k tops u)`
    ASSUME_TAC THENL [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM(ISPEC `EXTENSIONAL (k':L->bool):(L->B)->bool` IN)] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `j:L` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(j:L) IN jset` THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(v:L->B->bool) j = u' j` SUBST1_TAC THENL
     [UNDISCH_TAC `~((j:L) IN jset)` THEN EXPAND_TAC "jset" THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:K` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(x:K->A) IN cartesian_product k
        (\i. if (p:K->L) i IN jset then topspace((tops:K->A topology) i)
             else u i)` THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `i:K` o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

let REAL_ZPOW_ISUM = prove
 (`!(x:real) (f:A->int) s.
        FINITE s /\ ~(x = &0)
        ==> x zpow (isum s f) = product s (\i. x zpow (f i))`,
  GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `x:real = &0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[ISUM_CLAUSES; PRODUCT_CLAUSES; REAL_ZPOW_ADD] THEN
  REWRITE_TAC[REAL_ZPOW_NUM; real_pow]);;

let NUMBER_FIELD_PRIME_IDEAL_CONTRACTION = prove
 (`!k:A ring l:B ring h P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers l) P /\
        ~(P = {ring_0(ring_of_integers l)})
        ==> prime_ideal (ring_of_integers k)
             {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} /\
            ~({x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} =
              {ring_0(ring_of_integers k)}) /\
            IMAGE h {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P}
            SUBSET P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `ring_of_integers l:B ring` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[EXTENSION; IN_SING; IN_ELIM_THM; NOT_FORALL_THM] THEN
    EXISTS_TAC
     `ring_of_num (ring_of_integers k)
       (ideal_norm (ring_of_integers (l:B ring)) (P:B->bool)):A` THEN
    REWRITE_TAC[RING_OF_NUM] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    SUBGOAL_THEN
     `FINITE(ring_carrier(quotient_ring (ring_of_integers l) (P:B->bool)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IDEAL_NORM_IN_IDEAL; PRIME_IMP_RING_IDEAL] THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0] THEN
    MATCH_MP_TAC(ARITH_RULE `1 <= n ==> ~(n = 0)`) THEN
    ASM_SIMP_TAC[IDEAL_NORM_POS];
    SET_TAC[]]);;

let COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ = prove
 (`!k:A ring l:B ring h g.
        ring_homomorphism(k,l) h
        ==> ring_homomorphism_extensions (k,l,complex_ring)
             (h,RESTRICTION (ring_carrier k) (cnj o g)) =
            IMAGE (\f. RESTRICTION (ring_carrier l) (cnj o f))
                  (ring_homomorphism_extensions (k,l,complex_ring) (h,g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:B->complex.
      f IN EXTENSIONAL (ring_carrier l) /\
      ring_homomorphism (l,complex_ring) f
      ==> RESTRICTION (ring_carrier l) (cnj o f) IN
            EXTENSIONAL (ring_carrier l) /\
          ring_homomorphism (l,complex_ring)
            (RESTRICTION (ring_carrier l) (cnj o f)) /\
          RESTRICTION (ring_carrier l)
            (cnj o RESTRICTION (ring_carrier l) (cnj o f)) = f`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `f:B->complex`] COMPLEX_EMBEDDINGS_CNJ) THEN
    MP_TAC(ISPECL [`l:B ring`; `f:B->complex`] COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
    ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; ring_homomorphism_extensions;
              IN_ELIM_THM] THEN
  X_GEN_TAC `f:B->complex` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION (ring_carrier l) (cnj o (f:B->complex))` THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM; CNJ_CNJ];
    DISCH_THEN(X_CHOOSE_THEN `f0:B->complex` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM]]);;


(* ------------------------------------------------------------------------- *)
(* Completions of an extension. For a monomorphism g : r -> s of Dedekind    *)
(* domains, a nonzero prime Q of s and its nonzero contraction P, the map of *)
(* completed fields K_P -> L_Q induced by g                                  *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP) is continuous for the valuation      *)
(* topologies, since the completion of g maps P^n O_P into Q^n O_Q           *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP_CONTINUOUS). For number fields this   *)
(* map is adic_completion_field_hom (O_k,O_l) h p P, a continuous            *)
(* monomorphism compatible with the embeddings of k into K_p and of l into   *)
(* L_P (NUMBER_FIELD_ADIC_COMPLETION_EXTENSION). A Dedekind domain is dense  *)
(* in the product of its completed rings of integers at finitely many        *)
(* nonzero primes (FINITE_ADELE_MAP_DENSE_INTEGRAL_PRODUCT, from             *)
(* FINITE_ADELE_MAP_DENSE).                                                  *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ADIC_COMPLETION_FIELD_MAP_CONTINUOUS = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r})
        ==> continuous_map
             (adic_completion_field_topology r P,
              adic_completion_field_topology s Q)
             (fraction_field_map
               (adic_completion_ring r P,
                fraction_ring(adic_completion_ring r P))
               (ring_fractionate (adic_completion_ring r P)
                 {a | ring_regular (adic_completion_ring r P) a})
               (fraction_ring(adic_completion_ring s Q))
               (ring_fractionate (adic_completion_ring s Q)
                 {a | ring_regular (adic_completion_ring s Q) a} o
                adic_completion_ring_hom s Q g))`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime_ideal r (P:A->bool) /\ IMAGE (g:A->B) P SUBSET Q`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `fraction_ring(adic_completion_ring (s:B ring) Q)`;
    `fraction_field_map
      (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
      (ring_fractionate (adic_completion_ring r P)
        {a | ring_regular (adic_completion_ring (r:A ring) P) a})
      (fraction_ring(adic_completion_ring s Q))
      (ring_fractionate (adic_completion_ring s Q)
        {a | ring_regular (adic_completion_ring (s:B ring) Q) a} o
       adic_completion_ring_hom s Q (g:A->B))`]
   DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(adic_completion_ring r P,adic_completion_ring s Q)
                     (adic_completion_ring_hom s Q (g:A->B)) /\
    !a. a IN ring_carrier r
        ==> adic_completion_ring_hom s Q g (adic_completion_ring_map r P a) =
            adic_completion_ring_map s Q (g a)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC
   `mp = ideal_generated (adic_completion_ring r P)
          (IMAGE (adic_completion_ring_map r P) (P:A->bool))` THEN
  ABBREV_TAC
   `mq = ideal_generated (adic_completion_ring s Q)
          (IMAGE (adic_completion_ring_map s Q) (Q:B->bool))` THEN
  SUBGOAL_THEN
   `!n. IMAGE (adic_completion_ring_hom s Q (g:A->B))
              (ideal_pow (adic_completion_ring (r:A ring) P)
                         (mp:(num->A->bool)->bool) n) SUBSET
        ideal_pow (adic_completion_ring (s:B ring) Q)
                  (mq:(num->B->bool)->bool) n`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    MAP_EVERY EXPAND_TAC ["mp"; "mq"] THEN
    MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
                 `adic_completion_ring (s:B ring) Q`;
                 `adic_completion_ring_hom s Q (g:A->B)`;
                 `IMAGE (adic_completion_ring_map r P) (P:A->bool)`]
        IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `p:A`
     THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
      PRIME_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
    MATCH_MP_TAC(SET_RULE
     `!s t u:C->bool. t SUBSET u ==> s SUBSET t ==> s SUBSET u`)] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM IMAGE_o; o_THM] THEN
    X_GEN_TAC `p:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r /\ (g:A->B) p IN Q` STRIP_ASSUME_TAC
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `KP = fraction_ring(adic_completion_ring (r:A ring) P)` THEN
  ABBREV_TAC `LQ = fraction_ring(adic_completion_ring (s:B ring) Q)` THEN
  ABBREV_TAC
   `jp = ring_fractionate (adic_completion_ring r P)
          {a | ring_regular (adic_completion_ring (r:A ring) P) a}` THEN
  ABBREV_TAC
   `jq = ring_fractionate (adic_completion_ring s Q)
          {a | ring_regular (adic_completion_ring (s:B ring) Q) a}` THEN
  ABBREV_TAC
   `H = fraction_field_map
         (adic_completion_ring (r:A ring) P,
          KP:((num->A->bool)#(num->A->bool)->bool) ring) jp
         (LQ:((num->B->bool)#(num->B->bool)->bool) ring)
         (jq o adic_completion_ring_hom s Q (g:A->B))` THEN
  ABBREV_TAC
   `fp = \x:(num->A->bool)#(num->A->bool)->bool.
           if x = ring_0 KP then &0
           else &2 zpow --(dedekind_valuation
                            (adic_completion_ring (r:A ring) P,KP) jp mp x)`
                              THEN
  ABBREV_TAC
   `fq = \x:(num->B->bool)#(num->B->bool)->bool.
           if x = ring_0 LQ then &0
           else &2 zpow --(dedekind_valuation
                            (adic_completion_ring (s:B ring) Q,LQ) jq mq x)`
                              THEN
  SUBGOAL_THEN
   `adic_completion_field_topology (r:A ring) P =
    mtopology(absolute_value_metric KP fp) /\
    adic_completion_field_topology (s:B ring) Q =
    mtopology(absolute_value_metric LQ fq)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[adic_completion_field_topology] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
                 `KP:((num->A->bool)#(num->A->bool)->bool) ring`;
                 `jp:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                 `mp:(num->A->bool)->bool`; `&2:real`;
                 `fp:((num->A->bool)#(num->A->bool)->bool)->real`]
    DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`;
                 `LQ:((num->B->bool)#(num->B->bool)->bool) ring`;
                 `jq:(num->B->bool)->(num->B->bool)#(num->B->bool)->bool`;
                 `mq:(num->B->bool)->bool`; `&2:real`;
                 `fq:((num->B->bool)#(num->B->bool)->bool)->real`]
    DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`] THEN
  ANTS_TAC THENL [EXPAND_TAC "fq" THEN REWRITE_TAC[]; STRIP_TAC] THEN
  ANTS_TAC THENL [EXPAND_TAC "fp" THEN REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `field (KP:((num->A->bool)#(num->A->bool)->bool) ring) /\
                field (LQ:((num->B->bool)#(num->B->bool)->bool) ring) /\
                absolute_value KP fp /\ absolute_value LQ fq`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(KP,LQ)
     (H:((num->A->bool)#(num->A->bool)->bool)->
        ((num->B->bool)#(num->B->bool)->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ASM_SIMP_TAC[METRIC_CONTINUOUS_MAP; ABSOLUTE_VALUE_METRIC_FIELD] THEN
  REWRITE_TAC[LAMBDA_PAIR_THM] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`a:(num->A->bool)#(num->A->bool)->bool`; `e:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`inv(&2):real`; `e:real`] REAL_ARCH_POW_INV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `inv(&2) pow N` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN STRIP_TAC THEN
  ABBREV_TAC `z = ring_sub KP a (x:(num->A->bool)#(num->A->bool)->bool)` THEN
  SUBGOAL_THEN `(z:(num->A->bool)#(num->A->bool)->bool) IN ring_carrier KP`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub LQ ((H:((num->A->bool)#(num->A->bool)->bool)->
                    ((num->B->bool)#(num->B->bool)->bool)) a) (H x) =
    H z`
  SUBST1_TAC THENL
   [EXPAND_TAC "z" THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
    `(fp:((num->A->bool)#(num->A->bool)->bool)->real) z <= inv(&2) pow N`
  ASSUME_TAC THENL [ASM_SMT_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:(num->A->bool)#(num->A->bool)->bool) IN
    IMAGE jp (ring_carrier(adic_completion_ring (r:A ring) P))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_MCBALL; ABSOLUTE_VALUE_METRIC_FIELD; RING_0; RING_SUB_LZERO;
                 ABSOLUTE_VALUE_NEG] THEN
    TRANS_TAC REAL_LE_TRANS `inv(&2) pow N` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(c:num->A->bool) IN ideal_pow (adic_completion_ring r P) mp N`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
                   `KP:((num->A->bool)#(num->A->bool)->bool) ring`;
                   `jp:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                   `mp:(num->A->bool)->bool`; `&2:real`;
                   `fp:((num->A->bool)#(num->A->bool)->bool)->real`;
                   `c:num->A->bool`; `N:num`]
      DVR_ABSOLUTE_VALUE_IDEAL_POW) THEN
    ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`] THEN
    ANTS_TAC THENL [EXPAND_TAC "fp" THEN REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]
      THEN
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_POW_INV] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      has_var "fp" th &&
      has_var "z" th &&
      not(has_var "a" th))) THEN
    ASM_REWRITE_TAC[REAL_POW_INV];
    ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `inv(&2) pow N` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[REAL_ARITH `inv(&2) = &1 / &2`]] THEN
  SUBGOAL_THEN
   `(H:((num->A->bool)#(num->A->bool)->bool)->
       ((num->B->bool)#(num->B->bool)->bool)) z =
    jq(adic_completion_ring_hom s Q (g:A->B) c)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`adic_completion_ring (s:B ring) Q`;
                 `LQ:((num->B->bool)#(num->B->bool)->bool) ring`;
                 `jq:(num->B->bool)->(num->B->bool)#(num->B->bool)->bool`;
                 `mq:(num->B->bool)->bool`; `&2:real`;
                 `fq:((num->B->bool)#(num->B->bool)->bool)->real`;
                 `adic_completion_ring_hom s Q (g:A->B) c`; `N:num`]
    DVR_ABSOLUTE_VALUE_IDEAL_POW) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "fq" THEN REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_POW_INV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM SET_TAC[]]);;

let adic_completion_field_hom = new_definition
 `adic_completion_field_hom (r:A ring,s:B ring) (g:A->B) P Q =
        fraction_field_map
         (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
         (ring_fractionate (adic_completion_ring r P)
           {a | ring_regular (adic_completion_ring r P) a})
         (fraction_ring(adic_completion_ring s Q))
         (ring_fractionate (adic_completion_ring s Q)
           {a | ring_regular (adic_completion_ring s Q) a} o
          adic_completion_ring_hom s Q g)`;;

let NUMBER_FIELD_ADIC_COMPLETION_EXTENSION = prove
 (`!k:A ring l:B ring h p P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
        ==> ~(P = {ring_0 l}) /\
            {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} = p /\
            ring_monomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P) /\
            continuous_map
             (adic_completion_field_topology (ring_of_integers k) p,
              adic_completion_field_topology (ring_of_integers l) P)
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P) /\
            (!x. x IN ring_carrier k
                 ==> adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h p P
                      (finite_adele_map (ring_of_integers k,k) I x p) =
                     finite_adele_map (ring_of_integers l,l) I (h x) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    RING_OF_INTEGERS_IDEAL_EXTENSION_PRIME) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\X. (P:B->bool) IN X` o CONJUNCT2 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `P:B->bool`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP_CONTINUOUS) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `P:B->bool`; `p:A->bool`;
                 `fraction_ring(adic_completion_ring
                    (ring_of_integers k:A ring) p)`;
                 `fraction_ring(adic_completion_ring
                    (ring_of_integers l:B ring) P)`;
                 `adic_completion_field_hom
                   (ring_of_integers k:A ring,ring_of_integers l:B ring)
                   h p P`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `P:B->bool`; `p:A->bool`;
                 `k:A ring`; `I:A->A`; `l:B ring`; `I:B->B`; `h:A->B`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP_EMBEDDING) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
               I_THM] THEN
  REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k):A = ring_0 k /\
                ring_0(ring_of_integers l):B = ring_0 l`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN STRIP_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k):A = ring_0 k /\
                ring_0(ring_of_integers l):B = ring_0 l`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let FINITE_ADELE_MAP_DENSE_INTEGRAL_PRODUCT = prove
 (`!r k (h:A->B) S y U.
        dedekind_domain r /\ field_of_fractions (r,k) h /\ FINITE S /\
        (!P. P IN S ==> prime_ideal r P /\ ~(P = {ring_0 r})) /\
        y IN cartesian_product S
              (\P. IMAGE (ring_fractionate (adic_completion_ring r P)
                           {a | ring_regular (adic_completion_ring r P) a})
                         (ring_carrier(adic_completion_ring r P))) /\
        open_in (product_topology S (adic_completion_field_topology r)) U /\
        y IN U
        ==> ?x. x IN ring_carrier r /\
                RESTRICTION S (finite_adele_map (r,k) h (h x)) IN U`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th)
  and has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` o
    GEN_REWRITE_RULE I [OPEN_IN_PRODUCT_TOPOLOGY_ALT]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `w:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?n. !P N z.
          P IN S /\ n <= N /\
          z IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          ring_sub (fraction_ring(adic_completion_ring r P))
                   ((y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) z IN
          IMAGE (ring_fractionate (adic_completion_ring r P)
                  {c | ring_regular (adic_completion_ring r P) c})
                (ideal_pow (adic_completion_ring r P)
                  (ideal_generated (adic_completion_ring r P)
                    (IMAGE (adic_completion_ring_map r P) P)) N)
          ==> z IN w P`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!P. P IN S
          ==> ?n. !N z.
                n <= N /\
                z IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
                ring_sub (fraction_ring(adic_completion_ring r P))
                  ((y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) z IN
                IMAGE (ring_fractionate (adic_completion_ring r P)
                        {c | ring_regular (adic_completion_ring r P) c})
                      (ideal_pow (adic_completion_ring r P)
                        (ideal_generated (adic_completion_ring r P)
                          (IMAGE (adic_completion_ring_map r P) P)) N)
                ==> z IN w P`
    MP_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC
       `(y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN cartesian_product
         S w` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `np:(A->bool)->num` o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      MP_TAC(ISPECL [`np:(A->bool)->num`; `S:(A->bool)->bool`]
        UPPER_BOUND_FINITE_SET) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      ASM_SMT_TAC[LE_TRANS]];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (\P. if P IN S then
           (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P
              else ring_0(fraction_ring(adic_completion_ring r P)))` THEN
  SUBGOAL_THEN
    `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      integral_finite_adeles r`
  ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    REWRITE_TAC[integral_finite_adeles; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL
     [UNDISCH_TAC
       `(y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        cartesian_product S
         (\P. IMAGE (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a})
                    (ring_carrier(adic_completion_ring r P)))` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBRING_0 THEN
      REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
     ring_carrier(finite_adele_ring r)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                 `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                   `S:(A->bool)->bool`;
                 `n:num`] FINITE_ADELE_MAP_DENSE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `finite_adele_map (r,k) (h:A->B) x IN integral_finite_adeles r`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `finite_adele_map (r,k) (h:A->B) x =
      ring_sub (finite_adele_ring r) a
       (ring_sub (finite_adele_ring r) a (finite_adele_map (r,k) h x))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
       `a IN ring_carrier (R:C ring) /\ b IN ring_carrier R
        ==> ring_sub R a (ring_sub R a b) = b`) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP];
      MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `x:B`]
    FINITE_ADELE_MAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x':A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
    has_var "U" th &&
    is_comb(concl th) && is_comb(rator(concl th)) &&
    fst(dest_const(rator(rator(concl th)))) = "SUBSET")) THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
   [REWRITE_TAC[finite_adele_map; RESTRICTION] THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:B ring` THEN
    ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_FIELD;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  field_of_fractions; RING_HOMOMORPHISM_IN_CARRIER];
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
      is_forall(concl th) &&
      has_const "ideal_pow" th)) THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "a" THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The completion fibre. completion_fibre (k,l) h p is the product of the    *)
(* L_P over the primes P of O_l above p, completion_fibre_hom (k,l) h p the  *)
(* diagonal map from K_p and completion_fibre_map (k,l) h p the embedding of *)
(* l; they are ring homomorphisms, compatible with h                         *)
(* (COMPLETION_FIBRE_HOMOMORPHISMS). By the local degrees the fibre has      *)
(* dimension [l:k] over K_p (EXTENSION_DEGREE_COMPLETION_FIBRE). The         *)
(* O_p-combinations of a Z-basis of O_l form a compact subset of the fibre   *)
(* (Tychonoff and the continuity of the maps K_p -> L_P), closed since the   *)
(* fibre is Hausdorff; it contains the image of O_l, which is dense in the   *)
(* product of the O_P, so every integral element of the fibre is such a      *)
(* combination (COMPLETION_FIBRE_INTEGRAL_SPAN). Every element of the fibre  *)
(* differs from an element of l by an integral one, so the image of a        *)
(* k-basis of l spans the fibre over K_p, and by the dimension count it is a *)
(* free basis (FREE_BASIS_COMPLETION_FIBRE). Through this basis the trace    *)
(* and norm of l over k become those of the fibre over K_p, which by section *)
(* 1 are the sum and product over P of the local traces and norms            *)
(* (NUMBER_FIELD_TRACE_NORM_COMPLETIONS): N_{l/k}(y) = prod_{P|p}            *)
(* N_{L_P/K_p}(y) in K_p.                                                    *)
(* ------------------------------------------------------------------------- *)

let completion_fibre = new_definition
 `completion_fibre (k:A ring,l:B ring) (h:A->B) p =
        product_ring
         {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
         (\P. fraction_ring(adic_completion_ring (ring_of_integers l) P))`;;

let completion_fibre_hom = new_definition
 `completion_fibre_hom (k:A ring,l:B ring) (h:A->B) p =
        \a. RESTRICTION
             {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
             (\P. adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h p P a)`;;

let completion_fibre_map = new_definition
 `completion_fibre_map (k:A ring,l:B ring) (h:A->B) p =
        \x. RESTRICTION
             {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
             (finite_adele_map (ring_of_integers l,l) I x)`;;

let COMPLETION_FIBRE_HOMOMORPHISMS = prove
 (`!k:A ring l:B ring h p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ring_homomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              completion_fibre (k,l) h p)
             (completion_fibre_hom (k,l) h p) /\
            ring_homomorphism (l,completion_fibre (k,l) h p)
             (completion_fibre_map (k,l) h p) /\
            ring_homomorphism
             (k,fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (\a. finite_adele_map (ring_of_integers k,k) I a p) /\
            (!a. a IN ring_carrier k
                 ==> completion_fibre_map (k,l) h p (h a) =
                     completion_fibre_hom (k,l) h p
                      (finite_adele_map (ring_of_integers k,k) I a p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[completion_fibre; completion_fibre_hom; completion_fibre_map] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P
        ==> ~(P = {ring_0 l}) /\
            ring_monomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P) /\
            (!x. x IN ring_carrier k
                 ==> adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h p P
                      (finite_adele_map (ring_of_integers k,k) I x p) =
                     finite_adele_map (ring_of_integers l,l) I (h x) P)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k):A = ring_0 k /\
                ring_0(ring_of_integers l):B = ring_0 l`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN CONJ_TAC THENL
     [SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION; ETA_AX; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; ETA_AX];
    REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN CONJ_TAC THENL
     [SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION; ETA_AX; IN_ELIM_THM] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `fraction_field_map (ring_of_integers l,l) I
       (fraction_ring(adic_completion_ring (ring_of_integers l) P))
       (ring_fractionate (adic_completion_ring (ring_of_integers l) P)
         {a | ring_regular (adic_completion_ring (ring_of_integers
           (l:B ring)) P) a} o
        adic_completion_ring_map (ring_of_integers l) P)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers l:B ring`; `l:B ring`; `I:B->B`;
       `P:B->bool`]
        DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
                   RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `fraction_field_map (ring_of_integers k,k) I
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))
       (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
         {a | ring_regular (adic_completion_ring (ring_of_integers
           (k:A ring)) p) a} o
        adic_completion_ring_map (ring_of_integers k) p)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
       `p:A->bool`]
        DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
                   RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]]);;

let EXTENSION_DEGREE_COMPLETION_FIBRE = prove
 (`!k:A ring l:B ring h p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> extension_degree
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              completion_fibre (k,l) h p)
             (completion_fibre_hom (k,l) h p) =
            extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[completion_fibre; completion_fibre_hom] THEN
  ABBREV_TAC
   `S = {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}`
     THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN S
        ==> ring_monomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) (h:A->B) p P) /\
            field(fraction_ring(adic_completion_ring (ring_of_integers k) p)) /\
            field(fraction_ring(adic_completion_ring (ring_of_integers l) P)) /\
            1 <= extension_degree
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_RELATIVE_LOCAL_DEGREE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM adic_completion_field_hom] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
    REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0; CONJ_ASSOC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN S
        ==> ?g. free_basis
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l) P))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) (h:A->B) p P)
                 (extension_degree
                   (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                    fraction_ring(adic_completion_ring (ring_of_integers l) P))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h p P)) g`
  MP_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_EXTENSION_FREE_BASIS THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) p P`;
      `fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p)`;
      `fraction_ring(adic_completion_ring (ring_of_integers l:B ring) P)`]
      EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC(TAUT `~p ==> (p <=> ~q) ==> q`) THEN ASM_ARITH_TAC;
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC
      `g:(B->bool)->num->(num->B->bool)#(num->B->bool)->bool`)] THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p)`;
    `\P. fraction_ring(adic_completion_ring (ring_of_integers l:B ring) P)`;
    `\P. adic_completion_field_hom
          (ring_of_integers k:A ring,ring_of_integers l:B ring) (h:A->B) p P`;
    `S:(B->bool)->bool`;
    `\P. extension_degree
          (fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p),
           fraction_ring(adic_completion_ring (ring_of_integers l:B ring) P))
          (adic_completion_field_hom
            (ring_of_integers k,ring_of_integers l) (h:A->B) p P)`;
    `g:(B->bool)->num->(num->B->bool)#(num->B->bool)->bool`]
   FREE_BASIS_PRODUCT_RING) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_TAC
    `b:num->(B->bool)->(num->B->bool)#(num->B->bool)->bool`) THEN
  MP_TAC(ISPECL
   [`\a. RESTRICTION S
          (\P. adic_completion_field_hom
                (ring_of_integers k:A ring,ring_of_integers l:B ring)
                (h:A->B) p P a)`;
    `fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p)`;
    `product_ring S
      (\P. fraction_ring(adic_completion_ring (ring_of_integers l:B ring) P))`;
    `nsum S (\P. extension_degree
          (fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p),
           fraction_ring(adic_completion_ring (ring_of_integers l:B ring) P))
          (adic_completion_field_hom
            (ring_of_integers k,ring_of_integers l) (h:A->B) p P))`;
    `b:num->(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
   FREE_BASIS_EXTENSION_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_SIMP_TAC[ETA_AX] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_RELATIVE_LOCAL_DEGREES) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM adic_completion_field_hom]);;

let COMPLETION_FIBRE_INTEGRAL_SPAN = prove
 (`!k:A ring l:B ring h p m u y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        free_basis (integer_ring,ring_of_integers l) (ring_of_int l) m u /\
        y IN cartesian_product
              {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
              (\P. IMAGE (ring_fractionate
                           (adic_completion_ring (ring_of_integers l) P)
                           {a | ring_regular
                                 (adic_completion_ring (ring_of_integers l) P)
                                 a})
                         (ring_carrier
                           (adic_completion_ring (ring_of_integers l) P)))
        ==> ?c. (!j. j < m
                     ==> c j IN
                         IMAGE (ring_fractionate
                                 (adic_completion_ring (ring_of_integers k) p)
                                 {a | ring_regular
                                       (adic_completion_ring
                                         (ring_of_integers k) p) a})
                               (ring_carrier
                                 (adic_completion_ring
                                   (ring_of_integers k) p))) /\
                y = ring_sum (completion_fibre (k,l) h p) {j | j < m}
                     (\j. ring_mul (completion_fibre (k,l) h p)
                           (completion_fibre_hom (k,l) h p (c j))
                           (completion_fibre_map (k,l) h p (u j)))`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th)
  and has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[completion_fibre; completion_fibre_hom; completion_fibre_map] THEN
  ABBREV_TAC
   `S = {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}`
     THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN S
        ==> prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
            ring_monomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) (h:A->B) p P) /\
            continuous_map
             (adic_completion_field_topology (ring_of_integers k) p,
              adic_completion_field_topology (ring_of_integers l) P)
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P) /\
            (!x. x IN ring_carrier k
                 ==> adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h p P
                      (finite_adele_map (ring_of_integers k,k) I x p) =
                     finite_adele_map (ring_of_integers l,l) I (h x) P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = product_ring (S:(B->bool)->bool)
         (\P. fraction_ring(adic_completion_ring (ring_of_integers
           (l:B ring)) P))` THEN
  ABBREV_TAC
   `tw = product_topology (S:(B->bool)->bool)
         (adic_completion_field_topology (ring_of_integers (l:B ring)))` THEN
  ABBREV_TAC
   `D = \a. RESTRICTION (S:(B->bool)->bool)
             (\P. adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) (h:A->B) p P a)` THEN
  ABBREV_TAC
   `io = \x. RESTRICTION (S:(B->bool)->bool)
              (finite_adele_map (ring_of_integers (l:B ring),l) I (x:B))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!a. RESTRICTION S
          (\P. adic_completion_field_hom
                (ring_of_integers k,ring_of_integers l) (h:A->B) p P a) =
         (D:((num->A->bool)#(num->A->bool)->bool)->(B->bool)->
            (num->B->bool)#(num->B->bool)->bool) a) /\
    (!x. RESTRICTION S (finite_adele_map (ring_of_integers l,l) I x) =
         (io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool) x)`
  (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY EXPAND_TAC ["D"; "io"] THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN S
        ==> topological_ring
             (fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_topology (ring_of_integers (l:B ring)) P) /\
            hausdorff_space
             (adic_completion_field_topology (ring_of_integers l) P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_ring W
     (tw:((B->bool)->(num->B->bool)#(num->B->bool)->bool)topology) /\
    hausdorff_space tw /\ topspace tw = ring_carrier W`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["W"; "tw"] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_RING_PRODUCT_RING THEN ASM_SIMP_TAC[];
      SIMP_TAC[topological_ring] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[HAUSDORFF_SPACE_PRODUCT_TOPOLOGY] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (fraction_ring(adic_completion_ring (ring_of_integers k) p),W)
     (D:((num->A->bool)#(num->A->bool)->bool)->(B->bool)->
        (num->B->bool)#(num->B->bool)->bool) /\
    continuous_map
     (adic_completion_field_topology (ring_of_integers (k:A ring)) p,tw) D`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "W"; "tw"] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; CONTINUOUS_MAP_COMPONENTWISE;
                SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION; ETA_AX] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,W)
     (io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["io"; "W"] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION; ETA_AX] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
      is_forall(concl th) &&
      has_const "continuous_map" th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `fraction_field_map (ring_of_integers l,l) I
       (fraction_ring(adic_completion_ring (ring_of_integers l) P))
       (ring_fractionate (adic_completion_ring (ring_of_integers l) P)
         {a | ring_regular (adic_completion_ring (ring_of_integers
           (l:B ring)) P) a} o
        adic_completion_ring_map (ring_of_integers l) P)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers l:B ring`; `l:B ring`; `I:B->B`;
       `P:B->bool`]
        DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
                   RING_OF_INTEGERS; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  ABBREV_TAC
   `Op = IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers (k:A ring)) p)
                       a})
               (ring_carrier(adic_completion_ring (ring_of_integers k) p))` THEN
  SUBGOAL_THEN
   `compact_in (adic_completion_field_topology (ring_of_integers k) p)
               (Op:((num->A->bool)#(num->A->bool)->bool)->bool) /\
    topological_ring
     (fraction_ring(adic_completion_ring (ring_of_integers k) p))
     (adic_completion_field_topology (ring_of_integers (k:A ring)) p)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Op" THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th] THEN MP_TAC(last(CONJUNCTS th))) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  ABBREV_TAC
   `fc = \c. ring_sum W {j | j < m}
              (\j. ring_mul W
                    ((D:((num->A->bool)#(num->A->bool)->bool)->(B->bool)->
                         (num->B->bool)#(num->B->bool)->bool) (c j))
                    ((io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool)
                      ((u:num->B) j)))` THEN
  SUBGOAL_THEN `!j. j < m ==> (u:num->B) j IN ring_carrier l` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis] o
      check (fun th -> has_const "free_basis" th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
     (product_topology {j | j < m}
       (\j. adic_completion_field_topology (ring_of_integers (k:A ring)) p),
      tw) (fc:(num->(num->A->bool)#(num->A->bool)->bool)->(B->bool)->
               (num->B->bool)#(num->B->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fc" THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_SUM THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\x:num->(num->A->bool)#(num->A->bool)->bool.
          (D:((num->A->bool)#(num->A->bool)->bool)->(B->bool)->
             (num->B->bool)#(num->B->bool)->bool) (x j)) =
        D o (\x. x j)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `adic_completion_field_topology (ring_of_integers (k:A ring)) p` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`\j:num. adic_completion_field_topology (ring_of_integers
         (k:A ring)) p`;
        `{j:num | j < m}`; `j:num`] CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      DISJ2_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `C = IMAGE (fc:(num->(num->A->bool)#(num->A->bool)->bool)->(B->bool)->
                  (num->B->bool)#(num->B->bool)->bool)
              (cartesian_product {j | j < m}
                (\j. Op:((num->A->bool)#(num->A->bool)->bool)->bool))` THEN
  SUBGOAL_THEN
   `closed_in tw (C:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "C" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `product_topology {j:num | j < m}
       (\j. adic_completion_field_topology (ring_of_integers (k:A ring)) p)`
         THEN
    ASM_REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN C`
  MP_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "C"
      THEN REWRITE_TAC[IN_IMAGE; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN EXPAND_TAC "fc" THEN SIMP_TAC[]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers l:B ring`; `l:B ring`; `I:B->B`; `S:(B->bool)->bool`;
    `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
    `topspace tw DIFF
     (C:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool)`]
   FINITE_ADELE_MAP_DENSE_INTEGRAL_PRODUCT) THEN
  SUBGOAL_THEN `ring_0(ring_of_integers l):B = ring_0 l` SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD] THEN
  REWRITE_TAC[I_THM] THEN
  SUBGOAL_THEN
   `!x. RESTRICTION S (finite_adele_map (ring_of_integers l,l) I x) =
        (io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool) x`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "io" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ ~c ==> ~(a /\ b ==> c)`) THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `closed_in tw
     (C:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool)` THEN
    ASM_SIMP_TAC[closed_in];
    ASM_REWRITE_TAC[IN_DIFF] THEN EXPAND_TAC "W" THEN
    REWRITE_TAC[PRODUCT_RING] THEN
    UNDISCH_TAC
     `(y:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
      cartesian_product S
       (\P. IMAGE (ring_fractionate (adic_completion_ring
         (ring_of_integers l) P)
                   {a | ring_regular (adic_completion_ring
                     (ring_of_integers l) P) a})
                  (ring_carrier (adic_completion_ring
                    (ring_of_integers l) P)))` THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `P:B->bool` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[IN_IMAGE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `adic_completion_ring (ring_of_integers (l:B ring)) P` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM; IN_DIFF] THEN X_GEN_TAC `x:B` THEN
  REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [free_basis] o check (fun th ->
      has_const "free_basis" th)) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> ring_mul l (ring_of_int l ((z:num->int) j)) ((u:num->B) j) IN
            ring_carrier(ring_of_integers l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul l (ring_of_int l ((z:num->int) j)) ((u:num->B) j) =
      ring_mul (ring_of_integers l) (ring_of_int (ring_of_integers l) (z j))
               (u j)`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_INT] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis] o
      check (fun th -> has_const "free_basis" th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) = ring_sum l {j | j < m}
             (\j. ring_mul l (ring_of_int l ((z:num->int) j)) ((u:num->B) j))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x:B`)) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    MATCH_MP_TAC RING_SUM_RING_OF_INTEGERS THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `x:B` &&
    can (find_term
      (fun t -> is_const t && fst(dest_const t) = "ring_of_integers"))
        (rhs(concl th)))) THEN
  SUBGOAL_THEN
   `(io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool) x =
    ring_sum W {j | j < m}
     (\j. ring_mul W (ring_of_int W ((z:num->int) j)) (io ((u:num->B) j)))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x:B`)) THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th; FINITE_NUMSEG_LT;
                   IN_ELIM_THM; RING_MUL; RING_OF_INT; o_DEF;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) o
      check (fun th ->
        has_var "io" th &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism")) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[RING_OF_INT;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) o
      check (fun th ->
        has_var "io" th &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism"));
    ALL_TAC] THEN
  EXPAND_TAC "C" THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `RESTRICTION {j:num | j < m}
     (\j. ring_of_int
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
           ((z:num->int) j))` THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "fc" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC
      THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    FIRST_ASSUM((fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) o
      check (fun th ->
        has_var "D" th &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism"));
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXPAND_TAC "Op" THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `ring_of_int (adic_completion_ring (ring_of_integers (k:A ring)) p)
                  ((z:num->int) j)` THEN
    REWRITE_TAC[RING_OF_INT] THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers (k:A ring)) p`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
      `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) p)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
             RING_MONOMORPHISM_FRACTIONATE]]);;

let FREE_BASIS_COMPLETION_FIBRE = prove
 (`!k:A ring l:B ring h p n w.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        free_basis (k,l) h n w
        ==> free_basis
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              completion_fibre (k,l) h p)
             (completion_fibre_hom (k,l) h p) n
             (completion_fibre_map (k,l) h p o w)`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th)
  and has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    EXTENSION_DEGREE_COMPLETION_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `n = extension_degree(k:A ring,l:B ring) h` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
    EXISTS_TAC `w:num->B` THEN ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[completion_fibre; completion_fibre_hom; completion_fibre_map] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[completion_fibre; completion_fibre_hom]) THEN
  ABBREV_TAC
   `S = {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}`
     THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN S
        ==> prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
            ring_monomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) (h:A->B) p P) /\
            continuous_map
             (adic_completion_field_topology (ring_of_integers k) p,
              adic_completion_field_topology (ring_of_integers l) P)
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P) /\
            (!x. x IN ring_carrier k
                 ==> adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h p P
                      (finite_adele_map (ring_of_integers k,k) I x p) =
                     finite_adele_map (ring_of_integers l,l) I (h x) P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = product_ring (S:(B->bool)->bool)
         (\P. fraction_ring(adic_completion_ring (ring_of_integers
           (l:B ring)) P))` THEN
  ABBREV_TAC
   `tw = product_topology (S:(B->bool)->bool)
         (adic_completion_field_topology (ring_of_integers (l:B ring)))` THEN
  ABBREV_TAC
   `D = \a. RESTRICTION (S:(B->bool)->bool)
             (\P. adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) (h:A->B) p P a)` THEN
  ABBREV_TAC
   `io = \x. RESTRICTION (S:(B->bool)->bool)
              (finite_adele_map (ring_of_integers (l:B ring),l) I (x:B))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!a. RESTRICTION S
          (\P. adic_completion_field_hom
                (ring_of_integers k,ring_of_integers l) (h:A->B) p P a) =
         (D:((num->A->bool)#(num->A->bool)->bool)->(B->bool)->
            (num->B->bool)#(num->B->bool)->bool) a) /\
    (!x. RESTRICTION S (finite_adele_map (ring_of_integers l,l) I x) =
         (io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool) x)`
  (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY EXPAND_TAC ["D"; "io"] THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN S
        ==> topological_ring
             (fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_topology (ring_of_integers (l:B ring)) P) /\
            hausdorff_space
             (adic_completion_field_topology (ring_of_integers l) P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_ring W
     (tw:((B->bool)->(num->B->bool)#(num->B->bool)->bool)topology) /\
    hausdorff_space tw /\ topspace tw = ring_carrier W`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["W"; "tw"] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_RING_PRODUCT_RING THEN ASM_SIMP_TAC[];
      SIMP_TAC[topological_ring] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[HAUSDORFF_SPACE_PRODUCT_TOPOLOGY] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (fraction_ring(adic_completion_ring (ring_of_integers k) p),W)
     (D:((num->A->bool)#(num->A->bool)->bool)->(B->bool)->
        (num->B->bool)#(num->B->bool)->bool) /\
    continuous_map
     (adic_completion_field_topology (ring_of_integers (k:A ring)) p,tw) D`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "W"; "tw"] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; CONTINUOUS_MAP_COMPONENTWISE;
                SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION; ETA_AX] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,W)
     (io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["io"; "W"] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION; ETA_AX] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
      is_forall(concl th) &&
      has_const "continuous_map" th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `fraction_field_map (ring_of_integers l,l) I
       (fraction_ring(adic_completion_ring (ring_of_integers l) P))
       (ring_fractionate (adic_completion_ring (ring_of_integers l) P)
         {a | ring_regular (adic_completion_ring (ring_of_integers
           (l:B ring)) P) a} o
        adic_completion_ring_map (ring_of_integers l) P)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers l:B ring`; `l:B ring`; `I:B->B`;
       `P:B->bool`]
        DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
                   RING_OF_INTEGERS; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MATCH_MP_TAC FREE_BASIS_SPANNING_DEGREE THEN ASM_REWRITE_TAC[o_THM] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  SIMP_TAC[field_of_fractions];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:B ring` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis] o
    check (fun th -> has_const "free_basis" th)) THEN
  ASM_SIMP_TAC[];
    SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> (io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool) (h a) =
            (D:((num->A->bool)#(num->A->bool)->bool)->(B->bool)->
               (num->B->bool)#(num->B->bool)->bool)
             (finite_adele_map (ring_of_integers k,k) I a p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["io"; "D"] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
      is_forall(concl th) &&
      has_const "continuous_map" th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!i. i < extension_degree(k:A ring,l:B ring) h
        ==> (w:num->B) i IN ring_carrier l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis] o
      check (fun th ->
        has_const "free_basis" th &&
        has_var "w" th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!x:B. x IN ring_carrier l
          ==> (io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool) x IN
              ring_span
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),W)
               (D:((num->A->bool)#(num->A->bool)->bool)->(B->bool)->
                  (num->B->bool)#(num->B->bool)->bool)
               (IMAGE (io o w) {i | i < extension_degree(k:A ring,l:B ring)
                 (h:A->B)})`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [free_basis] o check (fun th ->
        has_const "free_basis" th &&
        has_var "w" th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN
     `!i. i < extension_degree(k:A ring,l:B ring) h
          ==> (h:A->B) (a i) IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th; FINITE_NUMSEG_LT;
                   IN_ELIM_THM; RING_MUL; o_DEF]) o
      check (fun th ->
        has_var "io" th &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism")) THEN
    MATCH_MP_TAC RING_SPAN_SUM THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) o
      check (fun th ->
        has_var "io" th &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism")) THEN
    MATCH_MP_TAC RING_SPAN_MUL THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
   `finite_adele_map (ring_of_integers k,k) I ((a:num->A) i) p IN
    ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers k) p))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
     `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
                 RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o SPEC `(a:num->A) i` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_SIMP_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
    ASM_REWRITE_TAC[]];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers
    (k:A ring)) p)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
               RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num->A) i` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    RING_HOMOMORPHISM_IN_CARRIER)) THEN
  ASM_SIMP_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
      MATCH_MP_TAC RING_SPAN_INC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:B ring` THEN
  ASM_SIMP_TAC[]];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!y. y IN cartesian_product S
              (\P. IMAGE (ring_fractionate
                           (adic_completion_ring (ring_of_integers l) P)
                           {a | ring_regular
                                 (adic_completion_ring (ring_of_integers l) P)
                                 a})
                         (ring_carrier
                           (adic_completion_ring (ring_of_integers
                             (l:B ring)) P)))
        ==> y IN
            ring_span
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),W)
             (D:((num->A->bool)#(num->A->bool)->bool)->(B->bool)->
                (num->B->bool)#(num->B->bool)->bool)
             (IMAGE ((io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool) o
                     (w:num->B))
                    {i | i < extension_degree(k:A ring,l:B ring) (h:A->B)})`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_FREE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `u:num->B`) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `extension_degree (subfield_generated l {},l)
                     (I:B->B)`;
                   `u:num->B`;
                     `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
      COMPLETION_FIBRE_INTEGRAL_SPAN) THEN
    ASM_REWRITE_TAC[completion_fibre; completion_fibre_hom;
      completion_fibre_map] THEN
    SUBGOAL_THEN
     `(!a. RESTRICTION S
            (\P. adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers l) (h:A->B) p P a) =
           (D:((num->A->bool)#(num->A->bool)->bool)->(B->bool)->
              (num->B->bool)#(num->B->bool)->bool) a) /\
      (!x. RESTRICTION S (finite_adele_map (ring_of_integers l,l) I x) =
           (io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool) x)`
    (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY EXPAND_TAC ["D"; "io"] THEN REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->(num->A->bool)#(num->A->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC RING_SPAN_SUM THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:num->(num->A->bool)#(num->A->bool)->bool) j IN
      ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k) p))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `adic_completion_ring (ring_of_integers (k:A ring)) p` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers
        (k:A ring)) p)` THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis] o
        check (fun th -> has_const "free_basis" th &&
          has_var "u" th)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!y. y IN ring_carrier W
        ==> y IN
            ring_span
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),W)
             (D:((num->A->bool)#(num->A->bool)->bool)->(B->bool)->
                (num->B->bool)#(num->B->bool)->bool)
             (IMAGE ((io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool) o
                     (w:num->B))
                    {i | i < extension_degree(k:A ring,l:B ring) (h:A->B)})`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
    DISCH_TAC THEN
    ABBREV_TAC
     `a = RESTRICTION
           {P | prime_ideal (ring_of_integers l) P /\
                ~(P = {ring_0 (ring_of_integers l)})}
           (\P. if P IN S then
             (y:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P
                else ring_0(fraction_ring(adic_completion_ring
                                           (ring_of_integers (l:B ring)) P)))`
                                             THEN
    SUBGOAL_THEN
     `(a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
      ring_carrier(finite_adele_ring (ring_of_integers l))`
    ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN
      REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM;
                  RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      UNDISCH_TAC
       `(y:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN ring_carrier W`
         THEN
      EXPAND_TAC "W" THEN REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:(B->bool)->bool` THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; RESTRICTION] THEN
        X_GEN_TAC `P:B->bool` THEN
        ASM_CASES_TAC `(P:B->bool) IN S` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBRING_0 THEN
        REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `l:B ring`; `I:B->B`;
                   `a:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
                   `S:(B->bool)->bool`; `0`] FINITE_ADELE_MAP_DENSE) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD]
      THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN `ring_0(ring_of_integers l):B = ring_0 l` SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
        is_forall(concl th) &&
        has_const "continuous_map" th)) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `(io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool) x IN
      ring_carrier W`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `y = ring_add W (ring_sub W y ((io:B->(B->bool)->(num->B->bool)#
                                        (num->B->bool)->bool) x)) (io x)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE `ring_add (R:C ring) (ring_sub R y z) z = y`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SPAN_ADD THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXPAND_TAC "W" THEN REWRITE_TAC[RING_SUB_PRODUCT_RING] THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_sub (finite_adele_ring (ring_of_integers l))
        (a:(B->bool)->(num->B->bool)#(num->B->bool)->bool)
        (finite_adele_map (ring_of_integers l,l) I x) IN
      integral_finite_adeles (ring_of_integers l)` THEN
    REWRITE_TAC[integral_finite_adeles; FINITE_ADELE_RING_SUB;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN
    SUBGOAL_THEN `prime_ideal (ring_of_integers l) (P:B->bool) /\
                  ~(P = {ring_0(ring_of_integers l)})` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_0(ring_of_integers l):B = ring_0 l` SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
        is_forall(concl th) &&
        has_const "continuous_map" th)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    EXPAND_TAC "a" THEN EXPAND_TAC "io" THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!i j. i < extension_degree(k:A ring,l:B ring) (h:A->B) /\
          j < extension_degree(k,l) h /\
          (io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool)
            ((w:num->B) i) =
          io (w j)
          ==> i = j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:num->B) i = w j` ASSUME_TAC THENL
     [MP_TAC(ASSUME `~(S:(B->bool)->bool = {})`) THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      DISCH_THEN(X_CHOOSE_TAC `P:B->bool`) THEN
      UNDISCH_TAC
       `(io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool) ((w:num->B) i) =
        io (w j)` THEN
      EXPAND_TAC "io" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
        is_forall(concl th) &&
        has_const "continuous_map" th)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM;
                  RING_OF_INTEGERS] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `prime_ideal (ring_of_integers l) (P:B->bool) /\
        ~(P = {ring_0 l})`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
      is_forall(concl th) &&
      has_const "continuous_map" th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    has_const "finite_adele_map" th)) THEN
  REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `l:B ring`; `I:B->B`;
                 `P:B->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
               RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(fun inj -> DISCH_TAC THEN MATCH_MP_TAC inj) THEN
  ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`h:A->B`; `k:A ring`; `l:B ring`; `extension_degree(k:A ring,l:B ring) h`;
      `w:num->B`; `\m:num. if m = i then ring_1 k else ring_0(k:A ring)`;
      `\m:num. if m = j then ring_1 k else ring_0(k:A ring)`]
     FREE_BASIS_UNIQUE) THEN
    ASM_SIMP_TAC[FREE_BASIS_DELTA] THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD]];
    ALL_TAC] THEN
    X_GEN_TAC `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool` o
    check (fun th -> is_forall(concl th) &&
      has_const "ring_span" th &&
      can (find_term (fun t -> is_var t && fst(dest_var t) = "W"))
          (lhand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`D:((num->A->bool)#(num->A->bool)->bool)->(B->bool)->
       (num->B->bool)#(num->B->bool)->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `W:((B->bool)->(num->B->bool)#(num->B->bool)->bool) ring`;
    `IMAGE ((io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool) o
            (w:num->B))
           {i | i < extension_degree(k:A ring,l:B ring) (h:A->B)}`]
    RING_SPAN_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM; o_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `c:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
       (num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\i. (c:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
          (num->A->bool)#(num->A->bool)->bool)
        ((io:B->(B->bool)->(num->B->bool)#(num->B->bool)->bool)
          ((w:num->B) i))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; o_THM] THEN ASM_SMT_TAC[];
    ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FREE_BASIS_RING_SUM_IMAGE o
      lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_THM]]]);;

let NUMBER_FIELD_TRACE_NORM_COMPLETIONS = prove
 (`!k:A ring l:B ring h p y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        y IN ring_carrier l
        ==> finite_adele_map (ring_of_integers k,k) I
             (algebra_trace (k,l) h y) p =
            ring_sum (fraction_ring(adic_completion_ring
              (ring_of_integers k) p))
             {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
             (\P. algebra_trace
                   (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                    fraction_ring(adic_completion_ring (ring_of_integers l) P))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h p P)
                   (finite_adele_map (ring_of_integers l,l) I y P)) /\
            finite_adele_map (ring_of_integers k,k) I
             (algebra_norm (k,l) h y) p =
            ring_product
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
             (\P. algebra_norm
                   (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                    fraction_ring(adic_completion_ring (ring_of_integers l) P))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h p P)
                   (finite_adele_map (ring_of_integers l,l) I y P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(X_CHOOSE_TAC `w:num->B` o MATCH_MP FINITE_EXTENSION_FREE_BASIS o
    CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `extension_degree(k:A ring,l:B ring) h`; `w:num->B`]
    FREE_BASIS_COMPLETION_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:A->B`; `completion_fibre_hom (k:A ring,l:B ring) h p`;
    `\a. finite_adele_map (ring_of_integers k,k) I a (p:A->bool)`;
    `completion_fibre_map (k:A ring,l:B ring) h p`;
    `k:A ring`; `l:B ring`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `completion_fibre (k:A ring,l:B ring) h p`;
    `extension_degree(k:A ring,l:B ring) h`; `w:num->B`; `y:B`]
   ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[completion_fibre; completion_fibre_hom; completion_fibre_map] THEN
  ABBREV_TAC
   `S = {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}`
     THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN S
        ==> ring_homomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) (h:A->B) p P) /\
            ?n g. free_basis
                   (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                    fraction_ring(adic_completion_ring (ring_of_integers l) P))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h p P) n g`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
    EXISTS_TAC
     `extension_degree
       (fraction_ring(adic_completion_ring (ring_of_integers k) p),
        fraction_ring(adic_completion_ring (ring_of_integers l) P))
       (adic_completion_field_hom
         (ring_of_integers k,ring_of_integers l) (h:A->B) p P)` THEN
    MATCH_MP_TAC FINITE_EXTENSION_FREE_BASIS THEN
    MP_TAC(ISPECL
     [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) p P`;
      `fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p)`;
      `fraction_ring(adic_completion_ring (ring_of_integers l:B ring) P)`]
      EXTENSION_DEGREE_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_RELATIVE_LOCAL_DEGREE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM adic_completion_field_hom] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
    REWRITE_TAC[field_extension; MULT_EQ_0] THEN
    ANTS_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(TAUT `~p ==> (p <=> ~q) ==> q`) THEN ASM_ARITH_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `\P. fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P)`;
    `\P. adic_completion_field_hom
          (ring_of_integers k:A ring,ring_of_integers l:B ring) (h:A->B) p P`;
    `S:(B->bool)->bool`;
    `RESTRICTION S (finite_adele_map (ring_of_integers l,l) I (y:B))`]
   ALGEBRA_TRACE_NORM_PRODUCT_RING) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ; MATCH_MP_TAC RING_PRODUCT_EQ] THEN
    SIMP_TAC[RESTRICTION]] THEN
  MP_TAC(ISPECL [`l:B ring`; `completion_fibre (k:A ring,l:B ring) h p`;
                 `completion_fibre_map (k:A ring,l:B ring) h p`; `y:B`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[completion_fibre; completion_fibre_map] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Norms and valuations in completions. Let g : r -> s be a monomorphism of  *)
(* Dedekind domains, Q a nonzero prime of s whose contraction P is nonzero,  *)
(* with ramification index e and residue degree f nonzero, and H : K_P ->    *)
(* L_Q the map of completed fields (adic_completion_field_hom).              *)
(*                                                                           *)
(* The completed extension O_P -> O_Q has a free basis of size e f, which is *)
(* also a K_P-basis of L_Q (DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS, from  *)
(* DEDEKIND_ADIC_COMPLETION_FREE_BASIS), so the norms and traces of integers *)
(* are integral (DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL). The          *)
(* completed extension has ramification index e                              *)
(* (DEDEKIND_ADIC_COMPLETION_RAMIFICATION_INDEX), so v_Q(H a) = e v_P(a)     *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION).                           *)
(*                                                                           *)
(* The norm formula v_P(N y) = f v_Q(y)                                      *)
(* (DEDEKIND_ADIC_COMPLETION_NORM_VALUATION) follows. Units of O_Q have unit *)
(* norms, so v_P(N y) depends only on v_Q(y). With m = v_Q(y) and a          *)
(* uniformizer p of K_P, y^e and the m-th power of H p have the same         *)
(* valuation, and N(H p) = p^(e f) gives e v_P(N y) = e f m. For number      *)
(* fields this is NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION.               *)
(*                                                                           *)
(* An element of K_P is an integral unit iff it is nonzero of valuation 0    *)
(* (FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT, from                             *)
(* FINITE_ADELE_VALUATION_UNIT). For number fields,                          *)
(* NUMBER_FIELD_ADIC_COMPLETION_DATA collects the hypotheses of this section *)
(* at a prime P above p, NUMBER_FIELD_PRIMES_ABOVE gives them for all P | p  *)
(* (finitely many), and the local norm maps units to units                   *)
(* (NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT).                                 *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ADIC_COMPLETION_RAMIFICATION_INDEX = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        {c | c IN ring_carrier(adic_completion_ring r P) /\
             adic_completion_ring_hom s Q g c IN
             ideal_generated (adic_completion_ring s Q)
              (IMAGE (adic_completion_ring_map s Q) Q)} =
        ideal_generated (adic_completion_ring r P)
         (IMAGE (adic_completion_ring_map r P) P)
        ==> ramification_index
             (adic_completion_ring r P,adic_completion_ring s Q)
             (adic_completion_ring_hom s Q g)
             (ideal_generated (adic_completion_ring s Q)
               (IMAGE (adic_completion_ring_map s Q) Q)) =
            ramification_index (r,s) g Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  SUBGOAL_THEN `prime_ideal r (P:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[ramification_index] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r /\ ~(t = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(ring_0 r IN ideal_pow r (P:A->bool) 2)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `t:A`]
    DEDEKIND_ADIC_COMPLETION_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL] THEN
    EXPAND_TAC "P" THEN SET_TAC[];
    STRIP_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) IDEAL_GENERATED_IMAGE_IDEAL_GENERATED o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SING_SUBSET] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
                 PRIME_IMP_RING_IDEAL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[IMAGE_CLAUSES] THEN
  SUBGOAL_THEN `(g:A->B) t IN ring_carrier s /\ ~(g t = ring_0 s)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_VALUATION] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `t:A`]
    IDEAL_VALUATION_HOMOMORPHIC_IMAGE_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ramification_index] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ideal_valuation r P (ideal_generated r {t:A}) = 1`
   (fun th -> REWRITE_TAC[th; MULT_CLAUSES]) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `t:A`]
    DEDEKIND_ADIC_COMPLETION_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `t:A`]
    DEDEKIND_ADIC_COMPLETION_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IDEAL_VALUATION_PRIME]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        ~(residue_degree (r,s) g Q = 0)
        ==> ?b. free_basis
                 (adic_completion_ring r P,adic_completion_ring s Q)
                 (adic_completion_ring_hom s Q g)
                 (ramification_index (r,s) g Q * residue_degree (r,s) g Q)
                 b /\
                free_basis
                 (fraction_ring(adic_completion_ring r P),
                  fraction_ring(adic_completion_ring s Q))
                 (adic_completion_field_hom (r,s) g P Q)
                 (ramification_index (r,s) g Q * residue_degree (r,s) g Q)
                 (ring_fractionate (adic_completion_ring s Q)
                   {a | ring_regular (adic_completion_ring s Q) a} o b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `e = ramification_index (r:A ring,s:B ring) g Q` THEN
  ABBREV_TAC `f = residue_degree (r:A ring,s:B ring) g Q` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM o check (is_var o lhs o concl))) THEN
  REPEAT DISCH_TAC THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(r,s) (g:A->B)`)) THEN
  SUBGOAL_THEN
   `prime_ideal r (P:A->bool) /\ ring_ideal r P /\ ring_ideal s (Q:B->bool) /\
    IMAGE (g:A->B) P SUBSET Q /\ maximal_ideal r P /\ maximal_ideal s Q`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL] THEN
    EXPAND_TAC "P" THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
                 `f:num`] RESIDUE_DEGREE_LIFTED_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
                 `e:num`; `f:num`; `t:B`; `w:num->B`]
    DEDEKIND_ADIC_COMPLETION_FREE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`]
    DEDEKIND_RAMIFICATION_INDEX_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(adic_completion_ring r P,adic_completion_ring s Q)
                     (adic_completion_ring_hom s Q (g:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_MONOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`e * f:num`;
      `\i. adic_completion_ring_map s (Q:B->bool)
            (ring_mul s (ring_pow s (t:B) (i DIV f)) (w (i MOD f)))`] THEN
    ASM_REWRITE_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_DIVIDES_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  MP_TAC(ISPEC `adic_completion_ring s (Q:B->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  REPEAT(DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[field_of_fractions] th))) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `adic_completion_ring s (Q:B->bool)`;
    `adic_completion_ring_hom s (Q:B->bool) (g:A->B)`; `e * f:num`;
    `\i. adic_completion_ring_map s (Q:B->bool)
          (ring_mul s (ring_pow s (t:B) (i DIV f)) (w (i MOD f)))`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r (P:A->bool))
      {a | ring_regular (adic_completion_ring r P) a}`;
    `fraction_ring(adic_completion_ring s (Q:B->bool))`;
    `ring_fractionate (adic_completion_ring s (Q:B->bool))
      {a | ring_regular (adic_completion_ring s Q) a}`]
   FREE_BASIS_FRACTION_FIELD_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC
   `\i. adic_completion_ring_map s (Q:B->bool)
         (ring_mul s (ring_pow s (t:B) (i DIV f)) (w (i MOD f)))` THEN
  ASM_REWRITE_TAC[adic_completion_field_hom]);;

let DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL = prove
 (`!r s (g:A->B) Q P x.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        ~(residue_degree (r,s) g Q = 0) /\
        x IN ring_carrier(adic_completion_ring s Q)
        ==> algebra_trace
             (fraction_ring(adic_completion_ring r P),
              fraction_ring(adic_completion_ring s Q))
             (adic_completion_field_hom (r,s) g P Q)
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a} x) =
            ring_fractionate (adic_completion_ring r P)
             {a | ring_regular (adic_completion_ring r P) a}
             (algebra_trace (adic_completion_ring r P,adic_completion_ring s Q)
               (adic_completion_ring_hom s Q g) x) /\
            algebra_norm
             (fraction_ring(adic_completion_ring r P),
              fraction_ring(adic_completion_ring s Q))
             (adic_completion_field_hom (r,s) g P Q)
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a} x) =
            ring_fractionate (adic_completion_ring r P)
             {a | ring_regular (adic_completion_ring r P) a}
             (algebra_norm (adic_completion_ring r P,adic_completion_ring s Q)
               (adic_completion_ring_hom s Q g) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `fraction_ring(adic_completion_ring (s:B ring) Q)`;
    `adic_completion_field_hom (r:A ring,s:B ring) g P Q`]
   DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ASM_REWRITE_TAC[adic_completion_field_hom] THEN
  REWRITE_TAC[GSYM adic_completion_field_hom] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring_hom (s:B ring) Q (g:A->B)`;
    `adic_completion_field_hom (r:A ring,s:B ring) g P Q`;
    `ring_fractionate (adic_completion_ring r (P:A->bool))
      {a | ring_regular (adic_completion_ring r P) a}`;
    `ring_fractionate (adic_completion_ring s (Q:B->bool))
      {a | ring_regular (adic_completion_ring s Q) a}`;
    `adic_completion_ring (r:A ring) P`; `adic_completion_ring (s:B ring) Q`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `fraction_ring(adic_completion_ring (s:B ring) Q)`;
    `ramification_index (r:A ring,s:B ring) g Q *
     residue_degree (r:A ring,s:B ring) g Q`;
    `b:num->num->B->bool`; `x:num->B->bool`]
   ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
      MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      EXPAND_TAC "P" THEN SET_TAC[]];
    ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION = prove
 (`!r s (g:A->B) Q P a.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        a IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        ~(a = ring_0(fraction_ring(adic_completion_ring r P)))
        ==> dedekind_valuation
             (adic_completion_ring s Q,fraction_ring(adic_completion_ring s Q))
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a})
             (ideal_generated (adic_completion_ring s Q)
               (IMAGE (adic_completion_ring_map s Q) Q))
             (adic_completion_field_hom (r,s) g P Q a) =
            &(ramification_index (r,s) g Q) *
            dedekind_valuation
             (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a})
             (ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P))
             a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RING_HOM_MONOMORPHISM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `fraction_ring(adic_completion_ring (s:B ring) Q)`;
    `adic_completion_field_hom (r:A ring,s:B ring) g P Q`]
   DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ASM_REWRITE_TAC[adic_completion_field_hom] THEN
  REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `prime_ideal r (P:A->bool) /\ IMAGE (g:A->B) P SUBSET Q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `mp = ideal_generated (adic_completion_ring r P)
          (IMAGE (adic_completion_ring_map r P) (P:A->bool))` THEN
  ABBREV_TAC
   `mq = ideal_generated (adic_completion_ring s Q)
          (IMAGE (adic_completion_ring_map s Q) (Q:B->bool))` THEN
  SUBGOAL_THEN
   `IMAGE (adic_completion_ring_hom s Q (g:A->B)) mp SUBSET
    (mq:(num->B->bool)->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["mp"; "mq"] THEN
    MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
                   `adic_completion_ring (s:B ring) Q`;
                   `adic_completion_ring_hom s Q (g:A->B)`;
                   `IMAGE (adic_completion_ring_map r P) (P:A->bool)`]
          IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `p:A` THEN
      DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
                   PRIME_IMP_RING_IDEAL] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET o
        MATCH_MP PRIME_IMP_RING_IDEAL o
        check (fun th -> concl th = `prime_ideal r (P:A->bool)`)) THEN
      ASM SET_TAC[];
      MATCH_MP_TAC(SET_RULE
       `!s t u:C->bool. t SUBSET u ==> s SUBSET t ==> s SUBSET u`)] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM IMAGE_o; o_THM] THEN
    X_GEN_TAC `p:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r /\ (g:A->B) p IN Q`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(g:A->B) p` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{c | c IN ring_carrier(adic_completion_ring r P) /\
         adic_completion_ring_hom s Q (g:A->B) c IN mq} =
    (mp:(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `prime_ideal (adic_completion_ring r P)
       {c | c IN ring_carrier(adic_completion_ring r P) /\
            adic_completion_ring_hom s Q (g:A->B) c IN mq}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `adic_completion_ring (s:B ring) Q` THEN
      REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; MAXIMAL_IMP_PRIME_IDEAL];
      ALL_TAC] THEN
    UNDISCH_TAC `maximal_ideal (adic_completion_ring r P)
                  (mp:(num->A->bool)->bool)` THEN
    REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{c | c IN ring_carrier(adic_completion_ring r P) /\
           adic_completion_ring_hom s Q (g:A->B) c IN mq}` o CONJUNCT2) THEN
    ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL] THEN
    MATCH_MP_TAC(SET_RULE
     `!s t:C->bool. s SUBSET t ==> ~(s PSUBSET t) ==> t = s`) THEN
    MP_TAC(MATCH_MP RING_IDEAL_IMP_SUBSET (MATCH_MP MAXIMAL_IMP_RING_IDEAL
     (ASSUME `maximal_ideal (adic_completion_ring (r:A ring) P)
                (mp:(num->A->bool)->bool)`))) THEN
    UNDISCH_TAC
     `IMAGE (adic_completion_ring_hom s Q (g:A->B)) mp SUBSET
      (mq:(num->B->bool)->bool)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (r:A ring) P`; `adic_completion_ring (s:B ring) Q`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `fraction_ring(adic_completion_ring (s:B ring) Q)`;
    `adic_completion_ring_hom s Q (g:A->B)`;
    `ring_fractionate (adic_completion_ring r P)
      {a | ring_regular (adic_completion_ring (r:A ring) P) a}`;
    `ring_fractionate (adic_completion_ring s Q)
      {a | ring_regular (adic_completion_ring (s:B ring) Q) a}`;
    `adic_completion_field_hom (r:A ring,s:B ring) g P Q`;
    `mq:(num->B->bool)->bool`; `a:(num->A->bool)#(num->A->bool)->bool`]
   DEDEKIND_VALUATION_RAMIFICATION_INDEX) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RAMIFICATION_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let DEDEKIND_ADIC_COMPLETION_NORM_VALUATION = prove
 (`!r s (g:A->B) Q P y.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        ~(residue_degree (r,s) g Q = 0) /\
        y IN ring_carrier(fraction_ring(adic_completion_ring s Q)) /\
        ~(y = ring_0(fraction_ring(adic_completion_ring s Q)))
        ==> dedekind_valuation
             (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a})
             (ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P))
             (algebra_norm
               (fraction_ring(adic_completion_ring r P),
                fraction_ring(adic_completion_ring s Q))
               (adic_completion_field_hom (r,s) g P Q) y) =
            &(residue_degree (r,s) g Q) *
            dedekind_valuation
             (adic_completion_ring s Q,fraction_ring(adic_completion_ring s Q))
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a})
             (ideal_generated (adic_completion_ring s Q)
               (IMAGE (adic_completion_ring_map s Q) Q))
             y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `fraction_ring(adic_completion_ring (s:B ring) Q)`;
    `adic_completion_field_hom (r:A ring,s:B ring) g P Q`]
   DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ASM_REWRITE_TAC[adic_completion_field_hom] THEN
  REWRITE_TAC[GSYM adic_completion_field_hom] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `prime_ideal r (P:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_REWRITE_TAC[]] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `KP = fraction_ring(adic_completion_ring (r:A ring) P)` THEN
  ABBREV_TAC `LQ = fraction_ring(adic_completion_ring (s:B ring) Q)` THEN
  ABBREV_TAC
   `jp = ring_fractionate (adic_completion_ring r P)
          {a | ring_regular (adic_completion_ring (r:A ring) P) a}` THEN
  ABBREV_TAC
   `jq = ring_fractionate (adic_completion_ring s Q)
          {a | ring_regular (adic_completion_ring (s:B ring) Q) a}` THEN
  ABBREV_TAC
   `mp = ideal_generated (adic_completion_ring r P)
          (IMAGE (adic_completion_ring_map r P) (P:A->bool))` THEN
  ABBREV_TAC
   `mq = ideal_generated (adic_completion_ring s Q)
          (IMAGE (adic_completion_ring_map s Q) (Q:B->bool))` THEN
  ABBREV_TAC `H = adic_completion_field_hom (r:A ring,s:B ring) g P Q` THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier LQ /\ ~(x = ring_0 LQ)
        ==> ~(algebra_norm (KP,LQ) H x =
              ring_0(KP:((num->A->bool)#(num->A->bool)->bool) ring)) /\
            algebra_norm (KP,LQ)
             (H:((num->A->bool)#(num->A->bool)->bool)->
                ((num->B->bool)#(num->B->bool)->bool)) x IN ring_carrier KP`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:(num->B->bool)#(num->B->bool)->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    MP_TAC(ISPECL
     [`H:((num->A->bool)#(num->A->bool)->bool)->
         ((num->B->bool)#(num->B->bool)->bool)`;
      `KP:((num->A->bool)#(num->A->bool)->bool) ring`;
      `LQ:((num->B->bool)#(num->B->bool)->bool) ring`;
      `x:(num->B->bool)#(num->B->bool)->bool`] ALGEBRA_NORM_UNIT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      MAP_EVERY EXISTS_TAC
       [`ramification_index (r:A ring,s:B ring) g Q *
         residue_degree (r:A ring,s:B ring) g Q`;
        `(jq:(num->B->bool)->(num->B->bool)#(num->B->bool)->bool) o
         (b:num->num->B->bool)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field (KP:((num->A->bool)#(num->A->bool)->bool) ring) /\
                  field (LQ:((num->B->bool)#(num->B->bool)->bool) ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_UNIT; ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier LQ /\ ~(x = ring_0 LQ) /\
        &0 <= dedekind_valuation (adic_completion_ring (s:B ring) Q,LQ) jq mq x
        ==> &0 <= dedekind_valuation
                   (adic_completion_ring (r:A ring) P,KP) jp mp
                   (algebra_norm (KP,LQ)
                     (H:((num->A->bool)#(num->A->bool)->bool)->
                        ((num->B->bool)#(num->B->bool)->bool)) x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:(num->B->bool)#(num->B->bool)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`adic_completion_ring (s:B ring) Q`;
                   `LQ:((num->B->bool)#(num->B->bool)->bool) ring`;
                   `jq:(num->B->bool)->(num->B->bool)#(num->B->bool)->bool`;
                   `mq:(num->B->bool)->bool`]
      DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:(num->B->bool)#(num->B->bool)->bool` o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
                   `c:num->B->bool`]
      DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
                   `KP:((num->A->bool)#(num->A->bool)->bool) ring`;
                   `jp:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                   `mp:(num->A->bool)->bool`]
      DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `algebra_norm (KP,LQ)
       (H:((num->A->bool)#(num->A->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool)) x` o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT1) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `algebra_norm (adic_completion_ring (r:A ring) P,
                    adic_completion_ring (s:B ring) Q)
        (adic_completion_ring_hom s Q (g:A->B)) c` THEN
    REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (KP:((num->A->bool)#(num->A->bool)->bool) ring) /\
                field (LQ:((num->B->bool)#(num->B->bool)->bool) ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier LQ /\ ~(x = ring_0 LQ) /\
        dedekind_valuation (adic_completion_ring (s:B ring) Q,LQ) jq mq x = &0
        ==> dedekind_valuation (adic_completion_ring (r:A ring) P,KP) jp mp
             (algebra_norm (KP,LQ)
               (H:((num->A->bool)#(num->A->bool)->bool)->
                  ((num->B->bool)#(num->B->bool)->bool)) x) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:(num->B->bool)#(num->B->bool)->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC(INT_ARITH `&0 <= x /\ &0 <= --x ==> x:int = &0`) THEN
SUBGOAL_THEN
   `ring_inv LQ (x:(num->B->bool)#(num->B->bool)->bool) IN ring_carrier LQ /\
    ~(ring_inv LQ x = ring_0 LQ)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_UNIT]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `&0:int`)) (concl th))) THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`H:((num->A->bool)#(num->A->bool)->bool)->
       ((num->B->bool)#(num->B->bool)->bool)`;
    `KP:((num->A->bool)#(num->A->bool)->bool) ring`;
    `LQ:((num->B->bool)#(num->B->bool)->bool) ring`;
    `x:(num->B->bool)#(num->B->bool)->bool`] ALGEBRA_NORM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
                 `KP:((num->A->bool)#(num->A->bool)->bool) ring`;
                 `jp:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                 `mp:(num->A->bool)->bool`;
                 `algebra_norm (KP,LQ)
                   (H:((num->A->bool)#(num->A->bool)->bool)->
                      ((num->B->bool)#(num->B->bool)->bool)) x`]
    DEDEKIND_VALUATION_INV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_inv"))
        (lhs(concl th)) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "algebra_norm"))
        (lhs(concl th)))) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> t = `&0:int`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`adic_completion_ring (s:B ring) Q`;
                 `LQ:((num->B->bool)#(num->B->bool)->bool) ring`;
                 `jq:(num->B->bool)->(num->B->bool)#(num->B->bool)->bool`;
                 `mq:(num->B->bool)->bool`;
                 `x:(num->B->bool)#(num->B->bool)->bool`]
    DEDEKIND_VALUATION_INV) THEN
  ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (KP,LQ)
     (H:((num->A->bool)#(num->A->bool)->bool)->
        ((num->B->bool)#(num->B->bool)->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a c:(num->B->bool)#(num->B->bool)->bool.
      a IN ring_carrier LQ /\ ~(a = ring_0 LQ) /\
      c IN ring_carrier LQ /\ ~(c = ring_0 LQ) /\
      dedekind_valuation (adic_completion_ring (s:B ring) Q,LQ)
        (jq:(num->B->bool)->(num->B->bool)#(num->B->bool)->bool) mq a =
      dedekind_valuation (adic_completion_ring s Q,LQ) jq mq c
      ==> dedekind_valuation (adic_completion_ring (r:A ring) P,KP)
           (jp:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) mp
           (algebra_norm (KP,LQ)
             (H:((num->A->bool)#(num->A->bool)->bool)->
                ((num->B->bool)#(num->B->bool)->bool)) a) =
          dedekind_valuation (adic_completion_ring r P,KP) jp mp
           (algebra_norm (KP,LQ) H c)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`a:(num->B->bool)#(num->B->bool)->bool`;
      `c:(num->B->bool)#(num->B->bool)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv LQ (c:(num->B->bool)#(num->B->bool)->bool) IN ring_carrier LQ /\
      ~(ring_inv LQ c = ring_0 LQ)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_UNIT]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `ring_mul LQ (a:(num->B->bool)#(num->B->bool)->bool) (ring_inv LQ c)` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> t = `&0:int`)) (concl th) &&
        is_eq(rand(concl(SPEC_ALL th))))) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; FIELD_INV_EQ_0;
                 ALGEBRA_NORM_MUL; ALGEBRA_NORM_INV; DEDEKIND_VALUATION_MUL;
                 DEDEKIND_VALUATION_INV; INT_ADD_RINV] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `t:A`]
    DEDEKIND_ADIC_COMPLETION_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `adic_completion_ring_map r P (t:A) IN
    ring_carrier(adic_completion_ring r P) /\
    ~(adic_completion_ring_map r P t = ring_0(adic_completion_ring r P))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
                   PRIME_IMP_RING_IDEAL];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `mp:(num->A->bool)->bool` &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "INSERT"))
            (lhs(concl th)))) THEN
      ASM_REWRITE_TAC[IDEAL_GENERATED_0] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (adic_completion_ring (r:A ring) P,KP)
     (jp:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(jp:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (adic_completion_ring_map r P (t:A)) IN ring_carrier KP /\
    ~(jp (adic_completion_ring_map r P t) = ring_0 KP) /\
    dedekind_valuation (adic_completion_ring (r:A ring) P,KP) jp mp
      (jp (adic_completion_ring_map r P t)) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_VALUATION_IMAGE; IDEAL_VALUATION_PRIME] THEN
    MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
                   `KP:((num->A->bool)#(num->A->bool)->bool) ring`;
                   `jp:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                   `adic_completion_ring_map r P (t:A)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `adic_completion_ring (r:A ring) P` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC
   `wpi = (jp:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)
          (adic_completion_ring_map r P (t:A))` THEN
  SUBGOAL_THEN
   `(H:((num->A->bool)#(num->A->bool)->bool)->
       ((num->B->bool)#(num->B->bool)->bool)) wpi IN ring_carrier LQ /\
    ~(H wpi = ring_0 LQ) /\
    dedekind_valuation (adic_completion_ring (s:B ring) Q,LQ)
      (jq:(num->B->bool)->(num->B->bool)#(num->B->bool)->bool) mq (H wpi) =
    &(ramification_index (r:A ring,s) (g:A->B) Q) /\
    algebra_norm (KP,LQ) H (H wpi) =
    ring_pow KP wpi (ramification_index (r,s) g Q * residue_degree (r,s) g Q)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `KP:((num->A->bool)#(num->A->bool)->bool) ring` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`KP:((num->A->bool)#(num->A->bool)->bool) ring`;
                     `LQ:((num->B->bool)#(num->B->bool)->bool) ring`;
                     `H:((num->A->bool)#(num->A->bool)->bool)->
                        ((num->B->bool)#(num->B->bool)->bool)`;
                     `wpi:(num->A->bool)#(num->A->bool)->bool`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`;
                     `P:A->bool`; `wpi:(num->A->bool)#(num->A->bool)->bool`]
        DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
      ASM_REWRITE_TAC[INT_MUL_RID];
      MP_TAC(ISPECL [`H:((num->A->bool)#(num->A->bool)->bool)->
                        ((num->B->bool)#(num->B->bool)->bool)`;
                     `KP:((num->A->bool)#(num->A->bool)->bool) ring`;
                     `LQ:((num->B->bool)#(num->B->bool)->bool) ring`;
                     `ramification_index (r:A ring,s:B ring) (g:A->B) Q *
                      residue_degree (r,s) g Q`;
                     `(jq:(num->B->bool)->(num->B->bool)#(num->B->bool)->bool) o
                      (b:num->num->B->bool)`;
                     `wpi:(num->A->bool)#(num->A->bool)->bool`]
        ALGEBRA_TRACE_NORM_BASE_FREE_BASIS) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:int. ?z:(num->B->bool)#(num->B->bool)->bool.
      z IN ring_carrier LQ /\ ~(z = ring_0 LQ) /\
      dedekind_valuation (adic_completion_ring (s:B ring) Q,LQ)
        (jq:(num->B->bool)->(num->B->bool)#(num->B->bool)->bool) mq z =
      &(ramification_index (r:A ring,s) (g:A->B) Q) * m /\
      dedekind_valuation (adic_completion_ring r P,KP)
        (jp:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) mp
        (algebra_norm (KP,LQ)
          (H:((num->A->bool)#(num->A->bool)->bool)->
             ((num->B->bool)#(num->B->bool)->bool)) z) =
      &(ramification_index (r,s) g Q * residue_degree (r,s) g Q) * m`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:int` THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC)
      (SPEC `m:int` INT_IMAGE) THENL
     [EXISTS_TAC
       `ring_pow LQ ((H:((num->A->bool)#(num->A->bool)->bool)->
                        ((num->B->bool)#(num->B->bool)->bool)) wpi) k` THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; DEDEKIND_VALUATION_POW;
                   ALGEBRA_NORM_POW] THEN
      INT_ARITH_TAC;
      EXISTS_TAC
       `ring_inv LQ
         (ring_pow LQ ((H:((num->A->bool)#(num->A->bool)->bool)->
                          ((num->B->bool)#(num->B->bool)->bool)) wpi) k)` THEN
      ASM_SIMP_TAC[RING_INV; RING_POW; FIELD_INV_EQ_0; FIELD_POW_EQ_0;
                   DEDEKIND_VALUATION_INV; DEDEKIND_VALUATION_POW;
                   ALGEBRA_NORM_INV; ALGEBRA_NORM_POW] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ramification_index (r:A ring,s:B ring) (g:A->B) Q = 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DEDEKIND_RAMIFICATION_INDEX_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `dedekind_valuation (adic_completion_ring (s:B ring) Q,LQ)
     (jq:(num->B->bool)->(num->B->bool)#(num->B->bool)->bool) mq
     (y:(num->B->bool)#(num->B->bool)->bool)` o
   check (fun th -> is_forall(concl th) &&
     fst(dest_var(fst(dest_forall(concl th)))) = "m")) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(num->B->bool)#(num->B->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_pow LQ (y:(num->B->bool)#(num->B->bool)->bool)
      (ramification_index (r:A ring,s:B ring) (g:A->B) Q)`;
    `z:(num->B->bool)#(num->B->bool)->bool`] o
   check (fun th -> is_forall(concl th) &&
     fst(dest_var(fst(dest_forall(concl th)))) = "a")) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; DEDEKIND_VALUATION_POW;
               ALGEBRA_NORM_POW] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_MUL_ASSOC; INT_EQ_MUL_LCANCEL;
              INT_OF_NUM_EQ] THEN
  ASM_REWRITE_TAC[]);;

let NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION = prove
 (`!k:A ring l:B ring h p P y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
        y IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers l) P)) /\
        ~(y = ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers l) P)))
        ==> dedekind_valuation
             (adic_completion_ring (ring_of_integers k) p,
              fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) p) a})
             (ideal_generated (adic_completion_ring (ring_of_integers k) p)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p))
             (algebra_norm
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) P))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p P) y) =
            &(residue_degree (ring_of_integers k,ring_of_integers l) h P) *
            dedekind_valuation
             (adic_completion_ring (ring_of_integers l) P,
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (ring_fractionate (adic_completion_ring (ring_of_integers l) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers l) P) a})
             (ideal_generated (adic_completion_ring (ring_of_integers l) P)
               (IMAGE (adic_completion_ring_map (ring_of_integers l) P) P))
             y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DEDEKIND_ADIC_COMPLETION_NORM_VALUATION THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
               ARITH_RULE `1 <= n:num ==> ~(n = 0)`] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING]);;

let FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT = prove
 (`!r P (y:(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        y IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> (ring_unit
              (subring_generated (fraction_ring(adic_completion_ring r P))
                (IMAGE (ring_fractionate (adic_completion_ring r P)
                         {a | ring_regular (adic_completion_ring r P) a})
                       (ring_carrier(adic_completion_ring r P))))
              y <=>
             ~(y = ring_0(fraction_ring(adic_completion_ring r P))) /\
             dedekind_valuation
              (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
              (ring_fractionate (adic_completion_ring r P)
                {a | ring_regular (adic_completion_ring r P) a})
              (ideal_generated (adic_completion_ring r P)
                (IMAGE (adic_completion_ring_map r P) P))
              y = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `P:A->bool`;
    `RESTRICTION {Q | prime_ideal r Q /\ ~(Q = {ring_0 r})}
      (\Q. if Q = P then y
           else ring_1(fraction_ring(adic_completion_ring (r:A ring) Q)))`]
   FINITE_ADELE_VALUATION_UNIT) THEN
  ASM_REWRITE_TAC[finite_adele_valuation; RESTRICTION; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_1];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING; RESTRICTION] THEN
    X_GEN_TAC `Q:A->bool` THEN
    ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_1(adic_completion_ring (r:A ring) Q)` THEN
    REWRITE_TAC[RING_1] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    MP_TAC(ISPECL [`r:A ring`; `Q:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

let NUMBER_FIELD_ADIC_COMPLETION_DATA = prove
 (`!k:A ring l:B ring h p P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
        ==> dedekind_domain(ring_of_integers k) /\
            dedekind_domain(ring_of_integers l) /\
            ring_monomorphism(ring_of_integers k,ring_of_integers l) h /\
            ~(P = {ring_0(ring_of_integers l)}) /\
            p = {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} /\
            ~(p = {ring_0(ring_of_integers k)}) /\
            ~(ramification_index (ring_of_integers k,ring_of_integers l) h P =
              0) /\
            ~(residue_degree (ring_of_integers k,ring_of_integers l) h P = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
               ARITH_RULE `1 <= n:num ==> ~(n = 0)`] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING]);;

let NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT = prove
 (`!k:A ring l:B ring h p P y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
        y IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers l) P))
        ==> (ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
              (algebra_norm
                (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                 fraction_ring(adic_completion_ring (ring_of_integers l) P))
                (adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers l) h p P) y) <=>
             ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers l) P)) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MATCH_MP_TAC ALGEBRA_NORM_UNIT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `P:B->bool`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let NUMBER_FIELD_PRIMES_ABOVE = prove
 (`!k:A ring l:B ring h p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)})
        ==> FINITE {P | prime_ideal (ring_of_integers l) P /\
                        IMAGE h p SUBSET P} /\
            !P. prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
                ==> ~(P = {ring_0(ring_of_integers l)}) /\
                    p = {x | x IN ring_carrier(ring_of_integers k) /\
                             h x IN P}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN(K ALL_TAC) THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The idelic norm. For a homomorphism h : k -> l of number fields,          *)
(* idelic_norm (k,l) h takes an idele x of l to the pair of an infinite and  *)
(* a finite part. At a complex embedding g of k the infinite part is the     *)
(* product of x over the embeddings of l that extend g                       *)
(* (infinite_idelic_norm); at a nonzero prime p of O_k the finite part is    *)
(* the product over the P | p of the local norms N_{L_P/K_p}(x_P)            *)
(* (finite_idelic_norm). The idelic norm is the algebra norm of A_l over     *)
(* A_k; this is its componentwise form.                                      *)
(*                                                                           *)
(* The infinite part keeps the conjugation condition of the infinite adeles, *)
(* because conjugation permutes the extensions, and it takes units to units  *)
(* and is multiplicative (INFINITE_IDELIC_NORM). The finite part takes       *)
(* ideles to ideles: its components are units because local norms of units   *)
(* are, and at almost all p they are integral units, since v_p(N_{L_P/K_p}   *)
(* y) = f v_P(y) by section 4 (FINITE_IDELIC_NORM_UNIT); it is               *)
(* multiplicative (FINITE_IDELIC_NORM_MUL). So idelic_norm is a homomorphism *)
(* of idele groups (GROUP_HOMOMORPHISM_IDELIC_NORM). On principal ideles it  *)
(* is the global norm (IDELIC_NORM_ADELE_MAP): at the infinite places        *)
(* because the norm is the product of the conjugates over an embedding       *)
(* (ALGEBRA_TRACE_NORM_EMBEDDINGS_SEPARABLE), at the finite places by        *)
(* NUMBER_FIELD_TRACE_NORM_COMPLETIONS.                                      *)
(*                                                                           *)
(* The valuation of the norm at p is the sum over P | p of f_P v_P(x)        *)
(* (FINITE_IDELIC_NORM_VALUATION). So the divisor of the norm of a finite    *)
(* idele (finite_idele_content of FLT/idele_content.ml) is the image of its  *)
(* divisor under the norm of divisors, which sends P to f_P p (divisor_norm; *)
(* FINITE_IDELE_CONTENT_NORM), and for principal ideles the norm of the      *)
(* divisor of x is the divisor of N x (FINITE_IDELE_CONTENT_NORM_PRINCIPAL). *)
(* The norm also preserves the content |x| (IDELE_NORM_IDELIC_NORM): at the  *)
(* infinite places by grouping the embeddings of l by their restrictions to  *)
(* k (INFINITE_IDELE_NORM_IDELIC_NORM), at the finite places through N(P) =  *)
(* N(p)^f (FINITE_IDELE_NORM_IDELIC_NORM).                                   *)
(* ------------------------------------------------------------------------- *)

let infinite_idelic_norm = new_definition
 `infinite_idelic_norm (k:A ring,l:B ring) (h:A->B) (z:(B->complex)->complex) =
        RESTRICTION (complex_embeddings k)
         (\g. cproduct (ring_homomorphism_extensions (k,l,complex_ring) (h,g))
                       z)`;;

let finite_idelic_norm = new_definition
 `finite_idelic_norm (k:A ring,l:B ring) (h:A->B)
     (a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) =
        RESTRICTION {p | prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0(ring_of_integers k)})}
         (\p. ring_product
               (fraction_ring(adic_completion_ring (ring_of_integers k) p))
               {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
               (\P. algebra_norm
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) p),
                      fraction_ring
                       (adic_completion_ring (ring_of_integers l) P))
                     (adic_completion_field_hom
                       (ring_of_integers k,ring_of_integers l) h p P)
                     (a P)))`;;

let idelic_norm = new_definition
 `idelic_norm (k:A ring,l:B ring) (h:A->B)
     (x:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)) =
        infinite_idelic_norm (k,l) h (FST x),
        finite_idelic_norm (k,l) h (SND x)`;;

let INFINITE_IDELIC_NORM = prove
 (`!k:A ring l:B ring h.
        number_field l /\ ring_homomorphism(k,l) h
        ==> (!z. z IN ring_carrier(infinite_adele_ring l)
                 ==> infinite_idelic_norm (k,l) h z IN
                     ring_carrier(infinite_adele_ring k)) /\
            (!z. ring_unit (infinite_adele_ring l) z
                 ==> ring_unit (infinite_adele_ring k)
                      (infinite_idelic_norm (k,l) h z)) /\
            (!z w. infinite_idelic_norm (k,l) h
                    (ring_mul (infinite_adele_ring l) z w) =
                   ring_mul (infinite_adele_ring k)
                    (infinite_idelic_norm (k,l) h z)
                    (infinite_idelic_norm (k,l) h w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. FINITE(ring_homomorphism_extensions (k,l,complex_ring)
                ((h:A->B),g)) /\
        ring_homomorphism_extensions (k,l,complex_ring) (h,g) SUBSET
        complex_embeddings l`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(MESON[FINITE_SUBSET]
     `!s t:(B->complex)->bool.
        FINITE t /\ s SUBSET t ==> FINITE s /\ s SUBSET t`) THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    REWRITE_TAC[SUBSET; ring_homomorphism_extensions; complex_embeddings;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(infinite_adele_ring l)
        ==> infinite_idelic_norm (k:A ring,l:B ring) (h:A->B) z IN
            ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(B->complex)->complex` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[infinite_idelic_norm; RESTRICTION_IN_CARTESIAN_PRODUCT;
                IN_UNIV] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ;
                 COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f1:B->complex`; `f2:B->complex`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `f1:B->complex`]
        COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
      MP_TAC(ISPECL [`l:B ring`; `f2:B->complex`]
        COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
      ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CNJ_CPRODUCT] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `f:B->complex` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:(B->complex)->complex` THEN STRIP_TAC THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[infinite_idelic_norm; RESTRICTION; CPRODUCT_EQ_0] THEN
    ASM SET_TAC[];
    MAP_EVERY X_GEN_TAC
     [`z:(B->complex)->complex`; `w:(B->complex)->complex`] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; infinite_idelic_norm] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `g:A->complex` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; GSYM CPRODUCT_MUL] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `f:B->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:B->complex) IN complex_embeddings l`
     (fun th -> REWRITE_TAC[RESTRICTION; th]) THEN
    ASM SET_TAC[]]);;

let FINITE_IDELIC_NORM_UNIT = prove
 (`!k:A ring l:B ring h a.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (finite_adele_ring (ring_of_integers l)) a
        ==> ring_unit (finite_adele_ring (ring_of_integers k))
                      (finite_idelic_norm (k,l) h a)`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[finite_idelic_norm; EXTENSIONAL; IN_ELIM_THM; RESTRICTION] THEN
    MESON_TAC[];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIMES_ABOVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM;
                 RING_UNIT_PRODUCT] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P} = p`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`;
                   `(a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P`]
      NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
        REWRITE_TAC[RING_OF_INTEGERS];
        MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SMT_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\P. {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P})
       {P | prime_ideal (ring_of_integers l) P /\
            ~(P = {ring_0 (ring_of_integers l)}) /\
            ~ring_unit
             (subring_generated
              (fraction_ring (adic_completion_ring (ring_of_integers l) P))
             (IMAGE
              (ring_fractionate (adic_completion_ring (ring_of_integers l) P)
              {a | ring_regular (adic_completion_ring
                (ring_of_integers l) P) a})
             (ring_carrier (adic_completion_ring (ring_of_integers l) P))))
             ((a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P)}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `p:A->bool` THEN
    REWRITE_TAC[TAUT `a /\ b /\ ~c ==> d <=> a /\ b /\ ~d ==> c`;
                NOT_EXISTS_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIMES_ABOVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM] THEN
    W(fun (asl,w) ->
      let prod = find_term (fun t -> is_comb t &&
        (let f,_ = strip_comb t in is_const f &&
           fst(dest_const f) = "ring_product")) w in
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`; prod]
        FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT)) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_PRODUCT] THEN
    DISCH_THEN SUBST1_TAC THEN
    W(fun (asl,w) ->
      let prod = find_term (fun t -> is_comb t &&
        (let f,_ = strip_comb t in is_const f &&
           fst(dest_const f) = "ring_product")) w in
      let r,s,f = (match snd(strip_comb prod) with
                     [r;s;f] -> r,s,f | _ -> failwith "prod") in
      let x = genvar(type_of prod) in
      let pr = mk_abs(x,subst [x,prod] w) in
      MP_TAC(ISPECL [r; pr; f; s] RING_PRODUCT_CLOSED)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `field(fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p))`
    ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN MATCH_MP_TAC DEDEKIND_VALUATION_1 THEN
      ASM_SMT_TAC[field_of_fractions];
      CONJ_TAC] THENL
     [MAP_EVERY X_GEN_TAC
       [`x:(num->A->bool)#(num->A->bool)->bool`;
        `y:(num->A->bool)#(num->A->bool)->bool`] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; DEDEKIND_VALUATION_MUL; INT_ADD_LID];
      X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        has_const "SUBSET" th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
        is_forall(concl th) && is_neg(snd(dest_forall(concl th))))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers l) P))
         ((a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P)`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          has_const "ring_unit" th &&
          is_imp(snd(dest_forall(concl th))))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P IN
        ring_carrier(fraction_ring(adic_completion_ring
          (ring_of_integers l) P))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
         FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`;
                     `(a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P`]
        FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
      DISCH_THEN(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o EQ_MP th)) THEN
      SUBGOAL_THEN `~(p = {ring_0 k:A})` ASSUME_TAC THENL
       [UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
        REWRITE_TAC[RING_OF_INTEGERS];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`;
                     `(a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P`]
        NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[INT_MUL_RZERO] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`;
                     `(a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P`]
        NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[FIELD_UNIT; ASSUME
       `field(fraction_ring(adic_completion_ring
         (ring_of_integers k:A ring) p))`]]]);;

let FINITE_IDELIC_NORM_MUL = prove
 (`!k:A ring l:B ring h a b.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        a IN ring_carrier(finite_adele_ring (ring_of_integers l)) /\
        b IN ring_carrier(finite_adele_ring (ring_of_integers l))
        ==> finite_idelic_norm (k,l) h
             (ring_mul (finite_adele_ring (ring_of_integers l)) a b) =
            ring_mul (finite_adele_ring (ring_of_integers k))
             (finite_idelic_norm (k,l) h a) (finite_idelic_norm (k,l) h b)`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN
  REWRITE_TAC[finite_idelic_norm; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_PRODUCT_MUL o rand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `P:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    has_const "SUBSET" th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  REWRITE_TAC[ASSUME `prime_ideal (ring_of_integers l) (P:B->bool)`;
              ASSUME `~(P = {ring_0(ring_of_integers l:B ring)})`] THEN
  SUBGOAL_THEN `~(p = {ring_0 k:A})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MATCH_MP_TAC ALGEBRA_NORM_MUL THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let GROUP_HOMOMORPHISM_IDELIC_NORM = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> group_homomorphism
             (unit_group(adele_ring l),unit_group(adele_ring k))
             (idelic_norm (k,l) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] INFINITE_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM; FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING;
              idelic_norm; PROD_RING] THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; FINITE_IDELIC_NORM_UNIT;
               FINITE_IDELIC_NORM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the norm of the extension L_Q / K_P of the fraction fields  *)
(* of adic completions, in the case of                                       *)
(* DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS: by                             *)
(* ALGEBRA_NORM_PROJECTIVE_BASIS the norm is a determinant of basis          *)
(* coordinates, and each coordinate is continuous, since integral elements   *)
(* have integral coordinates (BASIS_COORDINATES_HOMOMORPHIC_IMAGE) and the   *)
(* powers of the maximal ideal give the neighbourhoods in K_P.               *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_NORM = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        ~(residue_degree (r,s) g Q = 0)
        ==> continuous_map (adic_completion_field_topology s Q,
                            adic_completion_field_topology r P)
             (algebra_norm (fraction_ring(adic_completion_ring r P),
                            fraction_ring(adic_completion_ring s Q))
                           (adic_completion_field_hom (r,s) g P Q))`,
  let lemma_crux = prove
   (`!k l (h:A->B) n g tk tl r (j:C->A) m s (j':D->B) i.
          topological_ring k tk /\ topological_ring l tl /\
          ring_monomorphism(k,l) h /\ field k /\ field l /\
          free_basis (k,l) h n g /\
          ring_monomorphism(r,k) j /\ ring_homomorphism(s,l) j' /\
          open_in tl (IMAGE j' (ring_carrier s)) /\
          (!y. y IN IMAGE j' (ring_carrier s)
               ==> basis_coordinates (k,l) h n g y i IN
                   IMAGE j (ring_carrier r)) /\
          ring_ideal r m /\ ~(m = {ring_0 r}) /\
          (!v y. open_in tk v /\ y IN v
                 ==> ?N. !z. z IN ring_carrier k /\
                             ring_sub k y z IN IMAGE j (ideal_pow r m N)
                             ==> z IN v)
          ==> continuous_map (tl,tk) (\x. basis_coordinates (k,l) h n g x i)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `topspace tl = ring_carrier(l:B ring) /\
      topspace tk = ring_carrier(k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,l) (h:A->B) /\ ring_homomorphism(r,k) (j:C->A)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[continuous_map] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER]; ALL_TAC] THEN
    X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x0:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`v:A->bool`; `basis_coordinates (k,l) (h:A->B) n g x0 i`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    SUBGOAL_THEN `?t:C. t IN m /\ ~(t = ring_0 r)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:C ring`; `m:C->bool`] IN_RING_IDEAL_0) THEN
      UNDISCH_TAC `~(m:C->bool = {ring_0 r})` THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(t:C) IN ring_carrier r /\ (j:C->A) t IN ring_carrier k /\
      ~(j t = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?a. a IN ring_carrier(k:A ring) /\ ~(a = ring_0 k) /\
          !w. w IN ring_carrier r
              ==> ring_mul k a ((j:C->A) w) IN IMAGE j (ideal_pow r m N)`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `(j:C->A) (ring_pow r t N)` THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW];
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
         (ASSUME `ring_homomorphism(r,k) (j:C->A)`)] THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
        X_GEN_TAC `w:C` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
         (ASSUME `ring_homomorphism(r,k) (j:C->A)`)); RING_POW] THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_POW_IN_IDEAL_POW]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit l ((h:A->B) a)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT] THEN ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    EXISTS_TAC
     `{x | x IN ring_carrier l /\
           ring_mul l (ring_inv l ((h:A->B) a)) (ring_sub l x0 x) IN
           IMAGE (j':D->B) (ring_carrier s)}` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\x. ring_mul l (ring_inv l ((h:A->B) a)) (ring_sub l x0 x)`;
        `tl:B topology`; `tl:B topology`;
        `IMAGE (j':D->B) (ring_carrier s)`]
       OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN ASM_SIMP_TAC[RING_INV] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID];
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_RZERO; RING_INV] THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0(s:D ring)` THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `y = ring_mul l (ring_inv l ((h:A->B) a)) (ring_sub l x0 x)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER] THEN
    SUBGOAL_THEN `x0 = ring_add l (ring_mul l ((h:A->B) a) y) x`
    SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID; RING_INV;
                   RING_SUB; RING_RULE `ring_add r (ring_sub r x y) y = x:B`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_ADD; BASIS_COORDINATES_LMUL; RING_MUL;
                 BASIS_COORDINATES_IN_CARRIER] THEN
    ASM_SIMP_TAC[RING_MUL; BASIS_COORDINATES_IN_CARRIER;
                 RING_RULE `ring_sub r (ring_add r x y) y = x:A`] THEN
    SUBGOAL_THEN
     `?w:C. basis_coordinates (k,l) (h:A->B) n g y i = j w /\
            w IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
    ASM_SIMP_TAC[]) in
  let lemma_normg = prove
   (`!k l (h:A->B) n g tk tl.
          topological_ring k tk /\ topological_ring l tl /\
          ring_homomorphism(k,l) h /\ free_basis (k,l) h n g /\
          (!i. continuous_map (tl,tk) (\x. basis_coordinates (k,l) h n g x i))
          ==> continuous_map (tl,tk) (algebra_norm (k,l) h)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `topspace tl = ring_carrier(l:B ring) /\
      topspace tk = ring_carrier(k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x. ring_det k {i | i < n}
           (\i j. ring_add k
                   (basis_coordinates (k,l) (h:A->B) n g (ring_mul l x (g j)) i)
                   (ring_sub k (if i = j then ring_1 k else ring_0 k)
                               (basis_coordinates (k,l) h n g (g j) i)))` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `g:num->B`;
                     `\i x. basis_coordinates (k,l) (h:A->B) n g x i`; `x:B`]
        ALGEBRA_NORM_PROJECTIVE_BASIS) THEN
      ASM_SIMP_TAC[FREE_BASIS_PROJECTIVE];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_DET THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\x. basis_coordinates (k,l) (h:A->B) n g (ring_mul l x (g j)) i) =
        (\x. basis_coordinates (k,l) h n g x i) o (\x. ring_mul l x (g j))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `tl:B topology` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID] THEN
      ASM_MESON_TAC[FREE_BASIS_IN_CARRIER];
      DISJ2_TAC THEN MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN
        ASM_SMT_TAC[FREE_BASIS_IN_CARRIER]]]) in
  let lemma_coord = prove
   (`!r s (g:A->B) Q P n b i.
          dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
          prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
          P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
          free_basis (adic_completion_ring r P,adic_completion_ring s Q)
                     (adic_completion_ring_hom s Q g) n b /\
          free_basis (fraction_ring(adic_completion_ring r P),
                      fraction_ring(adic_completion_ring s Q))
                     (adic_completion_field_hom (r,s) g P Q) n
                     (ring_fractionate (adic_completion_ring s Q)
                       {a | ring_regular (adic_completion_ring s Q) a} o b)
          ==> continuous_map (adic_completion_field_topology s Q,
                              adic_completion_field_topology r P)
               (\x. basis_coordinates
                     (fraction_ring(adic_completion_ring r P),
                      fraction_ring(adic_completion_ring s Q))
                     (adic_completion_field_hom (r,s) g P Q) n
                     (ring_fractionate (adic_completion_ring s Q)
                       {a | ring_regular (adic_completion_ring s Q) a} o b)
                     x i)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)))) THEN
    SUBGOAL_THEN `prime_ideal r (P:A->bool) /\ IMAGE (g:A->B) P SUBSET Q`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN EXPAND_TAC "P" THENL
       [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
        EXISTS_TAC `s:B ring` THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
      `fraction_ring(adic_completion_ring (r:A ring) P)`;
      `fraction_ring(adic_completion_ring (s:B ring) Q)`;
      `adic_completion_field_hom (r:A ring,s:B ring) g P Q`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
    ASM_REWRITE_TAC[adic_completion_field_hom] THEN
    REWRITE_TAC[GSYM adic_completion_field_hom] THEN
    REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_MAXIMAL_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE
     [`:(num->A->bool)#(num->A->bool)->bool`,`:A`;
      `:(num->B->bool)#(num->B->bool)->bool`,`:B`;
      `:num->A->bool`,`:C`; `:num->B->bool`,`:D`] lemma_crux) THEN
    MAP_EVERY EXISTS_TAC
     [`adic_completion_ring (r:A ring) P`;
      `ring_fractionate (adic_completion_ring r (P:A->bool))
         {a | ring_regular (adic_completion_ring r P) a}`;
      `ideal_generated (adic_completion_ring r P)
         (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
      `adic_completion_ring (s:B ring) Q`;
      `ring_fractionate (adic_completion_ring s (Q:B->bool))
         {a | ring_regular (adic_completion_ring s Q) a}`] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `y:num->B->bool` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`adic_completion_ring_hom (s:B ring) Q (g:A->B)`;
        `adic_completion_field_hom (r:A ring,s:B ring) g P Q`;
        `ring_fractionate (adic_completion_ring r (P:A->bool))
          {a | ring_regular (adic_completion_ring r P) a}`;
        `ring_fractionate (adic_completion_ring s (Q:B->bool))
          {a | ring_regular (adic_completion_ring s Q) a}`;
        `adic_completion_ring (r:A ring) P`;
        `adic_completion_ring (s:B ring) Q`;
        `fraction_ring(adic_completion_ring (r:A ring) P)`;
        `fraction_ring(adic_completion_ring (s:B ring) Q)`;
        `n:num`; `b:num->num->B->bool`; `y:num->B->bool`; `i:num`]
       BASIS_COORDINATES_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
                     `v:((num->A->bool)#(num->A->bool)->bool)->bool`;
                     `y:(num->A->bool)#(num->A->bool)->bool`]
        ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[LE_REFL]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `prime_ideal r (P:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC lemma_normg THEN
  MAP_EVERY EXISTS_TAC
   [`ramification_index (r:A ring,s:B ring) g Q * residue_degree (r,s) g Q`;
    `ring_fractionate (adic_completion_ring s (Q:B->bool))
      {a | ring_regular (adic_completion_ring s Q) a} o
     (b:num->num->B->bool)`] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
      `fraction_ring(adic_completion_ring (r:A ring) P)`;
      `fraction_ring(adic_completion_ring (s:B ring) Q)`;
      `adic_completion_field_hom (r:A ring,s:B ring) g P Q`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
    ASM_REWRITE_TAC[adic_completion_field_hom] THEN
    REWRITE_TAC[GSYM adic_completion_field_hom] THEN
    SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    GEN_TAC THEN MATCH_MP_TAC lemma_coord THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the idelic norm of number fields l over k, on the adeles    *)
(* and on the ideles (the ideles need their own proof, as their topology is  *)
(* not the subspace topology). The infinite part is a finite product of      *)
(* coordinates (CONTINUOUS_MAP_RING_PRODUCT, COMPLEX_RING_PRODUCT). The      *)
(* finite part is a fibred map of restricted products over the contraction   *)
(* of primes (CONTINUOUS_MAP_RESTRICTED_PRODUCT_FIBRED); each component is a *)
(* finite product of local norms                                             *)
(* (CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_NORM), which map integral         *)
(* elements and integral units of the completions to integral elements and   *)
(* integral units (DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL,             *)
(* NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION).                             *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_IDELIC_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> continuous_map (adele_topology l,adele_topology k)
                           (idelic_norm (k,l) h) /\
            continuous_map (idele_topology l,idele_topology k)
                           (idelic_norm (k,l) h)`,
  let lemma_data = prove
   (`!k:A ring l:B ring h p P.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\
          prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
          ==> dedekind_domain(ring_of_integers k) /\
              dedekind_domain(ring_of_integers l) /\
              ring_monomorphism(ring_of_integers k,ring_of_integers l) h /\
              ~(P = {ring_0(ring_of_integers l)}) /\
              {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} = p /\
              ~(residue_degree (ring_of_integers k,ring_of_integers l) h P =
                0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      SMT_TAC[]]) in
  let lemma_nint = prove
   (`!k:A ring l:B ring h p P y.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\
          prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
          y IN IMAGE (ring_fractionate
                       (adic_completion_ring (ring_of_integers l) P)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers l) P) a})
                     (ring_carrier(adic_completion_ring (ring_of_integers l) P))
          ==> algebra_norm
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) P))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p P) y IN
              IMAGE (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) p)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) p) a})
                    (ring_carrier
                      (adic_completion_ring (ring_of_integers k) p))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      lemma_data) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `P:B->bool`; `p:A->bool`;
                   `x:num->B->bool`]
      DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MESON_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]) in
  let lemma_nunit = prove
   (`!k:A ring l:B ring h p P y.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\
          prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
          ring_unit
           (subring_generated
             (fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (IMAGE (ring_fractionate
                      (adic_completion_ring (ring_of_integers l) P)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers l) P) a})
                    (ring_carrier
                      (adic_completion_ring (ring_of_integers l) P))))
           y
          ==> ring_unit
               (subring_generated
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                 (IMAGE (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                          {a | ring_regular
                                (adic_completion_ring (ring_of_integers k) p)
                                a})
                        (ring_carrier
                          (adic_completion_ring (ring_of_integers k) p))))
               (algebra_norm
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l) P))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h p P) y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      lemma_data) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = {ring_0 k:A})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`]
      ADIC_COMPLETION_INTEGRAL_UNITS) THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers l) P))
                (y:(num->B->bool)#(num->B->bool)->bool)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(y:(num->B->bool)#(num->B->bool)->bool) IN
      ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l) P))`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`;
                   `y:(num->B->bool)#(num->B->bool)->bool`]
      FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `field(fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p))`
    ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
    W(fun (asl,w) ->
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`; rand w]
        FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT)) THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`;
                   `y:(num->B->bool)#(num->B->bool)->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`;
                   `y:(num->B->bool)#(num->B->bool)->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_UNIT]) in
  let lemma_uprod = prove
   (`!r t (f:K->A) s.
          FINITE s /\ (!i. i IN s ==> ring_unit (subring_generated r t) (f i))
          ==> ring_unit (subring_generated r t) (ring_product r s f)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `t:A->bool`; `s:K->bool`; `f:K->A`]
      RING_PRODUCT_SUBRING_GENERATED_GEN) THEN
    SUBGOAL_THEN
     `{x | x IN s /\ (f:K->A) x IN ring_carrier(subring_generated r t)} = s`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      ASM_MESON_TAC[RING_UNIT_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_UNIT_PRODUCT]]) in
  let lemma_inf = prove
   (`!k:A ring l:B ring h.
          number_field l /\ ring_homomorphism(k,l) h
          ==> continuous_map (infinite_adele_topology l,
                              infinite_adele_topology k)
                             (infinite_idelic_norm (k,l) h)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!g. FINITE(ring_homomorphism_extensions (k,l,complex_ring)
                  ((h:A->B),g)) /\
          ring_homomorphism_extensions (k,l,complex_ring) (h,g) SUBSET
          complex_embeddings l`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MATCH_MP_TAC(MESON[FINITE_SUBSET]
       `!s t:(B->complex)->bool.
          FINITE t /\ s SUBSET t ==> FINITE s /\ s SUBSET t`) THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
      REWRITE_TAC[SUBSET; ring_homomorphism_extensions; complex_embeddings;
                  IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[infinite_adele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; infinite_idelic_norm;
                    RESTRICTION_IN_EXTENSIONAL];
        ALL_TAC] THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[infinite_idelic_norm; RESTRICTION] THEN
      MP_TAC(CONV_RULE (ONCE_DEPTH_CONV ETA_CONV) (BETA_RULE (ISPECL
       [`complex_ring`; `euclidean:complex topology`;
        `product_topology (complex_embeddings l)
                          (\g:B->complex. euclidean:complex topology)`;
        `\i:B->complex z:(B->complex)->complex. z i`;
        `ring_homomorphism_extensions (k,l,complex_ring)
                                      ((h:A->B),(g:A->complex))`]
       CONTINUOUS_MAP_RING_PRODUCT))) THEN
      ASM_SIMP_TAC[COMPLEX_RING_PRODUCT; TOPOLOGICAL_RING_COMPLEX_RING] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\g:B->complex. euclidean:complex topology`;
                     `complex_embeddings (l:B ring)`; `e:B->complex`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
      ASM_SMT_TAC[INFINITE_IDELIC_NORM]]) in
  let lemma_infi = prove
   (`!k:A ring l:B ring h.
          number_field l /\ ring_homomorphism(k,l) h
          ==> continuous_map (infinite_idele_topology l,
                              infinite_idele_topology k)
                             (infinite_idelic_norm (k,l) h)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[infinite_idele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; lemma_inf] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                IN_ELIM_THM] THEN
    ASM_MESON_TAC[INFINITE_IDELIC_NORM]) in
  let lemma_fin = prove
   (`!k:A ring l:B ring h.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> continuous_map (finite_adele_topology (ring_of_integers l),
                              finite_adele_topology (ring_of_integers k))
                             (finite_idelic_norm (k,l) h)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring)) /\
                  dedekind_domain(ring_of_integers(l:B ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    REWRITE_TAC[finite_adele_topology] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_FIBRED THEN
    EXISTS_TAC
     `\P. {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY];
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIMES_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rand o concl)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[SUBSET];
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIMES_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_PRODUCT THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY; IN_ELIM_THM] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                    `P:B->bool`] lemma_data) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
      EXISTS_TAC
       `adic_completion_field_topology (ring_of_integers l) (P:B->bool)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_PROJECTION THEN
        ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_FIELD_TOPOLOGY];
        MATCH_MP_TAC CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_NORM THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[finite_idelic_norm; RESTRICTION_IN_EXTENSIONAL];
      MAP_EVERY X_GEN_TAC
       [`x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`; `p:A->bool`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIMES_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
      REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS; IN_ELIM_THM] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                    `P:B->bool`] lemma_data) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC lemma_nint THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let lemma_fini = prove
   (`!k:A ring l:B ring h.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> continuous_map (finite_idele_topology (ring_of_integers l),
                              finite_idele_topology (ring_of_integers k))
                             (finite_idelic_norm (k,l) h)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring)) /\
                  dedekind_domain(ring_of_integers(l:B ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (finite_idele_topology (ring_of_integers l),
                      finite_adele_topology (ring_of_integers k))
                     (finite_idelic_norm (k,l) (h:A->B))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`finite_idele_topology (ring_of_integers(l:B ring))`;
        `finite_adele_topology (ring_of_integers(l:B ring))`;
        `finite_adele_topology (ring_of_integers(k:A ring))`;
        `\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x`;
        `finite_idelic_norm (k:A ring,l:B ring) (h:A->B)`]
       CONTINUOUS_MAP_COMPOSE) THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_FINITE_IDELE_INCLUSION; lemma_fin] THEN
      REWRITE_TAC[o_DEF; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)})
          ==> continuous_map
               (finite_idele_topology (ring_of_integers l),
                subtopology
                 (adic_completion_field_topology (ring_of_integers k) p)
                 {x | ring_unit
                       (fraction_ring(adic_completion_ring (ring_of_integers k)
                                       p)) x})
               (\x. finite_idelic_norm (k,l) (h:A->B) x p)`
    ASSUME_TAC THENL
     [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\x. finite_idelic_norm (k,l) (h:A->B) x p) =
          (\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool. y p) o
          finite_idelic_norm (k,l) h`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `finite_adele_topology (ring_of_integers(k:A ring))` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[finite_adele_topology] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_PROJECTION THEN
        ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_FIELD_TOPOLOGY];
        ASM_SIMP_TAC[TOPSPACE_FINITE_IDELE_TOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                     IN_ELIM_THM] THEN
        X_GEN_TAC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                       `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
          FINITE_IDELIC_NORM_UNIT) THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                    IN_ELIM_THM] THEN
        STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[finite_idele_topology] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[finite_idele_topology]) THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_FIBRED THEN
    EXISTS_TAC
     `\P. {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS];
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIMES_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rand o concl)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[SUBSET];
      FIRST_ASSUM MATCH_ACCEPT_TAC;
      REWRITE_TAC[finite_idelic_norm; RESTRICTION_IN_EXTENSIONAL];
      MAP_EVERY X_GEN_TAC
       [`x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`; `p:A->bool`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIMES_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC lemma_uprod THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                    `P:B->bool`] lemma_data) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC lemma_nunit THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `idelic_norm (k:A ring,l:B ring) (h:A->B) =
    \x. infinite_idelic_norm (k,l) h (FST x),
        finite_idelic_norm (k,l) h (SND x)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[idelic_norm];
    ALL_TAC] THEN
  REWRITE_TAC[adele_topology; idele_topology; CONTINUOUS_MAP_PAIRED] THEN
  REWRITE_TAC[CONTINUOUS_MAP_OF_FST; CONTINUOUS_MAP_OF_SND] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[lemma_inf; lemma_infi; lemma_fin; lemma_fini]);;

let IDELIC_NORM_ADELE_MAP = prove
 (`!k:A ring l:B ring h x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        x IN ring_carrier l
        ==> idelic_norm (k,l) h (adele_map l x) =
            adele_map k (algebra_norm (k,l) h x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idelic_norm; adele_map; PAIR_EQ] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[infinite_idelic_norm; infinite_adele_map;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `cproduct (ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),g))
               (\s:B->complex. s x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `s:B->complex` THEN
      REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM; RESTRICTION;
                  complex_embeddings] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `g:A->complex`; `k:A ring`; `l:B ring`;
                   `complex_ring`; `x:B`]
      ALGEBRA_TRACE_NORM_EMBEDDINGS_SEPARABLE) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
        ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
        ASM_MESON_TAC[number_field];
        UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
        SIMP_TAC[complex_embeddings; IN_ELIM_THM]];
      DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC COMPLEX_RING_PRODUCT THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `complex_embeddings(l:B ring)` THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    REWRITE_TAC[SUBSET; ring_homomorphism_extensions; complex_embeddings;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `p:A->bool` THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers k) p /\
      ~(p = {ring_0(ring_of_integers (k:A ring))})` THENL
     [FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `x:B`]
        NUMBER_FIELD_TRACE_NORM_COMPLETIONS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
        REWRITE_TAC[RING_OF_INTEGERS];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      ASM_REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM];
      ASM_REWRITE_TAC[finite_idelic_norm; finite_adele_map; RESTRICTION;
                      IN_ELIM_THM]]]);;

let FINITE_IDELIC_NORM_VALUATION = prove
 (`!k:A ring l:B ring h a p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (finite_adele_ring (ring_of_integers l)) a /\
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)})
        ==> finite_adele_valuation (ring_of_integers k) p
             (finite_idelic_norm (k,l) h a) =
            isum {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
                 (\P. &(residue_degree (ring_of_integers k,ring_of_integers l)
                         h P) *
                      finite_adele_valuation (ring_of_integers l) P a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = {ring_0 k:A})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P
        ==> ~(P = {ring_0(ring_of_integers l)}) /\
            ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers l) P))
             ((a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P) /\
            a P IN
            ring_carrier
             (fraction_ring(adic_completion_ring (ring_of_integers l) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `P:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    REWRITE_TAC[RING_UNIT_IN_CARRIER] THEN
    UNDISCH_TAC
     `ring_unit (finite_adele_ring (ring_of_integers l))
       (a:(B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[finite_adele_valuation] THEN
  ASM_REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand o rand) DEDEKIND_VALUATION_RING_PRODUCT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`;
                   `(a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P`]
      NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `field(fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p))`
    ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `P:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `field(fraction_ring(adic_completion_ring (ring_of_integers l:B ring) P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; field_of_fractions];
    ASM_SMT_TAC[FIELD_UNIT]]);;

let INFINITE_IDELE_NORM_IDELIC_NORM = prove
 (`!k:A ring l:B ring h z.
        number_field l /\ ring_homomorphism(k,l) h
        ==> infinite_idele_norm k (infinite_idelic_norm (k,l) h z) =
            infinite_idele_norm l z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[infinite_idele_norm; infinite_idelic_norm] THEN
  ABBREV_TAC
   `res = \f:B->complex. RESTRICTION (ring_carrier k) (f o (h:A->B))` THEN
  SUBGOAL_THEN
   `!f. f IN complex_embeddings l
        ==> (res:(B->complex)->(A->complex)) f IN complex_embeddings k`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->complex` THEN EXPAND_TAC "res" THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(f:B->complex) o (h:A->B)` THEN
    SIMP_TAC[RESTRICTION] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),g) =
            {f | f IN complex_embeddings l /\
                 (res:(B->complex)->(A->complex)) f = g}`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
    EXPAND_TAC "res" THEN
    REWRITE_TAC[EXTENSION; ring_homomorphism_extensions; IN_ELIM_THM] THEN
    X_GEN_TAC `f:B->complex` THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. FINITE(ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),g))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `complex_embeddings(l:B ring)` THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    REWRITE_TAC[SUBSET; ring_homomorphism_extensions; complex_embeddings;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `product (complex_embeddings (k:A ring))
     (\g. product (ring_homomorphism_extensions (k,l,complex_ring)
                    ((h:A->B),g))
                  (\f. norm((z:(B->complex)->complex) f)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN MATCH_MP_TAC NORM_CPRODUCT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`res:(B->complex)->(A->complex)`;
                 `\f. norm((z:(B->complex)->complex) f)`;
                 `complex_embeddings (l:B ring)`]
    (MATCH_MP ITERATE_IMAGE_GEN MONOIDAL_REAL_MUL)) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; GSYM product] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC PRODUCT_SUPERSET THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
    X_GEN_TAC `g:A->complex` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{f | f IN complex_embeddings l /\
           (res:(B->complex)->(A->complex)) f = g} = {}`
     (fun th -> REWRITE_TAC[th; PRODUCT_CLAUSES]) THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN MESON_TAC[]]);;

let FINITE_IDELE_NORM_IDELIC_NORM = prove
 (`!k:A ring l:B ring h a.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (finite_adele_ring (ring_of_integers l)) a
        ==> finite_idele_norm (ring_of_integers k)
             (finite_idelic_norm (k,l) h a) =
            finite_idele_norm (ring_of_integers l) a`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_idele_norm] THEN
  ABBREV_TAC
   `c = \P:B->bool.
          {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P}` THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers l) P /\
        ~(P = {ring_0(ring_of_integers l)})
        ==> prime_ideal (ring_of_integers k) ((c:(B->bool)->(A->bool)) P) /\
            ~(c P = {ring_0(ring_of_integers k)}) /\
            IMAGE (h:A->B) (c P) SUBSET P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN EXPAND_TAC "c" THEN
    MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_CONTRACTION THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p P. prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\
          prime_ideal (ring_of_integers l) P
          ==> (IMAGE (h:A->B) p SUBSET P <=>
               (c:(B->bool)->(A->bool)) P = p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "c" THEN
    SUBGOAL_THEN `~(p = {ring_0 k:A})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `P:B->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC
   `Sl = {P | prime_ideal (ring_of_integers l) P /\
              ~(P = {ring_0(ring_of_integers l)}) /\
              ~(finite_adele_valuation (ring_of_integers l) P
                 (a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) = &0)}` THEN
  SUBGOAL_THEN `FINITE(Sl:(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Sl" THEN MATCH_MP_TAC FINITE_ADELE_VALUATION_FINITE THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:(B->bool)->(A->bool)`;
    `\P:B->bool. &(ideal_norm (ring_of_integers l) P) zpow
                 --(finite_adele_valuation (ring_of_integers l) P
                     (a:(B->bool)->(num->B->bool)#(num->B->bool)->bool))`;
    `Sl:(B->bool)->bool`]
   (MATCH_MP ITERATE_IMAGE_GEN MONOIDAL_REAL_MUL)) THEN
  ASM_REWRITE_TAC[GSYM product] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `product (IMAGE (c:(B->bool)->(A->bool)) Sl)
     (\p. &(ideal_norm (ring_of_integers k) p) zpow
          --finite_adele_valuation (ring_of_integers k) p
            (finite_idelic_norm (k,l) (h:A->B)
              (a:(B->bool)->(num->B->bool)#(num->B->bool)->bool)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC PRODUCT_SUPERSET THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `a:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
                     `p:A->bool`] FINITE_IDELIC_NORM_VALUATION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        has_const "isum" th)) THEN
      MATCH_MP_TAC(TAUT `(~q ==> ~p) ==> p ==> q`) THEN
      REWRITE_TAC[NOT_EXISTS_THM; NOT_CLAUSES] THEN DISCH_TAC THEN
      MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `P:B->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[INT_ENTIRE] THEN DISJ2_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
        NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
        REWRITE_TAC[RING_OF_INTEGERS];
        STRIP_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
        is_forall(concl th) && is_neg(snd(dest_forall(concl th))))) THEN
      EXPAND_TAC "Sl" THEN EXPAND_TAC "c" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)) &&
        fst(dest_var(lhs(concl th))) = "p")) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `P:B->bool` STRIP_ASSUME_TAC) MP_TAC) THEN
      SUBGOAL_THEN
       `prime_ideal (ring_of_integers l) (P:B->bool) /\
        ~(P = {ring_0(ring_of_integers l)})`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(P:B->bool) IN Sl` THEN EXPAND_TAC "Sl" THEN
        SIMP_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        has_const "SUBSET" th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)) &&
        fst(dest_var(lhs(concl th))) = "p")) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[INT_NEG_0; REAL_ZPOW_NUM; real_pow]];
    MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `P0:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers l) (P0:B->bool) /\
      ~(P0 = {ring_0(ring_of_integers l)})`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(P0:B->bool) IN Sl` THEN EXPAND_TAC "Sl" THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `P0:B->bool` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      has_const "SUBSET" th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `p = (c:(B->bool)->(A->bool)) P0` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `a:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
                   `p:A->bool`] FINITE_IDELIC_NORM_VALUATION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `isum {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}
        (\P. &(residue_degree (ring_of_integers k,ring_of_integers l) h P) *
             finite_adele_valuation (ring_of_integers l) P
              (a:(B->bool)->(num->B->bool)#(num->B->bool)->bool)) =
      isum {P | P IN Sl /\ (c:(B->bool)->(A->bool)) P = p}
        (\P. &(residue_degree (ring_of_integers k,ring_of_integers l) h P) *
             finite_adele_valuation (ring_of_integers l) P a)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ISUM_SUPERSET THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `P:B->bool` THEN
        STRIP_TAC THEN
        UNDISCH_TAC `(P:B->bool) IN Sl` THEN EXPAND_TAC "Sl" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
          is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
          has_const "SUBSET" th)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
        X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        REWRITE_TAC[INT_ENTIRE] THEN DISJ2_TAC THEN
        SUBGOAL_THEN `(c:(B->bool)->(A->bool)) P = p` ASSUME_TAC THENL
         [FIRST_ASSUM(MP_TAC o SPECL [`p:A->bool`; `P:B->bool`] o
            check (fun th -> is_forall(concl th) &&
                             length(fst(strip_forall(concl th))) = 2)) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SMT_TAC[]];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                       `P:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
          REWRITE_TAC[RING_OF_INTEGERS];
          STRIP_TAC] THEN
        UNDISCH_TAC `~((P:B->bool) IN Sl /\
          (c:(B->bool)->(A->bool)) P = p)` THEN
        EXPAND_TAC "Sl" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM ISUM_NEG] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) REAL_ZPOW_ISUM o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[REAL_OF_NUM_EQ] THEN
        MATCH_MP_TAC(ARITH_RULE `1 <= n:num ==> ~(n = 0)`) THEN
        MATCH_MP_TAC IDEAL_NORM_POS THEN
        MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `P:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers l) (P:B->bool) /\
      ~(P = {ring_0(ring_of_integers l)})`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(P:B->bool) IN Sl` THEN EXPAND_TAC "Sl" THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P} = p`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(c:(B->bool)->(A->bool)) P = p` THEN EXPAND_TAC "c" THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`;
                     `P:B->bool`] IDEAL_NORM_RESIDUE_DEGREE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                       `P:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
            REWRITE_TAC[RING_OF_INTEGERS];
            FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
              is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
              has_const "SUBSET" th)) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]];
          SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
        MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
        ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_POW; GSYM REAL_ZPOW_NUM; REAL_ZPOW_ZPOW] THEN
    REWRITE_TAC[INT_MUL_RNEG]]);;

let IDELE_NORM_IDELIC_NORM = prove
 (`!k:A ring l:B ring h x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (adele_ring l) x
        ==> idele_norm k (idelic_norm (k,l) h x) = idele_norm l x`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
  SIMP_TAC[idele_norm; idelic_norm; FINITE_IDELE_NORM_IDELIC_NORM;
           INFINITE_IDELE_NORM_IDELIC_NORM]);;

(* ------------------------------------------------------------------------- *)
(* Ideles that are local norms.                                              *)
(* An idele u of k is the idelic norm of an idele of l                       *)
(* (IDELIC_NORM_LOCAL_NORMS) if, at each nonzero prime p, u_p is a local     *)
(* norm N_{L_P/K_p}(y) for one P | p, and u_g > 0 at each real embedding g   *)
(* of k whose extensions to l are all complex. This is the componentwise     *)
(* statement, not the Hasse norm theorem.                                    *)
(*                                                                           *)
(* At the finite places (FINITE_IDELIC_NORM_LOCAL_NORMS), take y at the      *)
(* chosen prime over each p and 1 at the other primes. This is an idele: at  *)
(* almost all p, u_p is an integral unit, so v_P(y) = 0 by                   *)
(* NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION (section 4). Its norm is u,   *)
(* because the other local norms are 1.                                      *)
(*                                                                           *)
(* At the infinite places (INFINITE_IDELIC_NORM_LOCAL_NORMS), choose for     *)
(* each embedding g of k an extension to l (sel g in the proof). When g is   *)
(* real and has a real extension, the chosen one is real. When g is not      *)
(* real, the extension chosen for the conjugate of g is the conjugate of the *)
(* one for g, through a choice of one embedding in each conjugate pair. Put  *)
(* u_g at the chosen extension, or, when g is real with only complex         *)
(* extensions, the real square root of u_g at it and at its conjugate, and 1 *)
(* elsewhere. This satisfies the conjugation condition of the infinite       *)
(* adeles, and its norm at g is u_g.                                         *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELIC_NORM_LOCAL_NORMS = prove
 (`!k:A ring l:B ring h a.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (finite_adele_ring (ring_of_integers k)) a /\
        (!p. prime_ideal (ring_of_integers k) p /\
             ~(p = {ring_0(ring_of_integers k)})
             ==> ?P y. prime_ideal (ring_of_integers l) P /\
                       IMAGE h p SUBSET P /\
                       y IN ring_carrier
                             (fraction_ring
                               (adic_completion_ring (ring_of_integers l) P)) /\
                       algebra_norm
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p),
                         fraction_ring
                          (adic_completion_ring (ring_of_integers l) P))
                        (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p P) y =
                       a p)
        ==> ?b. ring_unit (finite_adele_ring (ring_of_integers l)) b /\
                finite_idelic_norm (k,l) h b = a`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th)
  and has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `Q:(A->bool)->(B->bool)`
     (X_CHOOSE_THEN `y:(A->bool)->(num->B->bool)#(num->B->bool)->bool`
       (LABEL_TAC "loc")) o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]))))) THEN
  ABBREV_TAC
   `c = \P:B->bool.
          {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P}` THEN
  EXISTS_TAC
   `RESTRICTION {P | prime_ideal (ring_of_integers l) P /\
                     ~(P = {ring_0(ring_of_integers l)})}
     (\P. if P = (Q:(A->bool)->(B->bool)) ((c:(B->bool)->(A->bool)) P)
          then (y:(A->bool)->(num->B->bool)#(num->B->bool)->bool) (c P)
          else ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers l) P)))` THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers l) P /\
        ~(P = {ring_0(ring_of_integers l)})
        ==> prime_ideal (ring_of_integers k) ((c:(B->bool)->(A->bool)) P) /\
            ~(c P = {ring_0(ring_of_integers k)}) /\
            IMAGE (h:A->B) (c P) SUBSET P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN EXPAND_TAC "c" THEN
    MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_CONTRACTION THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)})
        ==> ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) p)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (finite_adele_ring (ring_of_integers k))
       (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)})
        ==> prime_ideal (ring_of_integers l)
             ((Q:(A->bool)->(B->bool)) p) /\
            ~(Q p = {ring_0(ring_of_integers l)}) /\
            (c:(B->bool)->(A->bool)) (Q p) = p /\
            ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers l) (Q p)))
             ((y:(A->bool)->(num->B->bool)#(num->B->bool)->bool) p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "loc" (fun th -> LABEL_TAC "loc" th THEN
      MP_TAC(SPEC `p:A->bool` th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(Q:(A->bool)->(B->bool)) p`]
      NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      STRIP_TAC] THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = "p")) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "c" THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(Q:(A->bool)->(B->bool)) p`;
                   `(y:(A->bool)->(num->B->bool)#(num->B->bool)->bool) p`]
      NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
          is_eq(concl th) && is_var(lhs(concl th)) &&
          fst(dest_var(lhs(concl th))) = "P")) THEN
        FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
          is_forall(concl th) &&
          has_const "SUBSET" th)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPEC `(c:(B->bool)->(A->bool)) P` o check
          (fun th ->
          is_forall(concl th) &&
          has_const "ring_unit" th &&
          has_var "y" th)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        REWRITE_TAC[RING_UNIT_1]];
      SUBGOAL_THEN
       `FINITE {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0(ring_of_integers k)}) /\
                    ~ring_unit
                      (subring_generated
                        (fraction_ring(adic_completion_ring
                          (ring_of_integers k) p))
                        (IMAGE (ring_fractionate
                                 (adic_completion_ring (ring_of_integers k) p)
                                 {a | ring_regular
                                       (adic_completion_ring
                                         (ring_of_integers k) p)
                                       a})
                               (ring_carrier
                                 (adic_completion_ring
                                   (ring_of_integers k) p))))
                      ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) p)}`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_unit (finite_adele_ring (ring_of_integers k))
           (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING] THEN SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `IMAGE (Q:(A->bool)->(B->bool))
         {p | prime_ideal (ring_of_integers k) p /\
              ~(p = {ring_0(ring_of_integers k)}) /\
              ~ring_unit
                (subring_generated
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                  (IMAGE (ring_fractionate
                           (adic_completion_ring (ring_of_integers k) p)
                           {a | ring_regular
                                 (adic_completion_ring (ring_of_integers k) p)
                                 a})
                         (ring_carrier
                           (adic_completion_ring (ring_of_integers k) p))))
                ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) p)}` THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN
      GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `P:B->bool` THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        has_const "ring_unit" th)) THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [ALL_TAC;
        MP_TAC(ISPEC
         `subring_generated
           (fraction_ring(adic_completion_ring (ring_of_integers l) P))
           (IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers l) (P:B->bool))
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers l) P) a})
                  (ring_carrier(adic_completion_ring (ring_of_integers l) P)))`
         RING_UNIT_1) THEN
        REWRITE_TAC[SUBRING_GENERATED] THEN SIMP_TAC[]] THEN
      DISCH_TAC THEN EXISTS_TAC `(c:(B->bool)->(A->bool)) P` THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)) &&
        fst(dest_var(lhs(concl th))) = "P")) THEN
      FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
        is_forall(concl th) &&
        has_const "SUBSET" th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        has_var "y" th)) THEN
      REWRITE_TAC[] THEN
      REMOVE_THEN "loc" (MP_TAC o SPEC `(c:(B->bool)->(A->bool)) P`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `(c:(B->bool)->(A->bool)) P` o check (fun th ->
        is_forall(concl th) &&
        has_const "ring_unit" th &&
        has_var "y" th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`;
                     `(y:(A->bool)->(num->B->bool)#(num->B->bool)->bool)
                       ((c:(B->bool)->(A->bool)) P)`]
        FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `field(fraction_ring(adic_completion_ring
         (ring_of_integers l:B ring) P))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`]
          DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; field_of_fractions];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `~((y:(A->bool)->(num->B->bool)#(num->B->bool)->bool)
           ((c:(B->bool)->(A->bool)) P) =
          ring_0(fraction_ring(adic_completion_ring (ring_of_integers l) P)))`
      ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `(c:(B->bool)->(A->bool)) P` o check (fun th ->
        is_forall(concl th) &&
        has_const "ring_unit" th &&
        has_var "a" th &&
        not (has_var "y" th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `(c:(B->bool)->(A->bool)) P`;
                     `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                       ((c:(B->bool)->(A->bool)) P)`]
        FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_UNIT_IN_CARRIER];
        ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
      SUBGOAL_THEN `~((c:(B->bool)->(A->bool)) P = {ring_0 k})` ASSUME_TAC THENL
       [UNDISCH_TAC
         `~((c:(B->bool)->(A->bool)) P = {ring_0(ring_of_integers k)})` THEN
        REWRITE_TAC[RING_OF_INTEGERS];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `(c:(B->bool)->(A->bool)) P`; `P:B->bool`;
                     `(y:(A->bool)->(num->B->bool)#(num->B->bool)->bool)
                       ((c:(B->bool)->(A->bool)) P)`]
        NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `(c:(B->bool)->(A->bool)) P`; `P:B->bool`]
        NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o last o CONJUNCTS)] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[INT_ARITH `&0:int = x <=> x = &0`; INT_ENTIRE;
        INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[]];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `p:A->bool` THEN
    REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM] THEN
    COND_CASES_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC
       `ring_unit (finite_adele_ring (ring_of_integers k))
         (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                  EXTENSIONAL; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIMES_ABOVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      has_const "ring_unit" th &&
      has_var "y" th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REMOVE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_product
       (fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p))
       {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}
       (\P. if P = (Q:(A->bool)->(B->bool)) p
            then algebra_norm
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                   fraction_ring(adic_completion_ring (ring_of_integers l)
                                   (Q p)))
                  (adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers l) h p (Q p))
                  ((y:(A->bool)->(num->B->bool)#(num->B->bool)->bool) p)
            else ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers k) p)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[RING_PRODUCT_DELTA] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; ALGEBRA_TRACE_NORM_IN_CARRIER]] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `P:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "SUBSET"))
          (lhand(snd(dest_forall(concl th)))))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))] THEN
    SUBGOAL_THEN `(c:(B->bool)->(A->bool)) P = p` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRA_NORM_1 THEN
    SUBGOAL_THEN `~(p = {ring_0 k:A})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

let INFINITE_IDELIC_NORM_LOCAL_NORMS = prove
 (`!k:A ring l:B ring h z.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (infinite_adele_ring k) z /\
        (!g. g IN real_embeddings k /\
             ring_homomorphism_extensions (k,l,complex_ring) (h,g) INTER
             real_embeddings l = {}
             ==> &0 < Re(z g))
        ==> ?w. ring_unit (infinite_adele_ring l) w /\
                infinite_idelic_norm (k,l) h w = z`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th)
  and has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `cjk = \g:A->complex. RESTRICTION (ring_carrier k) (cnj o g)` THEN
  ABBREV_TAC `cjl = \f:B->complex. RESTRICTION (ring_carrier l) (cnj o f)` THEN
  ABBREV_TAC
   `E = \g:A->complex.
          ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),g)` THEN
  ABBREV_TAC
   `res = \f:B->complex. RESTRICTION (ring_carrier k) (f o (h:A->B))` THEN
  SUBGOAL_THEN
   `!g. FINITE((E:(A->complex)->(B->complex)->bool) g) /\
        E g SUBSET complex_embeddings l`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "E" THEN
    MATCH_MP_TAC(MESON[FINITE_SUBSET]
     `!s t:(B->complex)->bool.
        FINITE t /\ s SUBSET t ==> FINITE s /\ s SUBSET t`) THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    REWRITE_TAC[SUBSET; ring_homomorphism_extensions; complex_embeddings;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. (E:(A->complex)->(B->complex)->bool)
     ((cjk:(A->complex)->(A->complex)) g) =
        IMAGE (cjl:(B->complex)->(B->complex)) (E g)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["E"; "cjk"; "cjl"] THEN
    MATCH_MP_TAC COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> ~((E:(A->complex)->(B->complex)->bool) g = {})`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN EXPAND_TAC "E" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY THEN
    REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
        `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f. f IN complex_embeddings l
         ==> (cjl:(B->complex)->(B->complex)) f IN complex_embeddings l /\
             cjl(cjl f) = f) /\
    (!g. g IN complex_embeddings k
         ==> (cjk:(A->complex)->(A->complex)) g IN complex_embeddings k /\
             cjk(cjk g) = g)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cjk"; "cjl"] THEN
    SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN complex_embeddings l
        ==> (res:(B->complex)->(A->complex)) f IN complex_embeddings k`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->complex` THEN EXPAND_TAC "res" THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(f:B->complex) o (h:A->B)` THEN
    SIMP_TAC[RESTRICTION] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g f. g IN complex_embeddings k
          ==> (f IN (E:(A->complex)->(B->complex)->bool) g <=>
               f IN complex_embeddings l /\
               (res:(B->complex)->(A->complex)) f = g)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:A->complex`; `f:B->complex`] THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["E"; "res"] THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN complex_embeddings l
        ==> (res:(B->complex)->(A->complex))
             ((cjl:(B->complex)->(B->complex)) f) =
            (cjk:(A->complex)->(A->complex)) (res f)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->complex` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["res"; "cjk"; "cjl"] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) x IN ring_carrier l`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t0:(A->complex)->(B->complex).
      !g. g IN complex_embeddings k
          ==> t0 g IN (E:(A->complex)->(B->complex)->bool) g /\
              (E g INTER real_embeddings l = {} \/
               t0 g IN real_embeddings l)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `g:A->complex` THEN
    REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM] THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `(E:(A->complex)->(B->complex)->bool) g INTER real_embeddings l = {}`
    THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        is_neg(rand(snd(dest_forall(concl th)))))) THEN
      ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY; IN_INTER] o
        check (fun th -> is_neg(concl th) &&
          has_const "INTER" th)) THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rep:(A->complex)->(A->complex).
      !g. g IN complex_embeddings k
          ==> (rep g = g \/ rep g = (cjk:(A->complex)->(A->complex)) g) /\
              rep (cjk g) = rep g`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\g:A->complex. @s. s = g \/ s = (cjk:(A->complex)->(A->complex)) g` THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [CONV_TAC SELECT_CONV THEN MESON_TAC[];
      AP_TERM_TAC THEN ABS_TAC THEN ASM_SIMP_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `sel = \g:A->complex.
            if (rep:(A->complex)->(A->complex)) g = g
            then (t0:(A->complex)->(B->complex)) g
            else (cjl:(B->complex)->(B->complex))
                  (t0((cjk:(A->complex)->(A->complex)) g))` THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> (sel:(A->complex)->(B->complex)) g IN
            (E:(A->complex)->(B->complex)->bool) g /\
            (~((cjk:(A->complex)->(A->complex)) g = g)
             ==> sel(cjk g) = (cjl:(B->complex)->(B->complex)) (sel g)) /\
            (cjk g = g ==> sel g = (t0:(A->complex)->(B->complex)) g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN EXPAND_TAC "sel" THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
      is_forall(concl th) &&
      has_var "rep" th)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `(cjk:(A->complex)->(A->complex)) g IN complex_embeddings k /\
      cjk(cjk g) = g`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
      is_forall(concl th) &&
      has_var "t0" th)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
    FIRST_ASSUM(MP_TAC o SPEC `(cjk:(A->complex)->(A->complex)) g` o
      check (fun th -> is_forall(concl th) &&
        has_var "t0" th)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `(t0:(A->complex)->(B->complex)) g IN complex_embeddings l /\
      t0((cjk:(A->complex)->(A->complex)) g) IN complex_embeddings l`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(rep:(A->complex)->(A->complex)) g = g` THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `~((rep:(A->complex)->(A->complex))
           ((cjk:(A->complex)->(A->complex)) g) = cjk g)`
       (fun th -> REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[];
      SUBGOAL_THEN
       `(rep:(A->complex)->(A->complex)) g =
        (cjk:(A->complex)->(A->complex)) g`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `(cjk:(A->complex)->(A->complex)) g` o
          check (fun th -> is_forall(concl th) &&
                           is_eq(snd(dest_forall(concl th))) &&
                           has_const "IMAGE" th)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[];
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s (a:B->complex) b.
      FINITE s /\ a IN s
      ==> cproduct s (\f. if f = a then b else Cx(&1)) = b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `cproduct {a:B->complex} (\f. if f = a then b else Cx(&1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_SUPERSET THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN MESON_TAC[];
      REWRITE_TAC[CPRODUCT_SING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g. g IN real_embeddings k <=>
         g IN complex_embeddings k /\
         (cjk:(A->complex)->(A->complex)) g = g) /\
    (!f. f IN real_embeddings l <=>
         f IN complex_embeddings l /\
         (cjl:(B->complex)->(B->complex)) f = f)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cjk"; "cjl"] THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z IN ring_carrier(infinite_adele_ring k) /\
    !g. g IN complex_embeddings k ==> ~((z:(A->complex)->complex) g = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_INFINITE_ADELE_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> (z:(A->complex)->complex) ((cjk:(A->complex)->(A->complex)) g) =
            cnj(z g)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
    EXPAND_TAC "cjk" THEN REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (complex_embeddings l)
     (\f:B->complex.
        if ~((cjk:(A->complex)->(A->complex))
              ((res:(B->complex)->(A->complex)) f) = res f) \/
           (cjl:(B->complex)->(B->complex))
            ((sel:(A->complex)->(B->complex)) (res f)) = sel (res f)
        then (if f = sel (res f) then (z:(A->complex)->complex) (res f)
              else Cx(&1))
        else (if f = sel (res f) \/ f = cjl (sel (res f))
              then Cx(sqrt(Re(z (res f)))) else Cx(&1)))` THEN
  SUBGOAL_THEN
   `!f. RESTRICTION (ring_carrier l) (cnj o f) =
        (cjl:(B->complex)->(B->complex)) f`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "cjl" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN complex_embeddings l /\ x IN complex_embeddings l
          ==> ((cjl:(B->complex)->(B->complex)) f = x <=> f = cjl x)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN (X_GEN_TAC `f:B->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(cjl:(B->complex)->(B->complex)) f IN complex_embeddings l /\
      cjl(cjl f) = f /\
      (res:(B->complex)->(A->complex)) f IN complex_embeddings k /\
      res(cjl f) = (cjk:(A->complex)->(A->complex)) (res f)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    ABBREV_TAC `g = (res:(B->complex)->(A->complex)) f` THEN
    SUBGOAL_THEN
     `(cjk:(A->complex)->(A->complex)) g IN complex_embeddings k /\
      cjk(cjk g) = g`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
      is_forall(concl th) &&
      has_var "sel" th &&
      has_var "t0" th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(sel:(A->complex)->(B->complex)) g IN complex_embeddings l`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THENL
     [SUBGOAL_THEN
       `(cjl:(B->complex)->(B->complex))
         ((sel:(A->complex)->(B->complex)) g) IN complex_embeddings l /\
        cjl(cjl(sel g)) = sel g`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `((cjl:(B->complex)->(B->complex)) f =
         (sel:(A->complex)->(B->complex)) g <=> f = cjl(sel g)) /\
        (cjl f = cjl(sel g) <=> f = sel g)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ASSUME `(cjl:(B->complex)->(B->complex)) (cjl f) = f`) THEN
        MP_TAC(ASSUME
         `(cjl:(B->complex)->(B->complex))
           (cjl((sel:(A->complex)->(B->complex)) g)) = sel g`) THEN
        MESON_TAC[];
        ALL_TAC] THEN
      ASM_CASES_TAC `(cjk:(A->complex)->(A->complex)) g = g` THENL
       [SUBGOAL_THEN `cnj((z:(A->complex)->complex) g) = z g` ASSUME_TAC THENL
         [FIRST_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
            is_forall(concl th) &&
            has_const "cnj" th &&
            has_var "z" th)) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN MESON_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THENL
         [SUBGOAL_THEN `f = (sel:(A->complex)->(B->complex)) g <=>
                        f = (cjl:(B->complex)->(B->complex)) (sel g)`
           SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_CX];
          ONCE_REWRITE_TAC[DISJ_SYM] THEN
          COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_CX]];
        SUBGOAL_THEN `~(g =
          (cjk:(A->complex)->(A->complex)) g)` ASSUME_TAC THENL
         [UNDISCH_TAC `~((cjk:(A->complex)->(A->complex)) g = g)` THEN
          MESON_TAC[];
          ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
          is_neg(lhand(concl th)))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_CX]];
      COND_CASES_TAC THENL
       [COND_CASES_TAC THEN
        ASM_SIMP_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
        COND_CASES_TAC THEN REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
        MATCH_MP_TAC(REAL_ARITH `&0 < x:real ==> ~(x = &0)`) THEN
        MATCH_MP_TAC SQRT_POS_LT THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
          is_disj(rand(concl th)))) THEN
        REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `(sel:(A->complex)->(B->complex)) g =
           (t0:(A->complex)->(B->complex)) g`
        ASSUME_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
            is_eq(lhand(concl th)))) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          has_const "Re" th)) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
          is_forall(concl th) &&
          has_var "t0" th &&
          not(has_var "sel" th))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        EXPAND_TAC "E" THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(TAUT `~q ==> p /\ (r \/ q) ==> r`) THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]];
    SUBGOAL_THEN
     `(z:(A->complex)->complex) IN EXTENSIONAL (complex_embeddings k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
      REWRITE_TAC[IN] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[infinite_idelic_norm] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:A->complex` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC
       `(z:(A->complex)->complex) IN EXTENSIONAL (complex_embeddings k)` THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_SMT_TAC[]] THEN
    SUBGOAL_THEN
     `ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),g) =
      (E:(A->complex)->(B->complex)->bool) g`
    SUBST1_TAC THENL [EXPAND_TAC "E" THEN REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
      is_forall(concl th) &&
      has_var "sel" th &&
      has_var "t0" th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    TRANS_TAC EQ_TRANS
     `cproduct ((E:(A->complex)->(B->complex)->bool) g)
       (\f. if ~((cjk:(A->complex)->(A->complex)) g = g) \/
               (cjl:(B->complex)->(B->complex))
                ((sel:(A->complex)->(B->complex)) g) = sel g
            then (if f = sel g then (z:(A->complex)->complex) g else Cx(&1))
            else (if f = sel g \/ f = cjl (sel g)
                  then Cx(sqrt(Re(z g))) else Cx(&1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `f:B->complex` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `f IN complex_embeddings l /\ (res:(B->complex)->(A->complex)) f = g`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `~((cjk:(A->complex)->(A->complex)) g = g) \/
      (cjl:(B->complex)->(B->complex)) ((sel:(A->complex)->(B->complex)) g) =
      sel g` THEN
    ASM_REWRITE_TAC[] THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        has_const "cproduct" th &&
        length(fst(strip_forall(concl th))) = 3)) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
        is_forall(concl th) &&
        has_const "FINITE" th &&
        has_var "E" th)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM; NOT_CLAUSES] o
      check (fun th -> is_neg(concl th) && is_disj(rand(concl th)))) THEN
    SUBGOAL_THEN `FINITE((E:(A->complex)->(B->complex)->bool) g)` ASSUME_TAC
    THENL
     [FIRST_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
        is_forall(concl th) &&
        has_const "FINITE" th &&
        has_var "E" th)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(cjl:(B->complex)->(B->complex)) ((sel:(A->complex)->(B->complex)) g) IN
      (E:(A->complex)->(B->complex)->bool) g`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
        is_forall(concl th) && is_eq(snd(dest_forall(concl th))) &&
        has_const "IMAGE" th)) THEN
      REWRITE_TAC[ASSUME `(cjk:(A->complex)->(A->complex)) g = g`] THEN
      DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `cnj((z:(A->complex)->complex) g) = z g` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
        is_forall(concl th) &&
        has_const "cnj" th &&
        has_var "z" th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < Re((z:(A->complex)->complex) g)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(sel:(A->complex)->(B->complex)) g = (t0:(A->complex)->(B->complex)) g`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
          is_eq(lhand(concl th)))) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        has_const "Re" th)) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
        is_forall(concl th) &&
        has_var "t0" th &&
        not(has_var "sel" th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "E" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `~q ==> p /\ (r \/ q) ==> r`) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `cproduct ((E:(A->complex)->(B->complex)->bool) g)
       (\f. (if f = (sel:(A->complex)->(B->complex)) g
             then Cx(sqrt(Re((z:(A->complex)->complex) g))) else Cx(&1)) *
            (if f = (cjl:(B->complex)->(B->complex)) (sel g)
             then Cx(sqrt(Re(z g))) else Cx(&1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `f:B->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `f = (sel:(A->complex)->(B->complex)) g` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_RID] THEN
      SUBGOAL_THEN
       `~((sel:(A->complex)->(B->complex)) g =
          (cjl:(B->complex)->(B->complex)) (sel g))`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RID]) THEN
      UNDISCH_TAC
       `~((cjl:(B->complex)->(B->complex))
           ((sel:(A->complex)->(B->complex)) g) = sel g)` THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CPRODUCT_MUL] THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM REAL_POW_2] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    MP_TAC(SPEC `(z:(A->complex)->complex) g` REAL_CNJ) THEN
    ASM_REWRITE_TAC[REAL_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real` SUBST1_TAC) THEN
    REWRITE_TAC[RE_CX]]);;

let IDELIC_NORM_LOCAL_NORMS = prove
 (`!k:A ring l:B ring h u.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (adele_ring k) u /\
        (!p. prime_ideal (ring_of_integers k) p /\
             ~(p = {ring_0(ring_of_integers k)})
             ==> ?P y. prime_ideal (ring_of_integers l) P /\
                       IMAGE h p SUBSET P /\
                       y IN ring_carrier
                             (fraction_ring
                               (adic_completion_ring (ring_of_integers l) P)) /\
                       algebra_norm
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p),
                         fraction_ring
                          (adic_completion_ring (ring_of_integers l) P))
                        (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p P) y =
                       SND u p) /\
        (!g. g IN real_embeddings k /\
             ring_homomorphism_extensions (k,l,complex_ring) (h,g) INTER
             real_embeddings l = {}
             ==> &0 < Re(FST u g))
        ==> ?x. ring_unit (adele_ring l) x /\ idelic_norm (k,l) h x = u`,
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; adele_ring;
              RING_UNIT_PROD_RING; idelic_norm; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `z:(A->complex)->complex`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `z:(A->complex)->complex`]
    INFINITE_IDELIC_NORM_LOCAL_NORMS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_IDELIC_NORM_LOCAL_NORMS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
