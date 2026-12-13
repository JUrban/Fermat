(* ========================================================================= *)
(* Taylor-Wiles primes over Q, the Chebotarev part (B6b-B8; twprimes.ml has  *)
(* B1-B6a). Write G_Q = galois_group(Q,qb) I for the absolute Galois group,  *)
(* K_S = maximal_unramified_outside (Q,qb) I S and G_S = galois_group(Q,K_S) *)
(* I, res_S for restriction to K_S, and Ms, acts for the dual of the         *)
(* trace-zero module with the twisted action of twprimes.ml. B6b turns a     *)
(* seed into a Taylor-Wiles prime (TAYLOR_WILES_PRIME_FROM_SEED): for an s   *)
(* in G_S fixing a root of unity z of order p^n, with r s regular and c s    *)
(* outside (s - 1)Ms for a continuous crossed homomorphism c of G_S into Ms, *)
(* there is a prime q outside any given finite set with q == 1 (mod p^n),    *)
(* (q) not in S, r unramified at q, every Frobenius at q regular, and c o    *)
(* res_S not a coboundary on the decomposition group of any place over q.    *)
(* The proof applies the unconditional density theorem of galrepfrob.ml      *)
(* (FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ_UNCOND) to a lift of s and a     *)
(* finite Galois e on which r and c o res_S factor                           *)
(* (GALOIS_REP_CONTINUOUS_CROSSED_FINITE_LEVEL).                             *)
(*                                                                           *)
(* B7 inflates from G_{S'} to G_S                                            *)
(* (CONTINUOUS_CROSSED_HOMOMORPHISM_INFLATION_UNRAMIFIED_OUTSIDE): for S     *)
(* SUBSET S' and an action on G_{S'} that factors through G_S, a continuous  *)
(* crossed homomorphism of G_{S'} that vanishes on the inertia at every q    *)
(* with (q) not in S is c0 o res_S for a continuous crossed homomorphism c0  *)
(* of G_S. The fixed field of its kernel in a finite level is unramified     *)
(* outside S (QBAR_SUBFIELD_UNRAMIFIED_OF_INERTIA), so lies in K_S           *)
(* (CROSSED_HOMOMORPHISM_UNRAMIFIED_OUTSIDE_INFLATION_FIELD).                *)
(*                                                                           *)
(* B8 chooses the primes (TAYLOR_WILES_PRIMES_DUAL_SELMER_Q, in the form for *)
(* TAYLOR_WILES_TANGENT_BOUND_Q): for r as in twprimes.ml, every n and every *)
(* finite T there is a finite set Q of primes outside T, all with q == 1     *)
(* (mod p^n), (q) not in S, r unramified at q and every Frobenius at q       *)
(* regular, with as many elements as the k-dimension of H^1(G_S,Ms), such    *)
(* that the dual Selmer group of G_{S u Q} for local conditions Ls that are  *)
(* everything at the places of Sw and 0 at Q is 0. H^1(G_S,Ms) is finite     *)
(* (FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_1, by the p-finiteness       *)
(* condition of kummerfinite.ml), and for each prime q the classes that are  *)
(* coboundaries on the decomposition groups over q form a submodule          *)
(* (SUBMODULE_GALOIS_COHOMOLOGY_1_LOCALLY_TRIVIAL). Each nonzero class lies  *)
(* outside it for some admissible q outside any finite set                   *)
(* (TAYLOR_WILES_PRIME_NOT_LOCALLY_TRIVIAL: B4 and B6a on G_Q for the        *)
(* pulled-back crossed homomorphism, then B6b), so linear algebra gives Q    *)
(* (FINITE_DIMENSIONAL_CHOICE). A dual Selmer class vanishes on the inertia  *)
(* over Q (CROSSED_HOMOMORPHISM_COBOUNDARY_INERTIA_TRANSPORT), so it is      *)
(* inflated from G_S by B7 and is locally trivial at every q in Q, hence 0   *)
(* (TAYLOR_WILES_DUAL_SELMER_VANISHING).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 47 of the 48 theorems of this file are kept.  *)

needs "FLT/twprimes.ml";;
needs "FLT/galrepfrob.ml";;
needs "FLT/maxunramified.ml";;
needs "FLT/kummerfinite.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas. A crossed homomorphism that is a coboundary at a          *)
(* conjugate t x t^-1 is one at x                                            *)
(* (CROSSED_HOMOMORPHISM_COBOUNDARY_CONJUGATE), and a coboundary at x stays  *)
(* one at its powers (_POW); the elements where it vanishes and the action   *)
(* is trivial are closed under products, inverses                            *)
(* (CROSSED_HOMOMORPHISM_KERNEL_TRIVIAL_ACTION) and conjugation              *)
(* (_CONJUGATE). Coset and power identities (NORMAL_SUBGROUP_IN_RIGHT_COSET, *)
(* GROUP_POW_CONJUGATION_POW_FIXED); a power a^i of a regular a with a^(ij)  *)
(* = a is regular (GENERAL_LINEAR_GROUP_REGULAR_POW_2); the cyclotomic       *)
(* character depends only on the values at the roots of unity                *)
(* (CYCLOTOMIC_CHARACTER_AGREE), the twisted action on Ms only on r and chi  *)
(* (DUAL_TRACE_ZERO_TWIST_ACTION_EQ); only finitely many primes have their   *)
(* ideal in a finite S (FINITE_PRIMES_IDEAL_GENERATED_IN), and distinct      *)
(* primes have distinct ideals (IDEAL_GENERATED_RING_OF_NUM_PRIME_EQ).       *)
(*                                                                           *)
(* For B8: an epimorphism onto a cyclic group has a g0 that generates the    *)
(* group together with the kernel                                            *)
(* (GROUP_EPIMORPHISM_CYCLIC_KERNEL_GENERATED); matrix_action keeps the size *)
(* of the image (CARD_IMAGE_MATRIX_ACTION); a proper submodule has smaller   *)
(* dimension (MODULE_DIMENSION_SUBMODULE_LT), so if each nonzero vector lies *)
(* outside some K q with q in P outside any finite set, there are dim many q *)
(* in P outside a given finite set with the K q meeting in 0                 *)
(* (FINITE_DIMENSIONAL_CHOICE, by induction on the dimension:                *)
(* FINITE_DIMENSIONAL_CHOICE_STEP); a subgroup generated by a subset of {0}  *)
(* has dimension 0 (MODULE_DIMENSION_SUBGROUP_GENERATED_SUBSET_TRIVIAL). In  *)
(* degree 1 of continuous cohomology the class of a continuous crossed       *)
(* homomorphism c is 0 iff c is principal                                    *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_ZERO), every class is such a class   *)
(* (_CLASS_EXISTS), the classes that become principal along a homomorphism   *)
(* form a submodule                                                          *)
(* (SUBMODULE_GROUP_CONTINUOUS_COHOMOLOGY_1_PULLBACK_PRINCIPAL), and a class *)
(* with zero image under a compatible map becomes principal there            *)
(* (GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_1_CLASS_ZERO).                    *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISM_COBOUNDARY_CONJUGATE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f t x m.
        group_module r G M act /\ f IN crossed_homomorphisms G M act /\
        t IN group_carrier G /\ x IN group_carrier G /\
        m IN group_carrier(FST M) /\
        f(group_mul G (group_mul G t x) (group_inv G t)) =
        group_div (FST M)
          (act (group_mul G (group_mul G t x) (group_inv G t)) m) m
        ==> f x =
            group_div (FST M)
             (act x (act (group_inv G t) (group_mul (FST M) m (f t))))
             (act (group_inv G t) (group_mul (FST M) m (f t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G t x) (group_inv G (t:K)) IN group_carrier G /\
    group_mul G t x =
    group_mul G (group_mul G (group_mul G t x) (group_inv G t)) t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G t x:K. t IN group_carrier G /\ x IN group_carrier G
                ==> group_mul G t x =
                    group_mul G (group_mul G (group_mul G t x)
                                             (group_inv G t)) t`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `y = group_mul G (group_mul G t x) (group_inv G (t:K))` THEN
  SUBGOAL_THEN
   `group_mul (FST(M:B group#(A->B->B))) ((f:K->B) t) (act t (f x)) =
    group_mul (FST M) (group_div (FST M) (act y m) m) (act y (f t))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(f:K->B)(group_mul G t x) =
      group_mul (FST(M:B group#(A->B->B))) (f t) (act t (f x)) /\
      f(group_mul G y t) = group_mul (FST M) (f y) (act y (f t))`
    (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(M:B group#(A->B->B)))
        ==> (act:K->B->B) (group_inv G t) (act y z) =
            act x (act (group_inv G t) z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `(act:K->B->B) (group_mul G (group_inv G t) (y:K)) (z:B)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (group_inv G t) (y:K) =
                  group_mul G x (group_inv G t)` SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN MATCH_MP_TAC(GROUP_RULE
       `!G t x:K. t IN group_carrier G /\ x IN group_carrier G
                  ==> group_mul G (group_inv G t)
                        (group_mul G (group_mul G t x) (group_inv G t)) =
                      group_mul G x (group_inv G t)`) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:K->B) x = (act:K->B->B) (group_inv G t) (act t (f x))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(act:K->B->B) (group_mul G (group_inv G t) t) ((f:K->B) x)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LINV];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) t ((f:K->B) x) =
    group_mul (FST(M:B group#(A->B->B))) (group_inv (FST M) (f t))
      (group_mul (FST M) (group_div (FST M) (act y m) m) (act y (f t)))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_mul (FST(M:B group#(A->B->B))) (group_inv (FST M) ((f:K->B) t))
        (group_mul (FST M) (f t) (act t (f x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `!G a b:B. a IN group_carrier G /\ b IN group_carrier G
                  ==> b = group_mul G (group_inv G a) (group_mul G a b)`) THEN
      ASM_SIMP_TAC[];
      AP_TERM_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_div] THEN
  DEEP_ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_INV_MUL] THEN
  MODULE_NORM_TAC[]);;

let CROSSED_HOMOMORPHISM_COBOUNDARY_POW = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f x m.
        group_module r G M act /\ f IN crossed_homomorphisms G M act /\
        x IN group_carrier G /\ m IN group_carrier(FST M) /\
        f x = group_div (FST M) (act x m) m
        ==> !j. f(group_pow G x j) =
                group_div (FST M) (act (group_pow G x j) m) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
  STRIP_TAC THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[group_pow] THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL] THEN
    MATCH_MP_TAC CROSSED_HOMOMORPHISM_ID THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `act:K->B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_pow] THEN ASM_SIMP_TAC[GROUP_POW] THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_POW] THEN
  ALL_TAC THEN
  REWRITE_TAC[group_div] THEN ASM_SIMP_TAC[GROUP_INV; GROUP_POW; GROUP_MUL] THEN
  MODULE_NORM_TAC[] THEN
  W(fun (asl,w) ->
    let l = lhand w in
    let a = rand(rator l) and b = rand l in
    MP_TAC(ISPECL [a; b] (REWRITE_RULE[abelian_group] (MP
      (REWRITE_RULE[PAIR] (ISPECL
        [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`]
        MODULE_IMP_ABELIAN_GROUP))
      (ASSUME `module (r:A ring) (M:B group#(A->B->B))`)))) THEN
    ANTS_TAC THENL [DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
                    DISCH_THEN SUBST1_TAC]) THEN
  MATCH_MP_TAC(GROUP_RULE
   `!G a b m:B.
      a IN group_carrier G /\ b IN group_carrier G /\ m IN group_carrier G
      ==> group_mul G (group_mul G b (group_inv G a))
                      (group_mul G a (group_inv G m)) =
          group_mul G b (group_inv G m)`) THEN
  DEEP_ASM_SIMP_TAC[GROUP_POW]);;

let CROSSED_HOMOMORPHISM_KERNEL_TRIVIAL_ACTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f x y.
        group_module r G M act /\ f IN crossed_homomorphisms G M act /\
        x IN group_carrier G /\ y IN group_carrier G /\
        f x = group_id(FST M) /\ f y = group_id(FST M) /\
        (!m. m IN group_carrier(FST M) ==> act x m = m)
        ==> f(group_mul G x y) = group_id(FST M) /\
            f(group_inv G x) = group_id(FST M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CROSSED_HOMOMORPHISM_ID o
    CONJ (ASSUME `group_module r G (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[crossed_homomorphisms;
    IN_ELIM_THM] o check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID];
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:K`; `group_inv G x:K`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_mul")) (concl th) &&
        free_in `f:K->B` (concl th))) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID] THEN
    MESON_TAC[]]);;

let CROSSED_HOMOMORPHISM_KERNEL_TRIVIAL_ACTION_CONJUGATE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f a b.
        group_module r G M act /\ f IN crossed_homomorphisms G M act /\
        a IN group_carrier G /\ b IN group_carrier G /\
        f b = group_id(FST M) /\
        (!m. m IN group_carrier(FST M) ==> act b m = m)
        ==> f(group_mul G (group_inv G a) (group_mul G b a)) =
            group_id(FST M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CROSSED_HOMOMORPHISM_ID o
    CONJ (ASSUME `group_module r G (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[crossed_homomorphisms;
    IN_ELIM_THM] o check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
  FIRST_ASSUM((fun th ->
    MP_TAC(SPECL [`group_inv G a:K`; `group_mul G b a:K`] th) THEN
    MP_TAC(SPECL [`b:K`; `a:K`] th)) o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_mul")) (concl th) &&
      free_in `f:K->B` (concl th))) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_MUL_LID] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`group_inv G a:K`; `a:K`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_mul")) (concl th) &&
      free_in `f:K->B` (concl th))) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV]);;

let NORMAL_SUBGROUP_IN_RIGHT_COSET = prove
 (`!G n a b:A.
        n normal_subgroup_of G /\
        a IN group_carrier G /\ b IN group_carrier G /\
        group_mul G (group_inv G b) a IN n
        ==> a IN right_coset G n b`,
  REWRITE_TAC[normal_subgroup_of] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[IN_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET]);;

let GROUP_POW_CONJUGATION_POW_FIXED = prove
 (`!G c (f:A) i j.
        c IN group_carrier G /\ f IN group_carrier G /\
        group_pow G (group_conjugation G c (group_pow G f j)) i =
        group_conjugation G c f
        ==> group_pow G (group_conjugation G c (group_pow G f j)) (i * j) =
            group_conjugation G c (group_pow G f j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_conjugation G c (group_pow G (f:A) j) IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_MUL] THEN
  MP_TAC(ISPECL [`G:A group`; `c:A`] GROUP_HOMOMORPHISM_CONJUGATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]));;

let GENERAL_LINEAR_GROUP_REGULAR_POW_2 = prove
 (`!(k:A ring) (a:A^2^2) x y i j.
        field k /\ a IN group_carrier(general_linear_group k) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = y) /\
        ring_matrix_trace k a = ring_add k x y /\
        ring_matrix_det k a = ring_mul k x y /\
        group_pow (general_linear_group k) a (i * j) = a
        ==> ~(ring_pow k x i = ring_pow k y i) /\
            ring_matrix_trace k (group_pow (general_linear_group k) a i) =
            ring_add k (ring_pow k x i) (ring_pow k y i) /\
            ring_matrix_det k (group_pow (general_linear_group k) a i) =
            ring_mul k (ring_pow k x i) (ring_pow k y i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `ring_matrix k (a:A^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:A^2^2) IN group_carrier(general_linear_group k)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k (a:A^2^2)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k x ((a:A^2^2)$1$1)) (ring_sub k x (a$2$2)) =
    ring_mul k (a$1$2) (a$2$1) /\
    ring_mul k (ring_sub k y ((a:A^2^2)$1$1)) (ring_sub k y (a$2$2)) =
    ring_mul k (a$1$2) (a$2$1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_add k x y = ring_add k ((a:A^2^2)$1$1) (a$2$2)` THEN
    UNDISCH_TAC `ring_mul k x y =
      ring_sub k (ring_mul k ((a:A^2^2)$1$1) (a$2$2))
                 (ring_mul k (a$1$2) (a$2$1))` THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`w:A`] `(w:A) IN ring_carrier k`))
     [`(a:A^2^2)$1$1`; `(a:A^2^2)$1$2`; `(a:A^2^2)$2$1`; `(a:A^2^2)$2$2`;
      `x:A`; `y:A`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A^2^2`; `x:A`] RING_MATRIX_2_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v:A^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A^2^2`; `y:A`] RING_MATRIX_2_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!c d (u:A^2). c IN ring_carrier k /\ d IN ring_carrier k /\
                  ring_vector k u /\ ~(u = lambda i. ring_0 k) /\
                  (lambda i. ring_mul k c (u$i)):A^2 =
                  (lambda i. ring_mul k d (u$i))
                  ==> c = d`
  (LABEL_TAC "canc") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_VECTOR_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(u:A^2)$1 = ring_0 k` THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(u:A^2)$2`] THEN
      ASM_MESON_TAC[RING_MUL_SYM];
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(u:A^2)$1`] THEN
      ASM_MESON_TAC[RING_MUL_SYM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A^2^2`; `v:A^2`; `x:A`]
    GENERAL_LINEAR_GROUP_POW_EIGENVECTOR) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A^2^2`; `w:A^2`; `y:A`]
    GENERAL_LINEAR_GROUP_POW_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pw") THEN
  DISCH_THEN(LABEL_TAC "pv") THEN
  SUBGOAL_THEN `ring_pow k x (i * j) = x /\ ring_pow k y (i * j) = (y:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REMOVE_THEN "canc" MATCH_MP_TAC THENL
     [EXISTS_TAC `v:A^2` THEN ASM_SIMP_TAC[RING_POW] THEN
      USE_THEN "pv" (fun th -> REWRITE_TAC[GSYM(SPEC `i * j:num` th)]);
      EXISTS_TAC `w:A^2` THEN ASM_SIMP_TAC[RING_POW] THEN
      USE_THEN "pw" (fun th -> REWRITE_TAC[GSYM(SPEC `i * j:num` th)])] THEN
    REWRITE_TAC[ASSUME
     `group_pow (general_linear_group k) (a:A^2^2) (i * j) = a`] THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "canc" (K ALL_TAC)] THEN
  SUBGOAL_THEN `~(ring_pow k (x:A) i = ring_pow k y i)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(x:A = y)` THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `ring_pow k (x:A) (i * j)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_pow k (y:A) (i * j)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    SIMP_TAC[RING_POW_MUL; ASSUME `(x:A) IN ring_carrier k`;
             ASSUME `(y:A) IN ring_carrier k`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    SIMP_TAC[GENERAL_LINEAR_GROUP_DET_POW; ASSUME
      `(a:A^2^2) IN group_carrier(general_linear_group k)`] THEN
    REWRITE_TAC[ASSUME `ring_matrix_det k (a:A^2^2) = ring_mul k x y`] THEN
    SIMP_TAC[RING_MUL_POW; ASSUME `(x:A) IN ring_carrier k`;
             ASSUME `(y:A) IN ring_carrier k`]] THEN
  SUBGOAL_THEN
   `group_pow (general_linear_group k) (a:A^2^2) i IN
    group_carrier(general_linear_group k)`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  USE_THEN "pv" (MP_TAC o SPEC `i:num`) THEN
  USE_THEN "pw" (MP_TAC o SPEC `i:num`) THEN
  SPEC_TAC(`group_pow (general_linear_group k) (a:A^2^2) i`,`b:A^2^2`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix k (b:A^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(b:A^2^2) IN group_carrier(general_linear_group k)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A^2^2`; `v:A^2`; `ring_pow k (x:A) i`]
    RING_MATRIX_2_EIGENVALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A^2^2`; `w:A^2`; `ring_pow k (y:A) i`]
    RING_MATRIX_2_EIGENVALUE) THEN
  ASM_SIMP_TAC[RING_POW] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix k (b:A^2^2)`)) THEN
  SUBST1_TAC(CONJUNCT1(MATCH_MP RING_MATRIX_TRACE_DET_2
    (ASSUME `ring_matrix k (b:A^2^2)`))) THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `ring_sub k (ring_pow k x i) (ring_pow k (y:A) i)`] THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW; RING_ADD; RING_SUB_EQ_0] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term ((=) `(b:A^2^2)$1$2`)) (concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_pow"))
      (concl th)))) THEN
  SUBGOAL_THEN `ring_pow k (x:A) i IN ring_carrier k /\
                ring_pow k (y:A) i IN ring_carrier k`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier k`))
   [`(b:A^2^2)$1$1`; `(b:A^2^2)$1$2`; `(b:A^2^2)$2$1`; `(b:A^2^2)$2$2`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  SPEC_TAC(`ring_pow k (x:A) i`,`p:A`) THEN
  SPEC_TAC(`ring_pow k (y:A) i`,`q:A`) THEN
  CONV_TAC RING_RULE);;

let CYCLOTOMIC_CHARACTER_AGREE = prove
 (`!(k:A ring) n (f:A->A) f'.
        (!x. x IN ring_carrier k /\ ring_pow k x n = ring_1 k ==> f x = f' x)
        ==> cyclotomic_character k n f = cyclotomic_character k n f'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cyclotomic_character] THEN
  AP_TERM_TAC THEN ABS_TAC THEN ASM_MESON_TAC[]);;

let DUAL_TRACE_ZERO_TWIST_ACTION_EQ = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2) (chi:H->K) h h'.
        group_homomorphism(G,general_linear_group k) r /\
        h IN group_carrier G /\ h' IN group_carrier G /\
        r h = r h' /\ chi h = chi h'
        ==> hom_module_action G
              (trace_zero_module k (free_module k {i:num | i < 2}))
              (hom_module_action G (free_module k {i:num | i < 2})
                 (matrix_action k r) (matrix_action k r))
              (\g. ring_mul k (chi g)) h =
            hom_module_action G
              (trace_zero_module k (free_module k {i:num | i < 2}))
              (hom_module_action G (free_module k {i:num | i < 2})
                 (matrix_action k r) (matrix_action k r))
              (\g. ring_mul k (chi g)) h'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(r:H->K^2^2)(group_inv G h) = r(group_inv G h')`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th]);
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `f:((num->K)->num->K)->K` THEN
  REWRITE_TAC[hom_module_action; matrix_action] THEN
  ASM_SIMP_TAC[GROUP_INV_INV; GROUP_INV]);;

let FINITE_PRIMES_IDEAL_GENERATED_IN = prove
 (`!(k:A ring) S.
        field k /\ ring_char k = 0 /\ FINITE S
        ==> FINITE {t | prime t /\
                        ideal_generated
                          (ring_of_integers(subfield_generated k {}))
                          {ring_of_num k t} IN S}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. ideal_generated (ring_of_integers(subfield_generated (k:A ring)
                                           {}))
                         {ring_of_num k t}`;
    `S:(A->bool)->bool`; `{t:num | prime t}`] FINITE_IMAGE_INJ_GENERAL) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. ring_of_num k t IN
        ring_carrier(ring_of_integers(subfield_generated (k:A ring)
                                        {}))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(subfield_generated (k:A ring) {})`;
                   `t:num`] RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k x IN
    ideal_generated (ring_of_integers(subfield_generated (k:A ring)
                                        {}))
                    {ring_of_num k y}`
  MP_TAC THENL
   [FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers(subfield_generated (k:A ring) {})`;
    `ideal_generated (ring_of_integers(subfield_generated (k:A ring)
                                        {}))
                     {ring_of_num k y}`; `y:num`]
    RING_OF_INT_IN_PRIME_IDEAL) THEN
  REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED;
              RING_OF_INT_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
     `ideal_generated (ring_of_integers(subfield_generated (k:A ring)
                                         {}))
                      {ring_of_num k y}`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [EXISTS_TAC `y:num` THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `&x:int`) THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; GSYM num_divides] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN
    MESON_TAC[]]);;

let IDEAL_GENERATED_RING_OF_NUM_PRIME_EQ = prove
 (`!(k:A ring) x y.
        field k /\ ring_char k = 0 /\ prime x /\ prime y /\
        ideal_generated (ring_of_integers(subfield_generated k {}))
                        {ring_of_num k x} =
        ideal_generated (ring_of_integers(subfield_generated k {}))
                        {ring_of_num k y}
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. ring_of_num k t IN
        ring_carrier(ring_of_integers(subfield_generated (k:A ring)
                                        {}))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(subfield_generated (k:A ring) {})`;
                   `t:num`] RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k x IN
    ideal_generated (ring_of_integers(subfield_generated (k:A ring)
                                        {}))
                    {ring_of_num k y}`
  MP_TAC THENL
   [FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers(subfield_generated (k:A ring) {})`;
    `ideal_generated (ring_of_integers(subfield_generated (k:A ring)
                                        {}))
                     {ring_of_num k y}`; `y:num`]
    RING_OF_INT_IN_PRIME_IDEAL) THEN
  REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED;
              RING_OF_INT_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
     `ideal_generated (ring_of_integers(subfield_generated (k:A ring)
                                         {}))
                      {ring_of_num k y}`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [EXISTS_TAC `y:num` THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `&x:int`) THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; GSYM num_divides] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN
    MESON_TAC[]]);;

let GROUP_EPIMORPHISM_CYCLIC_KERNEL_GENERATED = prove
 (`!G H (f:A->B).
        group_epimorphism(G,H) f /\ cyclic_group H
        ==> ?g0. g0 IN group_carrier G /\
                 group_carrier(subgroup_generated G
                   (g0 INSERT group_kernel (G,H) f)) = group_carrier G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_epimorphism; CYCLIC_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?g0:A. g0 IN group_carrier G /\ f g0 = (u:B)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `g0:A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?n. (f:A->B) g = group_zpow H u n` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(f:A->B) g IN group_carrier H` MP_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((g0:A) INSERT group_kernel (G,H:B group) (f:A->B)) SUBSET group_carrier G`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET; group_kernel] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g = group_mul G (group_zpow G (g0:A) n)
          (group_mul G (group_inv G (group_zpow G g0 n)) g)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN
  REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN ASM_REWRITE_TAC[IN_INSERT];
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN ASM_REWRITE_TAC[IN_INSERT] THEN
    DISJ2_TAC THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ZPOW] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ZPOW;
                   MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_INV th;
                   MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]) THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_ZPOW]]);;

let CARD_IMAGE_MATRIX_ACTION = prove
 (`!(G:H group) (k:K ring) (r:H->K^N^N).
        FINITE(ring_carrier k) /\
        group_homomorphism(G,general_linear_group k) r
        ==> CARD(IMAGE (matrix_action k r) (group_carrier G)) =
            CARD(IMAGE r (group_carrier G))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (matrix_action k (r:H->K^N^N)) (group_carrier G) =
    IMAGE (matrix_action k (\M:K^N^N. M)) (IMAGE r (group_carrier G))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; matrix_action];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN X_GEN_TAC `h:H` THEN DISCH_TAC THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `\M:K^N^N. M`; `(r:H->K^N^N) g`;
                   `(r:H->K^N^N) h`] MATRIX_ACTION_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX
      THEN
    EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(general_linear_group k:(K^N^N)group)` THEN
    ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN
    ASM_REWRITE_TAC[]]);;

let MODULE_DIMENSION_SUBMODULE_LT = prove
 (`!k (G:B group) (e:A->B->B) w w' x.
        field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
        submodule k (G,e) w /\ submodule k (G,e) w' /\ w' SUBSET w /\
        x IN w /\ ~(x IN w')
        ==> module_dimension k (subgroup_generated G w',e) <
            module_dimension k (subgroup_generated G w,e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`; `w:B->bool`]
    MODULE_DIMENSION_QUOTIENT) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module k (subgroup_generated (G:B group) w,e:A->B->B)`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (G:B group) w) = (w:B->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `e:A->B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule k (subgroup_generated (G:B group) w,e:A->B->B) w'`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(subgroup_generated (G:B group) w,e:A->B->B)`;
                 `w':B->bool`] MODULE_DIMENSION_QUOTIENT) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `subgroup_generated (subgroup_generated (G:B group) w)
    (w':B->bool) =
                subgroup_generated G (w':B->bool)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `a < a + b <=> ~(b = 0:num)`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `FST(quotient_module (subgroup_generated (G:B group) w,e:A->B->B) w')`;
    `SND(quotient_module (subgroup_generated (G:B group) w,e:A->B->B) w')`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_SIMP_TAC[PAIR; MODULE_QUOTIENT_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `b:(B->bool)->bool = {}` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
      `FST(quotient_module (subgroup_generated (G:B group) w,e:A->B->B) w')`;
      `SND(quotient_module (subgroup_generated (G:B group) w,e:A->B->B) w')`;
      `b:(B->bool)->bool`] MODULE_DIMENSION_EQ_CARD) THEN
    ASM_SIMP_TAC[PAIR; MODULE_QUOTIENT_MODULE] THEN
    CONV_TAC(LAND_CONV SYM_CONV) THEN ASM_SIMP_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `FST(quotient_module (subgroup_generated (G:B group) w,e:A->B->B) w')`;
    `SND(quotient_module (subgroup_generated (G:B group) w,e:A->B->B) w')`;
    `{}:(B->bool)->bool`] MODULE_BASIS_EMPTY) THEN
  ASM_SIMP_TAC[PAIR; MODULE_QUOTIENT_MODULE; FIELD_NONTRIVIAL] THEN
  REWRITE_TAC[trivial_group] THEN
  MP_TAC(ISPECL [`k:A ring`; `(subgroup_generated (G:B group) w,e:A->B->B)`;
                 `w':B->bool`] QUOTIENT_MODULE_TRIVIAL) THEN
  ASM_SIMP_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~((x:B) IN w')` THEN ASM_REWRITE_TAC[]);;

let FINITE_DIMENSIONAL_CHOICE_STEP = prove
 (`!k (G:B group) (e:A->B->B) (K:num->B->bool) P.
        field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
        (!q. q IN P ==> submodule k (G,e) (K q)) /\
        (!x t. x IN group_carrier G /\ ~(x = group_id G) /\ FINITE t
               ==> ?q. q IN P /\ ~(q IN t) /\ ~(x IN K q))
        ==> !n w t. submodule k (G,e) w /\
                    module_dimension k (subgroup_generated G w,e) <= n /\
                    FINITE t
                    ==> ?Q. FINITE Q /\ Q SUBSET P /\ DISJOINT Q t /\
                            CARD Q <= module_dimension k
                                        (subgroup_generated G w,e) /\
                            !x. x IN w /\ (!q. q IN Q ==> x IN K q)
                                ==> x = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`w:B->bool`; `t:num->bool`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `!x:B. x IN w ==> x = group_id G` THENL
   [EXISTS_TAC `{}:num->bool` THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; DISJOINT_EMPTY; CARD_CLAUSES;
                    LE_0; NOT_IN_EMPTY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBSET o check (fun th ->
      concl th = `submodule k (G:B group,e:A->B->B) w`)) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `t:num->bool`] o check (fun th ->
    is_forall(concl th) && fst(dest_var(fst(dest_forall(concl th)))) = "x" &&
    can (find_term (fun t -> t = `P:num->bool`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `submodule k (G,e:A->B->B) (w INTER K(q:num))` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_INTER THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k (subgroup_generated G (w INTER K(q:num)),e:A->B->B) <
    module_dimension k (subgroup_generated G w,e)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_DIMENSION_SUBMODULE_LT THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[IN_INTER; INTER_SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `module_dimension k (subgroup_generated G (w INTER K(q:num)),e:A->B->B)` o
    check (fun th -> is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "m")) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`w INTER K(q:num):B->bool`;
    `(q:num) INSERT t`]) THEN
  ASM_REWRITE_TAC[LE_REFL; FINITE_INSERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:num->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(q:num) INSERT Q` THEN
  SUBGOAL_THEN `~((q:num) IN Q)` ASSUME_TAC THENL
   [UNDISCH_TAC `DISJOINT (Q:num->bool) (q INSERT t)` THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_INSERT; CARD_CLAUSES; INSERT_SUBSET] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `DISJOINT (Q:num->bool) (q INSERT t)` THEN
    UNDISCH_TAC `~((q:num) IN t)` THEN SET_TAC[];
    ASM_ARITH_TAC;
    X_GEN_TAC `y:B` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INTER]]);;

let FINITE_DIMENSIONAL_CHOICE = prove
 (`!k (G:B group) (e:A->B->B) (K:num->B->bool) P t.
        field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
        (!q. q IN P ==> submodule k (G,e) (K q)) /\
        (!x t. x IN group_carrier G /\ ~(x = group_id G) /\ FINITE t
               ==> ?q. q IN P /\ ~(q IN t) /\ ~(x IN K q)) /\
        FINITE t
        ==> ?Q. FINITE Q /\ Q SUBSET P /\ DISJOINT Q t /\
                CARD Q = module_dimension k (G,e) /\
                !x. x IN group_carrier G /\ (!q. q IN Q ==> x IN K q)
                    ==> x = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `K:num->B->bool`;
                `P:num->bool`] FINITE_DIMENSIONAL_CHOICE_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`module_dimension k (G:B group,e:A->B->B)`;
                             `group_carrier(G:B group)`; `t:num->bool`]) THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; LE_REFL;
    SUBMODULE_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q0:num->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!m. m <= module_dimension k (G:B group,e:A->B->B) - CARD(Q0:num->bool)
        ==> ?Q. FINITE Q /\ Q0 SUBSET Q /\ Q SUBSET P /\ DISJOINT Q t /\
                CARD Q = CARD Q0 + m`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `Q0:num->bool` THEN
      ASM_REWRITE_TAC[SUBSET_REFL; ADD_CLAUSES];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q1:num->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?x:B. x IN group_carrier G /\ ~(x = group_id G)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
        TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
      MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`]
        MODULE_DIMENSION_TRIVIAL) THEN
      ASM_REWRITE_TAC[FST; trivial_group] THEN
      MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p ==> q)`) THEN CONJ_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_SING] THEN ASM_MESON_TAC[GROUP_ID];
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `(Q1:num->bool) UNION t`] o
      check (fun th -> is_forall(concl th) &&
        fst(dest_var(fst(dest_forall(concl th)))) = "x" &&
        can (find_term (fun t -> t = `P:num->bool`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_UNION]; ALL_TAC] THEN
    REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(q:num) INSERT Q1` THEN
    ASM_SIMP_TAC[FINITE_INSERT; CARD_CLAUSES; INSERT_SUBSET] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(Q0:num->bool) SUBSET Q1` THEN SET_TAC[];
      UNDISCH_TAC `DISJOINT (Q1:num->bool) t` THEN
      UNDISCH_TAC `~((q:num) IN t)` THEN SET_TAC[];
      ASM_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC
     `module_dimension k (G:B group,e:A->B->B) - CARD(Q0:num->bool)`) THEN
    REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:num->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `Q:num->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      X_GEN_TAC `y:B` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]]);;

let MODULE_DIMENSION_SUBGROUP_GENERATED_SUBSET_TRIVIAL = prove
 (`!r G (e:A->B->B) s.
        field r /\ module r (G,e) /\ s SUBSET {group_id G}
        ==> module_dimension r (subgroup_generated G s,e) = 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `subgroup_generated G s = subgroup_generated G {group_id G:B}`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (SET_RULE
     `s SUBSET {a:B} ==> s = {} \/ s = {a}`)) THEN
    REWRITE_TAC[SUBGROUP_GENERATED_INSERT_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated G {group_id G:B},
                                 e:A->B->B)`] MODULE_DIMENSION_TRIVIAL) THEN
  REWRITE_TAC[FST] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_TRIVIAL] THEN
    MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN SET_TAC[];
    SIMP_TAC[]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_ZERO = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) c.
        profinite_group G top /\ discrete_group_module r G top M act /\
        c IN continuous_crossed_homomorphisms G top M act
        ==> (right_coset
              (subgroup_generated (FST(group_cochains G M 1))
                 (group_continuous_cocycles G top M act 1))
              (group_continuous_coboundaries G top M act 1)
              (RESTRICTION (group_tuples G 1) (\t. c(t 0))) =
             group_id(FST(group_continuous_cohomology G top M act 1)) <=>
             c IN principal_crossed_homomorphisms G M act)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
    THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `c:K->B`]
    CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
    GROUP_CONTINUOUS_COBOUNDARIES_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COBOUNDARIES_1 th]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `RESTRICTION (group_tuples G 1) (\t:num->K. (c:K->B)(t 0))`]
    GROUP_CONTINUOUS_COCYCLES_1) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EXISTS = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) y.
        profinite_group G top /\ discrete_group_module r G top M act /\
        y IN group_carrier(FST(group_continuous_cohomology G top M act 1))
        ==> ?c. c IN continuous_crossed_homomorphisms G top M act /\
                y = right_coset
                     (subgroup_generated (FST(group_cochains G M 1))
                        (group_continuous_cocycles G top M act 1))
                     (group_continuous_coboundaries G top M act 1)
                     (RESTRICTION (group_tuples G 1) (\t. c(t 0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1:num`]
    CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th; IN_ELIM_THM] o
      check (fun th' -> free_in `y:((num->K)->B)->bool` (concl th')))) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(num->K)->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `z:(num->K)->B`]
    GROUP_CONTINUOUS_COCYCLE_1_CROSSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `RESTRICTION (group_carrier G) (\g. (z:(num->K)->B)(\i:num. g))`
    THEN
  ASM_REWRITE_TAC[]);;

let SUBMODULE_GROUP_CONTINUOUS_COHOMOLOGY_1_PULLBACK_PRINCIPAL = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) (H:L group)
    (p:L->K).
        profinite_group G top /\ discrete_group_module r G top M act /\
        group_homomorphism (H,G) p
        ==> ?w. submodule r (group_continuous_cohomology G top M act 1) w /\
                !c. c IN continuous_crossed_homomorphisms G top M act
                    ==> (right_coset
                          (subgroup_generated (FST(group_cochains G M 1))
                             (group_continuous_cocycles G top M act 1))
                          (group_continuous_coboundaries G top M act 1)
                          (RESTRICTION (group_tuples G 1) (\t. c(t 0))) IN w <=>
                         ?m. m IN group_carrier(FST M) /\
                             !h. h IN group_carrier H
                                 ==> c(p h) =
                                     group_div (FST M) (act (p h) m) m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `H:L group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `p:L->K`] GROUP_MODULE_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `H:L group`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `M:B group#(A->B->B)`;
                 `\h:L. (act:K->B->B) (p h)`; `p:L->K`; `\x:B. x`; `1:num`]
    GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1:num`]
    GROUP_CONTINUOUS_COMPARISON) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `group_kernel
     (FST(group_continuous_cohomology G top (M:B group#(A->B->B))
            (act:K->B->B) 1),
      FST(group_cohomology (H:L group) M (\h:L. act((p:L->K) h)) 1))
     (group_compatible_cohomology_map H M (\h:L. act(p h)) 1 p (\x:B. x) o
      group_continuous_comparison G M act 1)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `FST(group_continuous_cohomology G top (M:B group#(A->B->B))
             (act:K->B->B) 1)`;
      `SND(group_continuous_cohomology G top (M:B group#(A->B->B))
             (act:K->B->B) 1)`;
      `FST(group_cohomology (H:L group) (M:B group#(A->B->B))
             (\h:L. (act:K->B->B)((p:L->K) h)) 1)`;
      `SND(group_cohomology (H:L group) (M:B group#(A->B->B))
             (\h:L. (act:K->B->B)((p:L->K) h)) 1)`;
      `group_compatible_cohomology_map H (M:B group#(A->B->B))
         (\h:L. (act:K->B->B)((p:L->K) h)) 1 p (\x:B. x) o
       group_continuous_comparison G M act 1`]
     SUBMODULE_GROUP_KERNEL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY;
      MODULE_GROUP_COHOMOLOGY] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `group_cohomology (G:K group) (M:B group#(A->B->B))
                  (act:K->B->B) 1` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:K->B` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
    THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `c:K->B`]
    CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `z = RESTRICTION (group_tuples G 1) (\t:num->K. (c:K->B)(t 0))`
    THEN
  SUBGOAL_THEN `(z:(num->K)->B) IN group_cocycles G (M:B group#(A->B->B))
    (act:K->B->B) 1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_continuous_cocycles; IN_INTER]; ALL_TAC] THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM; o_THM] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1:num`]
    CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (q <=> r) ==> (p /\ q <=> r)`) THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `z:(num->K)->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `H:L group`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `M:B group#(A->B->B)`;
                 `\h:L. (act:K->B->B) (p h)`; `p:L->K`; `\x:B. x`; `1:num`;
                 `z:(num->K)->B`]
    GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `H:L group`; `M:B group#(A->B->B)`;
                 `\h:L. (act:K->B->B) (p h)`; `1:num`]
    GROUP_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `H:L group`; `M:B group#(A->B->B)`;
                 `\h:L. (act:K->B->B)((p:L->K) h)`;
                 `group_compatible_cochain_map (H:L group) 1 (p:L->K)
                    (\x:B. x) z`]
    GROUP_COBOUNDARIES_1) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:L group`; `M:B group#(A->B->B)`;
                 `\h:L. (act:K->B->B)((p:L->K) h)`;
                 `group_compatible_cochain_map (H:L group) 1 (p:L->K)
                    (\x:B. x) z`]
    GROUP_COCYCLES_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier H
        ==> group_compatible_cochain_map (H:L group) 1 (p:L->K) (\x:B. x) z
              (\i:num. h) = (c:K->B)(p h)`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:L->K) h IN group_carrier G` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism] o check (fun th ->
          is_comb(concl th) &&
          fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism"
          && free_in `p:L->K` (concl th))) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "z" THEN
    REWRITE_TAC[group_compatible_cochain_map; RESTRICTION; IN_GROUP_TUPLES;
                o_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE; group_div;
              RESTRICTION_EXTENSION] THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[]);;

let GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_1_CLASS_ZERO = prove
 (`!r G (top:K topology) G' (top':L topology) (M:B group#(A->B->B))
    (act:K->B->B) (p:L->K) c.
        profinite_group G top /\ profinite_group G' top' /\
        discrete_group_module r G top M act /\
        group_homomorphism (G',G) p /\ continuous_map (top',top) p /\
        c IN continuous_crossed_homomorphisms G top M act /\
        group_continuous_compatible_cohomology_map G' top' M
          (\h. act(p h)) 1 p (\x. x)
          (right_coset
            (subgroup_generated (FST(group_cochains G M 1))
               (group_continuous_cocycles G top M act 1))
            (group_continuous_coboundaries G top M act 1)
            (RESTRICTION (group_tuples G 1) (\t. c(t 0)))) =
        group_id(FST(group_continuous_cohomology G' top' M
                       (\h. act(p h)) 1))
        ==> ?m. m IN group_carrier(FST M) /\
                !h. h IN group_carrier G'
                    ==> c(p h) = group_div (FST M) (act (p h) m) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `topological_group (G:K group) top /\
                topological_group (G':L group) top'` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `G':L group`;
                 `top':L topology`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `p:L->K`] DISCRETE_GROUP_MODULE_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module] o check (fun th ->
      free_in `top':L topology` (concl th))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `c:K->B`]
    CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    is_comb(lhs(concl th)) &&
    (let f,_ = strip_comb(lhs(concl th)) in is_const f &&
     fst(dest_const f) = "group_continuous_compatible_cohomology_map"))) THEN
  ABBREV_TAC `z = RESTRICTION (group_tuples G 1) (\t:num->K. (c:K->B)(t 0))`
    THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `G':L group`;
                 `top':L topology`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `\h:L. (act:K->B->B)(p h)`;
                 `p:L->K`; `\x:B. x`; `1:num`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(MP_TAC o SPEC `z:(num->K)->B` o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `G':L group`;
                 `top':L topology`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `\h:L. (act:K->B->B)(p h)`;
                 `p:L->K`; `\x:B. x`; `1:num`; `z:(num->K)->B`]
    GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `top':L topology`;
                 `M:B group#(A->B->B)`; `\h:L. (act:K->B->B)(p h)`; `1:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `right_coset
     (subgroup_generated (FST(group_cochains (G':L group)
        (M:B group#(A->B->B)) 1))
       (group_continuous_cocycles G' top' M (\h:L. (act:K->B->B)(p h)) 1))
     (group_continuous_coboundaries G' top' M (\h. act(p h)) 1)
     (group_compatible_cochain_map G' 1 p (\x:B. x) z) =
    group_id(FST(group_continuous_cohomology G' top' M
                   (\h. act((p:L->K) h)) 1))` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `top':L topology`;
                 `M:B group#(A->B->B)`; `\h:L. (act:K->B->B)(p h)`]
    GROUP_CONTINUOUS_COBOUNDARIES_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `M:B group#(A->B->B)`;
                 `\h:L. (act:K->B->B)(p h)`;
                 `group_compatible_cochain_map (G':L group) 1 (p:L->K)
                    (\x:B. x) z`]
    GROUP_COBOUNDARIES_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier G'
        ==> group_compatible_cochain_map (G':L group) 1 (p:L->K) (\x:B. x) z
              (\i:num. h) = (c:K->B)(p h)`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:L->K) h IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G',G) (p:L->K)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "z" THEN
    REWRITE_TAC[group_compatible_cochain_map; RESTRICTION; IN_GROUP_TUPLES;
                o_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `RESTRICTION (group_carrier G')
      (\h:L. group_compatible_cochain_map G' 1 (p:L->K) (\x:B. x) z
               (\i:num. h)) IN
    principal_crossed_homomorphisms G' (M:B group#(A->B->B))
      (\h. (act:K->B->B)(p h))` THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE; group_div;
              RESTRICTION_EXTENSION] THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Taylor-Wiles primes from a seed (B6b). A continuous crossed homomorphism  *)
(* of G_S and the representation factor through a finite Galois level        *)
(* (GALOIS_REP_CONTINUOUS_CROSSED_FINITE_LEVEL, by                           *)
(* PROFINITE_GROUP_LOCALLY_CONSTANT_UNIFORM); the density theorem gives q, a *)
(* Frobenius f and c0, j, i with s = c0 f^j c0^-1 and s^i = c0 f c0^-1 on    *)
(* that level, so s^(ij) = s there; then f fixes c0^-1(z), so q == 1 (mod    *)
(* p^n) (QBAR_CYCLOTOMIC_FROBENIUS), every Frobenius at q is conjugate to f  *)
(* on the level (GALOIS_REP_FROBENIUS_CONJUGATE) and is regular, and a       *)
(* coboundary on a decomposition group would make c a coboundary at s.       *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_CONTINUOUS_CROSSED_FINITE_LEVEL = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) S (R:C ring)
    (M:B group#(C->B->B)) (act:(A->A)->B->B) (c:(A->A)->B) s0.
   ring_char qb = 0 /\
   galois_extension(subfield_generated qb {},qb) I /\
   residual_galois_rep (subfield_generated qb {},qb) I k r /\
   module R M /\
   c IN continuous_crossed_homomorphisms
          (galois_group(subfield_generated qb {},
                        subfield_generated qb
                         (maximal_unramified_outside
                           (subfield_generated qb {},qb) I S)) I)
          (krull_topology(subfield_generated qb {},
                          subfield_generated qb
                           (maximal_unramified_outside
                             (subfield_generated qb {},qb) I S)) I)
          M act /\
   FINITE s0 /\ s0 SUBSET ring_carrier qb
   ==> ?e. e IN finite_galois_subfields
                  (subfield_generated qb {},qb) I /\
           s0 SUBSET e /\
           !g g'. g IN group_carrier
                       (galois_group(subfield_generated qb {},qb) I) /\
                  g' IN group_carrier
                       (galois_group(subfield_generated qb {},qb) I) /\
                  (!x. x IN e ==> g x = g' x)
                  ==> r g = r g' /\
                      c (\x. if x IN maximal_unramified_outside
                                     (subfield_generated qb {},qb) I S
                             then g x else x) =
                      c (\x. if x IN maximal_unramified_outside
                                     (subfield_generated qb {},qb) I S
                             then g' x else x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated qb {},
                  subfield_generated qb
                   (maximal_unramified_outside
                     (subfield_generated qb {},qb) I S)) (I:A->A)`;
    `krull_topology(subfield_generated qb {},
                    subfield_generated qb
                     (maximal_unramified_outside
                       (subfield_generated qb {},qb) I S)) (I:A->A)`;
    `M:B group#(C->B->B)`; `act:(A->A)->B->B`; `c:(A->A)->B`]
   IN_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:C ring`;
    `galois_group(subfield_generated qb {},
                  subfield_generated qb
                   (maximal_unramified_outside
                     (subfield_generated qb {},qb) I S)) (I:A->A)`;
    `krull_topology(subfield_generated qb {},
                    subfield_generated qb
                     (maximal_unramified_outside
                       (subfield_generated qb {},qb) I S)) (I:A->A)`;
    `M:B group#(C->B->B)`; `c:(A->A)->B`]
   PROFINITE_GROUP_LOCALLY_CONSTANT_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:(A->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `subfield_generated qb
      (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I S)`;
    `uu:(A->A)->bool`] OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `maximal_unramified_outside (subfield_generated qb {},qb) I S
    subfield_of (qb:A ring)`] o
   REWRITE_RULE[MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD (ASSUME
   `maximal_unramified_outside (subfield_generated qb {},qb) I S
    subfield_of (qb:A ring)`)]) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[residual_galois_rep;
    galois_rep_finite_level] o check (fun th -> can (find_term (fun t ->
      is_const t && fst(dest_const t) = "residual_galois_rep"))
      (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `s2:A->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `(s0 UNION s1 UNION s2):A->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `maximal_unramified_outside
                 (subfield_generated qb {},qb) I
                 (S:(A->bool)->bool)` THEN
    ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`; `S:(A->bool)->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:A->bool` THEN
  REWRITE_TAC[UNION_SUBSET] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`subfield_generated (qb:A ring) {}`;
      `qb:A ring`; `I:A->A`; `general_linear_group(k:K ring):(K^2^2)group`;
      `r:(A->A)->K^2^2`; `s2:A->bool`] GALOIS_REP_FIXED_SET_AGREE) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && free_in `g':A->A` (concl th))) THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
    check (fun th -> concl th = `(s2:A->bool) SUBSET e`)) THEN
  ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT1 o
    REWRITE_RULE[group_epimorphism; group_homomorphism] o CONJUNCT1) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `g':A->A` th) THEN MP_TAC(SPEC `g:A->A` th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term (fun t ->
    is_const t && fst(dest_const t) = "right_coset")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NORMAL_SUBGROUP_IN_RIGHT_COSET THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM] o
    check (fun th -> is_binary "SUBSET" (concl th) &&
                     rand(concl th) = `uu:(A->A)->bool`)) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM] o
    check (fun th -> let tm = concl th in
      is_binary "IN" tm && is_abs(lhand tm) && free_in `g':A->A` tm)) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSE_EQ th]) THEN
  SUBGOAL_THEN `(g:A->A) y = g' y` (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && free_in `g':A->A` (concl th) &&
    not(free_in `uu:(A->A)->bool` (concl th)))) THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
    check (fun th -> concl th = `(s1:A->bool) SUBSET e`)) THEN
  ASM_REWRITE_TAC[]]);;

let TAYLOR_WILES_PRIME_FROM_SEED = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) S p n (z:A)
    (c:(A->A)->((num->K)->num->K)->K) s T.
   ring_char qb = 0 /\
   galois_extension(subfield_generated qb {},qb) I /\
   field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
   prime p /\ ~(p = 2) /\
   FINITE S /\
   (!g. r g =
        r (\x. if x IN maximal_unramified_outside
                         (subfield_generated qb {},qb) I S
               then g x else x)) /\
   residual_galois_rep (subfield_generated qb {},qb) I k r /\
   group_homomorphism
    (galois_group(subfield_generated qb {},
                  subfield_generated qb
                   (maximal_unramified_outside
                     (subfield_generated qb {},qb) I S)) I,
     general_linear_group k) r /\
   group_homomorphism
    (galois_group(subfield_generated qb {},
                  subfield_generated qb
                   (maximal_unramified_outside
                     (subfield_generated qb {},qb) I S)) I,
     unit_group k)
    (\g. ring_of_int k (cyclotomic_character qb p g)) /\
   ~(n = 0) /\
   z IN maximal_unramified_outside (subfield_generated qb {},qb) I S /\
   ring_order qb z = p EXP n /\
   c IN continuous_crossed_homomorphisms
         (galois_group(subfield_generated qb {},
                       subfield_generated qb
                        (maximal_unramified_outside
                          (subfield_generated qb {},qb) I S)) I)
         (krull_topology(subfield_generated qb {},
                         subfield_generated qb
                          (maximal_unramified_outside
                            (subfield_generated qb {},qb) I S)) I)
         (dual_module k (trace_zero_module k (free_module k {i | i < 2})))
         (hom_module_action
            (galois_group(subfield_generated qb {},
                          subfield_generated qb
                           (maximal_unramified_outside
                             (subfield_generated qb {},qb) I S)) I)
            (trace_zero_module k (free_module k {i | i < 2}))
            (hom_module_action
               (galois_group(subfield_generated qb {},
                             subfield_generated qb
                              (maximal_unramified_outside
                                (subfield_generated qb {},qb) I S))
                             I)
               (free_module k {i | i < 2})
               (matrix_action k r) (matrix_action k r))
            (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g)))) /\
   s IN group_carrier
         (galois_group(subfield_generated qb {},
                       subfield_generated qb
                        (maximal_unramified_outside
                          (subfield_generated qb {},qb) I S)) I) /\
   s z = z /\
   (?x y. x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = y) /\
          ring_matrix_trace k (r s) = ring_add k x y /\
          ring_matrix_det k (r s) = ring_mul k x y) /\
   (!m. m IN group_carrier(FST(dual_module k
              (trace_zero_module k (free_module k {i | i < 2}))))
        ==> ~(c s =
              group_div
               (FST(dual_module k
                 (trace_zero_module k (free_module k {i | i < 2}))))
               (hom_module_action
                  (galois_group(subfield_generated qb {},
                                subfield_generated qb
                                 (maximal_unramified_outside
                                   (subfield_generated qb {},qb) I S))
                                I)
                  (trace_zero_module k (free_module k {i | i < 2}))
                  (hom_module_action
                     (galois_group(subfield_generated qb {},
                                   subfield_generated qb
                                    (maximal_unramified_outside
                                      (subfield_generated qb {},qb)
                                      I S)) I)
                     (free_module k {i | i < 2})
                     (matrix_action k r) (matrix_action k r))
                  (\g. ring_mul k
                         (ring_of_int k (cyclotomic_character qb p g))) s m)
               m)) /\
   FINITE T
   ==> ?q. prime q /\ ~(q IN T) /\ (q == 1) (mod (p EXP n)) /\
           ~(ideal_generated
               (ring_of_integers(subfield_generated qb {}))
               {ring_of_num qb q} IN S) /\
           galois_rep_unramified_at
             (subfield_generated qb {},qb) I
             (general_linear_group k) r q /\
           (!v m f. valuation_lies_over qb (v,m) q /\
                    is_frobenius_at
                      (subfield_generated qb {},qb) I (v,m) q f
                    ==> ?x y. x IN ring_carrier k /\
                              y IN ring_carrier k /\ ~(x = y) /\
                              ring_matrix_trace k (r f) = ring_add k x y /\
                              ring_matrix_det k (r f) = ring_mul k x y) /\
           (!v m mm.
              valuation_lies_over qb (v,m) q /\
              mm IN group_carrier(FST(dual_module k
                      (trace_zero_module k (free_module k {i | i < 2}))))
              ==> ?d. d IN group_carrier
                            (decomposition_group
                              (subfield_generated qb {},qb) I
                              (m INTER ring_carrier(ring_of_integers qb))) /\
                      ~(c (\x. if x IN maximal_unramified_outside
                                         (subfield_generated qb {},
                                          qb) I S
                               then d x else x) =
                        group_div
                         (FST(dual_module k
                           (trace_zero_module k
                             (free_module k {i | i < 2}))))
                         (hom_module_action
                            (galois_group(subfield_generated qb {},
                                          subfield_generated qb
                                           (maximal_unramified_outside
                                             (subfield_generated qb
                                               {},qb) I S)) I)
                            (trace_zero_module k (free_module k {i | i < 2}))
                            (hom_module_action
                               (galois_group
                                  (subfield_generated qb {},
                                   subfield_generated qb
                                    (maximal_unramified_outside
                                      (subfield_generated qb {},qb)
                                      I S)) I)
                               (free_module k {i | i < 2})
                               (matrix_action k r) (matrix_action k r))
                            (\g. ring_mul k
                                   (ring_of_int k
                                     (cyclotomic_character qb p g)))
                            (\x. if x IN maximal_unramified_outside
                                           (subfield_generated qb {},
                                            qb) I S
                                 then d x else x) mm)
                         mm))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (fun th ->
    let t = concl th in is_forall t &&
    (let b = snd(dest_forall t) in
     is_eq b && is_comb(rhs b) && is_abs(rand(rhs b))))) THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?s':A->A. s' IN group_carrier(galois_group(subfield_generated
    (qb:A ring) {},qb) (I:A->A)) /\
    (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
    {},qb) I (S:(A->bool)->bool) then s' x else x) = s`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      is_comb(lhs(concl th)) &&
      fst(dest_const(rator(rator(lhs(concl th))))) = "IMAGE")) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[residual_galois_rep] o check (fun th -> can (find_term
      (fun t -> is_const t && fst(dest_const t) = "residual_galois_rep"))
      (concl th))) THEN
  MP_TAC(BETA_RULE(ISPECL [`k:K ring`;
    `galois_group(subfield_generated (qb:A ring) {},subfield_generated
    qb (maximal_unramified_outside (subfield_generated qb {},qb) I
    (S:(A->bool)->bool))) (I:A->A)`; `r:(A->A)->K^2^2`;
    `(\g:A->A. ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p g))`]
    GROUP_MODULE_DUAL_TRACE_ZERO_TWIST)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
    `S:(A->bool)->bool`; `k:K ring`;
      `dual_module (k:K ring) (trace_zero_module k (free_module k {i:num | i <
      2}))`; `hom_module_action (galois_group(subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
      (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
      (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g)))`;
    `c:(A->A)->((num->K)->num->K)->K`; `{z:A}`]
    GALOIS_REP_CONTINUOUS_CROSSED_FINITE_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; EMPTY_SUBSET] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module] o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_module")) (concl th))) THEN
      SIMP_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "subfield_of")) (concl th))) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`qb:A ring`; `e:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `e:A->bool`; `s':A->A`;
   `(p:num) INSERT (T' UNION
      {t | prime t /\
           ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
             {})) {ring_of_num qb t} IN S})`]
   FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ_UNCOND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_UNION] THEN
    MATCH_MP_TAC FINITE_PRIMES_IDEAL_GENERATED_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; IN_UNION; IN_ELIM_THM; LEFT_IMP_EXISTS_THM;
              TAUT `~(a \/ b) <=> ~a /\ ~b`] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                       `c0:A->A`; `j:num`] THEN
  STRIP_TAC THEN EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(f:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},qb) (I:A->A))` ASSUME_TAC THENL
   [UNDISCH_TAC `is_frobenius_at (subfield_generated (qb:A ring) {},qb)
     I (v,m) q (f:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th ->
    let th1 = REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
               (CONJUNCT1(REWRITE_RULE[group_homomorphism] th)) in
    MAP_EVERY (fun (s,t) -> LABEL_TAC s (BETA_RULE t))
     ["rhoin",th1; "rhomul",MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      "rhoinv",MATCH_MP GROUP_HOMOMORPHISM_INV th;
      "rhopow",MATCH_MP GROUP_HOMOMORPHISM_POW th]) o
    check (fun th -> free_in `e:A->bool` (concl th) &&
                     can (MATCH_MP GROUP_HOMOMORPHISM_MUL) th)) THEN
  FIRST_ASSUM((fun th ->
    let th1 = REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
               (CONJUNCT1(REWRITE_RULE[group_homomorphism] th)) in
    MAP_EVERY (fun (s,t) -> LABEL_TAC s (BETA_RULE t))
     ["resin",th1; "resmul",MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      "resinv",MATCH_MP GROUP_HOMOMORPHISM_INV th;
      "respow",MATCH_MP GROUP_HOMOMORPHISM_POW th]) o
    check (fun th -> let t = rand(concl th) in
                     is_abs t && is_abs(body t) &&
                     not(free_in `e:A->bool` (concl th)) &&
                     can (MATCH_MP GROUP_HOMOMORPHISM_MUL) th)) THEN
  SUBGOAL_THEN
   `(\x:A. if x IN e then s' x else x) =
     group_conjugation (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb e) (I:A->A)) ((\x:A. if x IN e then c0 x else x))
     (group_pow (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb e) (I:A->A)) ((\x:A. if x IN e then f x else x))
     j) /\
    group_pow (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb e) (I:A->A)) ((\x:A. if x IN e then s' x else
      x)) i = group_conjugation (galois_group(subfield_generated (qb:A ring)
      {},subfield_generated qb e) (I:A->A)) ((\x:A. if x IN e then c0 x
      else x)) ((\x:A. if x IN e then f x else x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "fa") (LABEL_TAC "fb")) THENL
   [CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(\x:A. if x IN e then (group_conjugation
         (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
         c0 (group_pow (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) f j)) x else x)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[group_conjugation; GROUP_MUL; GROUP_INV; GROUP_POW]];
      TRANS_TAC EQ_TRANS `(\x:A. if x IN e then (group_pow
        (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
        s' i) x else x)` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(\x:A. if x IN e then (group_conjugation
        (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
        c0 f) x else x)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[group_conjugation; GROUP_MUL; GROUP_INV; GROUP_POW]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:A. if x IN e then (group_pow
    (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) s' (i
    * j)) x else x) = (\x:A. if x IN e then s' x else x)` (LABEL_TAC "fij")
    THENL
   [USE_THEN "rhopow" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},subfield_generated qb e) (I:A->A)`;
      `(\x:A. if x IN e then c0 x else x)`; `(\x:A. if x IN e then f x else x)`;
      `i:num`; `j:num`]
      GROUP_POW_CONJUGATION_POW_FIXED) THEN
    USE_THEN "fa" (fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN e /\ z IN ring_carrier qb /\ e subfield_of qb`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[SING_SUBSET; EMPTY_SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "maximal_unramified_outside")) (concl th) &&
          can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "subfield_of")) (concl th))) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `e IN finite_galois_subfields(subfield_generated (qb:A ring)
        {},qb) (I:A->A)` THEN
      SIMP_TAC[finite_galois_subfields; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier qb /\ ring_pow qb x p = ring_1 qb
          ==> x IN maximal_unramified_outside (subfield_generated (qb:A ring)
            {},qb) I (S:(A->bool)->bool) /\ x IN e`
  (LABEL_TAC "ru") THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `z:A`; `p EXP n`]
      ROOTS_OF_UNITY_RING_ORDER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; EXP_EQ_0; PRIME_IMP_NZ] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A` o GEN_REWRITE_RULE I [EXTENSION] o
      CONJUNCT1) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `p EXP n = p * p EXP (n - 1)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN
        ASM_ARITH_TAC;
        ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE]];
      DISCH_THEN(X_CHOOSE_THEN `jj:num` (SUBST1_TAC o CONJUNCT1)) THEN
      CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN
      ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g g'. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
     {},qb) (I:A->A)) /\
     g' IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\
           (\x:A. if x IN e then g x else x) =
             (\x:A. if x IN e then g' x else x)
           ==> r g = r g' /\
               (c:(A->A)->((num->K)->num->K)->K) ((\x. if x IN
                 maximal_unramified_outside (subfield_generated (qb:A ring)
                 {},qb) I (S:(A->bool)->bool) then g x else x)) =
                 c ((\x. if x IN maximal_unramified_outside (subfield_generated
                 (qb:A ring) {},qb) I (S:(A->bool)->bool) then g' x
                 else x)) /\
               hom_module_action (galois_group(subfield_generated (qb:A ring)
                 {},subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
                 (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num |
                 i < 2})) (hom_module_action (galois_group(subfield_generated
                 (qb:A ring) {},subfield_generated qb
                 (maximal_unramified_outside (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
                 ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                 (matrix_action k r)) (\g. ring_mul k (ring_of_int k
                 (cyclotomic_character qb p g))) ((\x. if x IN
                 maximal_unramified_outside (subfield_generated (qb:A ring)
                 {},qb) I (S:(A->bool)->bool) then g x else x)) =
                 hom_module_action (galois_group(subfield_generated (qb:A ring)
                 {},subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
                 (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num |
                 i < 2})) (hom_module_action (galois_group(subfield_generated
                 (qb:A ring) {},subfield_generated qb
                 (maximal_unramified_outside (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
                 ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                 (matrix_action k r)) (\g. ring_mul k (ring_of_int k
                 (cyclotomic_character qb p g))) ((\x. if x IN
                 maximal_unramified_outside (subfield_generated (qb:A ring)
                 {},qb) I (S:(A->bool)->bool) then g' x else x))`
  (LABEL_TAC "ag") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x:A. x IN e ==> (g:A->A) x = g' x` ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      UNDISCH_TAC `(\x:A. if x IN e then g x else x) =
        (\x:A. if x IN e then g' x else x)` THEN REWRITE_TAC[FUN_EQ_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`g:A->A`; `g':A->A`] o
      check (fun th -> is_forall(concl th) &&
        fst(dest_var(fst(dest_forall(concl th)))) = "g" &&
        free_in `c:(A->A)->((num->K)->num->K)->K` (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL [`k:K ring`;
      `galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)`; `r:(A->A)->K^2^2`;
      `(\g:A->A. ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p
      g))`]
      DUAL_TRACE_ZERO_TWIST_ACTION_EQ)) THEN
    USE_THEN "resin" (fun th -> ASM_SIMP_TAC[th]) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CYCLOTOMIC_CHARACTER_AGREE THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "ru" (MP_TAC o SPEC `x:A`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:A. if x IN e then (group_pow (galois_group(subfield_generated (qb:A
     ring) {},qb) (I:A->A)) s' i) x else x) =
     (\x:A. if x IN e then (group_conjugation (galois_group(subfield_generated
     (qb:A ring) {},qb) (I:A->A)) c0 f) x else x)`
  (LABEL_TAC "fb0") THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a u. a IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ u IN group_carrier(galois_group(subfield_generated
     (qb:A ring) {},qb) (I:A->A))
          ==> (\x:A. if x IN e then (group_conjugation
            (galois_group(subfield_generated (qb:A ring) {},qb)
            (I:A->A)) a u) x else x) =
              group_conjugation (galois_group(subfield_generated (qb:A ring)
                {},subfield_generated qb e) (I:A->A)) ((\x:A. if x IN e
                then a x else x)) ((\x:A. if x IN e then u x else x))`
  (LABEL_TAC "rhoconj") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_conjugation] THEN
    USE_THEN "rhomul" (fun mul -> USE_THEN "rhoinv" (fun inv ->
      ASM_SIMP_TAC[mul; inv; GROUP_MUL; GROUP_INV]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a u. a IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ u IN group_carrier(galois_group(subfield_generated
     (qb:A ring) {},qb) (I:A->A))
          ==> (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
            ring) {},qb) I (S:(A->bool)->bool) then (group_conjugation
            (galois_group(subfield_generated (qb:A ring) {},qb)
            (I:A->A)) a u) x else x) =
              group_mul (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
                (I:A->A)) (group_mul (galois_group(subfield_generated (qb:A
                ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) ((\x. if x IN
                maximal_unramified_outside (subfield_generated (qb:A ring)
                {},qb) I (S:(A->bool)->bool) then a x else x)) ((\x. if
                x IN maximal_unramified_outside (subfield_generated (qb:A ring)
                {},qb) I (S:(A->bool)->bool) then u x else x)))
                        (group_inv (galois_group(subfield_generated (qb:A ring)
                          {},subfield_generated qb
                          (maximal_unramified_outside (subfield_generated qb
                          {},qb) I (S:(A->bool)->bool))) (I:A->A))
                          ((\x. if x IN maximal_unramified_outside
                          (subfield_generated (qb:A ring) {},qb) I
                          (S:(A->bool)->bool) then a x else x)))`
  (LABEL_TAC "resconj") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_conjugation] THEN
    USE_THEN "resmul" (fun mul -> USE_THEN "resinv" (fun inv ->
      USE_THEN "resin" (fun rin ->
      ASM_SIMP_TAC[mul; inv; rin; GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC])));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:(A->A)->((num->K)->num->K)->K) IN
    crossed_homomorphisms (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (dual_module (k:K
      ring) (trace_zero_module k (free_module k {i:num | i < 2})))
      (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module
      (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
      (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g))))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t ->
      is_const t && fst(dest_const t) = "continuous_crossed_homomorphisms"))
      (concl th))) THEN
    SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb) I
      (general_linear_group k:(K^2^2)group) (r:(A->A)->K^2^2) q /\
    galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb) I
      (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb e) (I:A->A))
      (\f x:A. if x IN e then f x else x) q`
  (CONJUNCTS_THEN2 (LABEL_TAC "unr") (LABEL_TAC "unrrho")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_FIXED_SUBFIELD THEN
    EXISTS_TAC `e:A->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:A->A` THEN STRIP_TAC THENL
     [TRANS_TAC EQ_TRANS `(r:(A->A)->K^2^2) I` THEN CONJ_TAC THENL
       [USE_THEN "ag" (MP_TAC o SPECL [`g:A->A`; `I:A->A`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [MP_TAC(ISPEC `galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)` GROUP_ID) THEN
            REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)];
            REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:A` THEN
            COND_CASES_TAC THEN ASM_SIMP_TAC[]];
          SIMP_TAC[]];
        FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
          GEN_REWRITE_RULE I [group_homomorphism] o
          check (fun th -> rand(concl th) = `r:(A->A)->K^2^2` &&
            not(can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "maximal_unramified_outside"))
              (concl th)))) THEN
        REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]];
      BETA_TAC THEN REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
      REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:A` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "unr" (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `(s':A->A) z = z` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o C AP_THM `z:A` o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `s:A->A`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) s' i (z:A) = z` ASSUME_TAC THENL
   [SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; GALOIS_GROUP; I_THM; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_conjugation (galois_group(subfield_generated (qb:A ring)
    {},qb) (I:A->A)) c0 f (z:A) = z` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(z:A) IN e`) o
      check (fun th -> is_forall(concl th) &&
        free_in `c0:A->A` (concl th) && not(free_in `j:num` (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c0:A->A) permutes ring_carrier qb /\ ring_automorphism qb c0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c0:A->A) IN group_carrier(galois_group(subfield_generated
     (qb:A ring) {},qb) (I:A->A))` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) (inverse c0 z) = inverse c0 (z:A)` ASSUME_TAC THENL
   [UNDISCH_TAC `group_conjugation (galois_group(subfield_generated (qb:A ring)
     {},qb) (I:A->A)) c0 f (z:A) = z` THEN
    REWRITE_TAC[group_conjugation; GALOIS_GROUP; o_THM] THEN
    DISCH_THEN(MP_TAC o AP_TERM `inverse (c0:A->A)`) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSES th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(qb,qb) (inverse(c0:A->A))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
    MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A)`; `c0:A->A`] GROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM;
      ring_automorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_order qb (inverse (c0:A->A) (z:A)) = p EXP n /\
    inverse c0 z IN ring_carrier qb`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`inverse(c0:A->A)`; `qb:A ring`; `qb:A ring`; `z:A`]
      RING_ORDER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_monomorphism])
      THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `q:num`;
                 `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `p EXP n`;
                 `inverse (c0:A->A) (z:A)`; `f:A->A`]
    QBAR_CYCLOTOMIC_FROBENIUS) THEN
  ASM_SIMP_TAC[PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME] THEN
  DISCH_THEN(MP_TAC o SPEC `inverse (c0:A->A) (z:A)` o CONJUNCT1) THEN
  MP_TAC(ISPECL [`qb:A ring`; `inverse (c0:A->A) (z:A)`]
    RING_POW_RING_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [GSYM(MATCH_MP RING_POW_1
     (ASSUME `inverse (c0:A->A) (z:A) IN ring_carrier qb`))] THEN
  ASM_SIMP_TAC[RING_POW_EQ_GEN; EXP_EQ_0; PRIME_IMP_NZ];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_conj(rand(concl th)))) THEN
  ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`v':A->bool`; `m':A->bool`; `f':A->A`] THEN
      STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "rgq" o check (fun th ->
    can (MATCH_MP GROUP_HOMOMORPHISM_MUL) th &&
    rand(concl th) = `r:(A->A)->K^2^2` &&
    not(can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "maximal_unramified_outside")) (concl th)))) THEN
  SUBGOAL_THEN `(r:(A->A)->K^2^2) s = r s'` SUBST_ALL_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `s:A->A`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:(A->A)->K^2^2) s' IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [USE_THEN "rgq" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (general_linear_group k) ((r:(A->A)->K^2^2) s') (i * j) = r s'`
  ASSUME_TAC THENL
   [USE_THEN "rgq" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
    USE_THEN "ag" (MP_TAC o SPECL [`group_pow (galois_group(subfield_generated
      (qb:A ring) {},qb) (I:A->A)) s' (i * j)`; `s':A->A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `(r:(A->A)->K^2^2) s'`; `x:K`; `y:K`; `i:num`;
                 `j:num`] GENERAL_LINEAR_GROUP_REGULAR_POW_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ring_pow k (x:K) i`; `ring_pow k (y:K) i`] THEN
  ASM_SIMP_TAC[RING_POW] THEN
  SUBGOAL_THEN
   `ring_matrix_trace k ((r:(A->A)->K^2^2) f') = ring_matrix_trace k (r f) /\
    ring_matrix_det k (r f') = ring_matrix_det k (r f)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MP_TAC(ISPECL [`qb:A ring`; `general_linear_group(k:K ring):(K^2^2)group`;
                   `r:(A->A)->K^2^2`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `v':A->bool`; `m':A->bool`; `f:A->A`; `f':A->A`]
      GALOIS_REP_FROBENIUS_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`;
      `galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)`;
      `r:(A->A)->K^2^2`; `t:A->A`; `f:A->A`]
      GENERAL_LINEAR_GROUP_HOMOMORPHISM_CONJUGATE_TRACE_DET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GALOIS_GROUP; o_ASSOC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace k ((r:(A->A)->K^2^2) f) =
    ring_matrix_trace k (group_pow (general_linear_group k) (r s') i) /\
    ring_matrix_det k (r f) =
    ring_matrix_det k (group_pow (general_linear_group k) (r s') i)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [USE_THEN "ag" (MP_TAC o SPECL
     [`group_pow (galois_group(subfield_generated (qb:A ring) {},qb)
       (I:A->A)) s' i`; `group_conjugation (galois_group(subfield_generated
       (qb:A ring) {},qb) (I:A->A)) c0 f`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW; GROUP_CONJUGATION];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    USE_THEN "rgq" (fun th -> REWRITE_TAC[GSYM(MP (SPECL
      [`s':A->A`; `i:num`] (MATCH_MP GROUP_HOMOMORPHISM_POW th))
      (ASSUME `(s':A->A) IN group_carrier(galois_group(subfield_generated (qb:A
        ring) {},qb) (I:A->A))`))]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`;
      `galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)`;
      `r:(A->A)->K^2^2`; `c0:A->A`; `f:A->A`]
      GENERAL_LINEAR_GROUP_HOMOMORPHISM_CONJUGATE_TRACE_DET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_conjugation; GALOIS_GROUP; o_ASSOC] THEN SIMP_TAC[];
    ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`v':A->bool`; `m':A->bool`;
                       `mm:((num->K)->num->K)->K`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "cob" o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v':A->bool`; `m':A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f':A->A`) THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v':A->bool`; `m':A->bool`; `q:num`;
                 `f':A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f':A->A) IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},qb) (I:A->A))` ASSUME_TAC THENL
   [UNDISCH_TAC `is_frobenius_at (subfield_generated (qb:A ring) {},qb)
     I (v',m') q (f':A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`;
    `galois_group(subfield_generated (qb:A ring) {},subfield_generated
    qb e) (I:A->A)`; `\f x:A. if x IN e then f x else x`;
                 `q:num`; `v:A->bool`; `m:A->bool`; `v':A->bool`;
                 `m':A->bool`; `f:A->A`; `f':A->A`]
    GALOIS_REP_FROBENIUS_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o BETA_RULE))) THEN
  SUBGOAL_THEN
   `(\x:A. if x IN e then f' x else x) =
     (\x:A. if x IN e then (group_conjugation (galois_group(subfield_generated
     (qb:A ring) {},qb) (I:A->A)) (group_mul
     (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) t
     (group_inv (galois_group(subfield_generated (qb:A ring) {},qb)
     (I:A->A)) c0)) (group_pow (galois_group(subfield_generated (qb:A ring)
     {},qb) (I:A->A)) s' i)) x else x)`
  (LABEL_TAC "fconj") THENL
   [TRANS_TAC EQ_TRANS `(\x:A. if x IN e then (group_conjugation
     (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) t f)
     x else x)` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[group_conjugation; GALOIS_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_conjugation (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) t f =
      group_conjugation (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_mul (galois_group(subfield_generated (qb:A
        ring) {},qb) (I:A->A)) t (group_inv
        (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
        c0)) (group_conjugation (galois_group(subfield_generated (qb:A ring)
        {},qb) (I:A->A)) c0 f)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_CONJUGATION_CONJUGATION; GROUP_MUL; GROUP_INV] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_INV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    USE_THEN "rhoconj" (fun th ->
      ASM_SIMP_TAC[th; GROUP_MUL; GROUP_INV; GROUP_POW; GROUP_CONJUGATION]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:(A->A)->((num->K)->num->K)->K)
      ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
        {},qb) I (S:(A->bool)->bool) then (group_conjugation
        (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
        (group_mul (galois_group(subfield_generated (qb:A ring) {},qb)
        (I:A->A)) t (group_inv (galois_group(subfield_generated (qb:A ring)
        {},qb) (I:A->A)) c0)) (group_pow
        (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
        s' i)) x else x)) =
    group_div (FST(dual_module (k:K ring) (trace_zero_module k (free_module k
      {i:num | i < 2}))))
      (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
        (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int k
        (cyclotomic_character qb p g))) ((\x. if x IN maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)
        then (group_conjugation (galois_group(subfield_generated (qb:A ring)
        {},qb) (I:A->A)) (group_mul (galois_group(subfield_generated
        (qb:A ring) {},qb) (I:A->A)) t (group_inv
        (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
        c0)) (group_pow (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) s' i)) x else x)) mm) mm`
  MP_TAC THENL
   [USE_THEN "ag" (MP_TAC o SPECL
     [`f':A->A`; `group_conjugation (galois_group(subfield_generated (qb:A ring)
       {},qb) (I:A->A)) (group_mul (galois_group(subfield_generated
       (qb:A ring) {},qb) (I:A->A)) t (group_inv
       (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
       c0)) (group_pow (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) s' i)`]) THEN
    ANTS_TAC THENL
     [USE_THEN "fconj" (fun th -> ASM_SIMP_TAC[th; GROUP_CONJUGATION;
        GROUP_MUL; GROUP_INV; GROUP_POW]);
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
    USE_THEN "cob" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "resconj" (fun th ->
    ASM_SIMP_TAC[th; GROUP_MUL; GROUP_INV; GROUP_POW]) THEN
  USE_THEN "respow" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((group_mul (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) ((\x. if x IN
     maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     I (S:(A->bool)->bool) then t x else x)) (group_inv
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated qb {},qb) I
     (S:(A->bool)->bool))) (I:A->A)) ((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     c0 x else x))))) IN group_carrier(galois_group(subfield_generated (qb:A
     ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) /\
     group_pow (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) s i IN
     group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "resin" (fun th ->
      ASM_SIMP_TAC[th; GROUP_MUL; GROUP_INV; GROUP_POW]);
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_module")) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
    check (fun th -> is_comb(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "crossed_homomorphisms")) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "continuous_crossed_homomorphisms"))
        (concl th)))) THEN
  SUBGOAL_THEN
   `?m1. m1 IN group_carrier(FST(dual_module (k:K ring) (trace_zero_module k
     (free_module k {i:num | i < 2})))) /\
         (c:(A->A)->((num->K)->num->K)->K) (group_pow
           (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
           (I:A->A)) s i) =
         group_div (FST(dual_module (k:K ring) (trace_zero_module k (free_module
           k {i:num | i < 2})))) (hom_module_action
           (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
           (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num | i <
           2})) (hom_module_action (galois_group(subfield_generated (qb:A ring)
           {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
           (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
           (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int
           k (cyclotomic_character qb p g))) (group_pow
           (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
           (I:A->A)) s i) m1) m1`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `hom_module_action (galois_group(subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
     (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
     (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
     ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
     r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g)))
     (group_inv (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) ((group_mul
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated qb {},qb) I
     (S:(A->bool)->bool))) (I:A->A)) ((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     t x else x)) (group_inv (galois_group(subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
     ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
     {},qb) I (S:(A->bool)->bool) then c0 x else x))))))
      (group_mul (FST(dual_module (k:K ring) (trace_zero_module k (free_module k
        {i:num | i < 2})))) mm ((c:(A->A)->((num->K)->num->K)->K) ((group_mul
        (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
        {},qb) I (S:(A->bool)->bool) then t x else x)) (group_inv
        (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
        {},qb) I (S:(A->bool)->bool) then c0 x else x)))))))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      MATCH_MP_TAC CROSSED_HOMOMORPHISM_COBOUNDARY_CONJUGATE THEN
      EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
    `galois_group(subfield_generated (qb:A ring) {},subfield_generated
    qb (maximal_unramified_outside (subfield_generated qb {},qb) I
    (S:(A->bool)->bool))) (I:A->A)`;
    `dual_module (k:K ring) (trace_zero_module k (free_module k {i:num | i <
    2}))`; `hom_module_action (galois_group(subfield_generated (qb:A ring)
    {},subfield_generated qb (maximal_unramified_outside
    (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
    (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
    (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K ring)
    {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
    (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g)))`;
                 `c:(A->A)->((num->K)->num->K)->K`;
                   `group_pow (galois_group(subfield_generated (qb:A ring)
                   {},subfield_generated qb (maximal_unramified_outside
                   (subfield_generated qb {},qb) I
                   (S:(A->bool)->bool))) (I:A->A)) s i`;
                 `m1:((num->K)->num->K)->K`]
    CROSSED_HOMOMORPHISM_COBOUNDARY_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
  SUBGOAL_THEN
   `(c:(A->A)->((num->K)->num->K)->K) (group_pow
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated qb {},qb) I
     (S:(A->bool)->bool))) (I:A->A)) s (i * j)) = c s /\
    hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module
      (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
      (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g)))
      (group_pow (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) s (i * j)) =
      hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module
      (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
      (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g))) s`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `s:A->A`)) THEN
    USE_THEN "respow" (fun th ->
      SIMP_TAC[GSYM th; ASSUME `(s':A->A) IN
        group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))`]) THEN
    USE_THEN "ag" (MP_TAC o SPECL [`group_pow (galois_group(subfield_generated
      (qb:A ring) {},qb) (I:A->A)) s' (i * j)`; `s':A->A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m1:((num->K)->num->K)->K` o
    check (fun th -> is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "m" &&
      free_in `s:A->A` (concl th))) THEN
  ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Inflation from G_{S'} to G_S (B7). Inertia at a prime outside S fixes K_S *)
(* (QBAR_INERTIA_GROUP_FIXES_MAXIMAL_UNRAMIFIED); a finite Galois e is       *)
(* unramified at a prime if the inertia at one place over it fixes e         *)
(* (QBAR_SUBFIELD_UNRAMIFIED_OF_INERTIA); the level of a continuous crossed  *)
(* homomorphism of G_S can be taken inside K_S                               *)
(* (GALOIS_CONTINUOUS_CROSSED_FINITE_LEVEL_UNRAMIFIED). For the kernel N0 of *)
(* c o res_{S'} on Gal(Qbar/K_S), the fixed field of its image in Gal(e/Q)   *)
(* is finite Galois and unramified outside S, so lies in K_S, and c o        *)
(* res_{S'} kills every element fixing it                                    *)
(* (CROSSED_HOMOMORPHISM_UNRAMIFIED_OUTSIDE_INFLATION_FIELD). Choosing lifts *)
(* along res_S gives c0; it is continuous because that field is generated by *)
(* finitely many elements                                                    *)
(* (CONTINUOUS_CROSSED_HOMOMORPHISM_INFLATION_UNRAMIFIED_OUTSIDE).           *)
(* ------------------------------------------------------------------------- *)

let QBAR_INERTIA_GROUP_FIXES_MAXIMAL_UNRAMIFIED = prove
 (`!(qb:A ring) S q v m g.
        ring_char qb = 0 /\
        galois_extension(subfield_generated (qb:A ring) {},qb) I /\
        prime q /\
        ~(ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
          {})) {ring_of_num qb q} IN S) /\
        valuation_lies_over qb (v,m) q /\
        g IN group_carrier
              (inertia_group(subfield_generated (qb:A ring) {},qb) I
                (subring_generated qb v) m)
        ==> (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
          ring) {},qb) I (S:(A->bool)->bool) then g x else x) = I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`;
    `galois_group(subfield_generated (qb:A ring) {},subfield_generated
    qb (maximal_unramified_outside (subfield_generated qb {},qb) I
    (S:(A->bool)->bool))) (I:A->A)`; `S:(A->bool)->bool`; `\g:A->A. g`;
                 `q:num`] GALOIS_REP_INFLATION_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; galois_rep_unramified_at] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `g:A->A`]) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]);;

let GALOIS_CONTINUOUS_CROSSED_FINITE_LEVEL_UNRAMIFIED = prove
 (`!(qb:A ring) S (R:C ring) (M:B group#(C->B->B)) (act:(A->A)->B->B)
    (c:(A->A)->B) s0.
   ring_char qb = 0 /\
   galois_extension(subfield_generated qb {},qb) I /\
   module R M /\
   c IN continuous_crossed_homomorphisms
          (galois_group(subfield_generated qb {},
                        subfield_generated qb
                         (maximal_unramified_outside
                           (subfield_generated qb {},qb) I S)) I)
          (krull_topology(subfield_generated qb {},
                          subfield_generated qb
                           (maximal_unramified_outside
                             (subfield_generated qb {},qb) I S)) I)
          M act /\
   FINITE s0 /\
   s0 SUBSET maximal_unramified_outside
               (subfield_generated qb {},qb) I S
   ==> ?e. e IN finite_galois_subfields
                  (subfield_generated qb {},qb) I /\
           unramified_outside (subfield_generated qb {},qb) I S e /\
           e SUBSET maximal_unramified_outside
                      (subfield_generated qb {},qb) I S /\
           s0 SUBSET e /\
           !g g'. g IN group_carrier
                       (galois_group(subfield_generated qb {},qb) I) /\
                  g' IN group_carrier
                       (galois_group(subfield_generated qb {},qb) I) /\
                  (!x. x IN e ==> g x = g' x)
                  ==> c (\x. if x IN maximal_unramified_outside
                                     (subfield_generated qb {},qb) I S
                             then g x else x) =
                      c (\x. if x IN maximal_unramified_outside
                                     (subfield_generated qb {},qb) I S
                             then g' x else x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated qb {},
                  subfield_generated qb
                   (maximal_unramified_outside
                     (subfield_generated qb {},qb) I S)) (I:A->A)`;
    `krull_topology(subfield_generated qb {},
                    subfield_generated qb
                     (maximal_unramified_outside
                       (subfield_generated qb {},qb) I S)) (I:A->A)`;
    `M:B group#(C->B->B)`; `act:(A->A)->B->B`; `c:(A->A)->B`]
   IN_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:C ring`;
    `galois_group(subfield_generated qb {},
                  subfield_generated qb
                   (maximal_unramified_outside
                     (subfield_generated qb {},qb) I S)) (I:A->A)`;
    `krull_topology(subfield_generated qb {},
                    subfield_generated qb
                     (maximal_unramified_outside
                       (subfield_generated qb {},qb) I S)) (I:A->A)`;
    `M:B group#(C->B->B)`; `c:(A->A)->B`]
   PROFINITE_GROUP_LOCALLY_CONSTANT_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:(A->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `subfield_generated qb
      (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) I S)`;
    `uu:(A->A)->bool`] OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `maximal_unramified_outside (subfield_generated qb {},qb) I S
    subfield_of (qb:A ring)`] o
   REWRITE_RULE[MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD (ASSUME
   `maximal_unramified_outside (subfield_generated qb {},qb) I S
    subfield_of (qb:A ring)`)]) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`; `(s0 UNION s1):A->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; FINITE_UNION; UNION_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:A->bool` THEN
  REWRITE_TAC[UNION_SUBSET] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT1 o
    REWRITE_RULE[group_epimorphism; group_homomorphism] o CONJUNCT1) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `g':A->A` th) THEN MP_TAC(SPEC `g:A->A` th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term (fun t ->
    is_const t && fst(dest_const t) = "right_coset")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NORMAL_SUBGROUP_IN_RIGHT_COSET THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM] o
    check (fun th -> is_binary "SUBSET" (concl th) &&
                     rand(concl th) = `uu:(A->A)->bool`)) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM] o
    check (fun th -> let tm = concl th in
      is_binary "IN" tm && is_abs(lhand tm) && free_in `g':A->A` tm)) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSE_EQ th]) THEN
  SUBGOAL_THEN `(g:A->A) y = g' y` (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && free_in `g':A->A` (concl th) &&
    not(free_in `uu:(A->A)->bool` (concl th)))) THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
    check (fun th -> concl th = `(s1:A->bool) SUBSET e`)) THEN
  ASM_REWRITE_TAC[]);;

let QBAR_SUBFIELD_UNRAMIFIED_OF_INERTIA = prove
 (`!(k:A ring) p v m e.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        (!g x. g IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m) /\
               x IN e
               ==> g x = x)
        ==> weakly_unramified
             (ring_of_integers(subfield_generated k {}),
              ring_of_integers(subfield_generated k e)) I
             (ideal_generated
               (ring_of_integers(subfield_generated k {}))
               {ring_of_num k p})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
    ASM_SIMP_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated (k:A ring) {}) /\
    ring_homomorphism(subfield_generated k {},subfield_generated k e)
                     I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
      check (fun th -> can (term_match [] `finite_extension(a,b) (h:A->A)`)
                        (concl th))) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated (k:A ring) {}))
     (ideal_generated (ring_of_integers(subfield_generated k {}))
                      {ring_of_num k p}) /\
    ~(ideal_generated (ring_of_integers(subfield_generated k {}))
                      {ring_of_num k p} = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
     `ideal_generated (ring_of_integers(subfield_generated (k:A ring)
                                         {}))
                      {ring_of_num k p}`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (ring_of_integers(subfield_generated (k:A ring) {}))
                    {ring_of_num k p} SUBSET
    m INTER ring_carrier(ring_of_integers(subfield_generated k e))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `{x | x IN ring_carrier(ring_of_integers
                              (subfield_generated (k:A ring) {})) /\
           I x IN m INTER
                  ring_carrier(ring_of_integers(subfield_generated k e))}` THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[SUBSET; IN_ELIM_THM; I_THM]] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_ELIM_THM; I_THM; IN_INTER] THEN
      REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `&p:int`]
        RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) e`; `&p:int`]
        RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED] THEN
      UNDISCH_TAC `valuation_lies_over (k:A ring) (v,m) p` THEN
      SIMP_TAC[valuation_lies_over];
      MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `ring_of_integers(subfield_generated (k:A ring) e)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS; MAXIMAL_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index
     (ring_of_integers(subfield_generated k {}),
      ring_of_integers(subfield_generated k e)) (I:A->A)
     (m INTER ring_carrier(ring_of_integers(subfield_generated k e))) = 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:A->A`; `subfield_generated (k:A ring) {}`;
      `subfield_generated (k:A ring) e`;
      `ideal_generated (ring_of_integers(subfield_generated (k:A ring)
                                          {}))
                       {ring_of_num k p}`;
      `m INTER ring_carrier(ring_of_integers(subfield_generated (k:A ring) e))`]
      NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; IMAGE_I;
                 CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
      QBAR_INERTIA_GROUP_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_SING; NOT_IN_EMPTY] THEN X_GEN_TAC `f:A->A` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:A` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `I:A->A` THEN
      REWRITE_TAC[FUN_EQ_THM; I_THM; COND_ID] THEN
      MP_TAC(ISPEC `inertia_group(subfield_generated k {},k) (I:A->A)
                      (subring_generated k v) m` GROUP_ID) THEN
      REWRITE_TAC[INERTIA_GROUP]];
    ALL_TAC] THEN
  REWRITE_TAC[weakly_unramified; IMAGE_I] THEN X_GEN_TAC `P:A->bool` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (k:A ring) {}`;
    `subfield_generated (k:A ring) e`;
    `ideal_generated (ring_of_integers(subfield_generated (k:A ring)
                                        {}))
                     {ring_of_num k p}`;
    `m INTER ring_carrier(ring_of_integers(subfield_generated (k:A ring) e))`;
    `P:A->bool`] NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; IMAGE_I;
               CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (k:A ring) {}`;
    `subfield_generated (k:A ring) e`; `f:A->A`;
    `m INTER ring_carrier(ring_of_integers(subfield_generated (k:A ring) e))`]
    NUMBER_FIELD_RAMIFICATION_INDEX_CONJUGATE) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
      check (fun th -> can (term_match [] `finite_extension(a,b) (h:A->A)`)
                        (concl th))) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `!x:A. x IN s /\ ~(x = a) ==> ~(s = {a})`) THEN
  EXISTS_TAC `ring_of_num k p:A` THEN
  REWRITE_TAC[IN_ELIM_THM; I_THM; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN
    ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(subfield_generated (k:A ring) {})`;
                   `p:num`] RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
    is_binary "SUBSET" (concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "ideal_generated")) (lhand(concl th)) &&
    is_binary "INTER" (rand(concl th)))) THEN
  ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF]);;

let CROSSED_HOMOMORPHISM_UNRAMIFIED_OUTSIDE_INFLATION_FIELD = prove
 (`!(qb:A ring) S S' (R:C ring) (M:B group#(C->B->B)) (act:(A->A)->B->B)
    (c:(A->A)->B) e.
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   S SUBSET S' /\
   group_module R (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) M act /\
   c IN crossed_homomorphisms (galois_group(subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) M
     act /\
   e IN finite_galois_subfields(subfield_generated (qb:A ring) {},qb) I
     /\
   unramified_outside (subfield_generated (qb:A ring) {},qb) I S' e /\
   (!g g'. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
     {},qb) (I:A->A)) /\
     g' IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\
           (!x. x IN e ==> g x = g' x)
           ==> c ((\x. if x IN maximal_unramified_outside (subfield_generated
             (qb:A ring) {},qb) I (S':(A->bool)->bool) then g x else
             x)) = c ((\x. if x IN maximal_unramified_outside
             (subfield_generated (qb:A ring) {},qb) I
             (S':(A->bool)->bool) then g' x else x))) /\
   (!g x. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ (\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x) = I /\
          x IN group_carrier(FST M)
          ==> act ((\x. if x IN maximal_unramified_outside (subfield_generated
            (qb:A ring) {},qb) I (S':(A->bool)->bool) then g x else x))
            x = x) /\
   (!q v m d. prime q /\
              ~(ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
                {})) {ring_of_num qb q}
                IN S) /\
              valuation_lies_over qb (v,m) q /\
              d IN group_carrier
                    (inertia_group(subfield_generated (qb:A ring) {},qb) I (subring_generated qb v) m)
              ==> c ((\x. if x IN maximal_unramified_outside (subfield_generated
                (qb:A ring) {},qb) I (S':(A->bool)->bool) then d x else
                x)) = group_id(FST M))
   ==> ?fe. fe IN finite_galois_subfields(subfield_generated (qb:A ring) {},qb) I /\ fe SUBSET maximal_unramified_outside (subfield_generated (qb:A
     ring) {},qb) I (S:(A->bool)->bool) /\
            !h. h IN group_carrier(galois_group(subfield_generated (qb:A ring)
              {},qb) (I:A->A)) /\ (!x. x IN fe ==> h x = x)
                ==> c ((\x. if x IN maximal_unramified_outside
                  (subfield_generated (qb:A ring) {},qb) I
                  (S':(A->bool)->bool) then h x else x)) = group_id(FST M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CROSSED_HOMOMORPHISM_ID o
    CONJ (ASSUME `group_module (R:C ring) (galois_group(subfield_generated (qb:A
      ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A))
      (M:B group#(C->B->B)) act`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[crossed_homomorphisms;
    IN_ELIM_THM] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S':(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_epimorphism] o CONJUNCT1)
    THEN
  DISCH_THEN(fun th ->
    let th1 = REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
               (CONJUNCT1(REWRITE_RULE[group_homomorphism] th)) in
    MAP_EVERY (fun (s,t) -> LABEL_TAC s (BETA_RULE t))
     ["rpin",th1; "rpmul",MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      "rpinv",MATCH_MP GROUP_HOMOMORPHISM_INV th]) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_epimorphism] o CONJUNCT1)
    THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s (BETA_RULE t))
     ["rmul",MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      "rinv",MATCH_MP GROUP_HOMOMORPHISM_INV th]) THEN
  MP_TAC(ISPECL [`qb:A ring`; `e:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "estab")
    (CONJUNCTS_THEN2 (LABEL_TAC "ehom") (LABEL_TAC "eonto"))) THEN
  FIRST_ASSUM(LABEL_TAC "acttriv" o check (fun th -> is_forall(concl th) &&
    free_in `act:(A->A)->B->B` (concl th) &&
    free_in `S:(A->bool)->bool` (concl th))) THEN
  SUBGOAL_THEN `(\x. if x IN maximal_unramified_outside (subfield_generated
    (qb:A ring) {},qb) I (S':(A->bool)->bool) then I x else x) =
    (I:A->A) /\ (\x. if x IN maximal_unramified_outside (subfield_generated
    (qb:A ring) {},qb) I (S:(A->bool)->bool) then I x else x) =
    (I:A->A)`
  (CONJUNCTS_THEN2 (LABEL_TAC "rpI") (LABEL_TAC "rI")) THENL
   [REWRITE_TAC[FUN_EQ_THM; I_THM; COND_ID]; ALL_TAC] THEN
  MP_TAC(ISPEC `galois_group(subfield_generated (qb:A ring) {},qb)
    (I:A->A)` GROUP_ID) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] o
    check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "group_id"))
        (lhs(concl th)))) THEN
  SUBGOAL_THEN `{h | h IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},qb) (I:A->A)) /\
    (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
    {},qb) I (S:(A->bool)->bool) then h x else x) = I /\
    (c:(A->A)->B) ((\x. if x IN maximal_unramified_outside (subfield_generated
    (qb:A ring) {},qb) I (S':(A->bool)->bool) then h x else x)) =
    group_id(FST(M:B group#(C->B->B)))} subgroup_of
    galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)`
    (LABEL_TAC "n0sub") THENL
   [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
  USE_THEN "rpI" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "rI" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
   [X_GEN_TAC `h:A->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\x. if x IN maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (S':(A->bool)->bool) then h x else x) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S':(A->bool)->bool))) (I:A->A))` ASSUME_TAC THENL
     [USE_THEN "rpin" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
    MP_TAC(ISPECL [`R:C ring`;
      `galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S':(A->bool)->bool))) (I:A->A)`;
      `M:B group#(C->B->B)`;
      `act:(A->A)->B->B`; `c:(A->A)->B`;
        `(\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
        {},qb) I (S':(A->bool)->bool) then h x else x)`;
        `(\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
        {},qb) I (S':(A->bool)->bool) then h x else x)`]
      CROSSED_HOMOMORPHISM_KERNEL_TRIVIAL_ACTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `mm:B` THEN DISCH_TAC THEN
      USE_THEN "acttriv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    USE_THEN "rinv" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]) THEN
    USE_THEN "rpinv" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP)); INVERSE_I];
    MAP_EVERY X_GEN_TAC [`h1:A->A`; `h2:A->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\x. if x IN maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (S':(A->bool)->bool) then h1 x else x) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) /\
                  (\x. if x IN maximal_unramified_outside (subfield_generated
                    (qb:A ring) {},qb) I (S':(A->bool)->bool) then h2 x
                    else x) IN group_carrier(galois_group(subfield_generated
                    (qb:A ring) {},subfield_generated qb
                    (maximal_unramified_outside (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A))` STRIP_ASSUME_TAC
                    THENL
     [USE_THEN "rpin" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
    MP_TAC(ISPECL [`R:C ring`;
      `galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S':(A->bool)->bool))) (I:A->A)`;
      `M:B group#(C->B->B)`;
      `act:(A->A)->B->B`; `c:(A->A)->B`;
        `(\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
        {},qb) I (S':(A->bool)->bool) then h1 x else x)`;
        `(\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
        {},qb) I (S':(A->bool)->bool) then h2 x else x)`]
      CROSSED_HOMOMORPHISM_KERNEL_TRIVIAL_ACTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `mm:B` THEN DISCH_TAC THEN
      USE_THEN "acttriv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    USE_THEN "rmul" (fun th -> ASM_SIMP_TAC[th; GROUP_MUL]) THEN
    USE_THEN "rpmul" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[GALOIS_GROUP; I_O_ID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_epimorphism] o CONJUNCT1)
    THEN
  DISCH_THEN(LABEL_TAC "rin" o BETA_RULE o REWRITE_RULE[SUBSET;
    FORALL_IN_IMAGE] o
    CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_mul")) (concl th) &&
    free_in `c:(A->A)->B` (concl th) &&
    free_in `act:(A->A)->B->B` (concl th))) THEN
  SUBGOAL_THEN
   `!g h. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ h IN {h | h IN
     group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
     (I:A->A)) /\ (\x. if x IN maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) I (S:(A->bool)->bool) then h x else x) = I /\
     (c:(A->A)->B) ((\x. if x IN maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) I (S':(A->bool)->bool) then h x else x)) =
     group_id(FST(M:B group#(C->B->B)))}
          ==> group_mul (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_inv (galois_group(subfield_generated (qb:A
            ring) {},qb) (I:A->A)) g) (group_mul
            (galois_group(subfield_generated (qb:A ring) {},qb)
            (I:A->A)) h g) IN {h | h IN
            group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ (\x. if x IN maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) I
            (S:(A->bool)->bool) then h x else x) = I /\
            (c:(A->A)->B) ((\x. if x IN maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) I
            (S':(A->bool)->bool) then h x else x)) =
            group_id(FST(M:B group#(C->B->B)))}`
  (LABEL_TAC "n0norm") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    USE_THEN "rmul" (fun th -> ASM_SIMP_TAC[th; GROUP_MUL; GROUP_INV]) THEN
    USE_THEN "rinv" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "rpmul" (fun th -> ASM_SIMP_TAC[th; GROUP_MUL; GROUP_INV]) THEN
    USE_THEN "rpinv" (fun th -> ASM_SIMP_TAC[th]) THEN
    CONJ_TAC THENL
     [USE_THEN "rin" (fun th -> ASM_SIMP_TAC[th; GROUP_INV;
        REWRITE_RULE[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]
          (ISPEC `galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
            (I:A->A)` GROUP_MUL_LID);
        REWRITE_RULE[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]
          (ISPEC `galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
            (I:A->A)` GROUP_MUL_LINV)]);
      MATCH_MP_TAC CROSSED_HOMOMORPHISM_KERNEL_TRIVIAL_ACTION_CONJUGATE THEN
      MAP_EVERY EXISTS_TAC [`R:C ring`; `act:(A->A)->B->B`] THEN
      USE_THEN "rpin" (fun th -> ASM_SIMP_TAC[th]) THEN
      X_GEN_TAC `mm:B` THEN DISCH_TAC THEN
      USE_THEN "acttriv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `subfield_generated (qb:A ring) e`;
                 `IMAGE (\f x:A. if x IN e then f x else x) {h | h IN
                   group_carrier(galois_group(subfield_generated (qb:A ring)
                   {},qb) (I:A->A)) /\
                   (\x. if x IN maximal_unramified_outside (subfield_generated
                   (qb:A ring) {},qb) I (S:(A->bool)->bool) then h x
                   else x) = I /\ (c:(A->A)->B) ((\x. if x IN
                   maximal_unramified_outside (subfield_generated (qb:A ring)
                   {},qb) I (S':(A->bool)->bool) then h x else x)) =
                   group_id(FST(M:B group#(C->B->B)))}`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `fe = fixed_field (subfield_generated (qb:A ring) e)
                    (IMAGE (\f x:A. if x IN e then f x else x) {h | h IN
                      group_carrier(galois_group(subfield_generated (qb:A ring)
                      {},qb) (I:A->A)) /\
                      (\x. if x IN maximal_unramified_outside
                      (subfield_generated (qb:A ring) {},qb) I
                      (S:(A->bool)->bool) then h x else x) = I /\
                      (c:(A->A)->B) ((\x. if x IN maximal_unramified_outside
                      (subfield_generated (qb:A ring) {},qb) I
                      (S':(A->bool)->bool) then h x else x)) =
                      group_id(FST(M:B group#(C->B->B)))})` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN fe <=> x IN e /\
    !h. h IN {h | h IN group_carrier(galois_group(subfield_generated (qb:A ring)
    {},qb) (I:A->A)) /\
    (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
    {},qb) I (S:(A->bool)->bool) then h x else x) = I /\
    (c:(A->A)->B) ((\x. if x IN maximal_unramified_outside (subfield_generated
    (qb:A ring) {},qb) I (S':(A->bool)->bool) then h x else x)) =
    group_id(FST(M:B group#(C->B->B)))} ==> h x = x`
  (LABEL_TAC "infe") THENL
   [X_GEN_TAC `x:A` THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `fe:A->bool`)) THEN
    ASM_REWRITE_TAC[IN_FIXED_FIELD; FORALL_IN_IMAGE] THEN
    ASM_CASES_TAC `(x:A) IN e` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:A->A. g IN group_carrier(galois_group(subfield_generated
    (qb:A ring) {},qb) (I:A->A)) ==> IMAGE g fe SUBSET fe`
  (LABEL_TAC "festab") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
    USE_THEN "infe" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!g:A->A s x. IMAGE g s = s /\ x IN s ==> g x IN s`) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `h:A->A` THEN DISCH_TAC THEN
      USE_THEN "n0norm" (MP_TAC o SPECL [`g:A->A`; `h:A->A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
        `group_mul (galois_group(subfield_generated (qb:A ring) {},qb)
          (I:A->A)) (group_inv (galois_group(subfield_generated (qb:A ring)
          {},qb) (I:A->A)) g) (group_mul
          (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
          h g)` o
        check (fun th -> is_forall(concl th) &&
          fst(dest_var(fst(dest_forall(concl th)))) = "h" &&
          free_in `x:A` (concl th))) THEN
      ASM_REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
      DISCH_THEN(MP_TAC o AP_TERM `g:A->A`) THEN
      UNDISCH_TAC `(g:A->A) IN group_carrier(galois_group(subfield_generated
        (qb:A ring) {},qb) (I:A->A))` THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSES
        (CONJUNCT1 th)])];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fe:A->bool) subfield_of qb /\
    fe SUBSET e` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_REV];
      USE_THEN "infe" (fun th -> REWRITE_TAC[SUBSET; th]) THEN SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `fe IN finite_galois_subfields(subfield_generated (qb:A ring)
    {},qb) (I:A->A)`
  (LABEL_TAC "fefgs") THENL
   [REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
       `qb:A ring`; `S':(A->bool)->bool`;
                     `fe:A->bool`; `e:A->bool`] UNRAMIFIED_OUTSIDE_SUBFIELD)
                       THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
        `qb:A ring`; `fe:A->bool`]
        GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MATCH_MP_TAC GALOIS_GROUP_INTERMEDIATE_NORMAL_SUBGROUP THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "festab" (fun th -> SIMP_TAC[th]);
        SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fe:A->bool) SUBSET maximal_unramified_outside
    (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)`
    (LABEL_TAC "femu") THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
     `qb:A ring`; `S:(A->bool)->bool`;
                   `fe:A->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`; `S:(A->bool)->bool`; `fe:A->bool`]
      UNRAMIFIED_OUTSIDE_WEAKLY_UNRAMIFIED) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION] THEN DISCH_THEN(K ALL_TAC) THEN
    X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `P:A->bool`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`qb:A ring`; `q:num`] VALUATION_SUBRING_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool`
      (X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `valuation_lies_over (qb:A ring) (v,m) q` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
        VALUATION_LIES_OVER_PRIME) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC QBAR_SUBFIELD_UNRAMIFIED_OF_INERTIA THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`d:A->A`; `x:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "h" &&
      free_in `x:A` (concl th))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP
        (REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) o
        REWRITE_RULE[inertia_group] o check (fun th ->
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "inertia_group")) (concl th) &&
        free_in `d:A->A` (concl th)));
      MATCH_MP_TAC QBAR_INERTIA_GROUP_FIXES_MAXIMAL_UNRAMIFIED THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `v:A->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        fst(dest_var(fst(dest_forall(concl th)))) = "q")) THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `v:A->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `fe:A->bool` THEN REPEAT CONJ_TAC THENL
   [USE_THEN "fefgs" ACCEPT_TAC; USE_THEN "femu" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `h:A->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x:A. if x IN e then h x else x) IN
    group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb e) (I:A->A))`
  ASSUME_TAC THENL
   [USE_THEN "eonto" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `h:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:A. if x IN e then h x else x) IN
    IMAGE (\f x:A. if x IN e then f x else x) {h | h IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A)) /\ (\x. if x IN maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (S:(A->bool)->bool) then h x else x) = I /\
      (c:(A->A)->B) ((\x. if x IN maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (S':(A->bool)->bool) then h x else x)) =
      group_id(FST(M:B group#(C->B->B)))}`
  MP_TAC THENL
   [FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      is_eq(concl th) && is_comb(rhs(concl th)) &&
      is_comb(rator(rhs(concl th))) &&
      is_const(rator(rator(rhs(concl th)))) &&
      fst(dest_const(rator(rator(rhs(concl th))))) = "IMAGE")) THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM] o
      check (fun th -> is_comb(concl th) &&
        is_abs(lhand(concl th)) && free_in `h:A->A` (concl th))) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN SIMP_TAC[] THEN
    DISCH_THEN(K ALL_TAC) THEN
    FIRST_ASSUM((fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD th]) o
      check (fun th -> is_binary "subfield_of" (concl th) &&
        lhand(concl th) = `fe:A->bool` &&
        rand(concl th) = `subfield_generated (qb:A ring) e`)) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN e` (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      check (fun th -> concl th = `(fe:A->bool) SUBSET e`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:A->A` (CONJUNCTS_THEN2 ASSUME_TAC
    STRIP_ASSUME_TAC)) THEN
  TRANS_TAC EQ_TRANS `(c:(A->A)->B) ((\x. if x IN maximal_unramified_outside
    (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool) then
    h0 x else x))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in is_forall b &&
     fst(dest_var(fst(dest_forall b))) = "g'"))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A` o check (fun th ->
    is_eq(concl th) && free_in `h0:A->A` (concl th) &&
    free_in `h:A->A` (concl th) && is_abs(lhs(concl th)))) THEN
  ASM_REWRITE_TAC[]);;

let CONTINUOUS_CROSSED_HOMOMORPHISM_INFLATION_UNRAMIFIED_OUTSIDE = prove
 (`!(qb:A ring) S S' (R:C ring) (M:B group#(C->B->B)) (act:(A->A)->B->B)
    (act':(A->A)->B->B) (c:(A->A)->B).
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   S SUBSET S' /\
   group_module R (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) M act /\
   group_module R (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) M act' /\
   (!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) ==> act' ((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool) then
     g x else x)) = act ((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x))) /\
   c IN continuous_crossed_homomorphisms (galois_group(subfield_generated (qb:A
     ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A))
     (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) M act' /\
   (!q v m d. prime q /\
              ~(ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
                {})) {ring_of_num qb q}
                IN S) /\
              valuation_lies_over qb (v,m) q /\
              d IN group_carrier
                    (inertia_group(subfield_generated (qb:A ring) {},qb) I (subring_generated qb v) m)
              ==> c ((\x. if x IN maximal_unramified_outside (subfield_generated
                (qb:A ring) {},qb) I (S':(A->bool)->bool) then d x else
                x)) = group_id(FST M))
   ==> ?c0. c0 IN continuous_crossed_homomorphisms
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated qb {},qb) I
     (S:(A->bool)->bool))) (I:A->A)) (krull_topology(subfield_generated (qb:A
     ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) M
     act /\
            !g. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
              {},qb) (I:A->A)) ==>
              c ((\x. if x IN maximal_unramified_outside (subfield_generated
              (qb:A ring) {},qb) I (S':(A->bool)->bool) then g x else
              x)) = c0 ((\x. if x IN maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) I
              (S:(A->bool)->bool) then g x else x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "gma" o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> is_comb(concl th) && rand(concl th) =
      `act:(A->A)->B->B`)) THEN
  FIRST_ASSUM(LABEL_TAC "gmap" o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> is_comb(concl th) && rand(concl th) =
      `act':(A->A)->B->B`)) THEN
  SUBGOAL_THEN `(c:(A->A)->B) IN crossed_homomorphisms
    (galois_group(subfield_generated (qb:A ring) {},subfield_generated
    qb (maximal_unramified_outside (subfield_generated qb {},qb) I
    (S':(A->bool)->bool))) (I:A->A))
                (M:B group#(C->B->B)) act'`
  (LABEL_TAC "cross") THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t ->
      is_const t && fst(dest_const t) = "continuous_crossed_homomorphisms"))
      (concl th))) THEN
    SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S':(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_epimorphism] o CONJUNCT1)
    THEN
  DISCH_THEN(fun th ->
    let th1 = REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
               (CONJUNCT1(REWRITE_RULE[group_homomorphism] th)) in
    MAP_EVERY (fun (s,t) -> LABEL_TAC s (BETA_RULE t))
     ["rpin",th1; "rpmul",MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[group_epimorphism] o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    let th1 = REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
               (CONJUNCT1(REWRITE_RULE[group_homomorphism] th)) in
    MAP_EVERY (fun (s,t) -> LABEL_TAC s (BETA_RULE t))
     ["rin",th1; "rmul",MATCH_MP GROUP_HOMOMORPHISM_MUL th])
    (LABEL_TAC "ronto")) THEN
  MP_TAC(ISPECL [`qb:A ring`; `S':(A->bool)->bool`; `R:C ring`;
                 `M:B group#(C->B->B)`; `act':(A->A)->B->B`; `c:(A->A)->B`;
                 `{}:A->bool`]
    GALOIS_CONTINUOUS_CROSSED_FINITE_LEVEL_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `S':(A->bool)->bool`;
                 `R:C ring`; `M:B group#(C->B->B)`; `act':(A->A)->B->B`;
                 `c:(A->A)->B`; `e:A->bool`]
    CROSSED_HOMOMORPHISM_UNRAMIFIED_OUTSIDE_INFLATION_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "cross" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY X_GEN_TAC [`g:A->A`; `x:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(g:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
        ring) {},qb) (I:A->A))`)]) o check (fun th ->
        is_forall(concl th) && free_in `act':(A->A)->B->B` (concl th) &&
        free_in `act:(A->A)->B->B` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "gma" (fun th -> MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `fe:A->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
         ==> (c:(A->A)->B) ((\x. if x IN maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) I
           (S':(A->bool)->bool) then g x else x)) IN group_carrier(FST(M:B
           group#(C->B->B)))) /\
    (!g h. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
      {},qb) (I:A->A)) /\
      h IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
           ==> (c:(A->A)->B) ((\x. if x IN maximal_unramified_outside
             (subfield_generated (qb:A ring) {},qb) I
             (S':(A->bool)->bool) then (group_mul
             (galois_group(subfield_generated (qb:A ring) {},qb)
             (I:A->A)) g h) x else x)) =
               group_mul (FST(M:B group#(C->B->B))) (c ((\x. if x IN
                 maximal_unramified_outside (subfield_generated (qb:A ring)
                 {},qb) I (S':(A->bool)->bool) then g x else x)))
                 (act' ((\x. if x IN maximal_unramified_outside
                   (subfield_generated (qb:A ring) {},qb) I
                   (S':(A->bool)->bool) then g x else x)) (c ((\x. if x IN
                   maximal_unramified_outside (subfield_generated (qb:A ring)
                   {},qb) I (S':(A->bool)->bool) then h x else x)))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "cq")) THENL
   [USE_THEN "cross" (STRIP_ASSUME_TAC o
      REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM]) THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
       USE_THEN "rpin" (fun th -> ASM_SIMP_TAC[th]);
      USE_THEN "rpmul" (fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
        USE_THEN "rpin" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g g'. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
     {},qb) (I:A->A)) /\
     g' IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\
           (!x. x IN fe ==> g x = g' x)
           ==> (c:(A->A)->B) ((\x. if x IN maximal_unramified_outside
             (subfield_generated (qb:A ring) {},qb) I
             (S':(A->bool)->bool) then g x else x)) =
             c ((\x. if x IN maximal_unramified_outside (subfield_generated
             (qb:A ring) {},qb) I (S':(A->bool)->bool) then g' x else
             x))`
  (LABEL_TAC "kp") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(c:(A->A)->B) ((\x. if x IN maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) I (S':(A->bool)->bool) then (group_mul
       (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
       (group_inv (galois_group(subfield_generated (qb:A ring) {},qb)
       (I:A->A)) g') g) x else x)) =
      group_id(FST(M:B group#(C->B->B)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        free_in `fe:A->bool` (concl th) && free_in `c:(A->A)->B` (concl th)))
          THEN
      ASM_SIMP_TAC[ETA_AX; GROUP_MUL; GROUP_INV] THEN X_GEN_TAC `x:A` THEN
      DISCH_TAC THEN REWRITE_TAC[GALOIS_GROUP; o_THM] THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(g':A->A) IN group_carrier(galois_group(subfield_generated
        (qb:A ring) {},qb) (I:A->A))` THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSES
        (CONJUNCT1 th)]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (galois_group(subfield_generated (qb:A ring) {},qb)
       (I:A->A)) g' (group_mul (galois_group(subfield_generated (qb:A ring)
       {},qb) (I:A->A)) (group_inv (galois_group(subfield_generated
       (qb:A ring) {},qb) (I:A->A)) g') g) = g`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_INV];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(c:(A->A)->B)
        ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
          {},qb) I (S':(A->bool)->bool) then (group_mul
          (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
          g' (group_mul (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_inv (galois_group(subfield_generated (qb:A
          ring) {},qb) (I:A->A)) g') g)) x else x))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN ABS_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "cq" (fun th -> ASM_SIMP_TAC[th; GROUP_MUL; GROUP_INV]) THEN
      USE_THEN "gmap" (fun th -> USE_THEN "rpin" (fun th' ->
        USE_THEN "cin" (fun th'' ->
          ASM_SIMP_TAC[th; th'; th''; GROUP_MUL_RID])))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        ==> ?g:A->A. g IN group_carrier(galois_group(subfield_generated (qb:A
          ring) {},qb) (I:A->A)) /\
          (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
          ring) {},qb) I (S:(A->bool)->bool) then g x else x) = u`
  (LABEL_TAC "lift") THENL
   [X_GEN_TAC `u:A->A` THEN DISCH_TAC THEN
    USE_THEN "ronto" (MP_TAC o SPEC `u:A->A` o
      REWRITE_RULE[EXTENSION; IN_IMAGE]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) ==> (c:(A->A)->B) ((\x. if x IN
     maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     I (S':(A->bool)->bool) then g x else x)) =
     (RESTRICTION (group_carrier(galois_group(subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)))
     (\u. (c:(A->A)->B) ((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool) then
     (@g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ (\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x) = u) x else x)))) ((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x))`
  (LABEL_TAC "rel") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    USE_THEN "rin" (fun th -> ASM_SIMP_TAC[RESTRICTION; th]) THEN
    MP_TAC(ISPECL [`\g':A->A. g' IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A)) /\ (\x. if x IN maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (S:(A->bool)->bool) then g' x else x) =
      (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
      {},qb) I (S:(A->bool)->bool) then g x else x)`;
                   `g:A->A`] SELECT_AX) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "kp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN maximal_unramified_outside (subfield_generated (qb:A
      ring) {},qb) I (S:(A->bool)->bool)` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        is_binary "SUBSET" (concl th) && lhand(concl th) = `fe:A->bool`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A` o check (fun th ->
      is_eq(concl th) && is_abs(lhs(concl th)) && is_abs(rhs(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(RESTRICTION (group_carrier(galois_group(subfield_generated (qb:A
    ring) {},subfield_generated qb (maximal_unramified_outside
    (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)))
    (\u. (c:(A->A)->B) ((\x. if x IN maximal_unramified_outside
    (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool) then
    (@g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ (\x. if x IN maximal_unramified_outside
    (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then g
    x else x) = u) x else x))))` THEN CONJ_TAC THENL [ALL_TAC;
    USE_THEN "rel" ACCEPT_TAC] THEN
  REMOVE_THEN "rel" (LABEL_TAC "relr" o GSYM) THEN
  MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S:(A->bool)->bool))) (I:A->A)`;
    `krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S:(A->bool)->bool))) (I:A->A)`; `M:B group#(C->B->B)`;
    `act:(A->A)->B->B`;
                 `(RESTRICTION (group_carrier(galois_group(subfield_generated
                   (qb:A ring) {},subfield_generated qb
                   (maximal_unramified_outside (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))) (\u. (c:(A->A)->B)
                   ((\x. if x IN maximal_unramified_outside (subfield_generated
                   (qb:A ring) {},qb) I (S':(A->bool)->bool) then (@g.
                   g IN group_carrier(galois_group(subfield_generated (qb:A
                   ring) {},qb) (I:A->A)) /\
                   (\x. if x IN maximal_unramified_outside (subfield_generated
                   (qb:A ring) {},qb) I (S:(A->bool)->bool) then g x
                   else x) = u) x else x))))`]
                   IN_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
     `qb:A ring`; `S:(A->bool)->bool`]
      PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[profinite_group];
    DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "kp" (K ALL_TAC) THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `u:A->A` THEN DISCH_TAC THEN
      USE_THEN "lift" (MP_TAC o C MATCH_MP
        (ASSUME `(u:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
          ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
          (I:A->A))`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `g:A->A`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      USE_THEN "relr" (fun th -> USE_THEN "cin" (fun th' ->
    SIMP_TAC[th; th'; ASSUME `(g:A->A) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A))`]));
      MAP_EVERY X_GEN_TAC [`u1:A->A`; `u2:A->A`] THEN STRIP_TAC THEN
  USE_THEN "lift" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `(u1:A->A) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A))`)) THEN
    MP_TAC(MATCH_MP th (ASSUME `(u2:A->A) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A))`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `g2:A->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:A->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  MAP_EVERY (fun t -> ASSUME_TAC(ASSUME t))
   [`(g1:A->A) IN group_carrier(galois_group(subfield_generated (qb:A ring)
     {},qb) (I:A->A))`;
     `(g2:A->A) IN group_carrier(galois_group(subfield_generated (qb:A ring)
     {},qb) (I:A->A))`] THEN
  USE_THEN "rmul" (fun th -> SIMP_TAC[GSYM th;
    ASSUME `(g1:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},qb) (I:A->A))`;
    ASSUME `(g2:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},qb) (I:A->A))`]) THEN
  USE_THEN "relr" (fun th -> SIMP_TAC[th; GROUP_MUL;
    ASSUME `(g1:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},qb) (I:A->A))`;
    ASSUME `(g2:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},qb) (I:A->A))`]) THEN
  USE_THEN "cq" (fun th -> SIMP_TAC[th;
    ASSUME `(g1:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},qb) (I:A->A))`;
    ASSUME `(g2:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},qb) (I:A->A))`]) THEN
  FIRST_ASSUM((fun th -> SIMP_TAC[th;
    ASSUME `(g1:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},qb) (I:A->A))`]) o check (fun th ->
      is_forall(concl th) && free_in `act':(A->A)->B->B` (concl th) &&
      free_in `act:(A->A)->B->B` (concl th))) THEN
      SUBGOAL_THEN `group_mul (galois_group(subfield_generated (qb:A ring)
        {},qb) (I:A->A)) g1 g2 IN
        group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  USE_THEN "relr" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `group_mul (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) g1 g2 IN group_carrier(galois_group(subfield_generated
      (qb:A ring) {},qb) (I:A->A))`)]) THEN
  USE_THEN "cq" (fun th -> SIMP_TAC[th;
    ASSUME `(g1:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},qb) (I:A->A))`;
    ASSUME `(g2:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},qb) (I:A->A))`]) THEN
  FIRST_ASSUM((fun th -> SIMP_TAC[th;
    ASSUME `(g1:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},qb) (I:A->A))`]) o check (fun th ->
      is_forall(concl th) && free_in `act':(A->A)->B->B` (concl th) &&
      free_in `act:(A->A)->B->B` (concl th)))];
    X_GEN_TAC `u:A->A` THEN DISCH_TAC THEN
  USE_THEN "lift" (MP_TAC o C MATCH_MP
    (ASSUME `(u:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
      (I:A->A))`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `fe:A->bool`]
    FINITE_EXTENSION_SUBFIELD_GENERATORS) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[IN_FINITE_GALOIS_SUBFIELDS] o
      check (fun th -> concl th =
        `fe IN finite_galois_subfields(subfield_generated (qb:A ring) {},qb) (I:A->A)`)) THEN
    SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `{u' | u' IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},subfield_generated qb (maximal_unramified_outside
    (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) /\
    !x. x IN b ==> u' x = (u:A->A) x}` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[krull_topology] THEN
    MATCH_MP_TAC OPEN_IN_POINTWISE_TOPOLOGY_AGREE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
    X_GEN_TAC `u':A->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  USE_THEN "lift" (MP_TAC o C MATCH_MP
    (ASSUME `(u':A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
      (I:A->A))`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `g':A->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `u':A->A`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `u:A->A`)) THEN
  USE_THEN "relr" (fun th -> REWRITE_TAC[
    MATCH_MP th (ASSUME `(g:A->A) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A))`);
    MATCH_MP th (ASSUME `(g':A->A) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A))`)]) THEN
  USE_THEN "kp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x:A. x IN b ==> (g':A->A) x = g x` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
      is_forall(concl th) && free_in `b:A->bool` (concl th) &&
      free_in `g':A->A` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN maximal_unramified_outside (subfield_generated (qb:A
      ring) {},qb) I (S:(A->bool)->bool)` (fun th -> REWRITE_TAC[th])
      THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      is_binary "SUBSET" (concl th) && lhand(concl th) = `fe:A->bool`)) THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      is_binary "SUBSET" (concl th) && lhand(concl th) = `b:A->bool`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN `group_mul (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_inv (galois_group(subfield_generated (qb:A ring)
      {},qb) (I:A->A)) g) g' IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(fe:A->bool) SUBSET
    fixed_field qb {group_mul (galois_group(subfield_generated (qb:A ring)
      {},qb) (I:A->A)) (group_inv (galois_group(subfield_generated
      (qb:A ring) {},qb) (I:A->A)) g) g'}`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `fe:A->bool` &&
      can (find_term (fun t -> t = `b:A->bool`)) (lhs(concl th)))) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; FORALL_UNWIND_THM2] THEN
      MATCH_MP_TAC RING_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
      FIRST_ASSUM(MP_TAC o REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM] o
        check (fun th -> concl th =
          `group_mul (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_inv (galois_group(subfield_generated (qb:A
            ring) {},qb) (I:A->A)) g) g' IN
            group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))`)) THEN
      REWRITE_TAC[GALOIS_GROUP] THEN SIMP_TAC[]] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_FIXED_FIELD;
                IN_SING; NOT_IN_EMPTY; FORALL_UNWIND_THM2; I_THM] THEN
    REWRITE_TAC[GALOIS_GROUP] THEN SIMP_TAC[] THEN
    UNDISCH_TAC `(g:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
      ring) {},qb) (I:A->A))` THEN
  UNDISCH_TAC `(g':A->A) IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},qb) (I:A->A))` THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM; o_THM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  CONJ_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    MP_TAC(ISPECL [`g:A->A`;
      `ring_carrier(qb:A ring)`] PERMUTES_INVERSE_EQ) THEN
    ASM_SIMP_TAC[];
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[IN_FINITE_GALOIS_SUBFIELDS] o
      check (fun th -> concl th =
        `fe IN finite_galois_subfields(subfield_generated (qb:A ring) {},qb) (I:A->A)`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      is_binary "SUBSET" (concl th) && lhand(concl th) = `b:A->bool`)) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`g:A->A`;
      `ring_carrier(qb:A ring)`] PERMUTES_INVERSE_EQ) THEN
    ASM_SIMP_TAC[]];
    ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o REWRITE_RULE[SUBSET] o check (fun th ->
    is_binary "SUBSET" (concl th) && lhand(concl th) = `fe:A->bool` &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "fixed_field"))
      (concl th))) THEN
  ASM_REWRITE_TAC[IN_FIXED_FIELD; IN_SING; NOT_IN_EMPTY;
                  FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
  UNDISCH_TAC `(g:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},qb) (I:A->A))` THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSE_EQ
    (CONJUNCT1 th)]) THEN
  MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* G_S and the module Ms (for B8). A homomorphism on G_Q that factors        *)
(* through res_S is one on G_S                                               *)
(* (GALOIS_GROUP_HOMOMORPHISM_UNRAMIFIED_OUTSIDE), and the action of G_Q on  *)
(* Ms is that of G_S through res_S                                           *)
(* (DUAL_TRACE_ZERO_TWIST_ACTION_RESTRICTION). Roots of unity of p-power     *)
(* order lie in K_S when (p) is in S                                         *)
(* (ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE, by kummerfinite.ml), so the    *)
(* mod-p cyclotomic character, a homomorphism on G_Q                         *)
(* (CYCLOTOMIC_CHARACTER_MOD_HOMOMORPHISM), factors through G_S              *)
(* (CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION). A representation   *)
(* of finite level that factors through G_S has an open kernel there         *)
(* (GALOIS_REP_UNRAMIFIED_OUTSIDE_OPEN_KERNEL, by the infinite Galois        *)
(* correspondence), so Ms is a finite discrete G_S-module                    *)
(* (DISCRETE_GROUP_MODULE_DUAL_TRACE_ZERO_TWIST,                             *)
(* FINITE_DUAL_TRACE_ZERO_MODULE) with finite H^1                            *)
(* (FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_1). Commutators fix roots of *)
(* unity (GALOIS_GROUP_COMMUTATOR_FIXES_ROOT_OF_UNITY); the fixer of a root  *)
(* of unity of order p^m is normal with cyclic quotient                      *)
(* (GALOIS_GROUP_ROOT_OF_UNITY_FIXER, by primitive roots mod p^m) and has    *)
(* trivial mod-p character (CYCLOTOMIC_CHARACTER_FIXER_ROOT_OF_UNITY); the   *)
(* mod-p character has values of order dividing p - 1, takes the value 2     *)
(* (CYCLOTOMIC_CHARACTER_MOD_PROPERTIES) and has finite level                *)
(* (CYCLOTOMIC_CHARACTER_MOD_FINITE_LEVEL); a crossed homomorphism of G_S    *)
(* pulls back to G_Q, principal only if it was                               *)
(* (CROSSED_HOMOMORPHISM_UNRAMIFIED_OUTSIDE_PULLBACK).                       *)
(* GALOIS_DUAL_TRACE_ZERO_TWIST_UNRAMIFIED_OUTSIDE collects these facts for  *)
(* a given S.                                                                *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_HOMOMORPHISM_UNRAMIFIED_OUTSIDE = prove
 (`!(qb:A ring) S (H:X group) (f:(A->A)->X).
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   group_homomorphism(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A),H) f /\
   (!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) ==> f((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x)) = f g)
   ==> group_homomorphism(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A),H) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)`; `galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S:(A->bool)->bool))) (I:A->A)`; `H:X group`;
    `\g:A->A. (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
    ring) {},qb) I (S:(A->bool)->bool) then g x else x)`;
                       `f:(A->A)->X`; `f:(A->A)->X`]
    GROUP_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ASM_SIMP_TAC[GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION]);;

let DUAL_TRACE_ZERO_TWIST_ACTION_RESTRICTION = prove
 (`!(qb:A ring) S (k:K ring) (r:(A->A)->K^2^2) (chi:(A->A)->K) g.
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   (!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) ==> r((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x)) = r g) /\
   (!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) ==> chi((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x)) = chi g) /\
   g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
   ==> hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module
     (k:K ring) (free_module k {i:num | i < 2}))
         (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
           (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
           r)
            (matrix_action k r))
         (\g. ring_mul k (chi g)) ((\x. if x IN maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)
           then g x else x)) =
       hom_module_action (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num |
         i < 2}))
         (hom_module_action (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
           (matrix_action k r)
            (matrix_action k r))
         (\g. ring_mul k (chi g)) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_inv (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) ((\x. if x IN
     maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     I (S:(A->bool)->bool) then g x else x)) =
     (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
     {},qb) I (S:(A->bool)->bool) then (group_inv
     (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) g) x
     else x) /\
    (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
      {},qb) I (S:(A->bool)->bool) then g x else x) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) /\
    group_inv (galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A)) g IN group_carrier(galois_group(subfield_generated (qb:A ring)
      {},qb) (I:A->A))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `g:A->A` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
      THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:(A->A)->K^2^2) (group_inv (galois_group(subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
     ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
     {},qb) I (S:(A->bool)->bool) then g x else x))) =
    r (group_inv (galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A)) g) /\
    (r:(A->A)->K^2^2) (group_inv (galois_group(subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
      (group_inv (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) ((\x. if x IN
      maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      I (S:(A->bool)->bool) then g x else x)))) =
    r (group_inv (galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A)) (group_inv (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) g))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_INV] THEN REPEAT CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `matrix_action k (r:(A->A)->K^2^2) (group_inv
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated qb {},qb) I
     (S:(A->bool)->bool))) (I:A->A)) ((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x))) =
    matrix_action k r (group_inv (galois_group(subfield_generated (qb:A ring)
      {},qb) (I:A->A)) g) /\
    matrix_action k (r:(A->A)->K^2^2)
      (group_inv (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        (group_inv (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
        {},qb) I (S:(A->bool)->bool) then g x else x)))) =
    matrix_action k r (group_inv (galois_group(subfield_generated (qb:A ring)
      {},qb) (I:A->A)) (group_inv (galois_group(subfield_generated
      (qb:A ring) {},qb) (I:A->A)) g))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hom_module_action] THEN ASM_SIMP_TAC[]);;

let CYCLOTOMIC_CHARACTER_MOD_HOMOMORPHISM = prove
 (`!(qb:A ring) (k:K ring) p.
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   (?z. z IN ring_carrier qb /\ ring_order qb z = p) /\ ~(p = 0) /\
   ring_char k = p
   ==> group_homomorphism(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A),unit_group k)
         (\g. ring_of_int k (cyclotomic_character qb p g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\g. ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p g)) =
    ring_of_int k o cyclotomic_character qb p`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `unit_group(integer_mod_ring p)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_HOMOMORPHISM THEN
    EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    DIVIDES_REFL]]);;

let GALOIS_REP_UNRAMIFIED_OUTSIDE_OPEN_KERNEL = prove
 (`!(qb:A ring) S (H:X group) (r:(A->A)->X).
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   group_homomorphism(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A),H) r /\
   galois_rep_finite_level (subfield_generated (qb:A ring) {},qb) I H r
     /\
   (!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) ==> r((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x)) = r g)
   ==> open_in (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) {g | g IN
     group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) /\ r g = group_id H}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[group_epimorphism] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `group_homomorphism(galois_group(subfield_generated (qb:A ring)
    {},subfield_generated qb (maximal_unramified_outside
    (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A),H)
    (r:(A->A)->X)` ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_HOMOMORPHISM_UNRAMIFIED_OUTSIDE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `N = group_kernel (galois_group(subfield_generated (qb:A ring)
    {},qb) (I:A->A),H) (r:(A->A)->X)` THEN
  SUBGOAL_THEN `N subgroup_of (galois_group(subfield_generated (qb:A ring)
    {},qb) (I:A->A))` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_in (krull_topology(subfield_generated (qb:A ring) {},qb) I) (N:(A->A)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
      `qb:A ring`; `H:X group`;
                   `r:(A->A)->X`] GALOIS_REP_FINITE_LEVEL_OPEN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `closed_in (krull_topology(subfield_generated (qb:A ring) {},qb) I) (N:(A->A)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A)` THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`]
    INFINITE_GALOIS_CORRESPONDENCE_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `N:(A->A)->bool`)
    (MP_TAC o SPEC `maximal_unramified_outside (subfield_generated (qb:A ring)
      {},qb) I (S:(A->bool)->bool)`)) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  ABBREV_TAC `F0 = fixed_field (qb:A ring) N` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated qb (maximal_unramified_outside
    (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool))) =
    maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I
    (S:(A->bool)->bool)` ASSUME_TAC
  THENL [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated qb (maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)),qb)
     I) SUBSET
    (N:(A->A)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x:A. x IN maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (S:(A->bool)->bool) ==> g x =
      x` ASSUME_TAC THENL
     [UNDISCH_TAC `(g:A->A) IN
        group_carrier(galois_group(subfield_generated qb
          (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)),qb) I)` THEN
      ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:A->A) IN group_carrier(galois_group(subfield_generated
      (qb:A ring) {},qb) (I:A->A))` ASSUME_TAC THENL
     [UNDISCH_TAC `(g:A->A) IN
        group_carrier(galois_group(subfield_generated qb
          (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)),qb) I)` THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `IMAGE (I:A->A) (ring_carrier(subfield_generated (qb:A ring)
        {})) SUBSET maximal_unramified_outside (subfield_generated
        (qb:A ring) {},qb) I (S:(A->bool)->bool)` THEN
      REWRITE_TAC[IMAGE_I; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(\x. if x IN maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (S:(A->bool)->bool) then g x else x) =
      I` ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:A` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `group_kernel (galois_group(subfield_generated (qb:A ring)
        {},qb) (I:A->A),H) (r:(A->A)->X) = N`)) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A` o check (fun th ->
      is_forall(concl th) && free_in `r:(A->A)->X` (concl th) &&
      not(free_in `N:(A->A)->bool` (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
      [group_homomorphism] o check (fun th -> concl th =
        `group_homomorphism(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
          (I:A->A),H) (r:(A->A)->X)`)) THEN
    REWRITE_TAC[GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(F0:A->bool) SUBSET maximal_unramified_outside
    (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`qb:A ring`;
      `group_carrier(galois_group(subfield_generated qb
        (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)),qb) I)`;
      `N:(A->A)->bool`] FIXED_FIELD_ANTIMONO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension(subfield_generated (qb:A ring) {},subfield_generated qb F0) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
     `qb:A ring`; `F0:A->bool`]
      OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `F0:A->bool`]
    FINITE_EXTENSION_SUBFIELD_GENERATORS) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `subfield_generated qb (maximal_unramified_outside (subfield_generated (qb:A
    ring) {},qb) I (S:(A->bool)->bool))`;
                 `group_kernel (galois_group(subfield_generated (qb:A ring)
                   {},subfield_generated qb (maximal_unramified_outside
                   (subfield_generated qb {},qb) I
                   (S:(A->bool)->bool))) (I:A->A),H) (r:(A->A)->X)`]
    OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_kernel] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `b:A->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `g:A->A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ASSUME `(g:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},subfield_generated qb (maximal_unramified_outside
    (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))`)
    THEN
  FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
    check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
      is_const(fst(strip_comb(lhs(concl th)))) &&
      fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE")) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':A->A` (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `!x:A. x IN b ==> g' x = x` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
      is_forall(concl th) && free_in `b:A->bool` (concl th) &&
      free_in `g:A->A` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN maximal_unramified_outside (subfield_generated (qb:A
      ring) {},qb) I (S:(A->bool)->bool)` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g':A->A) IN N` ASSUME_TAC THENL
   [FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      concl th = `group_carrier (galois_group(subfield_generated qb F0,qb)
                    (I:A->A)) = N`)) THEN
    UNDISCH_TAC `(g':A->A) IN group_carrier(galois_group(subfield_generated
      (qb:A ring) {},qb) (I:A->A))` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    MP_TAC(ISPECL [`qb:A ring`; `fixed_field (qb:A ring) {g':A->A}`;
                   `ring_carrier(subfield_generated (qb:A ring) {})
                     UNION b`]
      SUBFIELD_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_UNION; IN_FIXED_FIELD; IN_SING;
                    NOT_IN_EMPTY] THEN
        ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET];
        MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
        ASM_SIMP_TAC[IN_SING; NOT_IN_EMPTY;
                     RING_AUTOMORPHISM_IMP_ENDOMORPHISM]];
      REWRITE_TAC[SUBSET; IN_FIXED_FIELD; IN_SING;
                  NOT_IN_EMPTY] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(g':A->A) IN N` THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
    concl th = `group_kernel (galois_group(subfield_generated (qb:A ring)
      {},qb) (I:A->A),H) (r:(A->A)->X) = N`)) THEN
  SIMP_TAC[group_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

let DISCRETE_GROUP_MODULE_DUAL_TRACE_ZERO_TWIST = prove
 (`!(G:H group) (top:H topology) (k:K ring) (r:H->K^2^2) (chi:H->K).
        topological_group G top /\ field k /\ ~(ring_char k divides 2) /\
        group_homomorphism(G,general_linear_group k) r /\
        group_homomorphism(G,unit_group k) chi /\
        open_in top {g | g IN group_carrier G /\ r g = ring_matrix_1 k} /\
        open_in top {g | g IN group_carrier G /\ chi g = ring_1 k}
        ==> discrete_group_module k G top
              (dual_module k
                (trace_zero_module k (free_module k {i:num | i < 2})))
              (hom_module_action G
                 (trace_zero_module k (free_module k {i:num | i < 2}))
                 (hom_module_action G (free_module k {i:num | i < 2})
                    (matrix_action k r) (matrix_action k r))
                 (\g. ring_mul k (chi g)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`; `chi:H->K`]
    GROUP_MODULE_DUAL_TRACE_ZERO_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[discrete_group_module] THEN
  X_GEN_TAC `m:((num->K)->num->K)->K` THEN DISCH_TAC THEN
  MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  MAP_EVERY EXISTS_TAC
   [`G:H group`;
    `{g | g IN group_carrier G /\ (r:H->K^2^2) g = ring_matrix_1 k} INTER
     {g | g IN group_carrier G /\ (chi:H->K) g = ring_1 k}`] THEN
  ASM_SIMP_TAC[OPEN_IN_INTER] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
    EXISTS_TAC `group_carrier(FST(dual_module (k:K ring)
      (trace_zero_module k (free_module k {i:num | i < 2}))))` THEN
    ASM_SMT_TAC[group_module];
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; GROUP_ID] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; UNIT_GROUP];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; group_stabilizer] THEN
    X_GEN_TAC `g:H` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `G:H group`; `r:H->K^2^2`; `chi:H->K`;
                   `g:H`; `ring_1 k:K`; `m:((num->K)->num->K)->K`]
      DUAL_TRACE_ZERO_TWIST_ACTION_SCALAR) THEN
    ASM_REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `module k (dual_module (k:K ring)
        (trace_zero_module k (free_module k {i:num | i < 2})))`
    ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL_GEN) THEN
    ASM_REWRITE_TAC[]]);;

let FINITE_DUAL_TRACE_ZERO_MODULE = prove
 (`!k:K ring.
        field k /\ FINITE(ring_carrier k) /\
          module k (trace_zero_module (k:K ring) (free_module k {i:num | i <
          2}))
        ==> FINITE(group_carrier(FST(dual_module (k:K ring) (trace_zero_module k
          (free_module k {i:num | i < 2})))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `dual_module (k:K ring) (trace_zero_module k (free_module k {i:num | i < 2}))
     = hom_module k (trace_zero_module (k:K ring) (free_module k {i:num | i <
     2}),(ring_additive_group k,ring_mul k))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[dual_module; PAIR];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_HOM_MODULE THEN
  ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE;
                  RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[trace_zero_module] THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `group_carrier(FST(hom_module k (free_module (k:K ring) {i:num | i
    < 2},free_module (k:K ring) {i:num | i < 2})))` THEN
  REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  MATCH_MP_TAC FINITE_HOM_MODULE THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_FREE_MODULE; FINITE_NUMSEG_LT]);;

let FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_1 = prove
 (`!(qb:A ring) S (k:K ring) (M:B group#(K->B->B)) (act:(A->A)->B->B) p.
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
     FINITE S /\
   (?z. z IN ring_carrier qb /\ ring_order qb z = p) /\
   ring_char k = p /\ prime p /\
   discrete_group_module k (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
     (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) M act /\
     FINITE(group_carrier(FST M))
   ==> FINITE(group_carrier
               (FST(group_continuous_cohomology (galois_group(subfield_generated
                 (qb:A ring) {},subfield_generated qb
                 (maximal_unramified_outside (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
                 (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
                 (I:A->A)) M act 1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_EXPONENT THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`] THEN
  ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC P_FINITENESS_CONDITION_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_char(k:K ring) = p`)) THEN
    MATCH_MP_TAC MODULE_GROUP_POW_RING_CHAR THEN
    ASM_SMT_TAC[discrete_group_module; group_module]]);;

let GALOIS_GROUP_COMMUTATOR_FIXES_ROOT_OF_UNITY = prove
 (`!(qb:A ring) z N x y.
   field qb /\ z IN ring_carrier qb /\ ring_order qb z = N /\ 1 < N /\
   x IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ y IN group_carrier(galois_group(subfield_generated
     (qb:A ring) {},qb) (I:A->A))
   ==> group_mul (galois_group(subfield_generated (qb:A ring) {},qb)
     (I:A->A)) (group_inv (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) x)
         (group_mul (galois_group(subfield_generated (qb:A ring) {},qb)
           (I:A->A)) (group_inv (galois_group(subfield_generated (qb:A ring)
           {},qb) (I:A->A)) y) (group_mul
           (galois_group(subfield_generated (qb:A ring) {},qb)
           (I:A->A)) x y)) z = z`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `w = group_mul (galois_group(subfield_generated (qb:A ring) {},qb)
     (I:A->A)) (group_inv (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) x)
          (group_mul (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_inv (galois_group(subfield_generated (qb:A
            ring) {},qb) (I:A->A)) y) (group_mul
            (galois_group(subfield_generated (qb:A ring) {},qb)
            (I:A->A)) x y))` THEN
  SUBGOAL_THEN `(w:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},qb) (I:A->A))` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `N:num`; `z:A`]
    CYCLOTOMIC_CHARACTER_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_RULE `1 < N ==> ~(N = 0:num)`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `cyclotomic_character (qb:A ring) N w = &1` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A)`; `unit_group(integer_mod_ring N)`;
                   `cyclotomic_character (qb:A ring) N`;
                   `group_inv (galois_group(subfield_generated (qb:A ring)
                     {},qb) (I:A->A)) x`;
                     `group_inv (galois_group(subfield_generated (qb:A ring)
                     {},qb) (I:A->A)) y`]
      GROUP_HOMOMORPHISM_COMMUTATOR_COMMUTING) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN ANTS_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[abelian_group] ABELIAN_UNIT_GROUP) THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[GROUP_INV];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING; INT_REM_EQ_SELF] THEN
    UNDISCH_TAC `1 < (N:num)` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `N:num`; `z:A`; `w:A->A`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_RULE `1 < N ==> ~(N = 0:num)`] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT2) THEN
  ASM_SIMP_TAC[NUM_OF_INT_OF_NUM; RING_POW_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `ring_order (qb:A ring) z = N`)) THEN
  ASM_SIMP_TAC[RING_POW_RING_ORDER]);;

let GALOIS_GROUP_ROOT_OF_UNITY_FIXER = prove
 (`!(qb:A ring) p m z.
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   prime p /\ ~(p = 2) /\ ~(m = 0) /\
   z IN ring_carrier qb /\ ring_order qb z = p EXP m
   ==> {g | g IN group_carrier(galois_group(subfield_generated (qb:A ring)
     {},qb) (I:A->A)) /\ g z =
     z} normal_subgroup_of (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\
       ?g0. g0 IN group_carrier(galois_group(subfield_generated (qb:A ring)
         {},qb) (I:A->A)) /\
            group_carrier(subgroup_generated (galois_group(subfield_generated
              (qb:A ring) {},qb) (I:A->A))
              (g0 INSERT {g | g IN group_carrier(galois_group(subfield_generated
                (qb:A ring) {},qb) (I:A->A)) /\ g z = z})) =
            group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < p EXP m /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p = 2:num)` THEN UNDISCH_TAC `~(m = 0:num)` THEN
    REWRITE_TAC[IMP_IMP] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `p <= x /\ 2 <= p ==> 1 < (x:num)`) THEN
      CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
      REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id(unit_group(integer_mod_ring(p EXP m))) = &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING; INT_REM_EQ_SELF] THEN
    UNDISCH_TAC `1 < p EXP m` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{g | g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ g z = z} =
    group_kernel (galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A),unit_group(integer_mod_ring(p EXP m)))
      (cyclotomic_character qb (p EXP m))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `g:A->A` THEN
    ASM_CASES_TAC `(g:A->A) IN group_carrier(galois_group(subfield_generated
      (qb:A ring) {},qb) (I:A->A))` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`qb:A ring`; `p EXP m`; `z:A`; `g:A->A`; `&1:int`]
      CYCLOTOMIC_CHARACTER_UNIQUE) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 ARITH_RULE `1 < N ==> ~(N = 0:num)`] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
       ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `&1:int`)) THEN
      REWRITE_TAC[GROUP_ID];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN ASM_SIMP_TAC[RING_POW_1] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p EXP m`; `z:A`]
    CYCLOTOMIC_CHARACTER_EPIMORPHISM) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 < N ==> ~(N = 0:num)`;
               GALOIS_IMP_NORMAL_EXTENSION] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
    ASM_SIMP_TAC[GROUP_EPIMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC GROUP_EPIMORPHISM_CYCLIC_KERNEL_GENERATED THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `p EXP m` GROUP_ISOMORPHISM_MODMUL_UNIT_GROUP) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 < N ==> ~(N = 0:num)`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `modmul_group(p EXP m) isomorphic_group
      unit_group(integer_mod_ring(p EXP m))`
    (fun th -> REWRITE_TAC[GSYM(MATCH_MP ISOMORPHIC_GROUP_CYCLICITY th)]) THENL
     [REWRITE_TAC[isomorphic_group] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CYCLIC_MODMUL_GROUP] THEN
    REPEAT DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`p:num`; `m:num`] THEN
    ASM_REWRITE_TAC[]]);;

let CYCLOTOMIC_CHARACTER_FIXER_ROOT_OF_UNITY = prove
 (`!(qb:A ring) p m z g.
   field qb /\ prime p /\ ~(m = 0) /\
   z IN ring_carrier qb /\ ring_order qb z = p EXP m /\
   g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ g z = z
   ==> cyclotomic_character qb p g = &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 < (p:num)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `z1 = ring_pow (qb:A ring) z (p EXP (m - 1))` THEN
  SUBGOAL_THEN `(z1:A) IN ring_carrier qb /\ ring_order qb z1 = p`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z1" THEN ASM_SIMP_TAC[RING_POW] THEN
    MP_TAC(ISPECL [`qb:A ring`; `z:A`; `p EXP (m - 1)`] RING_ORDER_POW) THEN
    ASM_REWRITE_TAC[EXP_EQ_0] THEN ANTS_TAC THENL
     [MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `p EXP m = p EXP (m - 1) * p` SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[DIV_MULT; EXP_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism qb (g:A->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) z1 = z1` ASSUME_TAC THENL
   [EXPAND_TAC "z1" THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
      GEN_REWRITE_RULE I [ring_automorphism]) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `group_id(unit_group(integer_mod_ring p)) = &1` ASSUME_TAC
  THENL
   [REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING; INT_REM_EQ_SELF] THEN
    UNDISCH_TAC `1 < (p:num)` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `z1:A`; `g:A->A`; `&1:int`]
    CYCLOTOMIC_CHARACTER_UNIQUE) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `&1:int`)) THEN
    REWRITE_TAC[GROUP_ID];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[NUM_OF_INT_OF_NUM; RING_POW_1]]);;

let CYCLOTOMIC_CHARACTER_MOD_PROPERTIES = prove
 (`!(qb:A ring) (k:K ring) p.
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   (?z. z IN ring_carrier qb /\ ring_order qb z = p) /\
   prime p /\ ~(p = 2) /\ ring_char k = p
   ==> (!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
     {},qb) (I:A->A))
            ==> ring_pow k (ring_of_int k (cyclotomic_character qb p g))
                  (ring_char k - 1) = ring_1 k) /\
       (?g. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
         {},qb) (I:A->A)) /\
            ring_of_int k (cyclotomic_character qb p g) = ring_of_num k 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= (p:num)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `z:A`]
    CYCLOTOMIC_CHARACTER_EPIMORPHISM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `p:num` UNIT_GROUP_INTEGER_MOD_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `cyclotomic_character (qb:A ring) p g IN
      IMAGE (&) {a | a < p /\ coprime(a,p)}`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(rhs(concl th)) &&
        is_const(fst(strip_comb(rhs(concl th)))) &&
        fst(dest_const(fst(strip_comb(rhs(concl th))))) = "IMAGE")) THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_POW; INT_OF_NUM_POW; RING_OF_INT_OF_NUM;
                    GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN
    MATCH_MP_TAC FERMAT_LITTLE_PRIME THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `&2:int IN group_carrier(unit_group(integer_mod_ring p))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `2:num` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      is_const(fst(strip_comb(lhs(concl th)))) &&
      fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE")) THEN
    REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM]]);;

let CYCLOTOMIC_CHARACTER_MOD_FINITE_LEVEL = prove
 (`!(qb:A ring) (k:K ring) p.
   field qb /\ prime p /\ (?z. z IN ring_carrier qb /\ ring_order qb z = p)
   ==> galois_rep_finite_level (subfield_generated (qb:A ring) {},qb) I
     (unit_group k) ((\g:A->A. ring_of_int (k:K ring) (cyclotomic_character
     (qb:A ring) p g)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[galois_rep_finite_level] THEN
  EXISTS_TAC `{z:A}` THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; EMPTY_SUBSET; IN_SING;
                  NOT_IN_EMPTY; UNIT_GROUP] THEN
  X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `1:num`; `z:A`; `g:A->A`]
    CYCLOTOMIC_CHARACTER_FIXER_ROOT_OF_UNITY) THEN
  ASM_SIMP_TAC[EXP_1; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_OF_INT_1]);;

let CROSSED_HOMOMORPHISM_UNRAMIFIED_OUTSIDE_PULLBACK = prove
 (`!(qb:A ring) S (R:C ring) (M:B group#(C->B->B)) (act:(A->A)->B->B)
    (actq:(A->A)->B->B) (c:(A->A)->B).
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   group_module R (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) M act /\
   (!g x. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ x IN group_carrier(FST M)
          ==> actq g x = act ((\x. if x IN maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) I
            (S:(A->bool)->bool) then g x else x)) x) /\
   c IN crossed_homomorphisms (galois_group(subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) M
     act
   ==> RESTRICTION (group_carrier(galois_group(subfield_generated (qb:A ring)
     {},qb) (I:A->A))) (\g. c((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x))) IN
       crossed_homomorphisms (galois_group(subfield_generated (qb:A ring)
         {},qb) (I:A->A)) M actq /\
       (RESTRICTION (group_carrier(galois_group(subfield_generated (qb:A ring)
         {},qb) (I:A->A))) (\g. c((\x. if x IN
         maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then g x else x))) IN
        principal_crossed_homomorphisms (galois_group(subfield_generated (qb:A
          ring) {},qb) (I:A->A)) M actq
        ==> c IN principal_crossed_homomorphisms
          (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
          (I:A->A)) M act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[group_epimorphism] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  UNDISCH_TAC `(c:(A->A)->B) IN crossed_homomorphisms
    (galois_group(subfield_generated (qb:A ring) {},subfield_generated
    qb (maximal_unramified_outside (subfield_generated qb {},qb) I
    (S:(A->bool)->bool))) (I:A->A))
                 (M:B group#(C->B->B)) act` THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION; GROUP_MUL] THEN ASM_SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`g:A->A`; `h:A->A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `group_mul
        (galois_group(subfield_generated (qb:A ring) {},qb)
        (I:A->A))`))
      (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S:(A->bool)->bool))) (I:A->A))` THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `h:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?g. g IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},qb) (I:A->A)) /\
    (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
    {},qb) I (S:(A->bool)->bool) then g x else x) = h`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `g:A->A`) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[]);;

let GALOIS_DUAL_TRACE_ZERO_TWIST_UNRAMIFIED_OUTSIDE = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) S p.
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   (?z. z IN ring_carrier qb /\ ring_order qb z = p) /\
   field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
   prime p /\ ~(p = 2) /\
   (!x. x IN ring_carrier qb /\ ring_pow qb x p = ring_1 qb ==>
     x IN maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)) /\
   (!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) ==> r((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x)) = r g) /\
   residual_galois_rep (subfield_generated (qb:A ring) {},qb) I k r
   ==> group_homomorphism(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A),general_linear_group k)
     r /\
       group_homomorphism(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
         (I:A->A),unit_group k) ((\g:A->A. ring_of_int (k:K ring)
         (cyclotomic_character (qb:A ring) p g))) /\
       (!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
         {},qb) (I:A->A))
            ==> ring_of_int k (cyclotomic_character qb p ((\x. if x IN
              maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then g x else x))) =
                ring_of_int k (cyclotomic_character qb p g)) /\
       profinite_group (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
         (I:A->A)) (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
         (I:A->A)) /\
       discrete_group_module k (galois_group(subfield_generated (qb:A ring)
         {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
         (I:A->A)) (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
         (I:A->A)) (dual_module (k:K ring) (trace_zero_module k (free_module k
         {i:num | i < 2}))) (hom_module_action (galois_group(subfield_generated
         (qb:A ring) {},subfield_generated qb
         (maximal_unramified_outside (subfield_generated qb {},qb) I
         (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module (k:K ring)
         (free_module k {i:num | i < 2})) (hom_module_action
         (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
         (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
         (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int k
         (cyclotomic_character qb p g)))) /\
       (!g x. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
         {},qb) (I:A->A)) /\
         x IN group_carrier(FST(dual_module (k:K ring) (trace_zero_module k
         (free_module k {i:num | i < 2}))))
              ==> hom_module_action (galois_group(subfield_generated (qb:A ring)
                {},qb) (I:A->A)) (trace_zero_module (k:K ring)
                (free_module k {i:num | i < 2})) (hom_module_action
                (galois_group(subfield_generated (qb:A ring) {},qb)
                (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
                (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g.
                ring_mul k (ring_of_int k (cyclotomic_character qb p g))) g x =
                hom_module_action (galois_group(subfield_generated (qb:A ring)
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
                (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num |
                i < 2})) (hom_module_action (galois_group(subfield_generated
                (qb:A ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
                ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                (matrix_action k r)) (\g. ring_mul k (ring_of_int k
                (cyclotomic_character qb p g))) ((\x. if x IN
                maximal_unramified_outside (subfield_generated (qb:A ring)
                {},qb) I (S:(A->bool)->bool) then g x else x)) x) /\
       (!g x. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
         {},qb) (I:A->A)) /\
         (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
         {},qb) I (S:(A->bool)->bool) then g x else x) = I /\
              x IN group_carrier(FST(dual_module (k:K ring) (trace_zero_module k
                (free_module k {i:num | i < 2}))))
              ==> hom_module_action (galois_group(subfield_generated (qb:A ring)
                {},qb) (I:A->A)) (trace_zero_module (k:K ring)
                (free_module k {i:num | i < 2})) (hom_module_action
                (galois_group(subfield_generated (qb:A ring) {},qb)
                (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
                (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g.
                ring_mul k (ring_of_int k (cyclotomic_character qb p g))) g x =
                x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `zp:A` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0:num) /\ ~(ring_char(k:K ring) divides 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `2:num`] DIVIDES_PRIME_PRIME) THEN
    ASM_REWRITE_TAC[PRIME_2];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
    THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
        ==> ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p
              ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
                ring) {},qb) I (S:(A->bool)->bool) then g x else x))) =
            ring_of_int k (cyclotomic_character qb p g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism(galois_group(subfield_generated (qb:A ring)
    {},qb) (I:A->A),unit_group k) ((\g:A->A. ring_of_int (k:K ring)
    (cyclotomic_character (qb:A ring) p g)))` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_MOD_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `zp:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A),general_linear_group k)
     (r:(A->A)->K^2^2) /\
    group_homomorphism(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A),unit_group k)
      ((\g:A->A. ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p
      g)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GALOIS_GROUP_HOMOMORPHISM_UNRAMIFIED_OUTSIDE THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ x IN group_carrier(FST(dual_module (k:K ring)
     (trace_zero_module k (free_module k {i:num | i < 2}))))
          ==> hom_module_action (galois_group(subfield_generated (qb:A ring)
            {},qb) (I:A->A)) (trace_zero_module (k:K ring) (free_module
            k {i:num | i < 2})) (hom_module_action
            (galois_group(subfield_generated (qb:A ring) {},qb)
            (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
            (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int
            k (cyclotomic_character qb p g))) g x =
            hom_module_action (galois_group(subfield_generated (qb:A ring)
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
            (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num | i <
            2})) (hom_module_action (galois_group(subfield_generated (qb:A ring)
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
            (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
            (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int
            k (cyclotomic_character qb p g))) ((\x. if x IN
            maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then g x else x)) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN AP_THM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `k:K ring`;
                   `r:(A->A)->K^2^2`; `(\g:A->A. ring_of_int (k:K ring)
                     (cyclotomic_character (qb:A ring) p g))`; `g:A->A`]
      DUAL_TRACE_ZERO_TWIST_ACTION_RESTRICTION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)`;
     `krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)`; `k:K ring`;
     `r:(A->A)->K^2^2`; `(\g:A->A. ring_of_int (k:K ring) (cyclotomic_character
     (qb:A ring) p g))`]
      DISCRETE_GROUP_MODULE_DUAL_TRACE_ZERO_TWIST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`;
                     `general_linear_group k:(K^2^2)group`;
                     `r:(A->A)->K^2^2`]
        GALOIS_REP_UNRAMIFIED_OUTSIDE_OPEN_KERNEL) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `unit_group k:K group`;
                     `(\g:A->A. ring_of_int (k:K ring) (cyclotomic_character
                       (qb:A ring) p g))`]
                       GALOIS_REP_UNRAMIFIED_OUTSIDE_OPEN_KERNEL) THEN
      REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC CYCLOTOMIC_CHARACTER_MOD_FINITE_LEVEL THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `zp:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(r:(A->A)->K^2^2) g = ring_matrix_scalar k (ring_1 k) /\
                ring_of_int k (cyclotomic_character qb p g) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN
    MP_TAC(MATCH_MP (ASSUME `!g. g IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A))
        ==> (r:(A->A)->K^2^2)((\x. if x IN maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)
          then g x else x)) = r g`)
      (ASSUME `(g:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
        ring) {},qb) (I:A->A))`)) THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:A->A) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
        (I:A->A))`) o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "cyclotomic_character")) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "hom_module_action")) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism] o check (fun th ->
        concl th = `group_homomorphism(galois_group(subfield_generated (qb:A
          ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
          (I:A->A),general_linear_group k)
                      (r:(A->A)->K^2^2)`)) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism] o check (fun th ->
        concl th = `group_homomorphism(galois_group(subfield_generated (qb:A
          ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
          (I:A->A),unit_group k) ((\g:A->A. ring_of_int (k:K ring)
          (cyclotomic_character (qb:A ring) p g)))`)) THEN
    REWRITE_TAC[GALOIS_GROUP; GENERAL_LINEAR_GROUP; UNIT_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`k:K ring`;
    `galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)`;
    `r:(A->A)->K^2^2`; `(\g:A->A. ring_of_int (k:K ring) (cyclotomic_character
    (qb:A ring) p g))`;
                 `g:A->A`; `ring_1 k:K`; `x:((num->K)->num->K)->K`]
    DUAL_TRACE_ZERO_TWIST_ACTION_SCALAR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `module k (dual_module (k:K ring) (trace_zero_module k
    (free_module k {i:num | i < 2})))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`;
     `galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)`;
     `r:(A->A)->K^2^2`; `(\g:A->A. ring_of_int (k:K ring) (cyclotomic_character
     (qb:A ring) p g))`]
      GROUP_MODULE_DUAL_TRACE_ZERO_TWIST) THEN
    ASM_SIMP_TAC[group_module];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL_GEN) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The choice of the Taylor-Wiles primes and the dual Selmer group (B8). A   *)
(* coboundary on the decomposition group at one place over q gives one at    *)
(* every place over q                                                        *)
(* (CROSSED_HOMOMORPHISM_COBOUNDARY_DECOMPOSITION_TRANSPORT, by              *)
(* conjugation), so the classes that are coboundaries on the decomposition   *)
(* groups over q form a submodule of H^1(G_S,Ms)                             *)
(* (SUBMODULE_GALOIS_COHOMOLOGY_1_LOCALLY_TRIVIAL); for (q) not in S such a  *)
(* coboundary for c o res_{S'} makes c vanish on the inertia at every place  *)
(* over q (CROSSED_HOMOMORPHISM_COBOUNDARY_INERTIA_TRANSPORT). A nonzero     *)
(* class misses the submodule at some admissible q outside any finite set    *)
(* (TAYLOR_WILES_PRIME_NOT_LOCALLY_TRIVIAL); a dual Selmer class over G_{S u *)
(* Q} is inflated from G_S and is locally trivial at Q, hence 0              *)
(* (TAYLOR_WILES_DUAL_SELMER_VANISHING); with FINITE_DIMENSIONAL_CHOICE this *)
(* gives TAYLOR_WILES_PRIMES_DUAL_SELMER_Q.                                  *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISM_COBOUNDARY_INERTIA_TRANSPORT = prove
 (`!(qb:A ring) S S' (R:C ring) (M:B group#(C->B->B)) (act':(A->A)->B->B)
    (c:(A->A)->B) q v m mm.
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   group_module R (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) M act' /\
   c IN crossed_homomorphisms (galois_group(subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) M
     act' /\
   prime q /\
   ~(ideal_generated (ring_of_integers(subfield_generated (qb:A ring) {})) {ring_of_num qb q} IN S) /\
   (!g x. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ (\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
     g x else x) = I /\
          x IN group_carrier(FST M)
          ==> act' ((\x. if x IN maximal_unramified_outside (subfield_generated
            (qb:A ring) {},qb) I (S':(A->bool)->bool) then g x else x))
            x = x) /\
   valuation_lies_over qb (v,m) q /\ mm IN group_carrier(FST M) /\
   (!d. d IN group_carrier
              (decomposition_group(subfield_generated (qb:A ring) {},qb) I
                 (m INTER ring_carrier(ring_of_integers qb)))
        ==> c ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
          ring) {},qb) I (S':(A->bool)->bool) then d x else x)) =
          group_div (FST M) (act' ((\x. if x IN maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool)
          then d x else x)) mm) mm)
   ==> !v' m' d. valuation_lies_over qb (v',m') q /\
                 d IN group_carrier
                       (inertia_group(subfield_generated (qb:A ring) {},qb) I (subring_generated qb v') m')
                 ==> c ((\x. if x IN maximal_unramified_outside
                   (subfield_generated (qb:A ring) {},qb) I
                   (S':(A->bool)->bool) then d x else x)) = group_id(FST M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`v':A->bool`; `m':A->bool`; `d:A->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S':(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_epimorphism] o CONJUNCT1)
    THEN
  DISCH_THEN(fun th ->
    let th1 = REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
               (CONJUNCT1(REWRITE_RULE[group_homomorphism] th)) in
    MAP_EVERY (fun (s,t) -> LABEL_TAC s (BETA_RULE t))
     ["rpin",th1; "rpmul",MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      "rpinv",MATCH_MP GROUP_HOMOMORPHISM_INV th]) THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  MP_TAC(ISPECL [`qb:A ring`; `v':A->bool`; `m':A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`] QBAR_VALUATION_SUBRING_TRANSITIVE)
                   THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `v':A->bool`;
                 `m':A->bool`; `f:A->A`] INERTIA_GROUP_VALUATION_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "inertia_group")) (concl th) &&
      free_in `d:A->A` (concl th)))) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:A->A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
    THEN
  SUBGOAL_THEN `(d0:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},qb) (I:A->A))` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP
      (REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) o
      REWRITE_RULE[inertia_group] o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "inertia_group")) (concl th) &&
      free_in `d0:A->A` (concl th)));
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. if x IN maximal_unramified_outside (subfield_generated
    (qb:A ring) {},qb) I (S:(A->bool)->bool) then d0 x else x) =
    I` ASSUME_TAC THENL
   [MATCH_MP_TAC QBAR_INERTIA_GROUP_FIXES_MAXIMAL_UNRAMIFIED THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d0:A->A) IN group_carrier
      (decomposition_group(subfield_generated (qb:A ring) {},qb) I
        (m INTER ring_carrier(ring_of_integers qb)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[inertia_group] o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "inertia_group")) (concl th) &&
      free_in `d0:A->A` (concl th))) THEN
    REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC(SET_RULE `!s t (x:A->A). s SUBSET t ==> x IN s ==>
      x IN t`) THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:(A->A)->B) ((\x. if x IN maximal_unramified_outside
    (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool) then
    d0 x else x)) = group_id(FST(M:B group#(C->B->B)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
     `(d0:A->A) IN group_carrier
        (decomposition_group(subfield_generated (qb:A ring) {},qb) I
          (m INTER ring_carrier(ring_of_integers qb)))`) o
      check (fun th -> is_forall(concl th) &&
        free_in `mm:B` (concl th))) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(d0:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
        ring) {},qb) (I:A->A))`) (CONJ
      (ASSUME `(\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
        ring) {},qb) I (S:(A->bool)->bool) then d0 x else x) = I`)
      (ASSUME `(mm:B) IN group_carrier(FST(M:B group#(C->B->B)))`)))]) o
      check (fun th -> is_forall(concl th) &&
        free_in `act':(A->A)->B->B` (concl th) &&
        free_in `S:(A->bool)->bool` (concl th))) THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_inv (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) f IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},qb) (I:A->A)) /\
                group_mul (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) d0 (group_inv
                  (galois_group(subfield_generated (qb:A ring) {},qb)
                  (I:A->A)) f) IN group_carrier(galois_group(subfield_generated
                  (qb:A ring) {},qb) (I:A->A))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) (group_inv
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated qb {},qb) I
     (S':(A->bool)->bool))) (I:A->A)) ((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool) then
     (group_inv (galois_group(subfield_generated (qb:A ring) {},qb)
     (I:A->A)) f) x else x)))
      (group_mul (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
        (I:A->A)) ((\x. if x IN maximal_unramified_outside (subfield_generated
        (qb:A ring) {},qb) I (S':(A->bool)->bool) then d0 x else x))
        ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
        {},qb) I (S':(A->bool)->bool) then (group_inv
        (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
        f) x else x))) =
    (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
      {},qb) I (S':(A->bool)->bool) then (f o d0 o inverse f) x else
      x)`
  (SUBST1_TAC o SYM) THENL
   [USE_THEN "rpinv" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `group_inv (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) f IN group_carrier(galois_group(subfield_generated
        (qb:A ring) {},qb) (I:A->A))`))]) THEN
    SIMP_TAC[GROUP_INV_INV; ASSUME `(f:A->A) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A))`] THEN
    USE_THEN "rpmul" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
      (ASSUME `(d0:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
        ring) {},qb) (I:A->A))`)
      (ASSUME `group_inv (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) f IN group_carrier(galois_group(subfield_generated
        (qb:A ring) {},qb) (I:A->A))`)))]) THEN
    USE_THEN "rpmul" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
      (ASSUME `(f:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
        ring) {},qb) (I:A->A))`)
      (ASSUME `group_mul (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) d0 (group_inv (galois_group(subfield_generated (qb:A
        ring) {},qb) (I:A->A)) f) IN
               group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))`)))]) THEN
    REWRITE_TAC[GALOIS_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC CROSSED_HOMOMORPHISM_KERNEL_TRIVIAL_ACTION_CONJUGATE THEN
  MAP_EVERY EXISTS_TAC [`R:C ring`; `act':(A->A)->B->B`] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "rpin" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "rpin" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]));;

let CROSSED_HOMOMORPHISM_COBOUNDARY_DECOMPOSITION_TRANSPORT = prove
 (`!(qb:A ring) S (R:C ring) (M:B group#(C->B->B)) (act:(A->A)->B->B)
    (c:(A->A)->B) q v m v' m' mm.
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   group_module R (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) M act /\
   c IN crossed_homomorphisms (galois_group(subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) M
     act /\
   prime q /\ valuation_lies_over qb (v,m) q /\
   valuation_lies_over qb (v',m') q /\
   mm IN group_carrier(FST M) /\
   (!d. d IN group_carrier
              (decomposition_group(subfield_generated (qb:A ring) {},qb) I
                 (m INTER ring_carrier(ring_of_integers qb)))
        ==> c ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
          ring) {},qb) I (S:(A->bool)->bool) then d x else x)) =
          group_div (FST M) (act ((\x. if x IN maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)
          then d x else x)) mm) mm)
   ==> ?mm'. mm' IN group_carrier(FST M) /\
             !d. d IN group_carrier
                        (decomposition_group(subfield_generated (qb:A ring)
                          {},qb) I
                           (m' INTER ring_carrier(ring_of_integers qb)))
                 ==> c ((\x. if x IN maximal_unramified_outside
                   (subfield_generated (qb:A ring) {},qb) I
                   (S:(A->bool)->bool) then d x else x)) =
                   group_div (FST M) (act ((\x. if x IN
                   maximal_unramified_outside (subfield_generated (qb:A ring)
                   {},qb) I (S:(A->bool)->bool) then d x else x)) mm')
                   mm'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_epimorphism] o CONJUNCT1)
    THEN
  DISCH_THEN(fun th ->
    let th1 = REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
               (CONJUNCT1(REWRITE_RULE[group_homomorphism] th)) in
    MAP_EVERY (fun (s,t) -> LABEL_TAC s (BETA_RULE t))
     ["rin",th1; "rmul",MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      "rinv",MATCH_MP GROUP_HOMOMORPHISM_INV th]) THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  MP_TAC(ISPECL [`qb:A ring`; `v':A->bool`; `m':A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`] QBAR_VALUATION_SUBRING_TRANSITIVE)
                   THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(\x. if x IN maximal_unramified_outside (subfield_generated
    (qb:A ring) {},qb) I (S:(A->bool)->bool) then f x else x) IN
    group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S:(A->bool)->bool))) (I:A->A))` ASSUME_TAC THENL
   [USE_THEN "rin" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
  EXISTS_TAC `act ((\x. if x IN maximal_unramified_outside (subfield_generated
    (qb:A ring) {},qb) I (S:(A->bool)->bool) then f x else x))
    (group_mul (FST(M:B group#(C->B->B))) mm
               ((c:(A->A)->B) (group_inv (galois_group(subfield_generated (qb:A
                 ring) {},subfield_generated qb
                 (maximal_unramified_outside (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) ((\x. if x IN
                 maximal_unramified_outside (subfield_generated (qb:A ring)
                 {},qb) I (S:(A->bool)->bool) then f x else x))))):B`
                 THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[crossed_homomorphisms;
      IN_ELIM_THM] o check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in is_forall b) &&
    can (find_term (fun t -> t = `act:(A->A)->B->B`)) (concl th) &&
    not(can (find_term (fun t -> t = `c:(A->A)->B`)) (concl th)) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "IN"))
      (snd(dest_imp(snd(strip_forall(concl th))))))) THEN
  ASM_SIMP_TAC[GROUP_INV];
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    lhand(lhs(concl th)) = `f:A->A` &&
    rhs(concl th) = `m' INTER ring_carrier(ring_of_integers(qb:A ring))`)) THEN
  ASM_SIMP_TAC[DECOMPOSITION_GROUP_CONJUGATE] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `d:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(d:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},qb) (I:A->A))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> free_in `d:A->A` (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "decomposition_group")) (concl th))) THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `f o d o inverse f =
                group_mul (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_mul (galois_group(subfield_generated
                  (qb:A ring) {},qb) (I:A->A)) f d) (group_inv
                  (galois_group(subfield_generated (qb:A ring) {},qb)
                  (I:A->A)) (f:A->A))`
  SUBST1_TAC THENL [REWRITE_TAC[GALOIS_GROUP; o_ASSOC]; ALL_TAC] THEN
  USE_THEN "rmul" (fun th -> ASM_SIMP_TAC[th; GROUP_MUL; GROUP_INV]) THEN
  USE_THEN "rinv" (fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN `(\x. if x IN maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) I (S:(A->bool)->bool) then d x else x) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A))` ASSUME_TAC THENL
   [USE_THEN "rin" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
  MP_TAC(ISPECL [`R:C ring`;
    `galois_group(subfield_generated (qb:A ring) {},subfield_generated
    qb (maximal_unramified_outside (subfield_generated qb {},qb) I
    (S:(A->bool)->bool))) (I:A->A)`; `M:B group#(C->B->B)`; `act:(A->A)->B->B`;
                 `c:(A->A)->B`; `group_inv (galois_group(subfield_generated
                   (qb:A ring) {},subfield_generated qb
                   (maximal_unramified_outside (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) ((\x. if x IN
                   maximal_unramified_outside (subfield_generated (qb:A ring)
                   {},qb) I (S:(A->bool)->bool) then f x else x))`;
                 `group_mul (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                   (subfield_generated qb {},qb) I
                   (S:(A->bool)->bool))) (I:A->A)) (group_mul
                   (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                   (subfield_generated qb {},qb) I
                   (S:(A->bool)->bool))) (I:A->A)) ((\x. if x IN
                   maximal_unramified_outside (subfield_generated (qb:A ring)
                   {},qb) I (S:(A->bool)->bool) then f x else x)) ((\x.
                   if x IN maximal_unramified_outside (subfield_generated (qb:A
                   ring) {},qb) I (S:(A->bool)->bool) then d x else
                   x)))
                    (group_inv (galois_group(subfield_generated (qb:A ring)
                      {},subfield_generated qb
                      (maximal_unramified_outside (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) ((\x. if x IN
                      maximal_unramified_outside (subfield_generated (qb:A ring)
                      {},qb) I (S:(A->bool)->bool) then f x else x)))`;
                      `mm:B`]
    CROSSED_HOMOMORPHISM_COBOUNDARY_CONJUGATE) THEN
  ASM_SIMP_TAC[GROUP_INV_INV; GROUP_INV; GROUP_MUL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
      (group_mul (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        (group_inv (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
        {},qb) I (S:(A->bool)->bool) then f x else x)))
        (group_mul (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
          (I:A->A)) (group_mul (galois_group(subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
          (I:A->A)) ((\x. if x IN maximal_unramified_outside (subfield_generated
          (qb:A ring) {},qb) I (S:(A->bool)->bool) then f x else x))
          ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
          ring) {},qb) I (S:(A->bool)->bool) then d x else x)))
           (group_inv (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
             (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
             (I:A->A)) ((\x. if x IN maximal_unramified_outside
             (subfield_generated (qb:A ring) {},qb) I
             (S:(A->bool)->bool) then f x else x)))))
      ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
        {},qb) I (S:(A->bool)->bool) then f x else x)) =
        (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
        {},qb) I (S:(A->bool)->bool) then d x else x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(GROUP_RULE
     `!G a b:A. a IN group_carrier G /\ b IN group_carrier G
                ==> group_mul G
                     (group_mul G (group_inv G a)
                       (group_mul G (group_mul G a b) (group_inv G a))) a =
                         b`) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let SUBMODULE_GALOIS_COHOMOLOGY_1_LOCALLY_TRIVIAL = prove
 (`!(qb:A ring) S (R:C ring) (M:B group#(C->B->B)) (act:(A->A)->B->B) q.
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   discrete_group_module R (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
     (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) M act /\ prime q
   ==> ?w. submodule R (group_continuous_cohomology
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated qb {},qb) I
     (S:(A->bool)->bool))) (I:A->A)) (krull_topology(subfield_generated (qb:A
     ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) M
     act 1) w /\
           !c. c IN continuous_crossed_homomorphisms
             (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
             (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
             (I:A->A)) (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
             (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
             (I:A->A)) M act
               ==> (right_coset
                     (subgroup_generated (FST(group_cochains
                       (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I
                       (S:(A->bool)->bool))) (I:A->A)) M 1))
                        (group_continuous_cocycles
                          (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                          (subfield_generated qb {},qb) I
                          (S:(A->bool)->bool))) (I:A->A))
                          (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                          (subfield_generated qb {},qb) I
                          (S:(A->bool)->bool))) (I:A->A)) M act 1))
                     (group_continuous_coboundaries
                       (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I
                       (S:(A->bool)->bool))) (I:A->A))
                       (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I
                       (S:(A->bool)->bool))) (I:A->A)) M act 1)
                     (RESTRICTION (group_tuples (galois_group(subfield_generated
                       (qb:A ring) {},subfield_generated qb
                       (maximal_unramified_outside (subfield_generated qb
                       {},qb) I (S:(A->bool)->bool))) (I:A->A)) 1) (\t.
                       c(t 0))) IN w <=>
                    !v m. valuation_lies_over qb (v,m) q
                          ==> ?mm. mm IN group_carrier(FST M) /\
                                   !d. d IN group_carrier
                                         (decomposition_group(subfield_generated
                                           (qb:A ring) {},qb) I
                                           (m INTER
                                            ring_carrier(ring_of_integers qb)))
                                       ==> c((\x. if x IN
                                         maximal_unramified_outside
                                         (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then d x
                                         else x)) =
                                           group_div (FST M)
                                             (act ((\x. if x IN
                                               maximal_unramified_outside
                                               (subfield_generated (qb:A ring)
                                               {},qb) I
                                               (S:(A->bool)->bool) then d x else
                                               x)) mm) mm)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
    THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_THEN `m0:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (qb:A ring) (v0,m0) q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[valuation_lies_over; INT_DIVIDES_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:C ring`;
    `galois_group(subfield_generated (qb:A ring) {},subfield_generated
    qb (maximal_unramified_outside (subfield_generated qb {},qb) I
    (S:(A->bool)->bool))) (I:A->A)`;
    `krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S:(A->bool)->bool))) (I:A->A)`; `M:B group#(C->B->B)`;
                 `act:(A->A)->B->B`;
                 `decomposition_group(subfield_generated (qb:A ring) {},qb) I
                    (m0 INTER ring_carrier(ring_of_integers (qb:A ring)))`;
                 `\g:A->A. (\x. if x IN maximal_unramified_outside
                   (subfield_generated (qb:A ring) {},qb) I
                   (S:(A->bool)->bool) then g x else x)`]
    SUBMODULE_GROUP_CONTINUOUS_COHOMOLOGY_1_PULLBACK_PRINCIPAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `c:(A->A)->B` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `mm:B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
    MATCH_MP_TAC CROSSED_HOMOMORPHISM_COBOUNDARY_DECOMPOSITION_TRANSPORT THEN
    MAP_EVERY EXISTS_TAC [`R:C ring`; `q:num`; `v0:A->bool`; `m0:A->bool`;
                          `v:A->bool`; `mm:B`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
    UNDISCH_TAC `(c:(A->A)->B) IN continuous_crossed_homomorphisms
                   (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                     (subfield_generated qb {},qb) I
                     (S:(A->bool)->bool))) (I:A->A))
                     (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                     (subfield_generated qb {},qb) I
                     (S:(A->bool)->bool))) (I:A->A)) (M:B group#(C->B->B))
                     (act:(A->A)->B->B)` THEN
    ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS];
    DISCH_THEN(MP_TAC o SPECL [`v0:A->bool`; `m0:A->bool`]) THEN
    ASM_REWRITE_TAC[]]);;

let TAYLOR_WILES_PRIME_NOT_LOCALLY_TRIVIAL = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) S p n
    (c:(A->A)->((num->K)->num->K)->K) t0.
   ring_char qb = 0 /\
   galois_extension(subfield_generated (qb:A ring) {},qb) I /\
   (!m. ?z. z IN ring_carrier qb /\ ring_order qb z = p EXP m) /\
   field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
   prime p /\ ~(p = 2) /\
   FINITE S /\
   ideal_generated (ring_of_integers(subfield_generated (qb:A ring) {})) {ring_of_num qb p} IN S /\
   (!g. r g = r ((\x. if x IN maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) I (S:(A->bool)->bool) then g x else x))) /\
   residual_galois_rep (subfield_generated (qb:A ring) {},qb) I k r /\
   galois_rep_absolutely_irreducible (subfield_generated (qb:A ring) {},qb) I k r /\
   (!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
        ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                  ring_matrix_trace k (r g) = ring_add k x y /\
                  ring_matrix_det k (r g) = ring_mul k x y) /\
   (!u. u subgroup_of (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\
        {left_coset (galois_group(subfield_generated (qb:A ring) {},qb)
          (I:A->A)) g u | g | g IN group_carrier(galois_group(subfield_generated
          (qb:A ring) {},qb) (I:A->A))} HAS_SIZE 2
        ==> absolutely_irreducible_group_module k
              (subgroup_generated (galois_group(subfield_generated (qb:A ring)
                {},qb) (I:A->A)) u)
              (free_module k {i | i < dimindex(:2)}) (matrix_action k r)) /\
   (p = 3
    ==> ~(9 divides CARD(IMAGE (matrix_action k r)
      (group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
      (I:A->A)))))) /\
   c IN continuous_crossed_homomorphisms (galois_group(subfield_generated (qb:A
     ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
     (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (dual_module (k:K
     ring) (trace_zero_module k (free_module k {i:num | i < 2})))
     (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module
     (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated qb {},qb) I
     (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
     (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k
     (ring_of_int k (cyclotomic_character qb p g)))) /\
   ~(c IN principal_crossed_homomorphisms (galois_group(subfield_generated (qb:A
     ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
     (dual_module (k:K ring) (trace_zero_module k (free_module k {i:num | i <
     2}))) (hom_module_action (galois_group(subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
     (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
     (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
     ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
     r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g))))) /\
   FINITE t0
   ==> ?q. prime q /\ ~(q IN t0) /\ (q == 1) (mod (p EXP n)) /\
           ~(ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
             {})) {ring_of_num qb q} IN S) /\
           galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb) I (general_linear_group k) r q /\
           (!v m f. valuation_lies_over qb (v,m) q /\
                    is_frobenius_at (subfield_generated (qb:A ring) {},qb) I (v,m) q f
                    ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                              ~(x = y) /\
                              ring_matrix_trace k (r f) = ring_add k x y /\
                              ring_matrix_det k (r f) = ring_mul k x y) /\
           (!v m mm.
              valuation_lies_over qb (v,m) q /\
              mm IN group_carrier(FST(dual_module (k:K ring) (trace_zero_module
                k (free_module k {i:num | i < 2}))))
              ==> ?d. d IN group_carrier
                            (decomposition_group (subfield_generated (qb:A ring)
                              {},qb) I
                              (m INTER ring_carrier(ring_of_integers qb))) /\
                      ~(c ((\x. if x IN maximal_unramified_outside
                        (subfield_generated (qb:A ring) {},qb) I
                        (S:(A->bool)->bool) then d x else x)) =
                        group_div (FST(dual_module (k:K ring) (trace_zero_module
                          k (free_module k {i:num | i < 2}))))
                          (hom_module_action (galois_group(subfield_generated
                          (qb:A ring) {},subfield_generated qb
                          (maximal_unramified_outside (subfield_generated qb
                          {},qb) I (S:(A->bool)->bool))) (I:A->A))
                          (trace_zero_module (k:K ring) (free_module k {i:num |
                          i < 2})) (hom_module_action
                          (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                          (subfield_generated qb {},qb) I
                          (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
                          ring) {i:num | i < 2}) (matrix_action k
                          (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul
                          k (ring_of_int k (cyclotomic_character qb p g))) ((\x.
                          if x IN maximal_unramified_outside (subfield_generated
                          (qb:A ring) {},qb) I (S:(A->bool)->bool) then
                          d x else x)) mm) mm))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (fun th ->
    let t = concl th in is_forall t &&
    (let b = snd(dest_forall t) in
     is_eq b && is_comb(rhs b) && is_abs(rand(rhs b))))) THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= (p:num) /\ ~(ring_char(k:K ring) = 2) /\
                ~(ring_char k divides 2)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `2:num`] DIVIDES_PRIME_PRIME) THEN
    ASM_REWRITE_TAC[PRIME_2];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `1:num` o check (fun th ->
    is_forall(concl th) && fst(dest_var(fst(dest_forall(concl th)))) = "m"))
    THEN REWRITE_TAC[EXP_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `zp:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUC n` o check (fun th ->
    is_forall(concl th) && fst(dest_var(fst(dest_forall(concl th)))) = "m"))
    THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
    THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  SUBGOAL_THEN `(z:A) IN maximal_unramified_outside (subfield_generated (qb:A
    ring) {},qb) I (S:(A->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `SUC n`] THEN
    ASM_REWRITE_TAC[NOT_SUC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      concl th = `ring_order (qb:A ring) z = p EXP SUC n`)) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier qb /\ ring_pow qb x p = ring_1 qb ==>
     x IN maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE
     THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1:num`] THEN ASM_REWRITE_TAC[EXP_1; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
        ==> ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p
              ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
                ring) {},qb) I (S:(A->bool)->bool) then g x else x))) =
            ring_of_int k (cyclotomic_character qb p g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A),unit_group k) ((\g:A->A. ring_of_int (k:K ring)
     (cyclotomic_character (qb:A ring) p g)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_MOD_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `zp:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A),general_linear_group k)
     (r:(A->A)->K^2^2) /\
    group_homomorphism(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A),unit_group k)
      ((\g:A->A. ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p
      g)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GALOIS_GROUP_HOMOMORPHISM_UNRAMIFIED_OUTSIDE THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
    `galois_group(subfield_generated (qb:A ring) {},subfield_generated
    qb (maximal_unramified_outside (subfield_generated qb {},qb) I
    (S:(A->bool)->bool))) (I:A->A)`; `r:(A->A)->K^2^2`;
    `(\g:A->A. ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p g))`]
    GROUP_MODULE_DUAL_TRACE_ZERO_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`;
    `galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)`;
    `r:(A->A)->K^2^2`; `(\g:A->A. ring_of_int (k:K ring) (cyclotomic_character
    (qb:A ring) p g))`]
    GROUP_MODULE_DUAL_TRACE_ZERO_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ x IN group_carrier(FST(dual_module (k:K ring)
     (trace_zero_module k (free_module k {i:num | i < 2}))))
          ==> hom_module_action (galois_group(subfield_generated (qb:A ring)
            {},qb) (I:A->A)) (trace_zero_module (k:K ring) (free_module
            k {i:num | i < 2})) (hom_module_action
            (galois_group(subfield_generated (qb:A ring) {},qb)
            (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
            (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int
            k (cyclotomic_character qb p g))) g x =
            hom_module_action (galois_group(subfield_generated (qb:A ring)
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
            (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num | i <
            2})) (hom_module_action (galois_group(subfield_generated (qb:A ring)
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
            (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
            (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int
            k (cyclotomic_character qb p g))) ((\x. if x IN
            maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then g x else x)) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN AP_THM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `k:K ring`;
                   `r:(A->A)->K^2^2`; `(\g:A->A. ring_of_int (k:K ring)
                     (cyclotomic_character (qb:A ring) p g))`; `g:A->A`]
      DUAL_TRACE_ZERO_TWIST_ACTION_RESTRICTION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:(A->A)->((num->K)->num->K)->K) IN
    crossed_homomorphisms (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (dual_module (k:K
      ring) (trace_zero_module k (free_module k {i:num | i < 2})))
      (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module
      (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
      (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(c:(A->A)->((num->K)->num->K)->K) IN
      continuous_crossed_homomorphisms (galois_group(subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        (dual_module (k:K ring) (trace_zero_module k (free_module k {i:num | i <
        2}))) (hom_module_action (galois_group(subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
        (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int k
        (cyclotomic_character qb p g))))` THEN
    ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `k:K ring`;
    `dual_module (k:K ring) (trace_zero_module k (free_module k {i:num | i <
    2}))`;
                 `hom_module_action (galois_group(subfield_generated (qb:A ring)
                   {},subfield_generated qb (maximal_unramified_outside
                   (subfield_generated qb {},qb) I
                   (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module (k:K ring)
                   (free_module k {i:num | i < 2})) (hom_module_action
                   (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                   (subfield_generated qb {},qb) I
                   (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K ring)
                   {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                   (matrix_action k r)) (\g. ring_mul k (ring_of_int k
                   (cyclotomic_character qb p g)))`;
                   `hom_module_action (galois_group(subfield_generated (qb:A
                   ring) {},qb) (I:A->A)) (trace_zero_module (k:K ring)
                   (free_module k {i:num | i < 2})) (hom_module_action
                   (galois_group(subfield_generated (qb:A ring) {},qb)
                   (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
                   (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g.
                   ring_mul k (ring_of_int k (cyclotomic_character qb p g)))`;
                   `c:(A->A)->((num->K)->num->K)->K`]
    CROSSED_HOMOMORPHISM_UNRAMIFIED_OUTSIDE_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `p:num`]
    CYCLOTOMIC_CHARACTER_MOD_PROPERTIES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXISTS_TAC `zp:A` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  SUBGOAL_THEN `FINITE(IMAGE (r:(A->A)->K^2^2)
    (group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
    (I:A->A))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(general_linear_group k:(K^2^2)group)` THEN
    ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP] THEN
    UNDISCH_TAC `group_homomorphism(galois_group(subfield_generated (qb:A ring)
      {},qb) (I:A->A),general_linear_group k)
                   (r:(A->A)->K^2^2)` THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
            ==> ?g. g IN group_carrier(galois_group(subfield_generated (qb:A
              ring) {},qb) (I:A->A)) /\
                    ~(ring_matrix_vector_mul k ((r:(A->A)->K^2^2) g) v IN
                      ring_vector_line k v)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2 THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `galois_rep_absolutely_irreducible (subfield_generated (qb:A
      ring) {},qb) I k
                   (r:(A->A)->K^2^2)` THEN
    REWRITE_TAC[galois_rep_absolutely_irreducible];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:K ring`; `galois_group(subfield_generated (qb:A ring) {},qb)
     (I:A->A)`; `r:(A->A)->K^2^2`;
     `(\g:A->A. ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p g))`;
    `{g | g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ g (z:A) = z}`;
      `(RESTRICTION (group_carrier(galois_group(subfield_generated (qb:A ring)
      {},qb) (I:A->A))) (\g. (c:(A->A)->((num->K)->num->K)->K) ((\x. if
      x IN maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then g x else x))))`]
    CROSSED_HOMOMORPHISMS_DUAL_TRACE_ZERO_KERNEL)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        is_eq(lhand(concl th)) && rand(lhand(concl th)) = `3:num`)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)`; `k:K ring`; `r:(A->A)->K^2^2`]
        CARD_IMAGE_MATRIX_ACTION) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        MATCH_MP_TAC GALOIS_GROUP_COMMUTATOR_FIXES_ROOT_OF_UNITY THEN
        EXISTS_TAC `p EXP SUC n` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(ARITH_RULE `p <= x /\ 2 <= p ==> 1 < (x:num)`) THEN
        CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
        REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC];
      MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)`; `k:K ring`; `matrix_action k (r:(A->A)->K^2^2)`;
                     `(\g:A->A. ring_of_int (k:K ring) (cyclotomic_character
                       (qb:A ring) p g))`] GROUP_INVARIANTS_DUAL_TWIST_TRIVIAL)
                       THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `galois_rep_absolutely_irreducible (subfield_generated (qb:A
        ring) {},qb) I k
                     (r:(A->A)->K^2^2)` THEN
      ASM_REWRITE_TAC[galois_rep_absolutely_irreducible; DIMINDEX_2] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `u:(A->A)->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `u:(A->A)->bool` o check (fun th ->
        is_forall(concl th) && can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "HAS_SIZE")) (concl th))) THEN
      ASM_REWRITE_TAC[DIMINDEX_2]];
    DISCH_THEN(X_CHOOSE_THEN `t:A->A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `SUC n`; `z:A`]
    GALOIS_GROUP_ROOT_OF_UNITY_FIXER) THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g0:A->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ g (z:A) = z
        ==> ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p g) =
            ring_1 k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`; `SUC n`; `z:A`; `g:A->A`]
      CYCLOTOMIC_CHARACTER_FIXER_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[NOT_SUC] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_OF_INT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:K^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
            ==> ?g. g IN {g | g IN group_carrier(galois_group(subfield_generated
              (qb:A ring) {},qb) (I:A->A)) /\ g (z:A) = z} /\
                    ~(ring_matrix_vector_mul k ((r:(A->A)->K^2^2) g) v IN
                      ring_vector_line k v)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_NORMAL_CYCLIC_NO_LINE_2 THEN
    MAP_EVERY EXISTS_TAC [`galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)`; `g0:A->A`] THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `u:(A->A)->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:(A->A)->bool` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "HAS_SIZE")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`;
      `subgroup_generated (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) u`;
                   `r:(A->A)->K^2^2`]
      ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:K ring`; `galois_group(subfield_generated (qb:A ring) {},qb)
     (I:A->A)`; `r:(A->A)->K^2^2`;
     `(\g:A->A. ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p g))`;
    `{g | g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) /\ g (z:A) = z}`;
      `(RESTRICTION (group_carrier(galois_group(subfield_generated (qb:A ring)
      {},qb) (I:A->A))) (\g. (c:(A->A)->((num->K)->num->K)->K) ((\x. if
      x IN maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then g x else x))))`; `t:A->A`]
    CROSSED_HOMOMORPHISMS_DUAL_TRACE_ZERO_SEED)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `s0:A->A` STRIP_ASSUME_TAC)] THEN
  UNDISCH_TAC
   `(s0:A->A) IN {g | g IN group_carrier(galois_group(subfield_generated (qb:A
     ring) {},qb) (I:A->A)) /\ g (z:A) = z}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                 `S:(A->bool)->bool`; `p:num`; `SUC n`; `z:A`;
                 `c:(A->A)->((num->K)->num->K)->K`;
                   `(\x. if x IN maximal_unramified_outside (subfield_generated
                   (qb:A ring) {},qb) I (S:(A->bool)->bool) then s0 x
                   else x)`; `t0:num->bool`]
    TAYLOR_WILES_PRIME_FROM_SEED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NOT_SUC] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        is_const(fst(strip_comb(lhs(concl th)))) &&
        fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE")) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `s0:A->A` THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`x:K`; `y:K`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `mm:((num->K)->num->K)->K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `mm:((num->K)->num->K)->K` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `s0:A->A`)) (concl th))) THEN
      ASM_SIMP_TAC[RESTRICTION]];
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `p EXP SUC n` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN ARITH_TAC]);;

let TAYLOR_WILES_DUAL_SELMER_VANISHING = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) S p Q.
   ring_char qb = 0 /\
   galois_extension(subfield_generated qb {},qb) I /\
   (!m. ?z. z IN ring_carrier qb /\ ring_order qb z = p EXP m) /\
   field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
   prime p /\ ~(p = 2) /\
   FINITE S /\
   ideal_generated (ring_of_integers(subfield_generated qb {}))
                   {ring_of_num qb p} IN S /\
   (!g. r g = r ((\x. if x IN maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) I (S:(A->bool)->bool) then g x else x))) /\
   residual_galois_rep (subfield_generated qb {},qb) I k r /\
   FINITE Q /\
   (!q. q IN Q
        ==> prime q /\
            ~(ideal_generated (ring_of_integers(subfield_generated qb {}))
                              {ring_of_num qb q} IN S)) /\
   (!c0. c0 IN continuous_crossed_homomorphisms (galois_group(subfield_generated
     (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
     (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (dual_module (k:K
     ring) (trace_zero_module k (free_module k {i:num | i < 2})))
     (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module
     (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated qb {},qb) I
     (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
     (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k
     (ring_of_int k (cyclotomic_character qb p g)))) /\
         (!q v m. q IN Q /\ valuation_lies_over qb (v,m) q
                  ==> ?mm. mm IN group_carrier(FST(dual_module (k:K ring)
                    (trace_zero_module k (free_module k {i:num | i < 2})))) /\
                           !d. d IN group_carrier
                                     (decomposition_group (subfield_generated
                                       (qb:A ring) {},qb) I
                                       (m INTER ring_carrier(ring_of_integers
                                         qb)))
                               ==> c0 ((\x. if x IN maximal_unramified_outside
                                 (subfield_generated (qb:A ring) {},qb)
                                 I (S:(A->bool)->bool) then d x else x)) =
                                   group_div (FST(dual_module (k:K ring)
                                     (trace_zero_module k (free_module k {i:num
                                     | i < 2})))) (hom_module_action
                                     (galois_group(subfield_generated (qb:A
                                     ring) {},subfield_generated qb
                                     (maximal_unramified_outside
                                     (subfield_generated qb {},qb) I
                                     (S:(A->bool)->bool))) (I:A->A))
                                     (trace_zero_module (k:K ring) (free_module
                                     k {i:num | i < 2})) (hom_module_action
                                     (galois_group(subfield_generated (qb:A
                                     ring) {},subfield_generated qb
                                     (maximal_unramified_outside
                                     (subfield_generated qb {},qb) I
                                     (S:(A->bool)->bool))) (I:A->A))
                                     (free_module (k:K ring) {i:num | i < 2})
                                     (matrix_action k (r:(A->A)->K^2^2))
                                     (matrix_action k r)) (\g. ring_mul k
                                     (ring_of_int k (cyclotomic_character qb p
                                     g))) ((\x. if x IN
                                     maximal_unramified_outside
                                     (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then d x else
                                     x)) mm) mm)
         ==> c0 IN principal_crossed_homomorphisms
           (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
           (I:A->A)) (dual_module (k:K ring) (trace_zero_module k (free_module k
           {i:num | i < 2}))) (hom_module_action
           (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
           (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num | i <
           2})) (hom_module_action (galois_group(subfield_generated (qb:A ring)
           {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
           (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
           (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int
           k (cyclotomic_character qb p g)))))
   ==> !(Gv:num->E group) topv iv Sw Ls.
             (!v. v IN Sw UNION Q
                  ==> profinite_group (Gv v) (topv v) /\
                      group_homomorphism
                        (Gv v,
                         galois_group(subfield_generated qb {},
                           subfield_generated qb
                            (maximal_unramified_outside
                              (subfield_generated qb {},qb) I
                              (S UNION
                               {ideal_generated
                                  (ring_of_integers
                                    (subfield_generated qb {}))
                                  {ring_of_num qb t} | t IN Q}))) I)
                        (iv v) /\
                      continuous_map
                        (topv v,
                         krull_topology(subfield_generated qb {},
                           subfield_generated qb
                            (maximal_unramified_outside
                              (subfield_generated qb {},qb) I
                              (S UNION
                               {ideal_generated
                                  (ring_of_integers
                                    (subfield_generated qb {}))
                                  {ring_of_num qb t} | t IN Q}))) I)
                        (iv v)) /\
             (!q. q IN Q
                  ==> ?v m. valuation_lies_over qb (v,m) q /\
                            IMAGE (\f x. if x IN maximal_unramified_outside
                                                (subfield_generated qb {},
                                                 qb) I
                                                (S UNION
                                                 {ideal_generated
                                                    (ring_of_integers
                                                      (subfield_generated qb
                                                        {}))
                                                    {ring_of_num qb t} | t IN
                                                      Q})
                                         then f x else x)
                              (group_carrier
                                (decomposition_group
                                  (subfield_generated qb {},qb) I
                                  (m INTER ring_carrier(ring_of_integers qb))))
                            SUBSET IMAGE (iv q) (group_carrier(Gv q))) /\
             (!v. v IN Sw
                  ==> Ls v =
                      group_carrier(FST(group_continuous_cohomology (Gv v) (topv
                        v)
                        (dual_module k
                           (trace_zero_module k (free_module k {i | i < 2})))
                        (\g. (hom_module_action (galois_group(subfield_generated
                          qb {},subfield_generated qb
                          (maximal_unramified_outside (subfield_generated qb
                          {},qb) I (S UNION {ideal_generated
                          (ring_of_integers(subfield_generated qb {}))
                          {ring_of_num qb t} | t IN Q}))) I) (trace_zero_module
                          k (free_module k {i | i < 2})) (hom_module_action
                          (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                          (subfield_generated qb {},qb) I (S UNION
                          {ideal_generated (ring_of_integers(subfield_generated
                          qb {})) {ring_of_num qb t} | t IN Q}))) I)
                          (free_module k {i | i < 2}) (matrix_action k r)
                          (matrix_action k r)) (\g. ring_mul k (ring_of_int k
                          (cyclotomic_character qb p g)))) (iv v g)) 1))) /\
             (!v. v IN Q
                  ==> Ls v =
                      {group_id(FST(group_continuous_cohomology (Gv v) (topv v)
                         (dual_module k
                            (trace_zero_module k (free_module k {i | i < 2})))
                         (\g. (hom_module_action
                           (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                           (subfield_generated qb {},qb) I (S UNION
                           {ideal_generated (ring_of_integers(subfield_generated
                           qb {})) {ring_of_num qb t} | t IN Q}))) I)
                           (trace_zero_module k (free_module k {i | i < 2}))
                           (hom_module_action (galois_group(subfield_generated
                           qb {},subfield_generated qb
                           (maximal_unramified_outside (subfield_generated qb
                           {},qb) I (S UNION {ideal_generated
                           (ring_of_integers(subfield_generated qb {}))
                           {ring_of_num qb t} | t IN Q}))) I) (free_module k {i
                           | i < 2}) (matrix_action k r) (matrix_action k r))
                           (\g. ring_mul k (ring_of_int k (cyclotomic_character
                           qb p g)))) (iv v g)) 1))})
             ==> module_dimension k
                   (subgroup_generated
                      (FST(group_continuous_cohomology
                        (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                        (subfield_generated qb {},qb) I (S UNION
                        {ideal_generated (ring_of_integers(subfield_generated qb
                        {})) {ring_of_num qb t} | t IN Q}))) I)
                        (krull_topology(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                        (subfield_generated qb {},qb) I (S UNION
                        {ideal_generated (ring_of_integers(subfield_generated qb
                        {})) {ring_of_num qb t} | t IN Q}))) I)
                             (dual_module k
                               (trace_zero_module k (free_module k {i | i <
                                 2})))
                             (hom_module_action (galois_group(subfield_generated
                               qb {},subfield_generated qb
                               (maximal_unramified_outside (subfield_generated
                               qb {},qb) I (S UNION {ideal_generated
                               (ring_of_integers(subfield_generated qb {})) {ring_of_num qb t} | t IN Q}))) I)
                               (trace_zero_module k (free_module k {i | i < 2}))
                               (hom_module_action
                               (galois_group(subfield_generated qb {},subfield_generated qb
                               (maximal_unramified_outside (subfield_generated
                               qb {},qb) I (S UNION {ideal_generated
                               (ring_of_integers(subfield_generated qb {})) {ring_of_num qb t} | t IN Q}))) I)
                               (free_module k {i | i < 2}) (matrix_action k r)
                               (matrix_action k r)) (\g. ring_mul k (ring_of_int
                               k (cyclotomic_character qb p g)))) 1))
                      {y | y IN group_carrier(FST(group_continuous_cohomology
                                 (galois_group(subfield_generated qb {},subfield_generated qb
                                   (maximal_unramified_outside
                                   (subfield_generated qb {},qb) I (S
                                   UNION {ideal_generated
                                   (ring_of_integers(subfield_generated qb
                                   {})) {ring_of_num qb t} | t IN Q})))
                                   I) (krull_topology(subfield_generated qb
                                   {},subfield_generated qb
                                   (maximal_unramified_outside
                                   (subfield_generated qb {},qb) I (S
                                   UNION {ideal_generated
                                   (ring_of_integers(subfield_generated qb
                                   {})) {ring_of_num qb t} | t IN Q})))
                                   I)
                                 (dual_module k
                                   (trace_zero_module k
                                      (free_module k {i | i < 2})))
                                 (hom_module_action
                                   (galois_group(subfield_generated qb {},subfield_generated qb
                                   (maximal_unramified_outside
                                   (subfield_generated qb {},qb) I (S
                                   UNION {ideal_generated
                                   (ring_of_integers(subfield_generated qb
                                   {})) {ring_of_num qb t} | t IN Q})))
                                   I) (trace_zero_module k (free_module k {i | i
                                   < 2})) (hom_module_action
                                   (galois_group(subfield_generated qb {},subfield_generated qb
                                   (maximal_unramified_outside
                                   (subfield_generated qb {},qb) I (S
                                   UNION {ideal_generated
                                   (ring_of_integers(subfield_generated qb
                                   {})) {ring_of_num qb t} | t IN Q})))
                                   I) (free_module k {i | i < 2}) (matrix_action
                                   k r) (matrix_action k r)) (\g. ring_mul k
                                   (ring_of_int k (cyclotomic_character qb p
                                   g)))) 1)) /\
                           !v. v IN Sw UNION Q
                               ==> group_continuous_compatible_cohomology_map
                                     (Gv v) (topv v)
                                     (dual_module k
                                       (trace_zero_module k
                                          (free_module k {i | i < 2})))
                                     (\g. (hom_module_action
                                       (galois_group(subfield_generated qb
                                       {},subfield_generated qb
                                       (maximal_unramified_outside
                                       (subfield_generated qb {},qb) I
                                       (S UNION {ideal_generated
                                       (ring_of_integers(subfield_generated qb
                                       {})) {ring_of_num qb t} | t IN
                                       Q}))) I) (trace_zero_module k
                                       (free_module k {i | i < 2}))
                                       (hom_module_action
                                       (galois_group(subfield_generated qb
                                       {},subfield_generated qb
                                       (maximal_unramified_outside
                                       (subfield_generated qb {},qb) I
                                       (S UNION {ideal_generated
                                       (ring_of_integers(subfield_generated qb
                                       {})) {ring_of_num qb t} | t IN
                                       Q}))) I) (free_module k {i | i < 2})
                                       (matrix_action k r) (matrix_action k r))
                                       (\g. ring_mul k (ring_of_int k
                                       (cyclotomic_character qb p g)))) (iv v
                                       g)) 1 (iv v) (\x. x) y
                                   IN Ls v},
                    SND(group_continuous_cohomology
                      (galois_group(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                      (subfield_generated qb {},qb) I (S UNION
                      {ideal_generated (ring_of_integers(subfield_generated qb
                      {})) {ring_of_num qb t} | t IN Q}))) I)
                      (krull_topology(subfield_generated qb {},subfield_generated qb (maximal_unramified_outside
                      (subfield_generated qb {},qb) I (S UNION
                      {ideal_generated (ring_of_integers(subfield_generated qb
                      {})) {ring_of_num qb t} | t IN Q}))) I)
                          (dual_module k
                            (trace_zero_module k (free_module k {i | i < 2})))
                          (hom_module_action (galois_group(subfield_generated qb
                            {},subfield_generated qb
                            (maximal_unramified_outside (subfield_generated qb
                            {},qb) I (S UNION {ideal_generated
                            (ring_of_integers(subfield_generated qb {})) {ring_of_num qb t} | t IN Q}))) I)
                            (trace_zero_module k (free_module k {i | i < 2}))
                            (hom_module_action (galois_group(subfield_generated
                            qb {},subfield_generated qb
                            (maximal_unramified_outside (subfield_generated qb
                            {},qb) I (S UNION {ideal_generated
                            (ring_of_integers(subfield_generated qb {})) {ring_of_num qb t} | t IN Q}))) I)
                            (free_module k {i | i < 2}) (matrix_action k r)
                            (matrix_action k r)) (\g. ring_mul k (ring_of_int k
                            (cyclotomic_character qb p g)))) 1)) = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (fun th ->
    let t = concl th in is_forall t &&
    (let b = snd(dest_forall t) in
     is_eq b && is_comb(rhs b) && is_abs(rand(rhs b))))) THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `1:num` o check (fun th ->
    is_forall(concl th) && fst(dest_var(fst(dest_forall(concl th)))) = "m"))
    THEN REWRITE_TAC[EXP_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `zp:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier qb /\ ring_pow qb x p = ring_1 qb ==>
     x IN maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE
     THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1:num`] THEN ASM_REWRITE_TAC[EXP_1; ARITH];
    ALL_TAC] THEN
  ABBREV_TAC
   `S' = (S:(A->bool)->bool) UNION
         {ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
           {})) {ring_of_num qb t} |
          t IN Q}` THEN
  SUBGOAL_THEN `(S:(A->bool)->bool) SUBSET S' /\ FINITE(S':(A->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S'" THEN REWRITE_TAC[SUBSET_UNION; FINITE_UNION] THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `maximal_unramified_outside (subfield_generated (qb:A ring)
    {},qb) I (S:(A->bool)->bool) SUBSET maximal_unramified_outside
    (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:A->A. (\x. if x IN maximal_unramified_outside
    (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then
    ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
    {},qb) I (S':(A->bool)->bool) then g x else x)) x else x) =
    (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
    {},qb) I (S:(A->bool)->bool) then g x else x)` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN maximal_unramified_outside (subfield_generated (qb:A
      ring) {},qb) I (S':(A->bool)->bool)` (fun th -> REWRITE_TAC[th])
      THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g. g IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},qb) (I:A->A))
                    ==> (r:(A->A)->K^2^2)((\x. if x IN
                      maximal_unramified_outside (subfield_generated (qb:A ring)
                      {},qb) I (S':(A->bool)->bool) then g x else x)) =
                      r g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) o
      check (fun th -> is_forall(concl th) &&
        free_in `r:(A->A)->K^2^2` (concl th) &&
        not(is_imp(snd(dest_forall(concl th)))))) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      is_forall(concl th) && not(free_in `r:(A->A)->K^2^2` (concl th)) &&
      is_eq(snd(dest_forall(concl th))) &&
      is_abs(lhs(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                 `S:(A->bool)->bool`; `p:num`]
    GALOIS_DUAL_TRACE_ZERO_TWIST_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `zp:A` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                 `S':(A->bool)->bool`; `p:num`]
    GALOIS_DUAL_TRACE_ZERO_TWIST_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `zp:A` THEN ASM_REWRITE_TAC[]; ASM SET_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) ==> hom_module_action (galois_group(subfield_generated
     (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A))
     (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
     (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) (free_module (k:K
     ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
     r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g)))((\x. if
     x IN maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool) then g x else x)) =
     hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module
     (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated qb {},qb) I
     (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
     (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k
     (ring_of_int k (cyclotomic_character qb p g)))((\x. if x IN
     maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     I (S:(A->bool)->bool) then g x else x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `k:K ring`;
                   `r:(A->A)->K^2^2`; `(\g:A->A. ring_of_int (k:K ring)
                     (cyclotomic_character (qb:A ring) p g))`; `g:A->A`]
      DUAL_TRACE_ZERO_TWIST_ACTION_RESTRICTION)) THEN
    MP_TAC(BETA_RULE(ISPECL [`qb:A ring`; `S':(A->bool)->bool`; `k:K ring`;
                   `r:(A->A)->K^2^2`; `(\g:A->A. ring_of_int (k:K ring)
                     (cyclotomic_character (qb:A ring) p g))`; `g:A->A`]
      DUAL_TRACE_ZERO_TWIST_ACTION_RESTRICTION)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_DIMENSION_SUBGROUP_GENERATED_SUBSET_TRIVIAL THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING;
              NOT_IN_EMPTY] THEN GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`;
    `galois_group(subfield_generated (qb:A ring) {},subfield_generated
    qb (maximal_unramified_outside (subfield_generated qb {},qb) I
    (S':(A->bool)->bool))) (I:A->A)`;
    `krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S':(A->bool)->bool))) (I:A->A)`;
    `dual_module (k:K ring) (trace_zero_module k (free_module k {i:num | i <
    2}))`; `hom_module_action (galois_group(subfield_generated (qb:A ring)
    {},subfield_generated qb (maximal_unramified_outside
    (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A))
    (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
    (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S':(A->bool)->bool))) (I:A->A)) (free_module (k:K ring)
    {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
    (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g)))`;
                 `x:((num->A->A)->((num->K)->num->K)->K)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':(A->A)->((num->K)->num->K)->K`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`k:K ring`;
    `galois_group(subfield_generated (qb:A ring) {},subfield_generated
    qb (maximal_unramified_outside (subfield_generated qb {},qb) I
    (S':(A->bool)->bool))) (I:A->A)`;
    `krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S':(A->bool)->bool))) (I:A->A)`;
    `dual_module (k:K ring) (trace_zero_module k (free_module k {i:num | i <
    2}))`; `hom_module_action (galois_group(subfield_generated (qb:A ring)
    {},subfield_generated qb (maximal_unramified_outside
    (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A))
    (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
    (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S':(A->bool)->bool))) (I:A->A)) (free_module (k:K ring)
    {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
    (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g)))`;
                 `c':(A->A)->((num->K)->num->K)->K`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(c':(A->A)->((num->K)->num->K)->K) IN
    crossed_homomorphisms (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) (dual_module (k:K
      ring) (trace_zero_module k (free_module k {i:num | i < 2})))
      (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) (trace_zero_module
      (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
      (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(c':(A->A)->((num->K)->num->K)->K) IN
      continuous_crossed_homomorphisms (galois_group(subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
        (I:A->A)) (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
        (I:A->A)) (dual_module (k:K ring) (trace_zero_module k (free_module k
        {i:num | i < 2}))) (hom_module_action (galois_group(subfield_generated
        (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated qb {},qb) I
        (S':(A->bool)->bool))) (I:A->A)) (trace_zero_module (k:K ring)
        (free_module k {i:num | i < 2})) (hom_module_action
        (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
        (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
        (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int k
        (cyclotomic_character qb p g))))` THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [profinite_group] o check (fun th -> concl th =
        `profinite_group (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
          (I:A->A)) (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
          (I:A->A))`)) THEN
    ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN Q
        ==> ?v m mm. valuation_lies_over qb (v,m) q /\
                     mm IN group_carrier(FST(dual_module (k:K ring)
                       (trace_zero_module k (free_module k {i:num | i < 2}))))
                       /\
                     !d. d IN group_carrier
                               (decomposition_group (subfield_generated (qb:A
                                 ring) {},qb) I
                                 (m INTER ring_carrier(ring_of_integers qb)))
                         ==> (c':(A->A)->((num->K)->num->K)->K) ((\x. if x IN
                           maximal_unramified_outside (subfield_generated (qb:A
                           ring) {},qb) I (S':(A->bool)->bool) then d x
                           else x)) =
                             group_div (FST(dual_module (k:K ring)
                               (trace_zero_module k (free_module k {i:num | i <
                               2})))) (hom_module_action
                               (galois_group(subfield_generated (qb:A ring)
                               {},subfield_generated qb
                               (maximal_unramified_outside (subfield_generated
                               qb {},qb) I (S':(A->bool)->bool)))
                               (I:A->A)) (trace_zero_module (k:K ring)
                               (free_module k {i:num | i < 2}))
                               (hom_module_action
                               (galois_group(subfield_generated (qb:A ring)
                               {},subfield_generated qb
                               (maximal_unramified_outside (subfield_generated
                               qb {},qb) I (S':(A->bool)->bool)))
                               (I:A->A)) (free_module (k:K ring) {i:num | i <
                               2}) (matrix_action k (r:(A->A)->K^2^2))
                               (matrix_action k r)) (\g. ring_mul k (ring_of_int
                               k (cyclotomic_character qb p g))) ((\x. if x IN
                               maximal_unramified_outside (subfield_generated
                               (qb:A ring) {},qb) I
                               (S':(A->bool)->bool) then d x else x)) mm) mm`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(q:num) IN Sw UNION Q` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_UNION]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(q:num) IN Q`) o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "SUBSET"))
        (concl th) &&
      can (find_term ((=) `iv:num->E->A->A`)) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(q:num) IN Sw UNION Q`) o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "profinite_group")) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP
      (ASSUME `(q:num) IN Sw UNION Q`) o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_continuous_compatible_cohomology_map"))
        (concl th))) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(q:num) IN Q`)]) o check (fun th ->
      is_forall(concl th) &&
      (let b = snd(dest_forall(concl th)) in is_imp b &&
       is_eq(rand b) && is_comb(rhs(rand b)) &&
       is_const(fst(strip_comb(rhs(rand b)))) &&
       fst(dest_const(fst(strip_comb(rhs(rand b))))) = "INSERT"))) THEN
    REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`;
      `galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S':(A->bool)->bool))) (I:A->A)`;
      `krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S':(A->bool)->bool))) (I:A->A)`;
      `(Gv:num->E group) q`;
                   `(topv:num->E topology) q`;
                     `dual_module (k:K ring) (trace_zero_module k (free_module k
                     {i:num | i < 2}))`; `hom_module_action
                     (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                     (subfield_generated qb {},qb) I
                     (S':(A->bool)->bool))) (I:A->A)) (trace_zero_module (k:K
                     ring) (free_module k {i:num | i < 2})) (hom_module_action
                     (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                     (subfield_generated qb {},qb) I
                     (S':(A->bool)->bool))) (I:A->A)) (free_module (k:K ring)
                     {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                     (matrix_action k r)) (\g. ring_mul k (ring_of_int k
                     (cyclotomic_character qb p g)))`;
                   `(iv:num->E->A->A) q`;
                   `c':(A->A)->((num->K)->num->K)->K`]
      GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_1_CLASS_ZERO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `mm:((num->K)->num->K)->K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `mm:((num->K)->num->K)->K` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `d:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?h. h IN group_carrier((Gv:num->E group) q) /\
          (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
            ring) {},qb) I (S':(A->bool)->bool) then d x else x) =
            (iv:num->E->A->A) q h`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module k (galois_group(subfield_generated (qb:A ring)
    {},subfield_generated qb (maximal_unramified_outside
    (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A))
    (dual_module (k:K ring) (trace_zero_module k (free_module k {i:num | i <
    2}))) (hom_module_action (galois_group(subfield_generated (qb:A ring)
    {},subfield_generated qb (maximal_unramified_outside
    (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A))
    (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
    (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S':(A->bool)->bool))) (I:A->A)) (free_module (k:K ring)
    {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
    (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g))))` ASSUME_TAC
    THENL
   [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g mx. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
     {},qb) (I:A->A)) /\
     (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
     {},qb) I (S:(A->bool)->bool) then g x else x) = I /\
           mx IN group_carrier(FST(dual_module (k:K ring) (trace_zero_module k
             (free_module k {i:num | i < 2}))))
           ==> hom_module_action (galois_group(subfield_generated (qb:A ring)
             {},subfield_generated qb (maximal_unramified_outside
             (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
             (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num | i <
             2})) (hom_module_action (galois_group(subfield_generated (qb:A
             ring) {},subfield_generated qb (maximal_unramified_outside
             (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
             (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
             (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k
             (ring_of_int k (cyclotomic_character qb p g))) ((\x. if x IN
             maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool) then g x else x)) mx = mx`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(MATCH_MP (ASSUME
     `!g x. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
       {},qb) (I:A->A)) /\
       x IN group_carrier(FST(dual_module (k:K ring) (trace_zero_module k
       (free_module k {i:num | i < 2}))))
            ==> hom_module_action (galois_group(subfield_generated (qb:A ring)
              {},qb) (I:A->A)) (trace_zero_module (k:K ring)
              (free_module k {i:num | i < 2})) (hom_module_action
              (galois_group(subfield_generated (qb:A ring) {},qb)
              (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action
              k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k
              (ring_of_int k (cyclotomic_character qb p g))) g x =
              hom_module_action (galois_group(subfield_generated (qb:A ring)
              {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
              (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num | i
              < 2})) (hom_module_action (galois_group(subfield_generated (qb:A
              ring) {},subfield_generated qb
              (maximal_unramified_outside (subfield_generated qb {},qb)
              I (S':(A->bool)->bool))) (I:A->A)) (free_module (k:K ring) {i:num
              | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
              (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g)))
              ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
              ring) {},qb) I (S':(A->bool)->bool) then g x else x)) x`)
     (CONJ (ASSUME `(g:A->A) IN group_carrier(galois_group(subfield_generated
       (qb:A ring) {},qb) (I:A->A))`)
           (ASSUME `(mx:((num->K)->num->K)->K) IN group_carrier(FST(dual_module
             (k:K ring) (trace_zero_module k (free_module k {i:num | i <
             2}))))`)))
    THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(ASSUME
     `!g x. g IN group_carrier(galois_group(subfield_generated (qb:A ring)
       {},qb) (I:A->A)) /\
       (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
       {},qb) I (S:(A->bool)->bool) then g x else x) = I /\
            x IN group_carrier(FST(dual_module (k:K ring) (trace_zero_module k
              (free_module k {i:num | i < 2}))))
            ==> hom_module_action (galois_group(subfield_generated (qb:A ring)
              {},qb) (I:A->A)) (trace_zero_module (k:K ring)
              (free_module k {i:num | i < 2})) (hom_module_action
              (galois_group(subfield_generated (qb:A ring) {},qb)
              (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action
              k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k
              (ring_of_int k (cyclotomic_character qb p g))) g x = x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q v m d. prime q /\
              ~(ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
                {})) {ring_of_num qb q}
                IN S) /\
              valuation_lies_over qb (v,m) q /\
              d IN group_carrier
                    (inertia_group(subfield_generated (qb:A ring) {},qb) I (subring_generated qb v) m)
              ==> (c':(A->A)->((num->K)->num->K)->K) ((\x. if x IN
                maximal_unramified_outside (subfield_generated (qb:A ring)
                {},qb) I (S':(A->bool)->bool) then d x else x)) =
                  group_id(FST(dual_module (k:K ring) (trace_zero_module k
                    (free_module k {i:num | i < 2}))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_CASES_TAC
     `ideal_generated (ring_of_integers(subfield_generated (qb:A ring) {})) {ring_of_num qb q} IN
      (S':(A->bool)->bool)`
    THENL
     [SUBGOAL_THEN `(q:num) IN Q` ASSUME_TAC THENL
       [UNDISCH_TAC
         `ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
           {})) {ring_of_num qb q} IN
          (S':(A->bool)->bool)` THEN
        EXPAND_TAC "S'" THEN ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `q:num = t` (fun th -> ASM_REWRITE_TAC[th]) THEN
        MATCH_MP_TAC IDEAL_GENERATED_RING_OF_NUM_PRIME_EQ THEN
        EXISTS_TAC `qb:A ring` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(q:num) IN Q`) o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `c':(A->A)->((num->K)->num->K)->K`))
            (concl th))) THEN
      DISCH_THEN(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_THEN `m0:A->bool`
        (X_CHOOSE_THEN `mm:((num->K)->num->K)->K` STRIP_ASSUME_TAC))) THEN
      MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`;
                     `S':(A->bool)->bool`; `k:K ring`;
                       `dual_module (k:K ring) (trace_zero_module k (free_module
                       k {i:num | i < 2}))`; `hom_module_action
                       (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I
                       (S':(A->bool)->bool))) (I:A->A)) (trace_zero_module (k:K
                       ring) (free_module k {i:num | i < 2})) (hom_module_action
                       (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
                       (subfield_generated qb {},qb) I
                       (S':(A->bool)->bool))) (I:A->A)) (free_module (k:K ring)
                       {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                       (matrix_action k r)) (\g. ring_mul k (ring_of_int k
                       (cyclotomic_character qb p g)))`;
                     `c':(A->A)->((num->K)->num->K)->K`; `q:num`;
                     `v0:A->bool`; `m0:A->bool`;
                     `mm:((num->K)->num->K)->K`]
        CROSSED_HOMOMORPHISM_COBOUNDARY_INERTIA_TRANSPORT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`qb:A ring`; `S':(A->bool)->bool`; `q:num`;
                     `v:A->bool`; `m:A->bool`; `d:A->A`]
        QBAR_INERTIA_GROUP_FIXES_MAXIMAL_UNRAMIFIED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:K ring`;
        `galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
        (I:A->A)`; `dual_module (k:K ring) (trace_zero_module k (free_module k
        {i:num | i < 2}))`; `hom_module_action (galois_group(subfield_generated
        (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated qb {},qb) I
        (S':(A->bool)->bool))) (I:A->A)) (trace_zero_module (k:K ring)
        (free_module k {i:num | i < 2})) (hom_module_action
        (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
        (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
        (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int k
        (cyclotomic_character qb p g)))`;
                     `c':(A->A)->((num->K)->num->K)->K`]
        CROSSED_HOMOMORPHISM_ID) THEN
      ASM_REWRITE_TAC[GALOIS_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module k (galois_group(subfield_generated (qb:A ring)
    {},subfield_generated qb (maximal_unramified_outside
    (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
    (dual_module (k:K ring) (trace_zero_module k (free_module k {i:num | i <
    2}))) (hom_module_action (galois_group(subfield_generated (qb:A ring)
    {},subfield_generated qb (maximal_unramified_outside
    (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
    (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
    (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K ring)
    {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
    (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g))))` ASSUME_TAC
    THENL
   [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `S':(A->bool)->bool`;
                 `k:K ring`; `dual_module (k:K ring) (trace_zero_module k
                   (free_module k {i:num | i < 2}))`;
                   `hom_module_action (galois_group(subfield_generated (qb:A
                   ring) {},subfield_generated qb
                   (maximal_unramified_outside (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module
                   (k:K ring) (free_module k {i:num | i < 2}))
                   (hom_module_action (galois_group(subfield_generated (qb:A
                   ring) {},subfield_generated qb
                   (maximal_unramified_outside (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
                   ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                   (matrix_action k r)) (\g. ring_mul k (ring_of_int k
                   (cyclotomic_character qb p g)))`;
                   `hom_module_action (galois_group(subfield_generated (qb:A
                   ring) {},subfield_generated qb
                   (maximal_unramified_outside (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) (trace_zero_module
                   (k:K ring) (free_module k {i:num | i < 2}))
                   (hom_module_action (galois_group(subfield_generated (qb:A
                   ring) {},subfield_generated qb
                   (maximal_unramified_outside (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) (free_module (k:K
                   ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                   (matrix_action k r)) (\g. ring_mul k (ring_of_int k
                   (cyclotomic_character qb p g)))`;
                 `c':(A->A)->((num->K)->num->K)->K`]
    CONTINUOUS_CROSSED_HOMOMORPHISM_INFLATION_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:(A->A)->((num->K)->num->K)->K`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(c0:(A->A)->((num->K)->num->K)->K) IN
    crossed_homomorphisms (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (dual_module (k:K
      ring) (trace_zero_module k (free_module k {i:num | i < 2})))
      (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module
      (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
      (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(c0:(A->A)->((num->K)->num->K)->K) IN
      continuous_crossed_homomorphisms (galois_group(subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        (dual_module (k:K ring) (trace_zero_module k (free_module k {i:num | i <
        2}))) (hom_module_action (galois_group(subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
        (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
        (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int k
        (cyclotomic_character qb p g))))` THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [profinite_group] o check (fun th -> concl th =
        `profinite_group (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
          (I:A->A)) (krull_topology(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I (S:(A->bool)->bool)))
          (I:A->A))`)) THEN
    ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c0:(A->A)->((num->K)->num->K)->K` o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "principal_crossed_homomorphisms")) (concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "c0")) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(q:num) IN Q`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "prime"))
          (concl th))) THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(q:num) IN Q`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `c':(A->A)->((num->K)->num->K)->K`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "decomposition_group")) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_THEN `m0:A->bool`
      (X_CHOOSE_THEN `mm:((num->K)->num->K)->K` STRIP_ASSUME_TAC))) THEN
    MATCH_MP_TAC CROSSED_HOMOMORPHISM_COBOUNDARY_DECOMPOSITION_TRANSPORT THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `q:num`; `v0:A->bool`; `m0:A->bool`;
                          `v:A->bool`; `mm:((num->K)->num->K)->K`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d:A->A) IN group_carrier(galois_group(subfield_generated
      (qb:A ring) {},qb) (I:A->A))` ASSUME_TAC THENL
     [UNDISCH_TAC `(d:A->A) IN group_carrier
        (decomposition_group (subfield_generated (qb:A ring) {},qb) I
          (m0 INTER ring_carrier(ring_of_integers qb)))` THEN
      REWRITE_TAC[decomposition_group] THEN
      MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)`;
        `{f | f IN group_carrier(galois_group(subfield_generated (qb:A ring)
          {},qb) (I:A->A)) /\
              IMAGE f (m0 INTER ring_carrier(ring_of_integers (qb:A ring))) =
              m0 INTER ring_carrier(ring_of_integers qb)}`]
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
      SET_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o C MATCH_MP
      (ASSUME `(d:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
        ring) {},qb) (I:A->A))`) o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `c0:(A->A)->((num->K)->num->K)->K`)) (concl th) &&
        can (find_term ((=) `c':(A->A)->((num->K)->num->K)->K`)) (concl th)))
      THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o C MATCH_MP
      (ASSUME `(d:A->A) IN group_carrier(galois_group(subfield_generated (qb:A
        ring) {},qb) (I:A->A))`) o check (fun th ->
        is_forall(concl th) &&
        (let b = snd(dest_forall(concl th)) in is_imp b &&
         is_eq(rand b) && is_comb(lhs(rand b)) &&
         is_comb(rator(lhs(rand b))) &&
         can (find_term ((=) `S':(A->bool)->bool`)) (lhs(rand b)) &&
         not(can (find_term ((=) `c':(A->A)->((num->K)->num->K)->K`))
           (concl th))))) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  UNDISCH_TAC `(c0:(A->A)->((num->K)->num->K)->K) IN
    principal_crossed_homomorphisms (galois_group(subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
      (dual_module (k:K ring) (trace_zero_module k (free_module k {i:num | i <
      2}))) (hom_module_action (galois_group(subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated qb {},qb) I (S:(A->bool)->bool))) (I:A->A))
      (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
      (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g))))`
      THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `mx:((num->K)->num->K)->K` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `mx:((num->K)->num->K)->K` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(galois_group(subfield_generated (qb:A ring)
    {},subfield_generated qb (maximal_unramified_outside
    (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A))`
    THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(c':(A->A)->((num->K)->num->K)->K) IN
      crossed_homomorphisms (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
        (I:A->A)) (dual_module (k:K ring) (trace_zero_module k (free_module k
        {i:num | i < 2}))) (hom_module_action (galois_group(subfield_generated
        (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated qb {},qb) I
        (S':(A->bool)->bool))) (I:A->A)) (trace_zero_module (k:K ring)
        (free_module k {i:num | i < 2})) (hom_module_action
        (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I (S':(A->bool)->bool)))
        (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
        (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k (ring_of_int k
        (cyclotomic_character qb p g))))` THEN
    SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC `h:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S':(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_epimorphism; group_homomorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
    `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_epimorphism; group_homomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?g. g IN group_carrier(galois_group(subfield_generated (qb:A
    ring) {},qb) (I:A->A)) /\
    (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
    {},qb) I (S':(A->bool)->bool) then g x else x) = h`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `h:A->A`)) THEN
  SUBGOAL_THEN `(\x. if x IN maximal_unramified_outside (subfield_generated
    (qb:A ring) {},qb) I (S:(A->bool)->bool) then g x else x) IN
    group_carrier(galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated qb
    {},qb) I (S:(A->bool)->bool))) (I:A->A)) /\
                (\x. if x IN maximal_unramified_outside (subfield_generated
                  (qb:A ring) {},qb) I (S':(A->bool)->bool) then g x
                  else x) IN group_carrier(galois_group(subfield_generated (qb:A
                  ring) {},subfield_generated qb
                  (maximal_unramified_outside (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(C MATCH_MP (ASSUME `(g:A->A) IN
    group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
    (I:A->A))`) (ASSUME
   `!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
        ==> (c':(A->A)->((num->K)->num->K)->K) ((\x. if x IN
          maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool) then g x else x)) =
            (c0:(A->A)->((num->K)->num->K)->K) ((\x. if x IN
              maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S:(A->bool)->bool) then g x else x))`)) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(C MATCH_MP (ASSUME `(g:A->A) IN
    group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
    (I:A->A))`) (ASSUME
   `!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) ==> hom_module_action (galois_group(subfield_generated
     (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A))
     (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
     (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) (free_module (k:K
     ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
     r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g)))((\x. if
     x IN maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool) then g x else x)) =
     hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module
     (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated qb {},qb) I
     (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
     (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k
     (ring_of_int k (cyclotomic_character qb p g)))((\x. if x IN
     maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     I (S:(A->bool)->bool) then g x else x))`))
  THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MP_TAC(C MATCH_MP (ASSUME `(g:A->A) IN
    group_carrier(galois_group(subfield_generated (qb:A ring) {},qb)
    (I:A->A))`) (ASSUME
   `!g. g IN group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) ==> hom_module_action (galois_group(subfield_generated
     (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated qb {},qb) I (S':(A->bool)->bool))) (I:A->A))
     (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
     (hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S':(A->bool)->bool))) (I:A->A)) (free_module (k:K
     ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
     r)) (\g. ring_mul k (ring_of_int k (cyclotomic_character qb p g)))((\x. if
     x IN maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) I (S':(A->bool)->bool) then g x else x)) =
     hom_module_action (galois_group(subfield_generated (qb:A ring) {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     qb {},qb) I (S:(A->bool)->bool))) (I:A->A)) (trace_zero_module
     (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
     (galois_group(subfield_generated (qb:A ring) {},subfield_generated
     qb (maximal_unramified_outside (subfield_generated qb {},qb) I
     (S:(A->bool)->bool))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
     (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g. ring_mul k
     (ring_of_int k (cyclotomic_character qb p g)))((\x. if x IN
     maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     I (S:(A->bool)->bool) then g x else x))`))
  THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;
