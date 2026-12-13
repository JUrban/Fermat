(* ========================================================================= *)
(* Local fields, extensions: the completion of a Dedekind extension at a     *)
(* prime. Let g : r -> s be a monomorphism of Dedekind domains, Q a nonzero  *)
(* prime of s and P = {x | x IN r /\ g x IN Q} nonzero, with e =             *)
(* ramification_index (r,s) g Q and f = residue_degree (r,s) g Q finite. The *)
(* goal of this file is that the completion O_Q is free over O_P with basis  *)
(* the images of w_i t^j (i < f, j < e), for lifts w_i of a basis of s/Q     *)
(* over r/P and a uniformizer t of Q, so that the completed fields have      *)
(* degree e f. Section 1 makes completion functorial                         *)
(* (adic_completion_ring_hom). Section 2 works at finite levels: lifting and *)
(* cancellation at an element of given valuation                             *)
(* (DEDEKIND_VALUATION_LIFT_CANCEL), the valuations of images                *)
(* (IDEAL_VALUATION_HOMOMORPHIC_IMAGE_SING,                                  *)
(* RAMIFICATION_INDEX_IMAGE_SUBSET), the lifted residue basis                *)
(* (RESIDUE_DEGREE_LIFTED_BASIS), and the expansions modulo Q^(eN) in the    *)
(* w_i t^j with coefficients from r, which exist and are unique modulo P^N   *)
(* (DEDEKIND_EXTENSION_DIGITS). Section 3 passes to the limit: the images of *)
(* the t^j w_i form a free basis of O_Q over O_P                             *)
(* (DEDEKIND_ADIC_COMPLETION_FREE_BASIS). Section 4 passes to the fraction   *)
(* fields K_P and L_Q: the extension degree is e f                           *)
(* (DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE). Section 5 specializes to     *)
(* number fields, where the local degrees at the primes above p add up to    *)
(* the global degree (NUMBER_FIELD_RELATIVE_LOCAL_DEGREES).                  *)
(* ========================================================================= *)

needs "ANT/relative_degree.ml";;
needs "FLT/localfield.ml";;

(* ------------------------------------------------------------------------- *)
(* The completion as a free module. Sums over k < e f are reindexed by the   *)
(* pairs (k MOD f,k DIV f) (RING_SUM_MOD_DIV of Library/ring_det.ml), and a  *)
(* combination in a completion is computed level by level from               *)
(* representatives (ADIC_COMPLETION_RING_SUM_COMPONENT). Taking digits at    *)
(* the levels e N then gives a free basis of O_Q over O_P via                *)
(* adic_completion_ring_hom, the images of the t^(k DIV f) w_(k MOD f) for k *)
(* < e f (DEDEKIND_ADIC_COMPLETION_FREE_BASIS).                              *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_RING_SUM_COMPONENT = prove
 (`!s (Q:B->bool) (k:K->bool) U u y M.
        ring_ideal s Q /\ FINITE k /\
        (!i. i IN k ==> U i IN ring_carrier(adic_completion_ring s Q) /\
                        u i IN ring_carrier s /\ y i IN ring_carrier s /\
                        U i M = ring_coset s (ideal_pow s Q M) (u i))
        ==> ring_sum (adic_completion_ring s Q) k
             (\i. ring_mul (adic_completion_ring s Q) (U i)
                   (adic_completion_ring_map s Q (y i))) M =
            ring_coset s (ideal_pow s Q M)
             (ring_sum s k (\i. ring_mul s (u i) (y i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`adic_completion_ring s (Q:B->bool)`;
                 `quotient_ring s (ideal_pow s (Q:B->bool) M)`;
                 `\x:num->B->bool. x M`; `k:K->bool`; `U:K->num->B->bool`;
                 `\i:K. adic_completion_ring_map s (Q:B->bool) (y i)`]
    RING_HOMOMORPHISM_SUM_MUL) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `quotient_ring s (ideal_pow s (Q:B->bool) M)`;
                 `ring_coset s (ideal_pow s (Q:B->bool) M)`; `k:K->bool`;
                 `u:K->B`; `y:K->B`] RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  ASM_SIMP_TAC[adic_completion_ring_map]);;

let DEDEKIND_ADIC_COMPLETION_FREE_BASIS = prove
 (`!r s (g:A->B) Q P e (f:num) t (w:num->B).
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        e = ramification_index (r,s) g Q /\ ~(f = 0) /\
        t IN Q /\ ~(t IN ideal_pow s Q 2) /\
        (!i. i < f ==> w i IN ring_carrier s) /\
        (!y. y IN ring_carrier s
             ==> ?a. (!i. a i IN ring_carrier r) /\
                     ring_sub s y
                      (ring_sum s {i | i < f} (\i. ring_mul s (g(a i)) (w i)))
                     IN Q) /\
        (!a. (!i. a i IN ring_carrier r) /\
             ring_sum s {i | i < f} (\i. ring_mul s (g(a i)) (w i)) IN Q
             ==> !i. i < f ==> a i IN P)
        ==> free_basis (adic_completion_ring r P,adic_completion_ring s Q)
             (adic_completion_ring_hom s Q g) (e * f)
             (\k. adic_completion_ring_map s Q
                   (ring_mul s (ring_pow s t (k DIV f)) (w (k MOD f))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM o check (is_var o lhs o concl))) THEN
  REPEAT DISCH_TAC THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(r,s) (g:A->B)`)) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier r ==> (g:A->B) x IN ring_carrier s) /\
    prime_ideal r (P:A->bool) /\ ring_ideal r P /\ ring_ideal s (Q:B->bool) /\
    IMAGE g P SUBSET Q /\ (t:B) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISCH_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN CONJ_TAC THENL
     [EXPAND_TAC "P" THEN SET_TAC[];
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; PRIME_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`; `e:num`;
    `f:num`; `t:B`; `p:A`; `w:num->B`;
    `\a:num->num->A. ring_sum s {j:num | j < e}
       (\j. ring_mul s (ring_pow s t j)
             (ring_sum s {i:num | i < f}
               (\i. ring_mul s ((g:A->B)(a i j)) (w i))))`]
   DEDEKIND_EXTENSION_DIGITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "span") (LABEL_TAC "indep")) THEN
  SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `p:A`]
      IDEAL_VALUATION_HOMOMORPHIC_IMAGE_SING) THEN
    MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `(g:A->B) p`; `1:num`]
      DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
    SUBGOAL_THEN
     `(p:A) IN ring_carrier r /\ ~(p = ring_0 r) /\
      (g:A->B) p IN Q /\ ~(g p = ring_0 s)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; DISCH_TAC] THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(ring_0 r IN ideal_pow r (P:A->bool) 2)` THEN
        ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW];
        DISCH_TAC] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IDEAL_POW_1; PRIME_IMP_RING_IDEAL; MULT_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`;
                 `Q:B->bool`] RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Gi"))] THEN
  SUBGOAL_THEN
   `!(x:num->A->bool) n a.
        a IN ring_carrier r /\ x n = ring_coset r (ideal_pow r P n) a
        ==> adic_completion_ring_hom s Q (g:A->B) x n =
            ring_coset s (ideal_pow s Q n) (g a)`
  (LABEL_TAC "Gc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ADIC_COMPLETION_RING_HOM_COMPONENT THEN
    EXISTS_TAC `r:A ring` THEN EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(A:num->num->A) M.
        (!k L. A k L IN ring_carrier r)
        ==> ring_sum s {k:num | k < e * f}
             (\k. ring_mul s ((g:A->B)(A k M))
                   (ring_mul s (ring_pow s t (k DIV f)) (w (k MOD f)))) =
            ring_sum s {j:num | j < e}
             (\j. ring_mul s (ring_pow s t j)
                   (ring_sum s {i:num | i < f}
                     (\i. ring_mul s (g(A (i + f * j) M)) (w i))))`
  (LABEL_TAC "reidx") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum s {k:num | k < e * f}
       (\k. (\i j. ring_mul s ((g:A->B)((A:num->num->A) (i + f * j) M))
                    (ring_mul s (ring_pow s t j) (w i)))
             (k MOD f) (k DIV f))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(SPECL [`k:num`; `f:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC
       (LAND_CONV o LAND_CONV o RAND_CONV o LAND_CONV) [CONJUNCT1 th]) THEN
      REWRITE_TAC[ADD_SYM; MULT_SYM];
      ALL_TAC] THEN
    SUBST1_TAC(ARITH_RULE `e * f = f * e:num`) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_MOD_DIV o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; FINITE_NUMSEG_LT; IN_ELIM_THM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g:A->B)((A:num->num->A) (i + f * j) M) IN ring_carrier s /\
      ring_pow s (t:B) j IN ring_carrier s /\ (w:num->B) i IN ring_carrier s`
    MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. (!i j. (a:num->num->A) i j IN ring_carrier r) /\
          (!i j. b i j IN ring_carrier r)
          ==> ring_sum s {j:num | j < e}
               (\j. ring_mul s (ring_pow s t j)
                     (ring_sum s {i:num | i < f}
                       (\i. ring_mul s ((g:A->B)(ring_sub r (a i j) (b i j)))
                                       (w i)))) =
              ring_sub s
               (ring_sum s {j:num | j < e}
                 (\j. ring_mul s (ring_pow s t j)
                       (ring_sum s {i:num | i < f}
                         (\i. ring_mul s (g(a i j)) (w i)))))
               (ring_sum s {j:num | j < e}
                 (\j. ring_mul s (ring_pow s t j)
                       (ring_sum s {i:num | i < f}
                         (\i. ring_mul s (g(b i j)) (w i)))))`
  (LABEL_TAC "sublin") THENL
   [REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; RING_POW; RING_SUM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sum s {i:num | i < f}
       (\i. ring_mul s ((g:A->B)(ring_sub r ((a:num->num->A) i j) (b i j)))
                       (w i)) =
      ring_sub s
       (ring_sum s {i:num | i < f} (\i. ring_mul s (g(a i j)) (w i)))
       (ring_sum s {i:num | i < f} (\i. ring_mul s (g(b i j)) (w i)))`
    SUBST1_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; IN_ELIM_THM];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism(r,s) (g:A->B)`)] THEN
      MATCH_MP_TAC RING_SUB_RDISTRIB THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUB_LDISTRIB THEN
      ASM_SIMP_TAC[RING_POW; RING_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(c:num->num->A->bool) (A:num->num->A) M.
        (!k. k < e * f ==> c k IN ring_carrier(adic_completion_ring r P)) /\
        (!k L. A k L IN ring_carrier r) /\
        (!k L. k < e * f ==> c k L = ring_coset r (ideal_pow r P L) (A k L))
        ==> ring_sum (adic_completion_ring s Q) {k:num | k < e * f}
             (\k. ring_mul (adic_completion_ring s Q)
                   (adic_completion_ring_hom s Q (g:A->B) (c k))
                   (adic_completion_ring_map s Q
                     (ring_mul s (ring_pow s t (k DIV f)) (w (k MOD f))))) M =
            ring_coset s (ideal_pow s Q M)
             (ring_sum s {j:num | j < e}
               (\j. ring_mul s (ring_pow s t j)
                     (ring_sum s {i:num | i < f}
                       (\i. ring_mul s (g(A (i + f * j) M)) (w i)))))`
  (LABEL_TAC "comp") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "reidx" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
     (ASSUME `!k L. (A:num->num->A) k L IN ring_carrier r`))]) THEN
    MATCH_MP_TAC ADIC_COMPLETION_RING_SUM_COMPONENT THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; MOD_LT_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `adic_completion_ring r (P:A->bool)` THEN ASM_SIMP_TAC[];
      USE_THEN "Gc" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j:num. i < f /\ j < e ==> (i + f * j) MOD f = i /\ (i + f * j) DIV f = j`
  (LABEL_TAC "dm") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(q /\ p) ==> (p /\ q)`) THEN
    MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[free_basis] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP; RING_MUL;
                 RING_POW; MOD_LT_EQ];
    X_GEN_TAC `y:num->B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `y:num->B->bool`]
      ADIC_COMPLETION_RING_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "ycomp")) THEN
    GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->B` (LABEL_TAC "z")) THEN
    SUBGOAL_THEN
     `?a:num->num->num->A.
        !L. (!i j. a L i j IN ring_carrier r) /\
            ring_sub s ((z:num->B) (e * L))
             (ring_sum s {j:num | j < e}
               (\j. ring_mul s (ring_pow s t j)
                     (ring_sum s {i:num | i < f}
                       (\i. ring_mul s ((g:A->B)(a L i j)) (w i)))))
            IN ideal_pow s Q (e * L)`
    (X_CHOOSE_THEN `a:num->num->num->A` (LABEL_TAC "a")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `L:num` THEN
      USE_THEN "span" MATCH_MP_TAC THEN
      USE_THEN "z" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!L i j. i < f /\ j < e
              ==> ring_sub r ((a:num->num->num->A) (SUC L) i j) (a L i j) IN
                  ideal_pow r P L`
    (LABEL_TAC "acomp") THENL
     [X_GEN_TAC `L:num` THEN
      USE_THEN "indep" (MP_TAC o SPECL
       [`L:num`; `\i j. ring_sub r ((a:num->num->num->A) (SUC L) i j)
                                  (a L i j)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      USE_THEN "sublin" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
        lhand o snd)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `!J x1 y1 z0 z1:B.
          ring_ideal s J /\ x1 IN ring_carrier s /\ y1 IN ring_carrier s /\
          z0 IN ring_carrier s /\ z1 IN ring_carrier s /\
          ring_sub s z0 y1 IN J /\ ring_sub s z1 x1 IN J /\
          ring_sub s z1 z0 IN J
          ==> ring_sub s x1 y1 IN J`
      MATCH_MP_TAC THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN
         `ring_sub s x1 y1 =
          ring_sub s (ring_add s (ring_sub s z0 y1) (ring_sub s z1 z0))
                     (ring_sub s (z1:B) x1)`
        SUBST1_TAC THENL
         [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
          RING_TAC;
          ASM_SIMP_TAC[IN_RING_IDEAL_SUB; IN_RING_IDEAL_ADD]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ideal_pow s Q (e * SUC L) SUBSET ideal_pow s (Q:B->bool) (e * L)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; LE_MULT_LCANCEL] THEN ARITH_TAC;
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`(z:num->B) (e * L)`; `(z:num->B) (e * SUC L)`] THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_SUM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(SET_RULE `!s t x:B. s SUBSET t /\ x IN s ==> x IN t`) THEN
        EXISTS_TAC `ideal_pow s (Q:B->bool) (e * SUC L)` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "ycomp" (MP_TAC o SPECL [`e * L:num`; `e * SUC L:num`]) THEN
      REWRITE_TAC[LE_MULT_LCANCEL; ARITH_RULE `L <= SUC L`] THEN
      USE_THEN "z" (fun th -> ONCE_REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RING_COSET_SUBSET_RING_COSET; RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `!M:num. M <= e * M` ASSUME_TAC THENL
     [GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `M = 1 * M:num`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. k < e * f
          ==> (\L. ring_coset r (ideal_pow r P L)
                    ((a:num->num->num->A) L (k MOD f) (k DIV f))) IN
              ring_carrier(adic_completion_ring r P)`
    (LABEL_TAC "cin") THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `k MOD f < f /\ k DIV f < e` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[MOD_LT_EQ; RDIV_LT_EQ] THEN
        ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_RING; IN_ELIM_THM] THEN
      X_GEN_TAC `L:num` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (P:A->bool) L`]
          RING_HOMOMORPHISM_RING_COSET) THEN
        ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SIMP_TAC[RING_COSET_SUBSET_RING_COSET; RING_IDEAL_IDEAL_POW;
                     IDEAL_POW_SUC_SUBSET]];
      ALL_TAC] THEN
    EXISTS_TAC
     `\k L. ring_coset r (ideal_pow r P L)
             ((a:num->num->num->A) L (k MOD f) (k DIV f))` THEN
    CONJ_TAC THENL [USE_THEN "cin" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `M:num` THEN
    USE_THEN "comp" (MP_TAC o SPECL
     [`\k L. ring_coset r (ideal_pow r P L)
              ((a:num->num->num->A) L (k MOD f) (k DIV f))`;
      `\k L. (a:num->num->num->A) L (k MOD f) (k DIV f)`; `M:num`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN USE_THEN "cin" (fun th -> SIMP_TAC[th]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_sum s {j:num | j < e}
       (\j. ring_mul s (ring_pow s t j)
             (ring_sum s {i:num | i < f}
               (\i. ring_mul s ((g:A->B)
                      ((\k L. (a:num->num->num->A) L (k MOD f) (k DIV f))
                       (i + f * j) M)) (w i)))) =
      ring_sum s {j:num | j < e}
       (\j. ring_mul s (ring_pow s t j)
             (ring_sum s {i:num | i < f}
               (\i. ring_mul s (g(a M i j)) (w i))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "dm" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "z" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`s:B ring`; `ideal_pow s (Q:B->bool) M`; `(z:num->B) M`;
      `ring_sum s {j:num | j < e}
        (\j. ring_mul s (ring_pow s t j)
              (ring_sum s {i:num | i < f}
                (\i. ring_mul s ((g:A->B)((a:num->num->num->A) M i j))
                                (w i))))`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_SUM] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `ideal_pow s Q (e * M) SUBSET ideal_pow s (Q:B->bool) M`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub s ((z:num->B) (e * M)) (z M) IN ideal_pow s Q M`
    ASSUME_TAC THENL
     [USE_THEN "ycomp" (MP_TAC o C MATCH_MP
       (SPEC `M:num` (ASSUME `!M:num. M <= e * M`)) o
       SPECL [`M:num`; `e * M:num`]) THEN
      USE_THEN "z" (fun th -> ONCE_REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RING_COSET_SUBSET_RING_COSET; RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub s ((z:num->B) (e * M))
       (ring_sum s {j:num | j < e}
         (\j. ring_mul s (ring_pow s t j)
               (ring_sum s {i:num | i < f}
                 (\i. ring_mul s ((g:A->B)((a:num->num->num->A) M i j))
                                 (w i))))) IN ideal_pow s Q M`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!s t x:B. s SUBSET t /\ x IN s ==> x IN t`) THEN
      EXISTS_TAC `ideal_pow s (Q:B->bool) (e * M)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `E0 = ring_sum s {j:num | j < e}
            (\j. ring_mul s (ring_pow s t j)
                  (ring_sum s {i:num | i < f}
                    (\i. ring_mul s ((g:A->B)((a:num->num->num->A) M i j))
                                    (w i))))` THEN
    SUBGOAL_THEN
     `ring_sub s ((z:num->B) M) E0 =
      ring_sub s (ring_sub s (z (e * M)) E0) (ring_sub s (z (e * M)) (z M))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(z:num->B) M IN ring_carrier s /\ z (e * M) IN ring_carrier s /\
        (E0:B) IN ring_carrier s`
      MP_TAC THENL
       [EXPAND_TAC "E0" THEN USE_THEN "z" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[RING_SUM];
        ALL_TAC] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      REPEAT STRIP_TAC THEN RING_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
    X_GEN_TAC `c:num->num->A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?A:num->num->A.
        !k L. A k L IN ring_carrier r /\
              (k < e * f ==> c k L = ring_coset r (ideal_pow r P L) (A k L))`
    (X_CHOOSE_THEN `A:num->num->A` (LABEL_TAC "A")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `L:num` THEN
      ASM_CASES_TAC `(k:num) < e * f` THENL
       [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `(c:num->num->A->bool) k`]
          ADIC_COMPLETION_RING_COMPONENTS) THEN
        ASM_SIMP_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `L:num` o CONJUNCT1) THEN MESON_TAC[];
        EXISTS_TAC `ring_0 r:A` THEN ASM_REWRITE_TAC[RING_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!L i j. i < f /\ j < e
              ==> (A:num->num->A) (i + f * j) (e * L) IN ideal_pow r P L`
    (LABEL_TAC "Az") THENL
     [X_GEN_TAC `L:num` THEN
      USE_THEN "indep" (MP_TAC o SPECL
       [`L:num`; `\i j. (A:num->num->A) (i + f * j) (e * L)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "comp" (MP_TAC o SPECL
       [`c:num->num->A->bool`; `A:num->num->A`; `e * L:num`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> REWRITE_TAC[check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) = `ring_0(adic_completion_ring s (Q:B->bool))`) th]) THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_RING] THEN
      DISCH_THEN(MP_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW; RING_SUM; RING_0;
                   RING_SUB_RZERO];
      ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `L:num` THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_RING] THEN
    USE_THEN "A" (fun th -> MP_TAC(SPECL [`k:num`; `L:num`] th)) THEN
    REWRITE_TAC[ASSUME `(k:num) < e * f`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(A:num->num->A) k (e * L) IN ideal_pow r P L`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `k = k MOD f + f * k DIV f` SUBST1_TAC THENL
       [MP_TAC(SPECL [`k:num`; `f:num`] DIVISION) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "Az" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MOD_LT_EQ; RDIV_LT_EQ] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `(c:num->num->A->bool) k`]
      ADIC_COMPLETION_RING_COMPONENTS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`L:num`; `e * L:num`] o CONJUNCT2) THEN
    ANTS_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `L = 1 * L:num`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(A:num->num->A) k (e * L)` o
               REWRITE_RULE[SUBSET]) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC IN_RING_COSET_SELF THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_pow r P L:A->bool`;
                   `(A:num->num->A) k (e * L)`; `(A:num->num->A) k L`]
      IN_RING_COSET) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]; DISCH_THEN SUBST1_TAC]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_pow r P L:A->bool`;
                   `(A:num->num->A) k (e * L)`; `ring_0 r:A`]
      RING_COSET_EQ) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_0];
       DISCH_THEN SUBST1_TAC]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The completed fields. A ring monomorphism with a free basis of size n > 0 *)
(* (FREE_BASIS_MONOMORPHISM), common denominators in a fraction field        *)
(* (FRACTION_FIELD_COMMON_DENOMINATOR), and the passage of a free basis to   *)
(* the fraction fields when every nonzero element of the bigger ring divides *)
(* a nonzero image (FREE_BASIS_FRACTION_FIELD_MAP). For Dedekind extensions  *)
(* e is nonzero (DEDEKIND_RAMIFICATION_INDEX_NONZERO) and every nonzero d of *)
(* O_Q divides some G c with c nonzero in O_P                                *)
(* (DEDEKIND_ADIC_COMPLETION_DIVIDES_IMAGE), so with K_P = fraction_ring O_P *)
(* and L_Q = fraction_ring O_Q the map induced by adic_completion_ring_hom   *)
(* makes L_Q an extension of K_P of degree e f                               *)
(* (DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE). Some e f elements of s span  *)
(* L_Q over K_P (DEDEKIND_ADIC_COMPLETION_GLOBAL_SPAN).                      *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ADIC_COMPLETION_DIVIDES_IMAGE = prove
 (`!r s (g:A->B) Q P d.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        d IN ring_carrier(adic_completion_ring s Q) /\
        ~(d = ring_0(adic_completion_ring s Q))
        ==> ?c z. c IN ring_carrier(adic_completion_ring r P) /\
                  ~(c = ring_0(adic_completion_ring r P)) /\
                  z IN ring_carrier(adic_completion_ring s Q) /\
                  ring_mul (adic_completion_ring s Q) d z =
                  adic_completion_ring_hom s Q g c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM o check (is_var o lhs o concl))) THEN
  REPEAT DISCH_TAC THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(r,s) (g:A->B)`)) THEN
  SUBGOAL_THEN
   `prime_ideal r (P:A->bool) /\ ring_ideal r P /\ ring_ideal s (Q:B->bool) /\
    IMAGE (g:A->B) P SUBSET Q`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN EXPAND_TAC "P" THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME t))))
   [`ring_monomorphism(r,adic_completion_ring r P)
                      (adic_completion_ring_map r (P:A->bool))`;
    `ring_monomorphism(s,adic_completion_ring s Q)
                      (adic_completion_ring_map s (Q:B->bool))`;
    `ring_monomorphism(r,s) (g:A->B)`] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "Gi")) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `(t:B) IN Q` THEN
    MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `t:B`]
    DEDEKIND_UNIFORMIZER_CRITERION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `t:B`]
    ADIC_COMPLETION_UNIFORMIZER_ORDER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_IMP_NOETHERIAN; DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL];
    DISCH_THEN(MP_TAC o SPEC `d:num->B->bool` o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `w:num->B->bool`
   STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?p:A. p IN P /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(P = {ring_0 r:A})` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ (g:A->B) p IN Q` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `(p:A) IN P` THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->B) p IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `t:B`; `m:num`]
    ADIC_COMPLETION_KERNEL_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `\X. adic_completion_ring_map s Q (ring_pow s ((g:A->B) p) m) IN X`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `adic_completion_ring_map s (Q:B->bool) (ring_pow s ((g:A->B) p) m) IN
    ring_carrier(adic_completion_ring s Q) /\
    adic_completion_ring_map s (Q:B->bool) (ring_pow s ((g:A->B) p) m) m =
    ideal_pow s Q m`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW];
      REWRITE_TAC[adic_completion_ring_map] THEN
      ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW; RING_POW;
                   RING_POW_IN_IDEAL_POW]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring s (Q:B->bool)`;
    `adic_completion_ring_map s (Q:B->bool) (ring_pow s (t:B) m)`;
    `adic_completion_ring_map s (Q:B->bool) (ring_pow s ((g:A->B) p) m)`]
   IN_IDEAL_GENERATED_SING_EQ) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->B->bool` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_unit]) THEN
  MAP_EVERY EXISTS_TAC
   [`adic_completion_ring_map r P (ring_pow r (p:A) m)`;
    `ring_mul (adic_completion_ring s Q)
      (ring_inv (adic_completion_ring s Q) w) (z:num->B->bool)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POW];
    MP_TAC(ISPECL [`r:A ring`; `adic_completion_ring r (P:A->bool)`;
                   `adic_completion_ring_map r (P:A->bool)`;
                   `ring_pow r (p:A) m`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ASM_SIMP_TAC[RING_MUL; RING_INV];
    ALL_TAC] THEN
  USE_THEN "Gi" (fun th -> REWRITE_TAC[MATCH_MP th
   (SPEC `m:num` (MATCH_MP RING_POW (ASSUME `(p:A) IN ring_carrier r`)))]) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
   (ASSUME `ring_homomorphism(r,s) (g:A->B)`)] THEN
  MP_TAC(ISPECL [`adic_completion_ring s (Q:B->bool)`; `w:num->B->bool`]
    RING_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (R:C ring) w v = ring_1 R
    ==> ring_mul R (ring_mul R a w) (ring_mul R v z) = ring_mul R a z`) THEN
  ASM_SIMP_TAC[RING_INV; RING_POW]);;

let DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE = prove
 (`!r s (g:A->B) Q P e f k l h.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        e = ramification_index (r,s) g Q /\
        f = residue_degree (r,s) g Q /\ ~(f = 0) /\
        k = fraction_ring(adic_completion_ring r P) /\
        l = fraction_ring(adic_completion_ring s Q) /\
        h = fraction_field_map (adic_completion_ring r P,k)
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a}) l
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a} o
              adic_completion_ring_hom s Q g)
        ==> ring_monomorphism
             (adic_completion_ring r P,adic_completion_ring s Q)
             (adic_completion_ring_hom s Q g) /\
            ring_monomorphism(k,l) h /\
            (!x. x IN ring_carrier(adic_completion_ring r P)
                 ==> h(ring_fractionate (adic_completion_ring r P)
                        {a | ring_regular (adic_completion_ring r P) a} x) =
                     ring_fractionate (adic_completion_ring s Q)
                      {a | ring_regular (adic_completion_ring s Q) a}
                      (adic_completion_ring_hom s Q g x)) /\
            extension_degree (k,l) h = e * f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[FREE_BASIS_EXTENSION_DEGREE]
   `!(h:A->B) k l n g.
        free_basis (k,l) h n g
        ==> field k /\ ring_homomorphism(k,l) h
            ==> n = extension_degree (k,l) h`)) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let DEDEKIND_ADIC_COMPLETION_GLOBAL_SPAN = prove
 (`!r s (g:A->B) Q P e f k l h.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        e = ramification_index (r,s) g Q /\
        f = residue_degree (r,s) g Q /\ ~(f = 0) /\
        k = fraction_ring(adic_completion_ring r P) /\
        l = fraction_ring(adic_completion_ring s Q) /\
        h = fraction_field_map (adic_completion_ring r P,k)
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a}) l
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a} o
              adic_completion_ring_hom s Q g)
        ==> ?b. (!i. i < e * f ==> b i IN ring_carrier s) /\
                !y. y IN ring_carrier l
                    ==> ?c. (!i. i < e * f ==> c i IN ring_carrier k) /\
                            y = ring_sum l {i | i < e * f}
                                 (\i. ring_mul l (h(c i))
                                       (ring_fractionate
                                        (adic_completion_ring s Q)
                                         {a | ring_regular
                                          (adic_completion_ring s Q) a}
                                         (adic_completion_ring_map s
                                          Q (b i))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN
  EXISTS_TAC `\i. ring_mul s (ring_pow s (t:B) (i DIV f)) (w (i MOD f):B)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_SMT_TAC[ring_ideal; SUBSET];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[DIVISION]];
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
                  [free_basis] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
             "free_basis"
                       with Failure _ -> false)) THEN
    REWRITE_TAC[o_THM] THEN EXPAND_TAC "h" THEN EXPAND_TAC "l" THEN
    EXPAND_TAC "k" THEN
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Number fields. For a homomorphism h : k -> l from a field k into a number *)
(* field l, a nonzero prime p of O_k and a prime P of O_l above p, the local *)
(* degree [L_P : K_p] is e(P|p) f(P|p) (NUMBER_FIELD_RELATIVE_LOCAL_DEGREE), *)
(* so the local degrees at the primes above p add up to [l : k]              *)
(* (NUMBER_FIELD_RELATIVE_LOCAL_DEGREES), by the relative fundamental        *)
(* identity NUMBER_FIELD_FUNDAMENTAL_IDENTITY of                    *)
(* ANT/relative_degree.ml.                                                   *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_RELATIVE_LOCAL_DEGREE = prove
 (`!k:A ring l:B ring h p P.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
        ==> extension_degree
              (fraction_ring(adic_completion_ring (ring_of_integers k) p),
               fraction_ring(adic_completion_ring (ring_of_integers l) P))
              (fraction_field_map
               (adic_completion_ring (ring_of_integers k) p,
                fraction_ring(adic_completion_ring (ring_of_integers k) p))
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) p)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) p) a})
               (fraction_ring(adic_completion_ring (ring_of_integers l) P))
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers l) P)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers l) P) a} o
                adic_completion_ring_hom (ring_of_integers l) P h)) =
            ramification_index (ring_of_integers k,ring_of_integers l) h P *
            residue_degree (ring_of_integers k,ring_of_integers l) h P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `number_field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_HOMOMORPHIC_PREIMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    RING_OF_INTEGERS_IDEAL_EXTENSION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\X. (P:B->bool) IN X` o CONJUNCT2 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
   (ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
            `h:A->B`; `P:B->bool`; `p:A->bool`;
            `ramification_index (ring_of_integers k,ring_of_integers l)
                                (h:A->B) P`;
            `residue_degree (ring_of_integers k,ring_of_integers l)
                            (h:A->B) P`]
    DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE)) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_MONOMORPHISM_RING_OF_INTEGERS;
               RING_OF_INTEGERS; ARITH_RULE `1 <= n ==> ~(n = 0)`]);;

let NUMBER_FIELD_RELATIVE_LOCAL_DEGREES = prove
 (`!k:A ring l:B ring h p.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> nsum {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
             (\P. extension_degree
                   (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                    fraction_ring(adic_completion_ring (ring_of_integers l) P))
                   (fraction_field_map
                    (adic_completion_ring (ring_of_integers k) p,
                     fraction_ring(adic_completion_ring (ring_of_integers k) p))
                    (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) p)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) p) a})
                    (fraction_ring(adic_completion_ring (ring_of_integers l) P))
                    (ring_fractionate
                      (adic_completion_ring (ring_of_integers l) P)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers l) P) a} o
                     adic_completion_ring_hom (ring_of_integers l) P h))) =
            extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_FUNDAMENTAL_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `P:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_RELATIVE_LOCAL_DEGREE THEN ASM_REWRITE_TAC[]);;
