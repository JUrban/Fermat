(* ========================================================================= *)
(* Nakayama's lemma for the Jacobson radical, prime avoidance, powers of     *)
(* ideals, the Chinese remainder theorem and the support of modules          *)
(* (Atiyah-Macdonald, chapters 1 and 3). The Jacobson radical, minimal       *)
(* primes, the radical as an intersection of primes and the ideals and       *)
(* primes of a localization (A-M 3.11-3.13) are in Library/ringtheory.ml,    *)
(* the exchange of generators of the maximal ideal of a local ring and       *)
(* products of ideals under localization in ANT/ideal_arith.ml, and the      *)
(* nilradical lemmas, stated with radical r {ring_0 r} (there is no constant *)
(* nilradical), in Library/ringtheory.ml.                                    *)
(* ========================================================================= *)

needs "ANT/ideal_arith.ml";;
needs "Algebra/localization.ml";;

(* ------------------------------------------------------------------------- *)
(* Nakayama's lemma for the Jacobson radical (Library/ringtheory.ml): if a   *)
(* is in the Jacobson radical, n SUBSET k with k finitely generated and k =  *)
(* n + ak, then n = k.                                                       *)
(* ------------------------------------------------------------------------- *)

let MODULE_NAKAYAMA_JACOBSON = prove
 (`!r G (e:A->B->B) k n a.
        module r (G,e) /\ submodule r (G,e) k /\ submodule r (G,e) n /\
        finitely_generated_module r (subgroup_generated G k,e) /\
        n SUBSET k /\ a IN jacobson_radical r /\
        (!x. x IN k ==> ?y z. y IN n /\ z IN k /\ x = group_mul G y (e a z))
        ==> n = k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(k:B->bool) subgroup_of G /\ (n:B->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `module r (subgroup_generated G (k:B->bool),(e:A->B->B))`
  ASSUME_TAC THENL [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (subgroup_generated G (k:B->bool),(e:A->B->B)) n`
  ASSUME_TAC THENL
   [UNDISCH_TAC `submodule r (G,(e:A->B->B)) n` THEN
    ASM_SIMP_TAC[submodule; SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A. c IN jacobson_radical r ==> ring_unit r (ring_add r (ring_1 r) c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN REWRITE_TAC[IN_JACOBSON_RADICAL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC `ring_neg r (ring_1 r):A`)) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_TERM_TAC THEN
    W(fun (asl,w) -> let th = RING_RULE w in
      MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC[]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (subgroup_generated G k,(e:A->B->B))
      (jacobson_radical r) k SUBSET k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated G (k:B->bool),
                                 (e:A->B->B))`;
                   `jacobson_radical(r:A ring)`; `k:B->bool`]
      MODULE_IDEAL_PRODUCT_SUBSET) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (k:B->bool)`;
                   `e:A->B->B`] SUBMODULE_CARRIER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 RING_IDEAL_JACOBSON_RADICAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul (subgroup_generated G k) n
     (module_ideal_product r (subgroup_generated G (k:B->bool),(e:A->B->B))
        (jacobson_radical r) k) = k`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_setmul; CONJUNCT2 SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      REPEAT STRIP_TAC THEN
      UNDISCH_TAC `(k:B->bool) subgroup_of G` THEN
      REWRITE_TAC[subgroup_of] THEN DISCH_THEN(MATCH_MP_TAC o last o
        CONJUNCTS) THEN
      ASM SET_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`y:B`; `(e:A->B->B) a z`] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_SIMP_TAC[RING_IDEAL_JACOBSON_RADICAL;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (k:B->bool)`;
                 `e:A->B->B`; `jacobson_radical(r:A ring)`; `n:B->bool`]
         MODULE_NAKAYAMA) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               RING_IDEAL_JACOBSON_RADICAL]);;

(* ------------------------------------------------------------------------- *)
(* Prime avoidance (Atiyah-Macdonald 1.11). Part (i) is PRIME_AVOIDANCE in   *)
(* ANT/ideal_arith.ml; part (ii), for intersections, follows.                *)
(* PRIME_AVOIDANCE_ADD: for an ideal i in none of finitely many pairwise     *)
(* incomparable primes, some y + w with w IN i lies in none of them.         *)
(* ------------------------------------------------------------------------- *)

let PRIME_AVOIDANCE_INTERS = prove
 (`!r p t:(A->bool)->bool.
        prime_ideal r p /\ FINITE t /\ (!a. a IN t ==> ring_ideal r a) /\
        INTERS t SUBSET p
        ==> ?a. a IN t /\ a SUBSET p`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a:A->bool. a IN t ==> ?y. y IN a /\ ~(y IN p)` MP_TAC THENL
   [ASM_MESON_TAC[SUBSET]; REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_TAC `x:(A->bool)->A`) THEN
  SUBGOAL_THEN `!a:A->bool. a IN t ==> (x:(A->bool)->A) a IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_product r t (x:(A->bool)->A) IN p` MP_TAC THENL
   [UNDISCH_TAC `INTERS t SUBSET (p:A->bool)` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_INTERS] THEN
    X_GEN_TAC `a:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_PRODUCT_IN_RING_IDEAL THEN EXISTS_TAC `a:A->bool` THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_PRODUCT_IN_PRIME_IDEAL] THEN ASM_MESON_TAC[]]);;

let PRIME_AVOIDANCE_INTERS_EQ = prove
 (`!r p t:(A->bool)->bool.
        prime_ideal r p /\ FINITE t /\ (!a. a IN t ==> ring_ideal r a) /\
        p = INTERS t
        ==> p IN t`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `INTERS t:A->bool`; `t:(A->bool)->bool`]
    PRIME_AVOIDANCE_INTERS) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  MESON_TAC[SUBSET_ANTISYM;
            SET_RULE `!a t:(A->bool)->bool. a IN t ==> INTERS t SUBSET a`]);;

let PRIME_AVOIDANCE_ADD = prove
 (`!r i s (y:A).
        ring_ideal r i /\ FINITE s /\ (!p. p IN s ==> prime_ideal r p) /\
        (!p q. p IN s /\ q IN s /\ p SUBSET q ==> p = q) /\
        (!p. p IN s ==> ~(i SUBSET p)) /\ y IN ring_carrier r
        ==> ?w. w IN i /\ !p. p IN s ==> ~(ring_add r y w IN p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(INTERS(i INSERT {p | p IN s /\ ~((y:A) IN p)}) SUBSET
      UNIONS {p | p IN s /\ y IN p})`
  MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `INTERS(i INSERT {p | p IN s /\ ~((y:A) IN p)})`;
                   `{p | p IN s /\ (y:A) IN p}`] PRIME_AVOIDANCE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
      MATCH_MP_TAC RING_IDEAL_INTERS THEN
      ASM_SIMP_TAC[FORALL_IN_INSERT; NOT_INSERT_EMPTY; IN_ELIM_THM;
                   PRIME_IMP_RING_IDEAL];
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`;
                   `(i:A->bool) INSERT {p | p IN s /\ ~((y:A) IN p)}`]
      PRIME_AVOIDANCE_INTERS) THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_RESTRICT; FORALL_IN_INSERT;
                 IN_ELIM_THM; PRIME_IMP_RING_IDEAL; EXISTS_IN_INSERT] THEN
    ASM_SMT_TAC[SUBSET];
    REWRITE_TAC[SUBSET; IN_INTERS; FORALL_IN_INSERT; IN_UNIONS; IN_ELIM_THM;
                NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_ideal r (p:A->bool) /\ (w:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    ASM_CASES_TAC `(y:A) IN p` THENL
     [MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `y:A`; `w:A`]
        RING_IDEAL_ADD_IN_EQ) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      SUBGOAL_THEN `(w:A) IN p` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `w:A`; `y:A`]
        RING_IDEAL_ADD_IN_EQ) THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Powers of ideals and quotient rings: j^(n+1) SUBSET j^n; a finite product *)
(* of n-th powers of ideals is the n-th power of their product; r/{0} is     *)
(* isomorphic to r; for a maximal ideal m, r/m^n is a local ring when n > 0, *)
(* and an element outside m is invertible modulo m. Images of powers under   *)
(* homomorphisms, x^n IN j^n for x IN j and products of such powers, and     *)
(* congruences modulo an ideal. The Chinese remainder theorem with its       *)
(* explicit map x |-> RESTRICTION s (\i. ring_coset r (j i) x): for finitely *)
(* many pairwise comaximal ideals the map onto the product of the quotient   *)
(* rings is surjective (CHINESE_REMAINDER_RING_EPIMORPHISM), and an          *)
(* isomorphism when the ideals meet in 0                                     *)
(* (CHINESE_REMAINDER_PRODUCT_RING_ISOMORPHISM). If r has finitely many      *)
(* maximal ideals, each of them, m, has an element c m that is 1 modulo m    *)
(* and 0 modulo the others (CHINESE_REMAINDER_MAXIMAL_IDEALS).               *)
(* ------------------------------------------------------------------------- *)

let IDEAL_PRODUCT_POW = prove
 (`!r s (f:K->A->bool) n.
        FINITE s /\ (!i. i IN s ==> ring_ideal r (f i))
        ==> ideal_product r s (\i. ideal_pow r (f i) n) =
            ideal_pow r (ideal_product r s f) n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[ideal_pow] THEN
    MP_TAC(ISPECL [`r:A ring`; `{}:K->bool`; `s:K->bool`;
                   `\i:K. ring_carrier r:A->bool`] IDEAL_PRODUCT_SUPERSET) THEN
    ASM_REWRITE_TAC[EMPTY_SUBSET; RING_IDEAL_CARRIER; IDEAL_PRODUCT_EMPTY;
                    NOT_IN_EMPTY];
    REWRITE_TAC[IDEAL_POW_SUC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `f:K->A->bool`;
                   `\i. ideal_pow r ((f:K->A->bool) i) n`]
      IDEAL_PRODUCT_MUL) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]]);;

let LOCAL_QUOTIENT_RING_MAXIMAL_POW = prove
 (`!r m:A->bool n.
        maximal_ideal r m /\ ~(n = 0)
        ==> local_ring(quotient_ring r (ideal_pow r m n))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `j = ideal_pow r (m:A->bool) n` THEN
  SUBGOAL_THEN
   `ring_ideal r (j:A->bool) /\ j SUBSET m /\ ring_ideal r m /\
    m SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; MAXIMAL_IMP_RING_IDEAL;
                 MAXIMAL_IDEAL_IMP_SUBSET] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `m:A->bool`; `n:num`]
      IDEAL_POW_SUBSET_PRIME_IDEAL) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; MAXIMAL_IDEAL_IMP_SUBSET;
                 SUBSET_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET o
    check (fun th -> concl th = `ring_ideal r (j:A->bool)`)) THEN
  SUBGOAL_THEN
   `!k. ring_ideal (quotient_ring r j) k
        ==> (maximal_ideal (quotient_ring r j) k <=>
             maximal_ideal r {x:A | x IN ring_carrier r /\
                                    ring_coset r j x IN k})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MAXIMAL_IDEAL_CORRESPONDENCE THEN
    EXISTS_TAC `ring_coset r (j:A->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x:A | x IN ring_carrier r /\
           ring_coset r j x IN IMAGE (ring_coset r j) m} = m`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL [ALL_TAC; ASM_SMT_TAC[SUBSET]] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`; `y:A`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `x = ring_add r (ring_sub r x y) (y:A)` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `x:A`; `y:A`]
       (RING_RULE
         `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                    ==> a = ring_add r (ring_sub r a b) b`)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[local_ring; EXISTS_UNIQUE] THEN
  EXISTS_TAC `IMAGE (ring_coset r (j:A->bool)) m` THEN
  SUBGOAL_THEN
   `ring_ideal (quotient_ring r j)
               (IMAGE (ring_coset r j) m:(A->bool)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `k:(A->bool)->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  ABBREV_TAC `i = {x:A | x IN ring_carrier r /\ ring_coset r j x IN k}` THEN
  SUBGOAL_THEN `maximal_ideal r (i:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
     (ASSUME `ring_ideal (quotient_ring r j) (k:(A->bool)->bool)`))]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:A->bool) SUBSET i` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(x:A) IN j` THEN SET_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`] RING_COSET_EQ_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0 o
      check (fun th ->
        concl th = `ring_ideal (quotient_ring r j) (k:(A->bool)->bool)`)) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(i:A->bool) = m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `i:A->bool`; `m:A->bool`; `n:num`]
      IDEAL_POW_SUBSET_PRIME_IDEAL) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN DISCH_TAC THEN
    UNDISCH_TAC `maximal_ideal r (m:A->bool)` THEN
    REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `i:A->bool` o CONJUNCT2) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; PSUBSET] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `(k:(A->bool)->bool) = IMAGE (ring_coset r j) i` SUBST1_TAC THENL
   [EXPAND_TAC "i" THEN
    MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`; `k:(A->bool)->bool`]
      RING_IDEAL_IMP_SUBSET) THEN
    UNDISCH_TAC
     `ring_epimorphism(r,quotient_ring r j) (ring_coset r (j:A->bool))` THEN
    REWRITE_TAC[ring_epimorphism;
      ASSUME `ring_ideal (quotient_ring r j) (k:(A->bool)->bool)`] THEN
    SET_TAC[];
    ASM_REWRITE_TAC[]]);;

let MAXIMAL_IDEAL_INVERSE_MOD = prove
 (`!r m c:A.
        maximal_ideal r m /\ c IN ring_carrier r /\ ~(c IN m)
        ==> ?d. d IN ring_carrier r /\
                ring_sub r (ring_mul r d c) (ring_1 r) IN m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ideal_generated r {c:A}`]
    MAXIMAL_IDEAL_COMAXIMAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  SUBGOAL_THEN `~(ideal_generated r {c:A} SUBSET m)` (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. ring_1 r IN s`) THEN
  REWRITE_TAC[RING_1; ring_setadd; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A`; `y:A`] IN_IDEAL_GENERATED_SING_EQ) THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `c:A`; `d:A`]
   (RING_RULE
     `!r a c d:A.
        a IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_sub r (ring_mul r d c) (ring_add r a (ring_mul r c d)) =
            ring_neg r a`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]);;

let RING_PRODUCT_POW_IN_IDEAL_POW = prove
 (`!r (j:A->bool) (x:K->A) k t.
        ring_ideal r j /\ FINITE t /\ (!v. v IN t ==> x v IN j)
        ==> ring_product r t (\v. ring_pow r (x v) (k v)) IN
            ideal_pow r j (nsum t k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; IDEAL_POW_0; RING_1] THEN
  MAP_EVERY X_GEN_TAC [`v:K`; `t:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:K->A) v IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; IDEAL_POW_ADD; RING_IDEAL_IMP_SUBSET] THEN
  MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
  ASM_SIMP_TAC[RING_POW; RING_POW_IN_IDEAL_POW; RING_PRODUCT]);;

let CHINESE_REMAINDER_RING_EPIMORPHISM = prove
 (`!r s (j:K->A->bool).
        FINITE s /\ (!i. i IN s ==> ring_ideal r (j i)) /\
        pairwise (\i i'. ring_setadd r (j i) (j i') = ring_carrier r) s
        ==> ring_epimorphism (r,product_ring s (\i. quotient_ring r (j i)))
                             (\x. RESTRICTION s (\i. ring_coset r (j i) x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_epimorphism; RING_HOMOMORPHISM_COMPONENTWISE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION; ETA_AX; RING_HOMOMORPHISM_RING_COSET] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
               IN_CARTESIAN_PRODUCT; QUOTIENT_RING_CARRIER] THEN
  CONJ_TAC THENL [SET_TAC[]; X_GEN_TAC `y:K->A->bool`] THEN
  REWRITE_TAC[IN_ELIM_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `a:K->A`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `j:K->A->bool`; `a:K->A`]
    CHINESE_REMAINDER_IDEALS) THEN
  ASM_SIMP_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
  ASM_SIMP_TAC[RING_COSET_EQ]);;

let CHINESE_REMAINDER_MAXIMAL_IDEALS = prove
 (`!r:A ring.
        FINITE {m | maximal_ideal r m}
        ==> ?c. !m. maximal_ideal r m
                    ==> c m IN ring_carrier r /\
                        !m'. maximal_ideal r m'
                             ==> ring_coset r m' (c m) =
                                 if m' = m then ring_1(quotient_ring r m')
                                 else ring_0(quotient_ring r m')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{m:A->bool | maximal_ideal r m}`; `\m:A->bool. m`]
    CHINESE_REMAINDER_RING_EPIMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; pairwise] THEN CONJ_TAC THENL
     [SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m1:A->bool`; `m2:A->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m1:A->bool`; `m2:A->bool`]
      MAXIMAL_IDEAL_COMAXIMAL) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_TAC THEN
    UNDISCH_TAC `maximal_ideal r (m2:A->bool)` THEN
    REWRITE_TAC[maximal_ideal] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[] THEN EXISTS_TAC `m1:A->bool` THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; PSUBSET] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_epimorphism; PRODUCT_RING] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
    `IMAGE (f:A->(A->bool)->(A->bool)) s = t ==> !y. y IN t ==> ?x. x IN
     s /\ f x = y`)
    o CONJUNCT2) THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM SKOLEM_THM] THEN
  REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
     `RESTRICTION {m:A->bool | maximal_ideal r m}
        (\m'. if m' = m then ring_1(quotient_ring r m')
              else ring_0(quotient_ring r m'))`) THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
      REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN X_GEN_TAC `m':A->bool` THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_0; RING_1]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m':A->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `m':A->bool`) THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN MESON_TAC[]);;

let CHINESE_REMAINDER_PRODUCT_RING_ISOMORPHISM = prove
 (`!r s (j:K->A->bool).
        FINITE s /\ (!i. i IN s ==> ring_ideal r (j i)) /\
        pairwise (\i i'. ring_setadd r (j i) (j i') = ring_carrier r) s /\
        ring_carrier r INTER INTERS {j i | i IN s} = {ring_0 r}
        ==> ring_isomorphism (r,product_ring s (\i. quotient_ring r (j i)))
                             (\x. RESTRICTION s (\i. ring_coset r (j i) x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CHINESE_REMAINDER_RING_EPIMORPHISM THEN ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM)] THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `{ring_0 r:A}`)) THEN
  REWRITE_TAC[EXTENSION; IN_INTER; INTERS_GSPEC; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "RESTRICTION"))
        (concl th))) THEN
  REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `i:K`) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* The support of a module, Supp M = {p prime | M_p <> 0}. For finitely      *)
(* generated M it is V(Ann M), since S^-1 M = 0 iff some s IN S kills M      *)
(* (Atiyah-Macdonald, exercises 3.1 and 3.19); for a short exact sequence    *)
(* the support of the middle term is the union of the other two.             *)
(* ------------------------------------------------------------------------- *)

let module_support = new_definition
 `module_support (r:A ring) (M:B group#(A->B->B)) =
        {p | prime_ideal r p /\
             ~trivial_group(FST(module_localization r
                                 (ring_carrier r DIFF p) M))}`;;

let IN_MODULE_SUPPORT = prove
 (`!r (M:B group#(A->B->B)) p.
        p IN module_support r M <=>
        prime_ideal r p /\
        ~trivial_group(FST(module_localization r (ring_carrier r DIFF p) M))`,
  REWRITE_TAC[module_support; IN_ELIM_THM]);;

let MODULE_SUPPORT_EQ_EMPTY = prove
 (`!r (M:B group#(A->B->B)).
        module r M ==> (module_support r M = {} <=> trivial_group(FST M))`,
  SIMP_TAC[MODULE_TRIVIAL_LOCAL_PRIME; EXTENSION; NOT_IN_EMPTY;
           IN_MODULE_SUPPORT] THEN
  MESON_TAC[]);;

let MODULE_SUPPORT_SUBSET_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module_support r M SUBSET
            {p | prime_ideal r p /\ module_annihilator r M SUBSET p}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_MODULE_SUPPORT; IN_ELIM_THM] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~trivial_group(FST(module_localization r (ring_carrier r DIFF p)
                       (M:B group#(A->B->B))))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC TRIVIAL_MODULE_LOCALIZATION THEN
  EXISTS_TAC `a:A` THEN ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; IN_DIFF] THEN
  UNDISCH_TAC `(a:A) IN module_annihilator r (M:B group#(A->B->B))` THEN
  REWRITE_TAC[MODULE_ANNIHILATOR_ALT; IN_ELIM_THM] THEN SIMP_TAC[]);;

let MODULE_SUPPORT_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finitely_generated_module r M
        ==> module_support r M =
            {p | prime_ideal r p /\ module_annihilator r M SUBSET p}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_MODULE_SUPPORT; IN_ELIM_THM] THEN
  X_GEN_TAC `p:A->bool` THEN
  ASM_CASES_TAC `prime_ideal r (p:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[TRIVIAL_MODULE_LOCALIZATION_EQ; RING_MULTSYS_NONPRIME] THEN
  REWRITE_TAC[SUBSET; IN_DIFF; NOT_EXISTS_THM] THEN
  REWRITE_TAC[MODULE_ANNIHILATOR_ALT; IN_ELIM_THM] THEN MESON_TAC[]);;

let MODULE_SUPPORT_QUOTIENT_RING = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> module_support r (quotient_module (ring_module r) j) =
            {p | prime_ideal r p /\ j SUBSET p}`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MODULE_SUPPORT_ANNIHILATOR o
    lhand o snd) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE;
               MODULE_ANNIHILATOR_QUOTIENT_RING] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC FINITELY_GENERATED_QUOTIENT_MODULE THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
                  FINITELY_GENERATED_RING_MODULE]);;

let MODULE_SUPPORT_SHORT_EXACT_SEQUENCE = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        module r M1 /\ module r M2 /\ module r M3 /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> module_support r M2 =
            module_support r M1 UNION module_support r M3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_UNION; IN_MODULE_SUPPORT] THEN
  X_GEN_TAC `p:A->bool` THEN
  ASM_CASES_TAC `prime_ideal r (p:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_carrier r DIFF p:A->bool`; `M1:B group#(A->B->B)`;
    `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`; `u:B->C`; `v:C->D`]
   SHORT_EXACT_MODULE_SEQUENCE_LOCALIZATION) THEN
  ASM_SIMP_TAC[RING_MULTSYS_NONPRIME] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SHORT_EXACT_MODULE_SEQUENCE_TRIVIALITY) THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The support of a tensor product (Atiyah-Macdonald, exercise 3.19 vi) and  *)
(* of M / jM (exercise 3.19 viii).                                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_SUPPORT_TENSOR_SUBSET = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module_support r (tensor_module r (M,N)) SUBSET
            module_support r M INTER module_support r N`,
  let lemma = REWRITE_RULE[GSYM trivial_group] TENSOR_MODULE_TRIVIAL_LEFT in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_MODULE_SUPPORT] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF p:A->bool`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    ISOMORPHIC_LOCALIZATION_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p ==> r) /\ (q ==> r) ==> ~r ==> ~p /\ ~q`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION];
    W(MP_TAC o PART_MATCH (lhand o rand o rand) ISOMORPHIC_TENSOR_MODULE_SYM o
      rand o rand o snd) THEN
    ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
    MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION]]);;

let MODULE_SUPPORT_TENSOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        finitely_generated_module r M /\ finitely_generated_module r N
        ==> module_support r (tensor_module r (M,N)) =
            module_support r M INTER module_support r N`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[MODULE_SUPPORT_TENSOR_SUBSET] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_MODULE_SUPPORT] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF p:A->bool`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    ISOMORPHIC_LOCALIZATION_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
  MATCH_MP_TAC TENSOR_MODULE_NONTRIVIAL_LOCAL_RING THEN
  ASM_SIMP_TAC[LOCAL_RING_LOCALIZATION; MODULE_MODULE_LOCALIZATION;
               FINITELY_GENERATED_MODULE_LOCALIZATION]);;

let MODULE_SUPPORT_EPIMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\ module_epimorphism r (M,N) f
        ==> module_support r N SUBSET module_support r M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_MODULE_SUPPORT] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> ~p`) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_localization r (ring_carrier r DIFF p):(A#A->bool)ring`;
    `module_localization r (ring_carrier r DIFF p) (M:B group#(A->B->B))`;
    `module_localization r (ring_carrier r DIFF p) (N:C group#(A->C->C))`;
    `module_localization_map r (ring_carrier r DIFF p)
      (M:B group#(A->B->B)) (N:C group#(A->C->C)) f`]
   TRIVIAL_MODULE_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_MAP_EPIMORPHISM; RING_MULTSYS_NONPRIME]);;

let MODULE_SUPPORT_ISOMORPHIC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\ isomorphic_module r (M,N)
        ==> module_support r M = module_support r N`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULE_SUPPORT_EPIMORPHIC_IMAGE THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `isomorphic_module r (N:C group#(A->C->C),M:B group#(A->B->B))`
    MP_TAC THENL [ASM_MESON_TAC[ISOMORPHIC_MODULE_SYM]; ALL_TAC];
    UNDISCH_TAC
     `isomorphic_module r (M:B group#(A->B->B),N:C group#(A->C->C))`] THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  MESON_TAC[MODULE_ISOMORPHISM_IMP_EPIMORPHISM]);;

let MODULE_SUPPORT_QUOTIENT_IDEAL_PRODUCT = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M /\ finitely_generated_module r M /\ ring_ideal r j
        ==> module_support r
             (quotient_module M
               (module_ideal_product r M j (group_carrier(FST M)))) =
            {p | p IN module_support r M /\ j SUBSET p}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`]
    ISOMORPHIC_TENSOR_QUOTIENT_RING_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (quotient_module (ring_module r) j,
                      (G:B group,e:A->B->B))`;
    `quotient_module (G:B group,e:A->B->B)
      (module_ideal_product r (G,e) j (group_carrier G))`]
   MODULE_SUPPORT_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_QUOTIENT_MODULE;
               SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[MODULE_SUPPORT_TENSOR; MODULE_QUOTIENT_RING_MODULE;
               FINITELY_GENERATED_QUOTIENT_RING_MODULE;
               MODULE_SUPPORT_QUOTIENT_RING] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_MODULE_SUPPORT] THEN MESON_TAC[]);;
