(* ========================================================================= *)
(* Local duality: local Tate duality for finite discrete modules over a      *)
(* finite field (CFT_LOCAL_DUALITY). For a finite extension K of Q_q inside  *)
(* an algebraically closed field c, G_K = galois_group(K,c) with its Krull   *)
(* topology, and a finite field r of characteristic p, the module r(1) =     *)
(* (ring_additive_group r,ring_mul r) with g acting by the mod-p cyclotomic  *)
(* character has H^2(G_K,r(1)) isomorphic to r as an r-module                *)
(* (CFT_LOCAL_H2_TWIST). For any such isomorphism invf and any finite        *)
(* discrete r-module M of G_K, the maps theta_i x = (y |-> invf(x u y)) are  *)
(* r-isomorphisms from H^i(G_K,M) onto the dual of H^(2-i)(G_K,D) for i <=   *)
(* 2, where D = dual_module r M with the action twisted by r(1)              *)
(* (CFT_LOCAL_DUALITY). Section 1 computes the size of H^n of a cyclotomic   *)
(* line in every degree, section 2 identifies H^n(G,r(1)) with r tensor      *)
(* H^n(G,mu_p) when the latter has p elements, compatibly with restriction   *)
(* to open subgroups, for any profinite G acting on a field with a primitive *)
(* p-th root of unity (the form used for the global invariants), section 3   *)
(* is the local statement, from |H^2(G_K,mu_p)| = p                          *)
(* (PADIC_KUMMER_ROOTS_COHOMOLOGY_2), also for the open subgroups of G_K,    *)
(* section 4 shows that H^2 of G_K and of its open subgroups is right exact  *)
(* on finite discrete r-modules, through the unramified levels               *)
(* Gal(c/K(mu_(q^N-1))) and a Frobenius lift, section 5 that H^1(G_K,mu_n)   *)
(* and H^1(S,r(1)) are finite for S open, and section 6 that theta_1 is an   *)
(* isomorphism for M = r(1) over an open subgroup S on which r(1) is trivial *)
(* (the Kummer pairing, through the carry classes of cyclic levels and the   *)
(* local norm index). These are the inputs of                                *)
(* GROUP_CONTINUOUS_DUALITY_CRITERION of FLT/contduality.ml, and section 7   *)
(* derives CFT_LOCAL_DUALITY from it.                                        *)
(* ========================================================================= *)

needs "FLT/contduality.ml";;
needs "FLT/kummerlocal.ml";;
needs "FLT/localfield_brauerunr.ml";;

(* ------------------------------------------------------------------------- *)
(* Cyclotomic lines in every degree. For G acting by automorphisms on a      *)
(* field l with an element of order p, mu_p discrete with |H^n(G,mu_p)| = N, *)
(* and a line M over a finite field k of characteristic p with |k| = p^d on  *)
(* which g acts by the cyclotomic character, |H^n(G,M)| = N^d                *)
(* (CYCLOTOMIC_LINE_COHOMOLOGY_CARD): M is (F_p(1))^d through a basis over   *)
(* F_p, and H^n of a finite product is the product of the H^n                *)
(* (CARD_GROUP_CONTINUOUS_COHOMOLOGY_PRODUCT_MODULE of FLT/contduality.ml).  *)
(* This is the degree-n form of CYCLOTOMIC_LINE_COHOMOLOGY_1_CARD, whose     *)
(* proof it follows.                                                         *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_LINE_COHOMOLOGY_CARD = prove
 (`!(l:A ring) p G (top:(A->A) topology) N (k:K ring)
    (M:B group#(K->B->B)) act d n.
        field l /\ prime p /\
        (?z. z IN ring_carrier l /\ ring_order l z = p) /\
        profinite_group G top /\
        (!g. g IN group_carrier G ==> ring_automorphism l g) /\
        discrete_group_module integer_ring G top
          (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p)
          (\f x. f x) /\
        group_carrier(FST(group_continuous_cohomology G top
          (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p)
          (\f x. f x) n)) HAS_SIZE N /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        CARD(ring_carrier k) = p EXP d /\
        discrete_group_module k G top M act /\
        FINITE(group_carrier(FST M)) /\ module_dimension k M = 1 /\
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act g x =
                   SND M (ring_of_int k (cyclotomic_character l p g)) x)
        ==> group_carrier(FST(group_continuous_cohomology G top M act n))
            HAS_SIZE N EXP d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; PRIME_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`; `G:(A->A)group`; `top:(A->A)topology`;
                 `n:num`; `N:num`]
                   KUMMER_ROOTS_INTEGER_MOD_RING_COHOMOLOGY) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_mod_ring p,k) (ring_of_int (k:K ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `k:K ring`; `ring_of_int(k:K ring)`;
                 `G:(A->A)group`; `top:(A->A)topology`;
                 `M:B group#(K->B->B)`; `act:(A->A)->B->B`]
    DISCRETE_GROUP_MODULE_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module (integer_mod_ring p)
      (FST(M:B group#(K->B->B)),\a. SND M (ring_of_int (k:K ring) a)) /\
    module (k:K ring) M`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `FST(M:B group#(K->B->B))`;
                 `\a. SND(M:B group#(K->B->B)) (ring_of_int (k:K ring) a)`]
    MODULE_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:B->bool`) THEN
  SUBGOAL_THEN `FINITE(s:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(FST(M:B group#(K->B->B)))` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`;
                 `(FST(M:B group#(K->B->B)),
                   \a. SND M (ring_of_int (k:K ring) a))`;
                 `s:B->bool`] MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `CARD(s:B->bool) = d` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `CARD(s:B->bool)`; `d:num`] EQ_EXP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `CARD(group_carrier(FST(free_module (integer_mod_ring p) (s:B->bool))))`
    THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[CARD_FREE_MODULE; FINITE_INTEGER_MOD_RING;
                   CARD_INTEGER_MOD_RING];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `CARD(group_carrier(FST(M:B group#(K->B->B))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o check (fun th ->
          name_of(fst(strip_comb(concl th))) = "module_isomorphism")) THEN
      REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP CARD_EQ_GROUP_ISOMORPHIC_IMAGE);
      MP_TAC(ISPECL [`k:K ring`; `M:B group#(K->B->B)`]
        CARD_MODULE_DIMENSION) THEN
      ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE; EXP_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(G:(A->A)group)
        ==> cyclotomic_character (l:A ring) p g IN
            ring_carrier(integer_mod_ring p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `p:num`; `z:A`; `g:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g c. g IN group_carrier(G:(A->A)group) /\
          c IN group_carrier(FST(free_module (integer_mod_ring p) (s:B->bool)))
          ==> RESTRICTION s
               (\i. ring_mul (integer_mod_ring p)
                     (cyclotomic_character (l:A ring) p g) (c i)) IN
              group_carrier(FST(free_module (integer_mod_ring p) s)) /\
              group_sum (FST(M:B group#(K->B->B))) s
               (\x. SND M (ring_of_int (k:K ring)
                    (RESTRICTION s (\i. ring_mul (integer_mod_ring p)
                       (cyclotomic_character l p g) (c i)) x)) x) =
              (act:(A->A)->B->B) g
               (group_sum (FST M) s (\x. SND M (ring_of_int k (c x)) x))`
  (LABEL_TAC "compat") THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `c:B->int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION s (\i. ring_mul (integer_mod_ring p)
                     (cyclotomic_character (l:A ring) p (g:A->A))
                     ((c:B->int) i)) =
      SND(free_module (integer_mod_ring p) (s:B->bool))
       (cyclotomic_character l p g) c`
    SUBST1_TAC THENL [REWRITE_TAC[FREE_MODULE]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th ->
        name_of(fst(strip_comb(concl th))) = "module_isomorphism")) THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th) THEN
      MP_TAC(CONJUNCT2(GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] th))) THEN
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_GEN
        (ISPECL [`integer_mod_ring p`; `s:B->bool`] MODULE_FREE_MODULE)) THEN
      ASM_SIMP_TAC[];
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module (integer_mod_ring p) G top
      (free_module (integer_mod_ring p) (s:B->bool))
      (\g x. RESTRICTION s
               (\i. ring_mul (integer_mod_ring p)
                     (cyclotomic_character (l:A ring) p g) ((x:B->int) i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRANSPORT THEN
    MAP_EVERY EXISTS_TAC
     [`(FST(M:B group#(K->B->B)),\a. SND M (ring_of_int (k:K ring) a))`;
      `act:(A->A)->B->B`;
      `\c. group_sum (FST(M:B group#(K->B->B))) (s:B->bool)
             (\x. SND M (ring_of_int (k:K ring) (c x)) x)`] THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`;
     `free_module (integer_mod_ring p) (s:B->bool)`;
     `(FST(M:B group#(K->B->B)),\a. SND M (ring_of_int (k:K ring) a))`;
     `\c. group_sum (FST(M:B group#(K->B->B))) (s:B->bool)
            (\x. SND M (ring_of_int (k:K ring) (c x)) x)`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `finv:B->B->int` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `G:(A->A)group`; `top:(A->A)topology`;
     `G:(A->A)group`; `top:(A->A)topology`;
     `free_module (integer_mod_ring p) (s:B->bool)`;
     `\g x. RESTRICTION (s:B->bool)
              (\i. ring_mul (integer_mod_ring p)
                    (cyclotomic_character (l:A ring) p g) ((x:B->int) i))`;
     `(FST(M:B group#(K->B->B)),\a. SND M (ring_of_int (k:K ring) a))`;
     `act:(A->A)->B->B`;
     `\x:A->A. x`; `\x:A->A. x`;
     `\c. group_sum (FST(M:B group#(K->B->B))) (s:B->bool)
            (\x. SND M (ring_of_int (k:K ring) (c x)) x)`;
     `finv:B->B->int`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM);
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM);
      MAP_EVERY X_GEN_TAC [`h:A->A`; `y:B->int`] THEN STRIP_TAC THEN
      REMOVE_THEN "compat" (MP_TAC o SPECL [`h:A->A`; `y:B->int`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o
             GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(fun th ->
    let eqn = CONJUNCT1(CONJUNCT2 th) in
    let m = rand(rator(lhand(concl eqn))) in
    ASSUME_TAC(MATCH_MP (ISPEC m HAS_SIZE_IMAGE_INJ_EQ)
                        (CONJUNCT2(CONJUNCT2 th))) THEN
    ASSUME_TAC eqn) THEN
  MP_TAC(ISPECL [`G:(A->A)group`; `top:(A->A)topology`; `M:B group#(K->B->B)`;
     `(FST(M:B group#(K->B->B)),\a. SND M (ring_of_int (k:K ring) a))`;
     `act:(A->A)->B->B`; `n:num`] GROUP_CONTINUOUS_COHOMOLOGY_SCALARS) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhand(concl th)) &&
    name_of(fst(strip_comb(lhand(concl th)))) = "IMAGE")) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`G:(A->A)group`; `top:(A->A)topology`;
     `product_module (s:B->bool)
        (\i. ring_additive_group(integer_mod_ring p),
             \j x. group_zpow (ring_additive_group(integer_mod_ring p)) x j)`;
     `free_module (integer_mod_ring p) (s:B->bool)`;
     `\g x. RESTRICTION (s:B->bool)
              (\i. ring_mul (integer_mod_ring p)
                    (cyclotomic_character (l:A ring) p g) ((x:B->int) i))`;
     `n:num`] GROUP_CONTINUOUS_COHOMOLOGY_SCALARS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FREE_MODULE; product_module; SUM_GROUP_EQ_PRODUCT_GROUP];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(A->A)group`; `top:(A->A)topology`;
     `(ring_additive_group(integer_mod_ring p),
       \j x. group_zpow (ring_additive_group(integer_mod_ring p)) x j)`;
     `\g. ring_mul (integer_mod_ring p) (cyclotomic_character (l:A ring) p g)`;
     `s:B->bool`; `n:num`; `N:num`]
    CARD_GROUP_CONTINUOUS_COHOMOLOGY_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; FINITE_INTEGER_MOD_RING]);;

(* ------------------------------------------------------------------------- *)
(* The twist r(1) = r tensor mu_p. Some group homomorphism lgm from mu_p to  *)
(* the additive group of r sends a chosen z of order p to 1                  *)
(* (KUMMER_ROOTS_LOG_EXISTS: lgm(z^j) = j for j < p), and then lgm(z^m) = m  *)
(* in r for every m (KUMMER_ROOTS_LOG_POW of FLT/kummerlocal.ml). For a      *)
(* Galois group with the Krull topology, any r-module on which g acts by the *)
(* cyclotomic character is a discrete module                                 *)
(* (DISCRETE_GROUP_MODULE_CYCLOTOMIC_CHARACTER: the stabilizers are          *)
(* preimages under the continuous character). If H^n(G,mu_p) has p elements  *)
(* and x0 is not its identity, then a |-> a . H^n(lgm)(x0) is an             *)
(* r-isomorphism from r onto H^n(G,r(1))                                     *)
(* (CYCLOTOMIC_TWIST_COHOMOLOGY_ISOMORPHISM): both sides have |r| elements   *)
(* by section 1, and z^(lam a), for an F_p-linear lam : r -> F_p with lam 1  *)
(* = 1 (MODULE_FUNCTIONAL_NONZERO), is a G-map r(1) -> mu_p whose composite  *)
(* with lgm is the identity, so H^n(lgm)(x0) is not zero. Restriction to an  *)
(* open subgroup U commutes with H^n(lgm), and H^n(lgm) on U keeps the       *)
(* identity (CYCLOTOMIC_TWIST_COHOMOLOGY_RESTRICTION, through the Z-module   *)
(* form of r(1) and GROUP_CONTINUOUS_RESTRICTION_COHOMOLOGY_MAP).            *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ROOTS_LOG_EXISTS = prove
 (`!(l:A ring) p z (r:K ring).
        field l /\ prime p /\ z IN ring_carrier l /\ ring_order l z = p /\
        ring_char r = p
        ==> ?lgm. group_homomorphism
                   (FST(kummer_roots
                     (unit_group l,\j x. group_zpow (unit_group l) x j) p),
                    ring_additive_group r) lgm /\
                  lgm z = ring_1 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 < p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 < p`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`] KUMMER_ROOTS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!j. j < p ==> (@i. i < p /\ ring_pow l (z:A) i = ring_pow l z j) = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC RING_POW_EQ_LT THEN
      MAP_EVERY EXISTS_TAC [`l:A ring`; `z:A`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x. ring_of_num (r:K ring) (@j. j < p /\ ring_pow l (z:A) j = x)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN ASM_REWRITE_TAC[RING_POW_1] THEN
    ASM_SIMP_TAC[RING_POW_1; RING_OF_NUM_1]] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
                  RING_OF_NUM] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
  SUBGOAL_THEN `ring_pow l (z:A) (a + b) = ring_pow l z ((a + b) MOD p)`
  SUBST1_TAC THENL
   [FIRST_ASSUM((fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> concl th = `ring_order l (z:A) = p`)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_POW_MOD_ORDER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT_EQ] THEN
  FIRST_ASSUM((fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) o
    check (fun th -> concl th = `ring_char(r:K ring) = p`)) THEN
  REWRITE_TAC[RING_OF_NUM_MOD; RING_OF_NUM_ADD]);;

let DISCRETE_GROUP_MODULE_CYCLOTOMIC_CHARACTER = prove
 (`!(h:B->C) (k:B ring) (c:C ring) z p (r:K ring) (M:D group#(K->D->D)).
        integral_domain c /\ z IN ring_carrier c /\ ring_order c z = p /\
        ~(p = 0) /\ ring_char r = p /\ module r M
        ==> discrete_group_module r (galois_group(k,c) h)
              (krull_topology(k,c) h) M
              (\g x. SND M (ring_of_int r (cyclotomic_character c p g)) x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`h:B->C`; `k:B ring`; `c:C ring`; `z:C`; `p:num`; `r:K ring`;
    `A0:D group`; `e:K->D->D`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:B->C`; `k:B ring`; `c:C ring`; `p:num`; `z:C`]
    CYCLOTOMIC_CHARACTER_CONTINUOUS_KRULL) THEN
  MP_TAC(ISPECL [`h:B->C`; `k:B ring`; `c:C ring`; `p:num`; `z:C`]
    CYCLOTOMIC_CHARACTER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_def]) THEN
  SUBGOAL_THEN
   `topspace(krull_topology(k,c) (h:B->C)) =
    group_carrier(galois_group(k,c) h)`
  ASSUME_TAC THENL
   [MESON_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY; topological_group];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. ring_of_int (r:K ring) (a rem &p) = ring_of_int r a`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV o
      RAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[RING_OF_INT_REM];
    ALL_TAC] THEN
  REWRITE_TAC[discrete_group_module; group_module; group_action] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT];
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; RING_OF_INT_1];
    ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; RING_OF_INT_MUL; RING_OF_INT];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    X_GEN_TAC `x:D` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`cyclotomic_character (c:C ring) p`;
                   `krull_topology(k,c) (h:B->C)`;
                   `discrete_topology {u | ring_unit (integer_mod_ring p) u}`;
                   `{u | u IN {u | ring_unit (integer_mod_ring p) u} /\
                         (e:K->D->D) (ring_of_int r u) x = x}`]
      OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[OPEN_IN_DISCRETE_TOPOLOGY; SUBSET_RESTRICT] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[group_stabilizer; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `g:C->C` THEN
    ASM_CASES_TAC `(g:C->C) IN group_carrier(galois_group(k,c) (h:B->C))` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:C->C` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_unit (integer_mod_ring p)`)) (concl th) &&
      not (can (find_term ((=) `group_mul (galois_group(k,c) (h:B->C))`))
              (concl th)))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]);;

let CYCLOTOMIC_TWIST_COHOMOLOGY_ISOMORPHISM = prove
 (`!(l:A ring) p z G (top:(A->A) topology) (r:K ring) lgm n x0.
        field l /\ prime p /\ z IN ring_carrier l /\ ring_order l z = p /\
        profinite_group G top /\
        (!g. g IN group_carrier G ==> ring_automorphism l g) /\
        discrete_group_module integer_ring G top
          (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p)
          (\f x. f x) /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        discrete_group_module r G top (ring_additive_group r,ring_mul r)
          (\g y. ring_mul r (ring_of_int r (cyclotomic_character l p g)) y) /\
        group_homomorphism
          (FST(kummer_roots
                (unit_group l,\j x. group_zpow (unit_group l) x j) p),
           ring_additive_group r) lgm /\
        lgm z = ring_1 r /\
        group_carrier(FST(group_continuous_cohomology G top
          (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p)
          (\f x. f x) n)) HAS_SIZE p /\
        x0 IN group_carrier(FST(group_continuous_cohomology G top
          (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p)
          (\f x. f x) n)) /\
        ~(x0 = group_id(FST(group_continuous_cohomology G top
          (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p)
          (\f x. f x) n)))
        ==> module_isomorphism r
             ((ring_additive_group r,ring_mul r),
              group_continuous_cohomology G top
                (ring_additive_group r,ring_mul r)
                (\g y. ring_mul r (ring_of_int r (cyclotomic_character l p g))
                                  y) n)
             (\a. SND(group_continuous_cohomology G top
                        (ring_additive_group r,ring_mul r)
                        (\g y. ring_mul r
                                (ring_of_int r (cyclotomic_character l p g)) y)
                        n) a
                    (group_continuous_cohomology_map G top
                       (ring_additive_group r,ring_mul r)
                       (\g y. ring_mul r
                               (ring_of_int r (cyclotomic_character l p g)) y)
                       n lgm x0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 < p` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 < p`];
    ALL_TAC] THEN
  SUBGOAL_THEN `topological_group (G:(A->A)group) top` ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`] KUMMER_ROOTS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car")
    (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "snd"))) THEN
  MP_TAC(ISPECL [`l:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(LABEL_TAC "size" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `group_module integer_ring (G:(A->A)group)
      (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)
      (\f x. f x) /\
    module integer_ring
      (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p) /\
    group_module r G (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) /\
    module r (ring_additive_group r,ring_mul (r:K ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:A) IN group_carrier(FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) x j) p)) /\
    group_zpow (FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)) =
    group_zpow (unit_group l) /\
    group_pow (FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)) =
    ring_pow l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "car" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_POW_RING_ORDER];
      REWRITE_TAC[kummer_roots; GROUP_ZPOW_SUBGROUP_GENERATED];
      REWRITE_TAC[kummer_roots; GROUP_POW_SUBGROUP_GENERATED; FUN_EQ_THM;
                  UNIT_GROUP_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> cyclotomic_character (l:A ring) p g IN
          ring_carrier(integer_mod_ring p) /\
            !x. x IN group_carrier(FST(kummer_roots
                     (unit_group l,\j x. group_zpow (unit_group l) x j) p))
                ==> (g:A->A) x =
                    group_zpow (unit_group l) x
                      (cyclotomic_character (l:A ring) p g)`
  (LABEL_TAC "chi") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `p:num`; `z:A`; `g:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cyclotomic_character l p (g:A->A) IN ring_carrier(integer_mod_ring p)`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN X_GEN_TAC `x:A` THEN
    USE_THEN "car" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 <= cyclotomic_character l p (g:A->A)` MP_TAC THENL
     [UNDISCH_TAC
       `cyclotomic_character l p (g:A->A) IN
        ring_carrier(integer_mod_ring p)` THEN
      ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; LE_1; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [GSYM(MATCH_MP INT_OF_NUM_OF_INT th)]) THEN
    REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(kummer_roots
            (unit_group l,\j x. group_zpow (unit_group l) x j) p))
        ==> (lgm:A->K) x IN ring_carrier r /\
            !m. lgm (group_zpow (unit_group l) x m) =
                ring_mul r (ring_of_int r m) (lgm x)`
  (LABEL_TAC "lgmz") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `lgm:A->K`)) (concl th) &&
      name_of(fst(strip_comb(concl th))) = "group_homomorphism")) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `x:A` (MATCH_MP GROUP_HOMOMORPHISM_ZPOW th)) THEN
      MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `m:int` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(REWRITE_RULE[ring_module] (ISPEC `r:K ring` MODULE_RING_MODULE)) THEN
    DISCH_THEN(MP_TAC o SPECL [`m:int`; `(lgm:A->K) x`] o
      MATCH_MP MODULE_OF_INT_SMUL) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring (G:(A->A)group)
     (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p,
      (ring_additive_group r,\a. ring_mul r (ring_of_int r a)))
     ((\f x. f x),
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)))
     (lgm:A->K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN] THEN
    USE_THEN "snd" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "lgmz" (fun th -> ASM_SIMP_TAC[th]);
      MAP_EVERY X_GEN_TAC [`g:A->A`; `x:A`] THEN STRIP_TAC THEN
      USE_THEN "chi" (MP_TAC o C MP (ASSUME `(g:A->A) IN group_carrier G`) o
        SPEC `g:A->A`) THEN
      DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "lgmz" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module integer_ring (G:(A->A)group) top
      (ring_additive_group r,\a. ring_mul r (ring_of_int r a))
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `r:K ring`; `ring_of_int (r:K ring)`;
                   `G:(A->A)group`; `top:(A->A)topology`;
                   `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
                   `\g y. ring_mul r
                    (ring_of_int r (cyclotomic_character (l:A ring) p g))
                            (y:K)`]
      DISCRETE_GROUP_MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPEC `r:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`; `G:(A->A)group`; `top:(A->A)topology`;
                 `p:num`; `r:K ring`;
                 `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
                 `\g y. ring_mul r
                  (ring_of_int r (cyclotomic_character (l:A ring) p g))
                          (y:K)`;
                 `d:num`; `n:num`] CYCLOTOMIC_LINE_COHOMOLOGY_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      MP_TAC(ISPEC `r:K ring` MODULE_DIMENSION_RING_MODULE) THEN
      ASM_REWRITE_TAC[ring_module] THEN SIMP_TAC[]];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `CARD(ring_carrier(r:K ring)) = p EXP d`)) THEN
    DISCH_THEN(LABEL_TAC "cardH")] THEN
  SUBGOAL_THEN
   `group_continuous_cohomology_map G top (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n
      (lgm:A->K) =
    group_continuous_cohomology_map G top
      (ring_additive_group r,\a. ring_mul r (ring_of_int r a))
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) y) n lgm`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_MAP_SCALARS THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(group_continuous_cohomology G top
         (ring_additive_group r,\a. ring_mul r (ring_of_int r a))
         (\g y. ring_mul r
          (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K))
         n) =
    FST(group_continuous_cohomology G top (ring_additive_group r,ring_mul r)
         (\g y. ring_mul r
          (ring_of_int r (cyclotomic_character (l:A ring) p g)) y) n)`
  (LABEL_TAC "fst") THENL
   [MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_SCALARS THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `y0 = group_continuous_cohomology_map G top
           (ring_additive_group r,\a. ring_mul r (ring_of_int r a))
           (\g y. ring_mul r
            (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K))
           n (lgm:A->K) x0` THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(A->A)group`; `top:(A->A)topology`;
     `kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p`;
     `\f (x:A). (f:A->A) x`;
     `(ring_additive_group r,\a. ring_mul r (ring_of_int r a)):
      K group#(int->K->K)`;
     `\g y. ring_mul r
      (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)`;
     `lgm:A->K`; `n:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  DISCH_THEN(fun th -> LABEL_TAC "Hlgm" th THEN
    MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] th))) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `x0:((num->A->A)->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module (integer_mod_ring p)
      (ring_additive_group r,\a. ring_mul r (ring_of_int (r:K ring) a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`; `r:K ring`; `ring_of_int (r:K ring)`;
                   `ring_additive_group (r:K ring)`; `ring_mul (r:K ring)`]
      MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`;
                 `(ring_additive_group r,\a. ring_mul r
                   (ring_of_int (r:K ring) a))`;
                 `ring_1 (r:K ring)`] MODULE_FUNCTIONAL_NONZERO) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; RING_ADDITIVE_GROUP; RING_1] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
      ASM_SMT_TAC[FIELD_NONTRIVIAL]];
    DISCH_THEN(X_CHOOSE_THEN `lam:K->int` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r
         ==> (lam:K->int) a IN ring_carrier(integer_mod_ring p)) /\
    (!a b. a IN ring_carrier r /\ b IN ring_carrier r
           ==> lam(ring_add r a b) = (lam a + lam b) rem &p) /\
    (!k a. k IN ring_carrier(integer_mod_ring p) /\ a IN ring_carrier r
           ==> lam(ring_mul r (ring_of_int r k) a) = (k * lam a) rem &p) /\
    lam(ring_1 r) = &1`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "module_homomorphism" &&
      can (find_term ((=) `lam:K->int`)) (concl th))) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; ring_module;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    MATCH_MP_TAC INT_REM_LT THEN ASM_SIMP_TAC[INT_OF_NUM_LT; INT_POS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `(lam:K->int)(ring_1 r) = ring_1(integer_mod_ring p)`)) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p))) /\
    CARD(group_carrier(FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p))) = p /\
    (z:A) IN group_carrier(unit_group l)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "car" SUBST1_TAC THEN
    USE_THEN "size" (fun th -> REWRITE_TAC[REWRITE_RULE[HAS_SIZE] th]) THEN
    MP_TAC(ISPECL [`unit_group(l:A ring)`;
      `group_kernel (unit_group l,unit_group l)
         (\x. group_pow (unit_group l) (x:A) p)`]
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
    UNDISCH_TAC `(z:A) IN group_carrier(FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) x j) p))` THEN
    REWRITE_TAC[kummer_roots] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. group_zpow (unit_group l) (z:A) (m rem &p) =
        group_zpow (unit_group l) z m`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)`;
       `z:A`; `m:int`] GROUP_ZPOW_REM_ORDER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `xpm = \a:K. group_zpow (unit_group l) (z:A) (lam a)` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ring_additive_group r,
      FST(kummer_roots
          (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p))
     (xpm:K->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "xpm" THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP MODULE_SMUL_GEN (ASSUME `module integer_ring
        (kummer_roots (unit_group l,\j x. group_zpow (unit_group l)
                       (x:A) j) p)`))
      THEN
      DISCH_THEN(MP_TAC o SPECL [`(lam:K->int) a`; `z:A`]) THEN
      REWRITE_TAC[INTEGER_RING; IN_UNIV; ASSUME `(z:A) IN group_carrier(FST
        (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p))`]
      THEN USE_THEN "snd" (fun th -> REWRITE_TAC[th]);
      MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN USE_THEN "mul" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 UNIT_GROUP)));
                   GROUP_ZPOW_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring (G:(A->A)group)
     ((ring_additive_group r,\a. ring_mul r (ring_of_int r a)),
      kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)
     ((\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)),
      (\f x. f x))
     (xpm:K->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN] THEN
    USE_THEN "snd" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`m:int`; `a:K`] THEN
      REWRITE_TAC[INTEGER_RING; IN_UNIV; RING_ADDITIVE_GROUP] THEN
      DISCH_TAC THEN
      MP_TAC(REWRITE_RULE[ring_module]
             (ISPEC `r:K ring` MODULE_RING_MODULE)) THEN
      DISCH_THEN(MP_TAC o SPECL [`m:int`; `a:K`] o
        MATCH_MP MODULE_OF_INT_SMUL) THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`a:K`; `m:int`] o
        MATCH_MP GROUP_HOMOMORPHISM_ZPOW o check (fun th ->
          can (find_term ((=) `xpm:K->A`)) (concl th) &&
          name_of(fst(strip_comb(concl th))) = "group_homomorphism")) THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
      MAP_EVERY X_GEN_TAC [`g:A->A`; `a:K`] THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
      USE_THEN "chi" (MP_TAC o C MP (ASSUME `(g:A->A) IN group_carrier G`) o
        SPEC `g:A->A`) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `z:A`)) THEN
      REWRITE_TAC[ASSUME `(z:A) IN group_carrier(FST
        (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p))`]
      THEN DISCH_TAC THEN EXPAND_TAC "xpm" THEN
      SUBGOAL_THEN
       `(g:A->A) (group_zpow (unit_group l) z ((lam:K->int) a)) =
        group_zpow (unit_group l) (g z) (lam a)`
      SUBST1_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `g:A->A` o CONJUNCT2 o CONJUNCT2 o
          GEN_REWRITE_RULE I [group_module] o check (fun th ->
            name_of(fst(strip_comb(concl th))) = "group_module" &&
            can (find_term ((=) `integer_ring`)) (concl th))) THEN
        REWRITE_TAC[ASSUME `(g:A->A) IN group_carrier G`;
                    MODULE_HOMOMORPHISM_GEN] THEN
        USE_THEN "snd" (fun th -> REWRITE_TAC[th]) THEN
        DISCH_THEN(MP_TAC o SPECL [`(lam:K->int) a`; `z:A`] o CONJUNCT2) THEN
        REWRITE_TAC[INTEGER_RING; IN_UNIV; ASSUME `(z:A) IN group_carrier(FST
          (kummer_roots (unit_group l,\j x. group_zpow
                         (unit_group l) x j) p))`];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_ZPOW_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(kummer_roots
            (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p))
        ==> (xpm:K->A)((lgm:A->K) x) = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?j. j < p /\ x = ring_pow l (z:A) j` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(x:A) IN group_carrier(FST(kummer_roots
         (unit_group l,\j x. group_zpow (unit_group l) x j) p))` THEN
      USE_THEN "car" SUBST1_TAC THEN
      MP_TAC(ISPECL [`l:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    SUBGOAL_THEN `ring_pow l (z:A) j = group_zpow (unit_group l) z (&j)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW]; ALL_TAC] THEN
    USE_THEN "lgmz" (MP_TAC o C MP (ASSUME `(z:A) IN group_carrier(FST
      (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p))`) o
      SPEC `z:A`) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_of_int (r:K ring) (&j) = ring_of_int r (&j rem &p)`
    SUBST1_TAC THENL
     [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC
                   (RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) o
        check (fun th -> concl th = `ring_char(r:K ring) = p`)) THEN
      REWRITE_TAC[RING_OF_INT_REM];
      ALL_TAC] THEN
    EXPAND_TAC "xpm" THEN
    SUBGOAL_THEN `&j rem &p IN ring_carrier(integer_mod_ring p)`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; LE_1; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ; INT_OF_NUM_LT;
                   LE_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1; INT_MUL_RID; INT_REM_REM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_cohomology_map G top
      (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)
      (\f x. f x) n (xpm:K->A) y0 = x0`
  ASSUME_TAC THENL
   [EXPAND_TAC "y0" THEN
    MP_TAC(ISPECL [`integer_ring`; `G:(A->A)group`; `top:(A->A)topology`;
       `kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p`;
       `\f (x:A). (f:A->A) x`;
       `(ring_additive_group r,\a. ring_mul r (ring_of_int r a)):
        K group#(int->K->K)`;
       `\g y. ring_mul r
        (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)`;
       `kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p`;
       `\f (x:A). (f:A->A) x`;
       `lgm:A->K`; `xpm:K->A`; `n:num`; `x0:((num->A->A)->A)->bool`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`integer_ring`; `G:(A->A)group`; `top:(A->A)topology`;
       `kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p`;
       `\f (x:A). (f:A->A) x`;
       `kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p`;
       `\f (x:A). (f:A->A) x`;
       `\x. group_pow (FST(kummer_roots
          (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)) x 1`;
       `(xpm:K->A) o (lgm:A->K)`; `n:num`; `x0:((num->A->A)->A)->bool`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP_EQ) THEN
    ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_POW; o_THM; GROUP_POW_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `G:(A->A)group`; `top:(A->A)topology`;
       `kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p`;
       `\f (x:A). (f:A->A) x`; `n:num`; `1`; `x0:((num->A->A)->A)->bool`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP_POW) THEN
    ASM_SIMP_TAC[GROUP_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((y0:((num->A->A)->K)->bool) =
      group_id(FST(group_continuous_cohomology G top
        (ring_additive_group r,ring_mul r)
        (\g y. ring_mul r
         (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K))
        n)))`
  ASSUME_TAC THENL
   [USE_THEN "fst" (fun th -> REWRITE_TAC[GSYM th]) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(x0 = group_id(FST(group_continuous_cohomology G top
          (kummer_roots (unit_group l,\j x. group_zpow
                         (unit_group l) (x:A) j) p)
          (\f x. f x) n)))` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) &&
                       rand(concl th) = `x0:((num->A->A)->A)->bool`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `y0:((num->A->A)->K)->bool`)) THEN
    MP_TAC(ISPECL [`integer_ring`; `G:(A->A)group`; `top:(A->A)topology`;
       `(ring_additive_group r,\a. ring_mul r (ring_of_int r a)):
        K group#(int->K->K)`;
       `\g y. ring_mul r
        (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)`;
       `kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p`;
       `\f (x:A). (f:A->A) x`; `xpm:K->A`; `n:num`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      CONJUNCT1) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y0:((num->A->A)->K)->bool) IN
    group_carrier(FST (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n))`
  ASSUME_TAC THENL
   [USE_THEN "fst" (fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [GSYM PAIR] o check (fun th ->
    concl th = `module (r:K ring) (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character (l:A ring) p g))
       (y:K)) n)`)) THEN
  REWRITE_TAC[module_def] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:K ring`; `FST (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character (l:A ring) p g))
       (y:K)) n)`; `SND (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character (l:A ring) p g))
       (y:K)) n)`] MODULE_SMUL_ID) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r /\
        SND (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character (l:A ring) p g))
       (y:K)) n) a (y0:((num->A->A)->K)->bool) =
        group_id(FST (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n))
        ==> a = ring_0 r`
  (LABEL_TAC "ker" o EQT_INTRO) THENL
   [X_GEN_TAC `a:K` THEN STRIP_TAC THEN
    ASM_CASES_TAC `a = ring_0 (r:K ring)` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((y0:((num->A->A)->K)->bool) =
                   group_id(FST (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character (l:A ring) p g))
       (y:K)) n)))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_unit r (a:K)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `SND (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character (l:A ring) p g))
       (y:K)) n) (ring_mul r (ring_inv r a) a) (y0:((num->A->A)->K)->bool)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LINV]; ASM_SIMP_TAC[RING_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
    ((ring_additive_group r,ring_mul r),(group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n))
      (\a. SND (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character (l:A ring) p g))
       (y:K)) n) a (y0:((num->A->A)->K)->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:K ring`; `FST (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character (l:A ring) p g))
       (y:K)) n)`; `SND (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n)`;
                     `y0:((num->A->A)->K)->bool`]
        GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT) THEN
      ASM_REWRITE_TAC[PAIR];
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
    (ring_additive_group r,FST (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n))
      (\a. SND (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character (l:A ring) p g))
       (y:K)) n) a (y0:((num->A->A)->K)->bool))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> can (find_term ((=) `y0:((num->A->A)->K)->bool`))
                         (concl th) &&
                       name_of(fst(strip_comb(concl th))) =
                       "module_homomorphism")) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier r /\ b IN ring_carrier r /\
          SND (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character (l:A ring) p g))
       (y:K)) n) a (y0:((num->A->A)->K)->bool) =
        SND (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character (l:A ring) p g))
       (y:K)) n) b y0
          ==> a = b`
  (LABEL_TAC "inj" o EQT_INTRO) THENL
   [SUBGOAL_THEN
     `group_monomorphism
      (ring_additive_group r,FST (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) n))
        (\a. SND (group_continuous_cohomology G top
      (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character (l:A ring) p g))
       (y:K)) n) a (y0:((num->A->A)->K)->bool))`
    MP_TAC THENL
     [REWRITE_TAC[GROUP_MONOMORPHISM_ALT; RING_ADDITIVE_GROUP] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[RING_ADDITIVE_GROUP] o
          check (fun th ->
            can (find_term ((=) `y0:((num->A->A)->K)->bool`)) (concl th) &&
            name_of(fst(strip_comb(concl th))) = "group_homomorphism"));
        USE_THEN "ker" (ACCEPT_TAC o EQT_ELIM)];
      REWRITE_TAC[group_monomorphism; RING_ADDITIVE_GROUP] THEN SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM; FST] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    USE_THEN "cardH" (STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE]) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "inj" (fun th -> MESON_TAC[EQT_ELIM th])];
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    USE_THEN "inj" (ACCEPT_TAC o EQT_ELIM)]);;

let CYCLOTOMIC_TWIST_COHOMOLOGY_RESTRICTION = prove
 (`!(l:A ring) p z G (top:(A->A) topology) (r:K ring) lgm U n x.
        field l /\ prime p /\ z IN ring_carrier l /\ ring_order l z = p /\
        profinite_group G top /\
        (!g. g IN group_carrier G ==> ring_automorphism l g) /\
        discrete_group_module integer_ring G top
          (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p)
          (\f x. f x) /\
        field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        discrete_group_module r G top (ring_additive_group r,ring_mul r)
          (\g y. ring_mul r (ring_of_int r (cyclotomic_character l p g)) y) /\
        group_homomorphism
          (FST(kummer_roots
                (unit_group l,\j x. group_zpow (unit_group l) x j) p),
           ring_additive_group r) lgm /\
        lgm z = ring_1 r /\
        U subgroup_of G /\ open_in top U /\
        x IN group_carrier(FST(group_continuous_cohomology G top
          (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p)
          (\f x. f x) n))
        ==> group_continuous_cohomology_map G top
              (ring_additive_group r,ring_mul r)
              (\g y. ring_mul r (ring_of_int r (cyclotomic_character l p g)) y)
              n lgm x IN
            group_carrier(FST(group_continuous_cohomology G top
              (ring_additive_group r,ring_mul r)
              (\g y. ring_mul r (ring_of_int r (cyclotomic_character l p g)) y)
              n)) /\
            group_continuous_restriction G top U
              (ring_additive_group r,ring_mul r)
              (\g y. ring_mul r (ring_of_int r (cyclotomic_character l p g)) y)
              n
              (group_continuous_cohomology_map G top
                 (ring_additive_group r,ring_mul r)
                 (\g y. ring_mul r
                         (ring_of_int r (cyclotomic_character l p g)) y)
                 n lgm x) =
            group_continuous_cohomology_map (subgroup_generated G U)
              (subtopology top U) (ring_additive_group r,ring_mul r)
              (\g y. ring_mul r (ring_of_int r (cyclotomic_character l p g)) y)
              n lgm
              (group_continuous_restriction G top U
                 (kummer_roots
                   (unit_group l,\j x. group_zpow (unit_group l) x j) p)
                 (\f x. f x) n x) /\
            group_continuous_cohomology_map (subgroup_generated G U)
              (subtopology top U) (ring_additive_group r,ring_mul r)
              (\g y. ring_mul r (ring_of_int r (cyclotomic_character l p g)) y)
              n lgm
              (group_id(FST(group_continuous_cohomology
                 (subgroup_generated G U) (subtopology top U)
                 (kummer_roots
                   (unit_group l,\j x. group_zpow (unit_group l) x j) p)
                 (\f x. f x) n))) =
            group_id(FST(group_continuous_cohomology
              (subgroup_generated G U) (subtopology top U)
              (ring_additive_group r,ring_mul r)
              (\g y. ring_mul r (ring_of_int r (cyclotomic_character l p g)) y)
              n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 < p` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 < p`];
    ALL_TAC] THEN
  SUBGOAL_THEN `topological_group (G:(A->A)group) top` ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`] KUMMER_ROOTS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car")
    (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "snd"))) THEN
  MP_TAC(ISPECL [`l:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(LABEL_TAC "size" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `group_module integer_ring (G:(A->A)group)
      (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)
      (\f x. f x) /\
    module integer_ring
      (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p) /\
    group_module r G (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)) /\
    module r (ring_additive_group r,ring_mul (r:K ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:A) IN group_carrier(FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) x j) p)) /\
    group_zpow (FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)) =
    group_zpow (unit_group l) /\
    group_pow (FST(kummer_roots
       (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)) =
    ring_pow l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "car" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_POW_RING_ORDER];
      REWRITE_TAC[kummer_roots; GROUP_ZPOW_SUBGROUP_GENERATED];
      REWRITE_TAC[kummer_roots; GROUP_POW_SUBGROUP_GENERATED; FUN_EQ_THM;
                  UNIT_GROUP_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> cyclotomic_character (l:A ring) p g IN
          ring_carrier(integer_mod_ring p) /\
            !x. x IN group_carrier(FST(kummer_roots
                     (unit_group l,\j x. group_zpow (unit_group l) x j) p))
                ==> (g:A->A) x =
                    group_zpow (unit_group l) x
                      (cyclotomic_character (l:A ring) p g)`
  (LABEL_TAC "chi") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `p:num`; `z:A`; `g:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cyclotomic_character l p (g:A->A) IN ring_carrier(integer_mod_ring p)`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN X_GEN_TAC `x:A` THEN
    USE_THEN "car" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 <= cyclotomic_character l p (g:A->A)` MP_TAC THENL
     [UNDISCH_TAC
       `cyclotomic_character l p (g:A->A) IN
        ring_carrier(integer_mod_ring p)` THEN
      ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; LE_1; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [GSYM(MATCH_MP INT_OF_NUM_OF_INT th)]) THEN
    REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(kummer_roots
            (unit_group l,\j x. group_zpow (unit_group l) x j) p))
        ==> (lgm:A->K) x IN ring_carrier r /\
            !m. lgm (group_zpow (unit_group l) x m) =
                ring_mul r (ring_of_int r m) (lgm x)`
  (LABEL_TAC "lgmz") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `lgm:A->K`)) (concl th) &&
      name_of(fst(strip_comb(concl th))) = "group_homomorphism")) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `x:A` (MATCH_MP GROUP_HOMOMORPHISM_ZPOW th)) THEN
      MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `m:int` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(REWRITE_RULE[ring_module] (ISPEC `r:K ring` MODULE_RING_MODULE)) THEN
    DISCH_THEN(MP_TAC o SPECL [`m:int`; `(lgm:A->K) x`] o
      MATCH_MP MODULE_OF_INT_SMUL) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring (G:(A->A)group)
     (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p,
      (ring_additive_group r,\a. ring_mul r (ring_of_int r a)))
     ((\f x. f x),
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)))
     (lgm:A->K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN] THEN
    USE_THEN "snd" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "lgmz" (fun th -> ASM_SIMP_TAC[th]);
      MAP_EVERY X_GEN_TAC [`g:A->A`; `x:A`] THEN STRIP_TAC THEN
      USE_THEN "chi" (MP_TAC o C MP (ASSUME `(g:A->A) IN group_carrier G`) o
        SPEC `g:A->A`) THEN
      DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "lgmz" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module integer_ring (G:(A->A)group) top
      (ring_additive_group r,\a. ring_mul r (ring_of_int r a))
      (\g y. ring_mul r
       (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `r:K ring`; `ring_of_int (r:K ring)`;
                   `G:(A->A)group`; `top:(A->A)topology`;
                   `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
                   `\g y. ring_mul r
                    (ring_of_int r (cyclotomic_character (l:A ring) p g))
                            (y:K)`]
      DISCRETE_GROUP_MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:(A->A)group`; `top:(A->A)topology`;
                   `(ring_additive_group r,\a. ring_mul r (ring_of_int r a)):
                    K group#(int->K->K)`;
                   `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
                   `\g y. ring_mul r
                    (ring_of_int r (cyclotomic_character (l:A ring) p g))
                            (y:K)`;
                   `n:num`; `lgm:A->K`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP_SCALARS) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`G:(A->A)group`; `top:(A->A)topology`;
                   `(ring_additive_group r,\a. ring_mul r (ring_of_int r a)):
                    K group#(int->K->K)`;
                   `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
                   `\g y. ring_mul r
                    (ring_of_int r (cyclotomic_character (l:A ring) p g))
                            (y:K)`;
                   `n:num`]
      GROUP_CONTINUOUS_COHOMOLOGY_SCALARS) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `G:(A->A)group`; `top:(A->A)topology`;
     `kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p`;
     `\f (x:A). (f:A->A) x`;
     `(ring_additive_group r,\a. ring_mul r (ring_of_int r a)):
      K group#(int->K->K)`;
     `\g y. ring_mul r
      (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)`;
     `lgm:A->K`; `n:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((num->A->A)->A)->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`subgroup_generated G (U:(A->A)->bool)`;
                   `subtopology (top:(A->A)topology) U`;
                   `(ring_additive_group r,\a. ring_mul r (ring_of_int r a)):
                    K group#(int->K->K)`;
                   `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
                   `\g y. ring_mul r
                    (ring_of_int r (cyclotomic_character (l:A ring) p g))
                            (y:K)`;
                   `n:num`; `lgm:A->K`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP_SCALARS) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (U:(A->A)->bool)`;
                   `subtopology (top:(A->A)topology) U`;
                   `(ring_additive_group r,\a. ring_mul r (ring_of_int r a)):
                    K group#(int->K->K)`;
                   `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
                   `\g y. ring_mul r
                    (ring_of_int r (cyclotomic_character (l:A ring) p g))
                            (y:K)`;
                   `n:num`]
      GROUP_CONTINUOUS_COHOMOLOGY_SCALARS) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `subgroup_generated G (U:(A->A)->bool)`;
     `subtopology (top:(A->A)topology) U`;
     `kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p`;
     `\f (x:A). (f:A->A) x`;
     `(ring_additive_group r,\a. ring_mul r (ring_of_int r a)):
      K group#(int->K->K)`;
     `\g y. ring_mul r
      (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)`;
     `lgm:A->K`; `n:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP;
                 GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    REWRITE_TAC[]] THEN
  REWRITE_TAC[group_continuous_restriction] THEN
  MP_TAC(ISPECL [`subgroup_generated G (U:(A->A)->bool)`;
                 `subtopology (top:(A->A)topology) U`;
                 `(ring_additive_group r,\a. ring_mul r (ring_of_int r a)):
                  K group#(int->K->K)`;
                 `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
                 `\g y. ring_mul r
                  (ring_of_int r (cyclotomic_character (l:A ring) p g)) (y:K)`;
                 `n:num`; `\x:A->A. x`; `\x:K. x`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_SCALARS) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY (fun (g,t) ->
    MP_TAC(ISPECL [g; t;
                   `(ring_additive_group r,\a. ring_mul r (ring_of_int r a)):
                    K group#(int->K->K)`;
                   `(ring_additive_group r,ring_mul r):K group#(K->K->K)`;
                   `\g y. ring_mul r
                    (ring_of_int r (cyclotomic_character (l:A ring) p g))
                            (y:K)`;
                   `n:num`; `lgm:A->K`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP_SCALARS) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC)
   [`G:(A->A)group`,`top:(A->A)topology`;
    `subgroup_generated G (U:(A->A)->bool)`,
    `subtopology (top:(A->A)topology) U`] THEN
  REWRITE_TAC[GSYM group_continuous_restriction] THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_RESTRICTION_COHOMOLOGY_MAP THEN
  EXISTS_TAC `integer_ring` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local statement (CFT_LOCAL_H2_TWIST). The algebraic closure c has     *)
(* characteristic 0, so it contains a primitive p-th root of unity z;        *)
(* |H^2(G_K,mu_p)| = p (PADIC_KUMMER_ROOTS_COHOMOLOGY_2), so it has an       *)
(* element x0 other than the identity, and section 2 gives the isomorphism,  *)
(* whose inverse is invf. The same holds for every open subgroup S of G_K    *)
(* (CFT_LOCAL_H2_TWIST_OPEN_SUBGROUP, the first input of                     *)
(* GROUP_CONTINUOUS_DUALITY_CRITERION at S): S = Gal(c/e) for its fixed      *)
(* field e (INFINITE_GALOIS_CORRESPONDENCE_KRULL with                        *)
(* CLOSED_IN_OPEN_SUBGROUP, and KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP), and e *)
(* is finite over Q_q (OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE,                  *)
(* FINITE_EXTENSION_TRANS).                                                  *)
(* ------------------------------------------------------------------------- *)

let CFT_LOCAL_H2_TWIST = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring).
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p
    ==> ?invf. module_isomorphism r
                (group_continuous_cohomology (galois_group(k,c) j)
                   (krull_topology(k,c) j) (ring_additive_group r,ring_mul r)
                   (\g y. ring_mul r
                    (ring_of_int r (cyclotomic_character c p g))
                                     y) 2,
                 (ring_additive_group r,ring_mul r)) invf`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
    UNDISCH_TAC
     `finite_extension(padic_number_field q,k:B ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
    SIMP_TAC[finite_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `j:B->C` THEN
    UNDISCH_TAC `field_extension(k:B ring,c:C ring) j` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `p:num`] PADIC_KUMMER_ROOTS_COHOMOLOGY_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?x0. x0 IN group_carrier(FST(group_continuous_cohomology
            (galois_group(k,c) j) (krull_topology(k,c) (j:B->C))
            (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n) p)
            (\f x. f x) 2)) /\
         ~(x0 = group_id(FST(group_continuous_cohomology
            (galois_group(k,c) j) (krull_topology(k,c) (j:B->C))
            (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n) p)
            (\f x. f x) 2)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!s a:X. a IN s /\ ~(s = {a}) ==> ?x. x IN s /\ ~(x = a)`) THEN
    CONJ_TAC THENL [REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM
               `CARD:((((num->C->C)->C)->bool)->bool)->num`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
    ASM_REWRITE_TAC[CARD_SING] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `z:C`; `r:A ring`]
    KUMMER_ROOTS_LOG_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lgm:C->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `discrete_group_module r (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j) (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) (y:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `z:C`; `p:num`;
                   `r:A ring`;
                   `(ring_additive_group r,ring_mul r):A group#(A->A->A)`]
      DISCRETE_GROUP_MODULE_CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 REWRITE_RULE[ring_module] MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k,c) (j:B->C)) (krull_topology(k,c) j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k,c) (j:B->C))
        ==> ring_automorphism c g`
  ASSUME_TAC THENL [MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `z:C`; `galois_group(k,c) (j:B->C)`;
                 `krull_topology(k,c) (j:B->C)`; `r:A ring`; `lgm:C->A`;
                 `2`; `x0:((num->C->C)->C)->bool`]
    CYCLOTOMIC_TWIST_COHOMOLOGY_ISOMORPHISM) THEN
  ASM_SIMP_TAC[KUMMER_DISCRETE_GROUP_MODULE;
               DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
     `(ring_additive_group r,ring_mul r):A group#(A->A->A)`;
     `group_continuous_cohomology (galois_group(k,c) j)
        (krull_topology(k,c) (j:B->C)) (ring_additive_group r,ring_mul r)
        (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g))
                          (y:A)) 2`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  DISCH_THEN(MP_TAC o SPEC
   `\a. SND(group_continuous_cohomology (galois_group(k,c) j)
           (krull_topology(k,c) (j:B->C)) (ring_additive_group r,ring_mul r)
           (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g))
                             (y:A)) 2) a
          (group_continuous_cohomology_map (galois_group(k,c) j)
             (krull_topology(k,c) (j:B->C)) (ring_additive_group r,ring_mul r)
             (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) y)
             2 (lgm:C->A) x0)`) THEN
  ASM_SIMP_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE;
               MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  MESON_TAC[]);;

let CFT_LOCAL_H2_TWIST_OPEN_SUBGROUP = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring) S.
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
    S subgroup_of galois_group(k,c) j /\ open_in (krull_topology(k,c) j) S
    ==> ?invh. module_isomorphism r
                (group_continuous_cohomology
                   (subgroup_generated (galois_group(k,c) j) S)
                   (subtopology (krull_topology(k,c) j) S)
                   (ring_additive_group r,ring_mul r)
                   (\g y. ring_mul r
                    (ring_of_int r (cyclotomic_character c p g))
                                     y) 2,
                 (ring_additive_group r,ring_mul r)) invh`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
    INFINITE_GALOIS_CORRESPONDENCE_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `S:(C->C)->bool` o CONJUNCT1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `galois_group(k:B ring,c:C ring) j` THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  ABBREV_TAC `e = fixed_field (c:C ring) (S:(C->C)->bool)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `S:(C->C)->bool`)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    finite_extension(k:B ring,subfield_generated c e) (j:B->C) /\
    field_extension(subfield_generated (c:C ring) e,c) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
      OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `subfield_generated (c:C ring) e`; `c:C ring`;
                 `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
                 `I:C->C`; `p:num`; `r:A ring`] CFT_LOCAL_H2_TWIST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `k:B ring`;
                     `subfield_generated (c:C ring) e`; `c:C ring`]
        ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ASM_SIMP_TAC[I_O_ID; FINITE_IMP_FIELD_EXTENSION];
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
        GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(fun th -> ACCEPT_TAC th)]);;

(* ------------------------------------------------------------------------- *)
(* Right exactness of H^2 for G_K and its open subgroups, the last two       *)
(* inputs of GROUP_CONTINUOUS_DUALITY_CRITERION, by the level form of the    *)
(* tower argument of section 9 of FLT/contduality.ml. Let the residue field  *)
(* of K have q^a elements and U_N = Gal(c/K(mu_(q^N-1))) for N > 0. Some z   *)
(* in G_K acts as y |-> y^(q^a) on all roots of unity of order prime to q    *)
(* (PADIC_GALOIS_FROBENIUS_LIFT of FLT/localfield_euler.ml), so on the       *)
(* (q^N-1)-th roots of unity for every N. For such z each U_N is open and    *)
(* normal, every g is z^i w with w in U_N, and z^i is in U_N exactly when    *)
(* [K(mu_(q^N-1)):K] divides i (PADIC_GALOIS_FROBENIUS_LEVELS). Every class  *)
(* of H^2(G_K,r(1)) dies on some U_N (PADIC_GALOIS_H2_TWIST_LEVEL: it is     *)
(* a.H^2(lgm)(x0) by CYCLOTOMIC_TWIST_COHOMOLOGY_ISOMORPHISM, the Kummer     *)
(* image of x0 is inflated from an unramified level                          *)
(* (PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED), so x0 dies on some     *)
(* U_N, where the Kummer map is injective by Hilbert 90, and                 *)
(* CYCLOTOMIC_TWIST_COHOMOLOGY_RESTRICTION carries this to the class), and   *)
(* for W open every class of H^2(W,r(1)) dies on W INTER U_N for some N,     *)
(* through the fixed field of W (PADIC_GALOIS_H2_TWIST_OPEN_LEVEL). The      *)
(* degrees [K(mu_(q^N-1)):K] are nonzero, the U_N decrease as N grows in     *)
(* divisibility, and some N' has degree p [K(mu_(q^N-1)):K]                  *)
(* (PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE_EXISTS), so the U_N with this z    *)
(* satisfy the hypotheses of                                                 *)
(* GROUP_CONTINUOUS_COHOMOLOGY_2_RIGHT_EXACT_LEVELS and H^2(G_K,-) is right  *)
(* exact on finite discrete r-modules (PADIC_GALOIS_H2_RIGHT_EXACT), and so  *)
(* is H^2(S,-) for S open, as S = Gal(c/e) for its fixed field e             *)
(* (PADIC_GALOIS_H2_RIGHT_EXACT_OPEN).                                       *)
(* ------------------------------------------------------------------------- *)

let PADIC_GALOIS_FROBENIUS_LEVELS = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) M a z N.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\
        maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring q,k)
                 (h o padic_integer_inclusion q) x}) M /\
        CARD(ring_carrier
              (quotient_ring
                (subring_generated k
                  {x | integral_element (padic_integer_ring q,k)
                        (h o padic_integer_inclusion q) x}) M)) =
        q EXP a /\
        z IN group_carrier(galois_group(k,c) j) /\
        (!N y. 0 < N /\ y IN ring_carrier c /\
               ring_pow c y (q EXP N - 1) = ring_1 c
               ==> z y = ring_pow c y (q EXP a)) /\
        0 < N
        ==> group_carrier(galois_group(subfield_generated c
               (IMAGE j (ring_carrier k) UNION
                {x | x IN ring_carrier c /\
                     ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)
            normal_subgroup_of galois_group(k,c) j /\
            open_in (krull_topology(k,c) j)
             (group_carrier(galois_group(subfield_generated c
               (IMAGE j (ring_carrier k) UNION
                {x | x IN ring_carrier c /\
                     ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)) /\
            (!g. g IN group_carrier(galois_group(k,c) j)
                 ==> ?i w. w IN group_carrier(galois_group(subfield_generated c
                                (IMAGE j (ring_carrier k) UNION
                                 {x | x IN ring_carrier c /\
                                      ring_pow c x (q EXP N - 1) =
                                      ring_1 c}),c) I) /\
                           g = group_mul (galois_group(k,c) j)
                                 (group_pow (galois_group(k,c) j) z i) w) /\
            (!i. group_pow (galois_group(k,c) j) z i IN
                 group_carrier(galois_group(subfield_generated c
                   (IMAGE j (ring_carrier k) UNION
                    {x | x IN ring_carrier c /\
                         ring_pow c x (q EXP N - 1) = ring_1 c}),c) I) <=>
                 extension_degree(k,subfield_generated c
                   (IMAGE j (ring_carrier k) UNION
                    {x | x IN ring_carrier c /\
                         ring_pow c x (q EXP N - 1) = ring_1 c})) j
                 divides i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `L = subfield_generated (c:C ring)
          (IMAGE (j:B->C) (ring_carrier k) UNION
           {x | x IN ring_carrier c /\ ring_pow c x (q EXP N - 1) =
            ring_1 c})` THEN
  SUBGOAL_THEN `~(q divides (q EXP N - 1)) /\ ~(q EXP N - 1 = 0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `1 < q EXP N` ASSUME_TAC THENL
     [MP_TAC(SPECL [`q:num`; `0`; `N:num`] LT_EXP) THEN
      ASM_SIMP_TAC[EXP; PRIME_GE_2];
      ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN DISCH_TAC THEN
    SUBGOAL_THEN `q divides q EXP N - (q EXP N - 1)` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[ARITH_RULE `1 < x ==> x - (x - 1) = 1`; DIVIDES_ONE] THEN
      ASM_SMT_TAC[PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `q EXP N - 1`] PADIC_ROOTS_OF_UNITY_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME
   `subfield_generated c (ring_carrier L) = (L:C ring)`] o
    GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "IN"
      with Failure _ -> false)) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`;
                 `ring_carrier(L:C ring)`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `rho = \(f:C->C) x. if x IN ring_carrier(L:C ring) then f x else x` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_epimorphism" with Failure _ -> false)) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `M:B->bool`; `q EXP N - 1`]
    PADIC_ROOTS_OF_UNITY_FROBENIUS_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:C->C` (X_CHOOSE_THEN `a':num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `a':num = a` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `q EXP a' = q EXP a` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EQ_EXP] THEN ASM_SMT_TAC[PRIME_0; PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier c /\ ring_pow c x (q EXP N - 1) = ring_1 c}
    SUBSET ring_carrier(L:C ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`;
                   `IMAGE (j:B->C) (ring_carrier k) UNION
                    {x | x IN ring_carrier c /\
                         ring_pow c x (q EXP N - 1) = ring_1 c}`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:(C->C)->(C->C)) z IN group_carrier(galois_group(k:B ring,L:C ring) j)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism] o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) =
            "group_homomorphism" &&
            rand(concl th) = `rho:(C->C)->(C->C)`
        with Failure _ -> false)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rho:(C->C)->(C->C)) z = f` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`j:B->C`; `(rho:(C->C)->(C->C)) z`; `f:C->C`; `k:B ring`; `L:C ring`;
      `{x | x IN ring_carrier c /\
            ring_pow c x (q EXP N - 1) = ring_1 (c:C ring)}`]
     GALOIS_GROUP_EQ_ON_GENERATORS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `subfield_generated (c:C ring)
          (IMAGE (j:B->C) (ring_carrier k) UNION
           {x | x IN ring_carrier c /\ ring_pow c x (q EXP N - 1) = ring_1 c}) =
        L` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
      UNDISCH_TAC
       `subfield_generated (c:C ring)
          (IMAGE (j:B->C) (ring_carrier k) UNION
           {x | x IN ring_carrier c /\ ring_pow c x (q EXP N - 1) = ring_1 c}) =
        L` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT];
      X_GEN_TAC `y:C` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      EXPAND_TAC "rho" THEN
      SUBGOAL_THEN `(y:C) IN ring_carrier(L:C ring)` (fun th ->
        REWRITE_TAC[th]) THENL
       [UNDISCH_TAC
         `{x | x IN ring_carrier c /\ ring_pow c x (q EXP N - 1) = ring_1 c}
          SUBSET ring_carrier(L:C ring)` THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `ring_pow c (y:C) (q EXP a)` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          try fst(dest_var(fst(dest_forall(concl th)))) = "N"
          with Failure _ -> false)) THEN
        EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k,L:C ring) (j:B->C))) /\
    group_carrier(galois_group(k,L) j) =
    {group_pow (galois_group(k,L) j) f n |n|
     n < group_element_order (galois_group(k,L) j) f} /\
    group_element_order (galois_group(k,L) j) f = extension_degree(k,L) j`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,L:C ring) (j:B->C)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
              "subgroup_generated" with Failure _ -> false)
      then ASSUME_TAC(SYM th) else NO_TAC) THEN
    SUBGOAL_THEN
     `group_carrier(galois_group(k,L:C ring) (j:B->C)) =
      group_carrier(subgroup_generated (galois_group(k,L) j) {f})`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_EXPLICIT; CARD_CYCLIC_SUBGROUP_ORDER;
                 FINITE_SUBGROUP_GENERATED] THEN
    MP_TAC(ISPECL [`galois_group(k,L:C ring) (j:B->C)`; `f:C->C`]
      CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `subgroup_generated (galois_group(k,L:C ring) (j:B->C)) {f} =
      galois_group(k,L) j`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `L:C ring`]
           GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k:B ring,c:C ring) j)
        ==> (rho:(C->C)->(C->C)) g IN
            group_carrier(galois_group(k,L:C ring) (j:B->C))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism] o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) =
            "group_homomorphism" &&
            rand(concl th) = `rho:(C->C)->(C->C)`
        with Failure _ -> false)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_kernel"
    with Failure _ -> false)) THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME
      `(g:C->C) IN group_carrier(galois_group(k:B ring,c:C ring) (j:B->C))`) o
      SPEC `g:C->C` o check (fun th ->
      try fst(dest_var(fst(dest_forall(concl th)))) = "g" &&
          can (find_term ((=) `rho:(C->C)->(C->C)`)) (concl th)
      with Failure _ -> false)) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhs(concl th) = `group_carrier(galois_group(k:B ring,
                                                     L:C ring) (j:B->C))`
      then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] else NO_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `i:num` THEN
    EXISTS_TAC
     `group_mul (galois_group(k:B ring,c:C ring) (j:B->C))
        (group_inv (galois_group(k,c) j)
           (group_pow (galois_group(k,c) j) z i)) (g:C->C)` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW] THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if (try fst(dest_const(fst(strip_comb(concl th)))) =
                "group_homomorphism" &&
                rand(concl th) = `rho:(C->C)->(C->C)`
            with Failure _ -> false)
        then ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MUL; GROUP_HOMOMORPHISM_INV;
                          GROUP_HOMOMORPHISM_POW;
                          MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                          MATCH_MP GROUP_HOMOMORPHISM_INV th;
                          MATCH_MP GROUP_HOMOMORPHISM_POW th;
                          GROUP_POW; GROUP_INV]
        else NO_TAC) THEN
      ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_POW];
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_POW;
                   GROUP_INV]];
    X_GEN_TAC `i:num` THEN ASM_SIMP_TAC[GROUP_POW] THEN
    FIRST_ASSUM(fun th ->
      if (try fst(dest_const(fst(strip_comb(concl th)))) =
              "group_homomorphism" &&
              rand(concl th) = `rho:(C->C)->(C->C)`
          with Failure _ -> false)
      then ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]
      else NO_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "extension_degree" ||
          (is_eq(concl th) &&
           fst(dest_const(fst(strip_comb(rhs(concl th))))) = "extension_degree")
      with Failure _ -> false)) THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID]]);;

let PADIC_GALOIS_H2_TWIST_LEVEL = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring) w.
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
    w IN group_carrier(FST(group_continuous_cohomology (galois_group(k,c) j)
           (krull_topology(k,c) j) (ring_additive_group r,ring_mul r)
           (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) y)
           2))
    ==> ?N. 0 < N /\
            group_continuous_restriction (galois_group(k,c) j)
              (krull_topology(k,c) j)
              (group_carrier(galois_group(subfield_generated c
                 (IMAGE j (ring_carrier k) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x (q EXP N - 1) = ring_1 c}),c) I))
              (ring_additive_group r,ring_mul r)
              (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) y)
              2 w =
            group_id(FST(group_continuous_cohomology
              (subgroup_generated (galois_group(k,c) j)
                 (group_carrier(galois_group(subfield_generated c
                   (IMAGE j (ring_carrier k) UNION
                    {x | x IN ring_carrier c /\
                         ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)))
              (subtopology (krull_topology(k,c) j)
                 (group_carrier(galois_group(subfield_generated c
                   (IMAGE j (ring_carrier k) UNION
                    {x | x IN ring_carrier c /\
                         ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)))
              (ring_additive_group r,ring_mul r)
              (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) y)
              2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
    UNDISCH_TAC
     `finite_extension(padic_number_field q,k:B ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
    SIMP_TAC[finite_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `j:B->C` THEN
    UNDISCH_TAC `field_extension(k:B ring,c:C ring) j` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `p:num`] PADIC_KUMMER_ROOTS_COHOMOLOGY_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?x0. x0 IN group_carrier(FST(group_continuous_cohomology
            (galois_group(k,c) j) (krull_topology(k,c) (j:B->C))
            (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n) p)
            (\f x. f x) 2)) /\
         ~(x0 = group_id(FST(group_continuous_cohomology
            (galois_group(k,c) j) (krull_topology(k,c) (j:B->C))
            (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n) p)
            (\f x. f x) 2)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!s a:X. a IN s /\ ~(s = {a}) ==> ?x. x IN s /\ ~(x = a)`) THEN
    CONJ_TAC THENL [REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM
               `CARD:((((num->C->C)->C)->bool)->bool)->num`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
    ASM_REWRITE_TAC[CARD_SING] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `z:C`; `r:A ring`]
    KUMMER_ROOTS_LOG_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lgm:C->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `discrete_group_module r (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j) (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) (y:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `z:C`; `p:num`;
                   `r:A ring`;
                   `(ring_additive_group r,ring_mul r):A group#(A->A->A)`]
      DISCRETE_GROUP_MODULE_CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 REWRITE_RULE[ring_module] MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k,c) (j:B->C)) (krull_topology(k,c) j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k,c) (j:B->C))
        ==> ring_automorphism c g`
  ASSUME_TAC THENL [MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `z:C`; `galois_group(k,c) (j:B->C)`;
                 `krull_topology(k,c) (j:B->C)`; `r:A ring`; `lgm:C->A`;
                 `2`; `x0:((num->C->C)->C)->bool`]
    CYCLOTOMIC_TWIST_COHOMOLOGY_ISOMORPHISM) THEN
  ASM_SIMP_TAC[KUMMER_DISCRETE_GROUP_MODULE;
               DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN
  DISCH_THEN(MP_TAC o SPEC `w:((num->C->C)->A)->bool` o
    GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A`
             (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `discrete_group_module integer_ring (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j)
      (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n) p)
      (\f x. f x) /\
    discrete_group_module integer_ring (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j)
      (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x) /\
    group_module_homomorphism integer_ring (galois_group(k,c) (j:B->C))
      (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n) p,
       (unit_group c,\n x. group_zpow (unit_group c) x n))
      ((\f x. f x),(\f x. f x)) (\x:C. x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[KUMMER_DISCRETE_GROUP_MODULE;
                 DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                   `(unit_group c,\n x. group_zpow (unit_group c) x n):
                    C group#(int->C->C)`;
                   `\f (x:C). (f:C->C) x`; `p:num`]
      KUMMER_SHORT_EXACT_SEQUENCE) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
        DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP) THEN
      SIMP_TAC[discrete_group_module];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `kx0 = group_continuous_cohomology_map (galois_group(k,c) (j:B->C))
            (krull_topology(k,c) j)
            (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x) 2
            (\x:C. x) x0` THEN
  SUBGOAL_THEN
   `kx0 IN group_carrier(FST(group_continuous_cohomology
            (galois_group(k,c) (j:B->C)) (krull_topology(k,c) j)
            (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x) 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                   `krull_topology(k:B ring,c:C ring) (j:B->C)`;
                   `kummer_roots (unit_group c,\n x. group_zpow
                                  (unit_group c) x n)
                      p:C group#(int->C->C)`;
                   `\f (x:C). (f:C->C) x`;
                   `(unit_group c,\n x. group_zpow (unit_group c) x n):
                    C group#(int->C->C)`;
                   `\f (x:C). (f:C->C) x`; `\x:C. x`; `2`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x0:((num->C->C)->C)->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`]
    PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `kx0:((num->C->C)->C)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `beta:(((num->(C->C)->bool)->C)->bool)`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(q divides (q EXP N - 1)) /\ ~(q EXP N - 1 = 0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `1 < q EXP N` ASSUME_TAC THENL
     [MP_TAC(SPECL [`q:num`; `0`; `N:num`] LT_EXP) THEN
      ASM_SIMP_TAC[EXP; PRIME_GE_2];
      ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN DISCH_TAC THEN
    SUBGOAL_THEN `q divides q EXP N - (q EXP N - 1)` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[ARITH_RULE `1 < x ==> x - (x - 1) = 1`; DIVIDES_ONE] THEN
      ASM_SMT_TAC[PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `q EXP N - 1`] PADIC_ROOTS_OF_UNITY_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ABBREV_TAC
   `L = subfield_generated (c:C ring)
          (IMAGE (j:B->C) (ring_carrier k) UNION
           {x | x IN ring_carrier c /\ ring_pow c x (q EXP N - 1) =
            ring_1 c})` THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(L:C ring)`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
              check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "normal_subgroup_of"
    with Failure _ -> false)) THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `z:C`;
                 `galois_group(k:B ring,c:C ring) (j:B->C)`;
                 `krull_topology(k:B ring,c:C ring) (j:B->C)`;
                 `r:A ring`; `lgm:C->A`;
                 `group_carrier(galois_group(L:C ring,c) I)`; `2`;
                 `x0:((num->C->C)->C)->bool`]
    CYCLOTOMIC_TWIST_COHOMOLOGY_RESTRICTION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[KUMMER_DISCRETE_GROUP_MODULE;
                 DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                 `krull_topology(k:B ring,c:C ring) (j:B->C)`;
                 `(ring_additive_group r,ring_mul r):A group#(A->A->A)`;
                 `\g y. ring_mul r
                  (ring_of_int r (cyclotomic_character (c:C ring) p g))
                                  (y:A)`;
                 `group_carrier(galois_group(L:C ring,c) I)`; `2`]
    GROUP_CONTINUOUS_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN] o
    CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`a:A`;
    `group_continuous_cohomology_map (galois_group(k,c) (j:B->C))
       (krull_topology(k,c) j) (ring_additive_group r,ring_mul r)
       (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) (y:A))
       2 (lgm:C->A) (x0:((num->C->C)->C)->bool)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_continuous_restriction (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j) (group_carrier(galois_group(L:C ring,c) I))
      (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n) p)
      (\f x. f x) 2 x0 =
    group_id(FST(group_continuous_cohomology
      (subgroup_generated (galois_group(k,c) j)
         (group_carrier(galois_group(L,c) I)))
      (subtopology (krull_topology(k,c) j)
         (group_carrier(galois_group(L,c) I)))
      (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n) p)
      (\f x. f x) 2))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "IN"
        with Failure _ -> false)) THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(L:C ring)`]
      GALOIS_GROUP_LEVEL_INFLATION_RESTRICTION_2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN
    DISCH_THEN(MP_TAC o SPEC `kx0:((num->C->C)->C)->bool` o
      REWRITE_RULE[group_image; group_kernel] o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `beta:(((num->(C->C)->bool)->C)->bool)` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `kx0:((num->C->C)->C)->bool`)) THEN
    MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                   `krull_topology(k:B ring,c:C ring) (j:B->C)`;
                   `kummer_roots (unit_group c,\n x. group_zpow
                                  (unit_group c) x n)
                      p:C group#(int->C->C)`;
                   `\f (x:C). (f:C->C) x`;
                   `(unit_group c,\n x. group_zpow (unit_group c) x n):
                    C group#(int->C->C)`;
                   `\f (x:C). (f:C->C) x`; `\x:C. x`;
                   `group_carrier(galois_group(L:C ring,c) I)`; `2`;
                   `x0:((num->C->C)->C)->bool`]
      GROUP_CONTINUOUS_RESTRICTION_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(L:C ring)`]
      KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(L:C ring)`]
      GALOIS_GROUP_LEVEL_HILBERT_90) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`I:C->C`; `L:C ring`; `c:C ring`; `p:num`]
      GROUP_CONTINUOUS_COHOMOLOGY_2_GALOIS_KUMMER_ALGEBRAICALLY_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_KERNEL_GEN] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `group_continuous_restriction (galois_group(k,c) (j:B->C))
        (krull_topology(k,c) j) (group_carrier(galois_group(L:C ring,c) I))
        (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n) p)
        (\f x. f x) 2 x0 IN
      group_carrier(FST(group_continuous_cohomology
        (subgroup_generated (galois_group(k,c) j)
           (group_carrier(galois_group(L,c) I)))
        (subtopology (krull_topology(k,c) j)
           (group_carrier(galois_group(L,c) I)))
        (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n) p)
        (\f x. f x) 2))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                     `krull_topology(k:B ring,c:C ring) (j:B->C)`;
                     `kummer_roots (unit_group c,\n x. group_zpow
                                    (unit_group c) x n)
                        p:C group#(int->C->C)`;
                     `\f (x:C). (f:C->C) x`;
                     `group_carrier(galois_group(L:C ring,c) I)`; `2`]
        GROUP_CONTINUOUS_RESTRICTION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `x0:((num->C->C)->C)->bool` o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      can (find_term ((=) `x0:((num->C->C)->C)->bool`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_continuous_cohomology_map"))
               (concl th))) THEN
    REWRITE_TAC[ASSUME
     `subgroup_generated (galois_group(k:B ring,c:C ring) (j:B->C))
        (group_carrier(galois_group(L:C ring,c) I)) =
      galois_group(L,c) I`;
                ASSUME
     `subtopology (krull_topology(k:B ring,c:C ring) (j:B->C))
        (group_carrier(galois_group(L:C ring,c) I)) =
      krull_topology(L,c) I`] THEN
    SMT_TAC[];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`;
      `subgroup_generated (galois_group(k,c) (j:B->C))
         (group_carrier(galois_group(L:C ring,c) I))`;
      `subtopology (krull_topology(k:B ring,c:C ring) (j:B->C))
         (group_carrier(galois_group(L:C ring,c) I))`;
      `(ring_additive_group r,ring_mul r):A group#(A->A->A)`;
      `\g y. ring_mul r (ring_of_int r (cyclotomic_character (c:C ring) p g))
                (y:A)`;
      `2`] MODULE_GROUP_CONTINUOUS_COHOMOLOGY) THEN
    ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP;
                 DISCRETE_GROUP_MODULE_SUBGROUP] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_SMUL_ID o
      ONCE_REWRITE_RULE[GSYM PAIR]) THEN
    ASM_SIMP_TAC[]]);;

let PADIC_GALOIS_H2_TWIST_OPEN_LEVEL = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring) W y.
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
    W subgroup_of galois_group(k,c) j /\ open_in (krull_topology(k,c) j) W /\
    y IN group_carrier(FST(group_continuous_cohomology
           (subgroup_generated (galois_group(k,c) j) W)
           (subtopology (krull_topology(k,c) j) W)
           (ring_additive_group r,ring_mul r)
           (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) y)
           2))
    ==> ?N. 0 < N /\
            group_continuous_restriction
              (subgroup_generated (galois_group(k,c) j) W)
              (subtopology (krull_topology(k,c) j) W)
              (W INTER group_carrier(galois_group(subfield_generated c
                 (IMAGE j (ring_carrier k) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x (q EXP N - 1) = ring_1 c}),c) I))
              (ring_additive_group r,ring_mul r)
              (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) y)
              2 y =
            group_id(FST(group_continuous_cohomology
              (subgroup_generated (galois_group(k,c) j)
                 (W INTER group_carrier(galois_group(subfield_generated c
                   (IMAGE j (ring_carrier k) UNION
                    {x | x IN ring_carrier c /\
                         ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)))
              (subtopology (krull_topology(k,c) j)
                 (W INTER group_carrier(galois_group(subfield_generated c
                   (IMAGE j (ring_carrier k) UNION
                    {x | x IN ring_carrier c /\
                         ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)))
              (ring_additive_group r,ring_mul r)
              (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) y)
              2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
    INFINITE_GALOIS_CORRESPONDENCE_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `W:(C->C)->bool` o CONJUNCT1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `galois_group(k:B ring,c:C ring) j` THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  ABBREV_TAC `e = fixed_field (c:C ring) (W:(C->C)->bool)` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `W:(C->C)->bool`)) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                       REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    finite_extension(k:B ring,subfield_generated c e) (j:B->C) /\
    field_extension(subfield_generated (c:C ring) e,c) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
      OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `subfield_generated (c:C ring) e`; `c:C ring`;
                 `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
                 `I:C->C`; `p:num`; `r:A ring`; `y:((num->C->C)->A)->bool`]
    PADIC_GALOIS_H2_TWIST_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `k:B ring`;
                     `subfield_generated (c:C ring) e`; `c:C ring`]
        ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ASM_SIMP_TAC[I_O_ID; FINITE_IMP_FIELD_EXTENSION];
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
        GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier c /\ ring_pow c x (q EXP N - 1) = ring_1 c}
    SUBSET ring_carrier(c:C ring)`
  ASSUME_TAC THENL [SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`;
                 `{x | x IN ring_carrier c /\
                       ring_pow c x (q EXP N - 1) = ring_1(c:C ring)}`]
    GALOIS_GROUP_INTER_SUBFIELD_GENERATED_UNION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated c
      (e UNION {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c}),c) I) SUBSET
    group_carrier(galois_group(subfield_generated (c:C ring) e,c) I)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "INTER"
       with Failure _ -> false))) THEN
    REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "INTER"
     with Failure _ -> false))) THEN
  SUBGOAL_THEN
   `subgroup_generated (galois_group(k:B ring,c:C ring) (j:B->C))
      (group_carrier(galois_group(subfield_generated c
        (e UNION {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)) =
    subgroup_generated (galois_group(subfield_generated c e,c) I)
      (group_carrier(galois_group(subfield_generated c
        (e UNION {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)) /\
    subtopology (krull_topology(k:B ring,c:C ring) (j:B->C))
      (group_carrier(galois_group(subfield_generated c
        (e UNION {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)) =
    subtopology (krull_topology(subfield_generated c e,c) I)
      (group_carrier(galois_group(subfield_generated c
        (e UNION {x | x IN ring_carrier c /\
                      ring_pow c x (q EXP N - 1) = ring_1 c}),c) I))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
      KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; SUBTOPOLOGY_SUBTOPOLOGY;
                 SET_RULE `(s:(C->C)->bool) SUBSET t ==> t INTER s = s`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
         "group_continuous_restriction"
     with Failure _ -> false))) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I]);;

let PADIC_GALOIS_H2_RIGHT_EXACT = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring) (X:D group#(A->D->D))
    (actx:(C->C)->D->D) (Y:E group#(A->E->E)) (acty:(C->C)->E->E) f.
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
    discrete_group_module r (galois_group(k,c) j) (krull_topology(k,c) j)
      X actx /\
    discrete_group_module r (galois_group(k,c) j) (krull_topology(k,c) j)
      Y acty /\
    FINITE(group_carrier(FST X)) /\
    group_module_homomorphism r (galois_group(k,c) j) (X,Y) (actx,acty) f /\
    IMAGE f (group_carrier(FST X)) = group_carrier(FST Y)
    ==> IMAGE (group_continuous_cohomology_map (galois_group(k,c) j)
                (krull_topology(k,c) j) Y acty 2 f)
              (group_carrier(FST(group_continuous_cohomology
                 (galois_group(k,c) j) (krull_topology(k,c) j) X actx 2))) =
        group_carrier(FST(group_continuous_cohomology (galois_group(k,c) j)
          (krull_topology(k,c) j) Y acty 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
    UNDISCH_TAC
     `finite_extension(padic_number_field q,k:B ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
    SIMP_TAC[finite_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `j:B->C` THEN
    UNDISCH_TAC `field_extension(k:B ring,c:C ring) j` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `zp:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j) (ring_module r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) (y:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `zp:C`; `p:num`;
                   `r:A ring`;
                   `(ring_additive_group r,ring_mul r):A group#(A->A->A)`]
      DISCRETE_GROUP_MODULE_CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ring_module;
                 REWRITE_RULE[ring_module] MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k,c) (j:B->C)) (krull_topology(k,c) j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?M. maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring q,k:B ring)
                 ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                  padic_integer_inclusion q) x}) M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `k:B ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`]
      PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N. 0 < N ==> ~(q divides q EXP N - 1)` (LABEL_TAC "qnd")
  THENL
   [X_GEN_TAC `N:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `q divides q EXP N` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL] THEN
      UNDISCH_TAC `0 < N` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `q divides q EXP N - (q EXP N - 1)` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `q EXP N - (q EXP N - 1) = 1` SUBST1_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `~((y:num) = 0) ==> y - (y - 1) = 1`) THEN
      REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
      ASM_SMT_TAC[DIVIDES_ONE; PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `M:B->bool`] PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `M:B->bool`] PADIC_GALOIS_FROBENIUS_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!N y. 0 < N /\ y IN ring_carrier c /\
          ring_pow c y (q EXP N - 1) = ring_1 c
          ==> (z:C->C) y = ring_pow c y (q EXP a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `q EXP N - 1` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "qnd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `M:B->bool`; `a:num`; `z:C->C`]
    PADIC_GALOIS_FROBENIUS_LEVELS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lev") THEN
  (* ----- the degrees of the levels are nonzero ----- *)
  SUBGOAL_THEN `!N. 0 < N ==>
                ~(extension_degree(k:B ring,subfield_generated (c:C ring)
                          (IMAGE (j:B->C) (ring_carrier k) UNION
                           {x | x IN ring_carrier c /\
                                ring_pow c x (q EXP N - 1) = ring_1 c})) j = 0)`
  (LABEL_TAC "deg") THENL
   [X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    USE_THEN "qnd" (ASSUME_TAC o C MP (ASSUME `0 < N`) o SPEC `N:num`) THEN
    MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                   `j:B->C`; `M:B->bool`; `q EXP N - 1`]
      PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ORDER_EQ_0; COPRIME_REXP] THEN DISJ1_TAC THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  (* ----- the levels decrease along divisibility ----- *)
  SUBGOAL_THEN
   `!N N'. N divides N'
           ==> group_carrier(galois_group(subfield_generated (c:C ring)
                 (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x (q EXP (N') - 1) = ring_1 c}),c) I) SUBSET
               group_carrier(galois_group(subfield_generated (c:C ring)
                 (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                  {x | x IN ring_carrier c /\
                       ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)`
  (LABEL_TAC "mono") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_ANTIMONO THEN
    REWRITE_TAC[IMAGE_I] THEN
    MATCH_MP_TAC PADIC_ROOTS_OF_UNITY_SUBFIELD_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ----- the hypotheses of the level criterion ----- *)
  SUBGOAL_THEN
   `!U. (?N. 0 < N /\ U =
         group_carrier(galois_group(subfield_generated (c:C ring)
                         (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                          {x | x IN ring_carrier c /\
                               ring_pow c x (q EXP N - 1) = ring_1 c}),c) I))
        ==> U normal_subgroup_of galois_group(k:B ring,c:C ring) (j:B->C) /\
            open_in (krull_topology(k,c) j) U /\
            !g. g IN group_carrier(galois_group(k,c) j)
                ==> ?i w. w IN U /\
                          g = group_mul (galois_group(k,c) j)
                                (group_pow (galois_group(k,c) j) z i) w`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num`
               (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "lev" (MP_TAC o C MP (ASSUME `0 < N`) o SPEC `N:num`) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?U0. ?N. 0 < N /\ U0 =
                group_carrier(galois_group(subfield_generated (c:C ring)
                            (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                             {x | x IN ring_carrier c /\
                                  ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)`
  ASSUME_TAC THENL [MESON_TAC[ARITH_RULE `0 < 1`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!U V. (?N. 0 < N /\ U =
           group_carrier(galois_group(subfield_generated (c:C ring)
                           (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                            {x | x IN ring_carrier c /\
                                 ring_pow c x (q EXP N - 1) = ring_1
                                   c}),c) I)) /\
          (?N. 0 < N /\ V =
           group_carrier(galois_group(subfield_generated (c:C ring)
                           (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                            {x | x IN ring_carrier c /\
                                 ring_pow c x (q EXP N - 1) = ring_1 c}),c) I))
          ==> ?W. (?N. 0 < N /\ W =
                   group_carrier(galois_group(subfield_generated (c:C ring)
                             (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                              {x | x IN ring_carrier c /\
                                   ring_pow c x (q EXP N - 1) = ring_1
                                     c}),c) I)) /\
                  W SUBSET U INTER V`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `N1:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
      (X_CHOOSE_THEN `N2:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    EXISTS_TAC `group_carrier(galois_group(subfield_generated (c:C ring)
                  (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                   {x | x IN ring_carrier c /\
                        ring_pow c x (q EXP (N1 * N2) - 1) = ring_1
                          c}),c) I)` THEN
    REWRITE_TAC[SUBSET_INTER] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `N1 * N2:num` THEN ASM_REWRITE_TAC[LT_MULT];
      USE_THEN "mono" MATCH_MP_TAC THEN CONV_TAC NUMBER_RULE;
      USE_THEN "mono" MATCH_MP_TAC THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!U. (?N. 0 < N /\ U =
         group_carrier(galois_group(subfield_generated (c:C ring)
                         (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                          {x | x IN ring_carrier c /\
                               ring_pow c x (q EXP N - 1) = ring_1 c}),c) I))
        ==> ?V n d m. (?N. 0 < N /\ V =
                       group_carrier(galois_group(subfield_generated (c:C ring)
                                    (IMAGE (j:B->C) (ring_carrier
                                                     (k:B ring)) UNION
                                     {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) = ring_1
                                            c}),c) I)) /\
                      V SUBSET U /\ ~(n = 0) /\
                      group_pow (galois_group(k,c) j) z n IN V /\
                      (!i. 0 < i /\ i < n
                           ==> ~(group_pow (galois_group(k,c) j) z i IN V)) /\
                      group_pow (galois_group(k,c) j) z d IN U /\
                      n = d * m /\ ring_of_num (r:A ring) m = ring_0 r`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num`
               (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "deg" (ASSUME_TAC o C MP (ASSUME `0 < N`) o SPEC `N:num`) THEN
    MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                   `j:B->C`; `M:B->bool`;
                   `p * extension_degree(k:B ring,subfield_generated (c:C ring)
                          (IMAGE (j:B->C) (ring_carrier k) UNION
                           {x | x IN ring_carrier c /\
                                ring_pow c x (q EXP N - 1) = ring_1 c})) j`]
      PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE_EXISTS) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[LT_MULT] THEN
      ASM_REWRITE_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`];
      DISCH_THEN(X_CHOOSE_THEN `N2:num` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `0 < N * N2` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LT_MULT]; ALL_TAC] THEN
    MAP_EVERY (fun t -> USE_THEN "lev" (fun th ->
        ASSUME_TAC(last(CONJUNCTS(MP (SPEC t th)
          (ASSUME(mk_comb(`(<) 0`,t))))))))
      [`N:num`; `N2:num`; `N * N2:num`] THEN
    ABBREV_TAC `d0 = extension_degree(k:B ring,subfield_generated (c:C ring)
                      (IMAGE (j:B->C) (ring_carrier k) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N - 1) = ring_1 c})) j` THEN
    ABBREV_TAC `e0 = extension_degree(k:B ring,subfield_generated (c:C ring)
                      (IMAGE (j:B->C) (ring_carrier k) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP N2 - 1) = ring_1 c})) j` THEN
    ABBREV_TAC `n0 = extension_degree(k:B ring,subfield_generated (c:C ring)
                      (IMAGE (j:B->C) (ring_carrier k) UNION
                       {x | x IN ring_carrier c /\
                            ring_pow c x (q EXP (N * N2) - 1) = ring_1
                              c})) j` THEN
    SUBGOAL_THEN `~(n0 = 0)` ASSUME_TAC THENL
     [EXPAND_TAC "n0" THEN USE_THEN "deg" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[LT_MULT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p * d0:num) divides n0` MP_TAC THENL
     [SUBGOAL_THEN
       `group_pow (galois_group(k:B ring,c:C ring) (j:B->C)) z n0 IN
        group_carrier(galois_group(subfield_generated (c:C ring)
          (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
           {x | x IN ring_carrier c /\
                ring_pow c x (q EXP N2 - 1) = ring_1 c}),c) I)`
      MP_TAC THENL
       [USE_THEN "mono" (MP_TAC o SPECL [`N2:num`; `N * N2:num`]) THEN
        ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[DIVIDES_REFL];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `t:num` o REWRITE_RULE[divides]) THEN
    EXISTS_TAC `group_carrier(galois_group(subfield_generated (c:C ring)
                  (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                   {x | x IN ring_carrier c /\
                        ring_pow c x (q EXP (N * N2) - 1) = ring_1
                          c}),c) I)` THEN
    MAP_EVERY EXISTS_TAC [`n0:num`; `d0:num`; `p * t:num`] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `N * N2:num` THEN ASM_REWRITE_TAC[LT_MULT];
      USE_THEN "mono" MATCH_MP_TAC THEN CONV_TAC NUMBER_RULE;
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[DIVIDES_REFL];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[DIVIDES_REFL];
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!W y. W subgroup_of galois_group(k:B ring,c:C ring) (j:B->C) /\
          open_in (krull_topology(k,c) j) W /\
          (!g a. g IN W /\ a IN ring_carrier r
                 ==> ring_mul r (ring_of_int r (cyclotomic_character c p g)) a =
                     a) /\
          y IN group_carrier(FST(group_continuous_cohomology
                 (subgroup_generated (galois_group(k,c) j) W)
                 (subtopology (krull_topology(k,c) j) W) (ring_module r)
                 (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g))
                          (y:A))
                 2))
          ==> ?U. (?N. 0 < N /\ U =
                   group_carrier(galois_group(subfield_generated (c:C ring)
                              (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                               {x | x IN ring_carrier c /\
                                    ring_pow c x (q EXP N - 1) = ring_1
                                      c}),c) I)) /\
                  group_continuous_restriction
                    (subgroup_generated (galois_group(k,c) j) W)
                    (subtopology (krull_topology(k,c) j) W) (W INTER U)
                    (ring_module r)
                    (\g y. ring_mul r
                             (ring_of_int r (cyclotomic_character c p g)) y)
                    2 y =
                  group_id(FST(group_continuous_cohomology
                    (subgroup_generated (galois_group(k,c) j) (W INTER U))
                    (subtopology (krull_topology(k,c) j) (W INTER U))
                    (ring_module r)
                    (\g y. ring_mul r
                             (ring_of_int r (cyclotomic_character c p g)) y)
                    2))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ring_module] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                   `j:B->C`; `p:num`; `r:A ring`; `W:(C->C)->bool`;
                   `y:((num->C->C)->A)->bool`]
      PADIC_GALOIS_H2_TWIST_OPEN_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `group_carrier(galois_group(subfield_generated (c:C ring)
                  (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                   {x | x IN ring_carrier c /\
                        ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)` THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ----- the level criterion ----- *)
  MP_TAC(ISPECL
   [`r:A ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
    `krull_topology(k:B ring,c:C ring) (j:B->C)`;
    `\g (y:A). ring_mul r
                 (ring_of_int r (cyclotomic_character (c:C ring) p g)) y`;
    `p:num`; `z:C->C`;
    `\U. ?N. 0 < N /\ U =
     group_carrier(galois_group(subfield_generated (c:C ring)
                            (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                             {x | x IN ring_carrier c /\
                                  ring_pow c x (q EXP N - 1) =
                                    ring_1 c}),c) I)`;
    `X:D group#(A->D->D)`; `actx:(C->C)->D->D`; `Y:E group#(A->E->E)`;
    `acty:(C->C)->E->E`; `f:D->E`]
   GROUP_CONTINUOUS_COHOMOLOGY_2_RIGHT_EXACT_LEVELS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let PADIC_GALOIS_H2_RIGHT_EXACT_OPEN = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring) S
    (X:D group#(A->D->D)) (actx:(C->C)->D->D)
    (Y:E group#(A->E->E)) (acty:(C->C)->E->E) f.
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
    S subgroup_of galois_group(k,c) j /\ open_in (krull_topology(k,c) j) S /\
    discrete_group_module r (subgroup_generated (galois_group(k,c) j) S)
      (subtopology (krull_topology(k,c) j) S) X actx /\
    discrete_group_module r (subgroup_generated (galois_group(k,c) j) S)
      (subtopology (krull_topology(k,c) j) S) Y acty /\
    FINITE(group_carrier(FST X)) /\
    group_module_homomorphism r (subgroup_generated (galois_group(k,c) j) S)
      (X,Y) (actx,acty) f /\
    IMAGE f (group_carrier(FST X)) = group_carrier(FST Y)
    ==> IMAGE (group_continuous_cohomology_map
                (subgroup_generated (galois_group(k,c) j) S)
                (subtopology (krull_topology(k,c) j) S) Y acty 2 f)
              (group_carrier(FST(group_continuous_cohomology
                 (subgroup_generated (galois_group(k,c) j) S)
                 (subtopology (krull_topology(k,c) j) S) X actx 2))) =
        group_carrier(FST(group_continuous_cohomology
          (subgroup_generated (galois_group(k,c) j) S)
          (subtopology (krull_topology(k,c) j) S) Y acty 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
    INFINITE_GALOIS_CORRESPONDENCE_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `S:(C->C)->bool` o CONJUNCT1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `galois_group(k:B ring,c:C ring) j` THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  ABBREV_TAC `e = fixed_field (c:C ring) (S:(C->C)->bool)` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `S:(C->C)->bool`)) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                       REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    finite_extension(k:B ring,subfield_generated c e) (j:B->C) /\
    field_extension(subfield_generated (c:C ring) e,c) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
      OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `subfield_generated (c:C ring) e`; `c:C ring`;
                 `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
                 `I:C->C`; `p:num`; `r:A ring`; `X:D group#(A->D->D)`;
                 `actx:(C->C)->D->D`; `Y:E group#(A->E->E)`;
                 `acty:(C->C)->E->E`; `f:D->E`]
    PADIC_GALOIS_H2_RIGHT_EXACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `k:B ring`;
                     `subfield_generated (c:C ring) e`; `c:C ring`]
        ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ASM_SIMP_TAC[I_O_ID; FINITE_IMP_FIELD_EXTENSION];
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
        GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness of H^1, an input of GROUP_CONTINUOUS_DUALITY_CRITERION. For n  *)
(* > 0, H^1(G_K,mu_n) is finite (PADIC_KUMMER_ROOTS_COHOMOLOGY_1_FINITE): by *)
(* Kummer theory (GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER_ROOTS of       *)
(* FLT/kummer.ml) it is isomorphic to the image of K^x in c^x modulo its     *)
(* n-th powers, which is isomorphic to K^x/K^xn                              *)
(* (ISOMORPHIC_QUOTIENT_GROUP_INJECTIVE_IMAGE), and K^x/K^xn is finite since *)
(* K is the field of fractions of a complete discrete valuation ring with    *)
(* finite residue field (PADIC_FINITE_EXTENSION_COMPLETE_DVR, with           *)
(* DVR_UNITS_MOD_POWERS and DVR_FIELD_OF_FRACTIONS_UNITS_MOD_POWERS of       *)
(* FLT/localfield_units.ml). So H^1(G_K,r(1)) is finite                      *)
(* (PADIC_GALOIS_H1_TWIST_FINITE: CYCLOTOMIC_LINE_COHOMOLOGY_CARD with N =   *)
(* |H^1(G_K,mu_p)|), and so is H^1(S,r(1)) for every open subgroup S of G_K, *)
(* through the fixed field of S as in section 3                              *)
(* (PADIC_GALOIS_H1_TWIST_FINITE_OPEN).                                      *)
(* ------------------------------------------------------------------------- *)

let PADIC_KUMMER_ROOTS_COHOMOLOGY_1_FINITE = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) n.
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\ ~(n = 0)
    ==> FINITE(group_carrier(FST(group_continuous_cohomology
          (galois_group(k,c) j) (krull_topology(k,c) j)
          (kummer_roots (unit_group c,\i x. group_zpow (unit_group c) x i) n)
          (\f x. f x) 1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ field(c:C ring) /\ ring_monomorphism(k,c) (j:B->C) /\
    ring_homomorphism(k,c) j`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
      GALOIS_IMP_FIELD_EXTENSION) THEN
    ASM_SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER_ROOTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN; MODULE_ISOMORPHISM_GEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(((num->(C->C))->C)->bool)->C->bool`
    (MP_TAC o MATCH_MP CARD_EQ_GROUP_ISOMORPHIC_IMAGE o CONJUNCT2)) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP CARD_FINITE_CONG th]) THEN
  REWRITE_TAC[quotient_module; FST] THEN
  SUBGOAL_THEN
   `group_carrier(unit_group(k:B ring)) = ring_carrier k DELETE ring_0 k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_pow k x n | x | ring_unit (k:B ring) x} =
    IMAGE (\x. group_pow (unit_group k) x n) (group_carrier(unit_group k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (j:B->C) (ring_carrier k DELETE ring_0 k) subgroup_of unit_group c`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) =
      `ring_carrier (k:B ring) DELETE ring_0 k`)) THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(k:B ring)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP; CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(k:B ring)`; `unit_group(c:C ring)`; `j:B->C`;
                 `group_carrier(unit_group(k:B ring))`;
                 `{ring_pow k x n | x | ring_unit (k:B ring) x}`;
                 `IMAGE (j:B->C) (ring_carrier k DELETE ring_0 k)`;
                 `IMAGE (\x. ring_pow c x n)
                    (IMAGE (j:B->C) (ring_carrier k DELETE ring_0 k))`]
    ISOMORPHIC_QUOTIENT_GROUP_INJECTIVE_IMAGE) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism] o check (fun th ->
        concl th = `ring_monomorphism(k:B ring,c:C ring) j`)) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      REWRITE_TAC[CARRIER_SUBGROUP_OF];
      SUBST1_TAC(ASSUME
       `{ring_pow k x n | x | ring_unit (k:B ring) x} =
        IMAGE (\x. group_pow (unit_group k) x n)
              (group_carrier(unit_group k))`) THEN
      SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `unit_group(k:B ring)` THEN
      SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_UNIT_GROUP;
               CARRIER_SUBGROUP_OF];
      SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
               ABELIAN_UNIT_GROUP] THEN
      SUBGOAL_THEN
       `IMAGE (\x. ring_pow c x n)
          (IMAGE (j:B->C) (ring_carrier k DELETE ring_0 k)) =
        IMAGE (\x. group_pow (subgroup_generated (unit_group c)
                               (IMAGE j (ring_carrier k DELETE ring_0 k))) x n)
              (group_carrier (subgroup_generated (unit_group c)
                               (IMAGE j (ring_carrier k DELETE ring_0 k))))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_POW_SUBGROUP_GENERATED; UNIT_GROUP_POW;
                     CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        ALL_TAC] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC
       `subgroup_generated (unit_group c)
         (IMAGE (j:B->C) (ring_carrier k DELETE ring_0 k))` THEN
      SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_SUBGROUP_GENERATED;
               ABELIAN_UNIT_GROUP; CARRIER_SUBGROUP_OF];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[GSYM IMAGE_o; o_DEF; UNIT_GROUP_POW] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:B. x IN s ==> (f:B->C) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
      REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW o check (fun th ->
        concl th = `ring_homomorphism(k:B ring,c:C ring) j`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP CARD_FINITE_CONG
    (MATCH_MP ISOMORPHIC_GROUP_CARD_EQ th))]) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`]
    PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ok = subring_generated k
         {x | integral_element (padic_integer_ring q,k:B ring)
               ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                padic_integer_inclusion q) x}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:B->bool`
      STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`ok:B ring`; `m:B->bool`; `n:num`] DVR_UNITS_MOD_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ok:B ring`; `k:B ring`; `I:B->B`; `m:B->bool`; `n:num`]
    DVR_FIELD_OF_FRACTIONS_UNITS_MOD_POWERS) THEN
  ASM_SIMP_TAC[HAS_SIZE]);;

let PADIC_GALOIS_H1_TWIST_FINITE = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring).
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p
    ==> FINITE(group_carrier(FST(group_continuous_cohomology
          (galois_group(k,c) j) (krull_topology(k,c) j)
          (ring_additive_group r,ring_mul r)
          (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) y)
          1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
    UNDISCH_TAC
     `finite_extension(padic_number_field q,k:B ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
    SIMP_TAC[finite_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `j:B->C` THEN
    UNDISCH_TAC `field_extension(k:B ring,c:C ring) j` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `zp:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j) (ring_additive_group r,ring_mul r)
      (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) (y:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `zp:C`; `p:num`;
                   `r:A ring`;
                   `(ring_additive_group r,ring_mul r):A group#(A->A->A)`]
      DISCRETE_GROUP_MODULE_CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 REWRITE_RULE[ring_module] MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k,c) (j:B->C)) (krull_topology(k,c) j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k,c) (j:B->C))
        ==> ring_automorphism c g`
  ASSUME_TAC THENL [MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `p:num`] PADIC_KUMMER_ROOTS_COHOMOLOGY_1_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `r:A ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `galois_group(k:B ring,c:C ring) j`;
                 `krull_topology(k:B ring,c:C ring) j`;
                 `CARD(group_carrier(FST(group_continuous_cohomology
                    (galois_group(k:B ring,c:C ring) j)
                    (krull_topology(k,c) j)
                    (kummer_roots
                      (unit_group c,\i x. group_zpow (unit_group c) x i) p)
                    (\f x. f x) 1)))`;
                 `r:A ring`;
                 `(ring_additive_group r,ring_mul r):A group#(A->A->A)`;
                 `\g y. ring_mul r
                  (ring_of_int r (cyclotomic_character (c:C ring) p g))
                          (y:A)`;
                 `d:num`; `1`] CYCLOTOMIC_LINE_COHOMOLOGY_CARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_ADDITIVE_GROUP; GSYM FINITE_HAS_SIZE;
                 KUMMER_DISCRETE_GROUP_MODULE;
                 DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      MP_TAC(ISPEC `r:A ring` MODULE_DIMENSION_RING_MODULE) THEN
      ASM_REWRITE_TAC[ring_module] THEN SIMP_TAC[]];
    SIMP_TAC[HAS_SIZE]]);;

let PADIC_GALOIS_H1_TWIST_FINITE_OPEN = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring) S.
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
    S subgroup_of galois_group(k,c) j /\ open_in (krull_topology(k,c) j) S
    ==> FINITE(group_carrier(FST(group_continuous_cohomology
          (subgroup_generated (galois_group(k,c) j) S)
          (subtopology (krull_topology(k,c) j) S)
          (ring_additive_group r,ring_mul r)
          (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) y)
          1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
    INFINITE_GALOIS_CORRESPONDENCE_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `S:(C->C)->bool` o CONJUNCT1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `galois_group(k:B ring,c:C ring) j` THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  ABBREV_TAC `e = fixed_field (c:C ring) (S:(C->C)->bool)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `S:(C->C)->bool`)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    finite_extension(k:B ring,subfield_generated c e) (j:B->C) /\
    field_extension(subfield_generated (c:C ring) e,c) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
      OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `subfield_generated (c:C ring) e`; `c:C ring`;
                 `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
                 `I:C->C`; `p:num`; `r:A ring`]
                   PADIC_GALOIS_H1_TWIST_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `k:B ring`;
                     `subfield_generated (c:C ring) e`; `c:C ring`]
        ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ASM_SIMP_TAC[I_O_ID; FINITE_IMP_FIELD_EXTENSION];
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
        GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(fun th -> ACCEPT_TAC th)]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer pairing: theta_1 for a trivial line, the third input of        *)
(* GROUP_CONTINUOUS_DUALITY_CRITERION. Two generic tools first. Finite       *)
(* modules X and Y of the same size over a finite field with a bilinear P :  *)
(* X x Y -> r whose right kernel is zero have x |-> P(x,.) an isomorphism    *)
(* onto the dual of Y (MODULE_PAIRING_PERFECT_CARD, from                     *)
(* MODULE_PAIRING_RIGHT_ISOMORPHISM and CARD_DUAL_MODULE). For a profinite G *)
(* acting trivially on r, every nonzero y in H^1(G,dual r) has a             *)
(* representative yt, an F_p-linear lam : r -> Z/p and g0 such that chi(g) = *)
(* lam(yt(g)(1)) is a homomorphism G -> Z/p with open kernel and chi(g0) = 1 *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_DUAL_TRIVIAL_CHARACTER, by                 *)
(* MODULE_FUNCTIONAL_NONZERO). Both are in FLT/contduality.ml. Norms: for a  *)
(* cyclic Galois extension l/k with k finite over Q_q, the Tate group        *)
(* H^0(Gal(l/k),l^x) has [l:k] elements                                      *)
(* (PADIC_GALOIS_TATE_COHOMOLOGY_0_CYCLIC, from                              *)
(* GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP of FLT/localfield_unitcoh.ml),  *)
(* so if [l:k] > 1 some w in k^x is not a norm from l^x                      *)
(* (PADIC_GALOIS_NOT_NORM_EXISTS). Carry classes: for a finite Galois level  *)
(* e of c/k with Gal(c/k)/Gal(c/e) cyclic, generated by s, and w in k^x not  *)
(* a norm from e, the carry cocycle of (s, j w) is not a coboundary          *)
(* (GALOIS_GROUP_LEVEL_CARRY_NONTRIVIAL, by                                  *)
(* GROUP_CARRY_COCYCLE_COBOUNDARY_EQ; the general form of                    *)
(* PADIC_ROOTS_OF_UNITY_LEVEL_CARRY_NONTRIVIAL), so when k is finite over    *)
(* Q_q and [e:k] > 1 some w in k^x has an inflated carry cochain that is not *)
(* a continuous coboundary of G_k on c^x                                     *)
(* (PADIC_GALOIS_LEVEL_CARRY_INFLATION, by                                   *)
(* GALOIS_GROUP_LEVEL_INFLATION_RESTRICTION_2). If alpha^[e:k] = a and i(g)  *)
(* is the index of the coset of g as a power of s, the coboundary of g |->   *)
(* alpha^i(g) is (t0 alpha/alpha)^i(t1) times the inflated carry cochain of  *)
(* (s,a) (GALOIS_GROUP_LEVEL_CARRY_KUMMER_COBOUNDARY, through the field      *)
(* identity FIELD_CARRY_POW_IDENTITY). The norm and carry lemmas are in      *)
(* FLT/localfield_brauerunr.ml. An open normal subgroup U of G_k is          *)
(* Gal(c/e) for its fixed field e, a finite Galois level                     *)
(* (GALOIS_GROUP_OPEN_NORMAL_LEVEL of FLT/infgalois.ml), and a homomorphism  *)
(* chi : G -> Z/p with chi(g0) = 1 has a normal kernel U, with G/U cyclic of *)
(* order p, generated by g0 U, and chi(g) the index of g U                   *)
(* (GROUP_HOMOMORPHISM_MOD_PRIME_QUOTIENT of Library/group_cohomology.ml).   *)
(* Together: for a homomorphism chi : G_k -> Z/p with open kernel and        *)
(* chi(g0) = 1 there are w in k^x and alpha with alpha^p = j w such that t   *)
(* |-> (t0 alpha/alpha)^chi(t1) is not a continuous coboundary of G_k on c^x *)
(* (PADIC_GALOIS_KUMMER_CHARACTER_NOT_COBOUNDARY). Now let G_k fix the p-th  *)
(* roots of unity and act trivially on r, and let lgm : mu_p -> r be as in   *)
(* section 2. Then t |-> lgm(t0 alpha/alpha) is a continuous 1-cocycle       *)
(* (GALOIS_KUMMER_LOG_COCYCLE, through the principal crossed homomorphism of *)
(* alpha), and for an additive lam : r -> Z/p and z in mu_p, a |-> z^lam(a)  *)
(* is a G-map of Z-modules from r to c^x (GALOIS_KUMMER_POWER_CHARACTER).    *)
(* For y <> 0 in H^1(G_k,dual r), take yt, lam and chi as above, w and alpha *)
(* for chi, and x the class of the cocycle of alpha: as lgm(z^m) = m, the    *)
(* image of the cup cochain of x and yt under z^lam is t |-> (t0             *)
(* alpha/alpha)^chi(t1), so x u y <> 0 (PADIC_GALOIS_H1_CUP_RIGHT_KERNEL).   *)
(* As dual r is isomorphic to r and H^1(G_k,r) is finite,                    *)
(* MODULE_PAIRING_PERFECT_CARD makes theta_1 an isomorphism for every invh   *)
(* (PADIC_GALOIS_H1_CUP_DUALITY), and the same holds over an open subgroup S *)
(* on which r(1) is trivial, through the fixed field of S, which contains    *)
(* the p-th roots of unity because the cyclotomic character is 1 on S        *)
(* (PADIC_GALOIS_H1_CUP_DUALITY_OPEN).                                       *)
(* ------------------------------------------------------------------------- *)

let PADIC_GALOIS_KUMMER_CHARACTER_NOT_COBOUNDARY = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p chi g0.
     prime q /\ finite_extension(padic_number_field q,k) h /\
     algebraic_extension(k,c) j /\ algebraically_closed_field c /\
     galois_extension(k,c) j /\ prime p /\
     group_homomorphism(galois_group(k,c) j,integer_mod_group p) chi /\
     open_in (krull_topology(k,c) j)
       (group_kernel(galois_group(k,c) j,integer_mod_group p) chi) /\
     g0 IN group_carrier(galois_group(k,c) j) /\ chi g0 = &1
     ==> ?w alpha. w IN ring_carrier k /\ ~(w = ring_0 k) /\
                   alpha IN ring_carrier c /\ ring_pow c alpha p = j w /\
                   ~(RESTRICTION (group_tuples (galois_group(k,c) j) 2)
                       (\t. ring_pow c (ring_mul c (t 0 alpha)
                                          (ring_inv c alpha))
                              (num_of_int(chi(t 1)))) IN
                     group_continuous_coboundaries (galois_group(k,c) j)
                       (krull_topology(k,c) j)
                       (unit_group c,\n x. group_zpow (unit_group c) x n)
                       (\f x. f x) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`galois_group(k:B ring,c:C ring) (j:B->C)`;
                 `chi:(C->C)->int`; `p:num`; `g0:C->C`]
    GROUP_HOMOMORPHISM_MOD_PRIME_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `U = group_kernel(galois_group(k:B ring,c:C ring) (j:B->C),
                     integer_mod_group p) (chi:(C->C)->int)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `U:(C->C)->bool`]
    GALOIS_GROUP_OPEN_NORMAL_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = fixed_field (c:C ring) (U:(C->C)->bool)` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `U:(C->C)->bool`)) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `e:C->bool`; `right_coset (galois_group(k:B ring,c:C ring) j)
                    (group_carrier(galois_group(subfield_generated c
                                                (e:C->bool),c:C ring)
                                   I)) (g0:C->C)`]
    PADIC_GALOIS_LEVEL_CARRY_INFLATION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:B ring) /\ field(c:C ring) /\
                ring_monomorphism(k,c) (j:B->C)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
      GALOIS_IMP_FIELD_EXTENSION) THEN
    ASM_SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) w IN ring_carrier c /\ ~(j w = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_TAC THEN UNDISCH_TAC `~(w:B = ring_0 k)` THEN REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
        [ring_monomorphism] o check (fun th ->
          concl th = `ring_monomorphism(k:B ring,c:C ring) j`)) THEN
      ASM_SIMP_TAC[RING_0] THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `(j:B->C) w`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `alpha:C` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`w:B`; `alpha:C`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(alpha:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((j:B->C) w = ring_0 c)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `(j:B->C) w`)) THEN
    ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "group_carry_cocycle"
                             with Failure _ -> false)) (concl th))) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k:B ring,c:C ring) (j:B->C))
        ==> ring_unit c (ring_mul c (g alpha) (ring_inv c alpha))`
  (LABEL_TAC "unit") THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `c:C ring` THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN
      ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      MATCH_MP_TAC RING_UNIT_INV THEN ASM_SIMP_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`;
                 `right_coset (galois_group(k:B ring,c:C ring) j)
                  (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                              c:C ring) I))
                    (g0:C->C)`;
                 `(j:B->C) w`; `alpha:C`]
    GALOIS_GROUP_LEVEL_CARRY_KUMMER_COBOUNDARY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `s = right_coset (galois_group(k:B ring,c:C ring) j)
              (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                          c:C ring) I))
                    (g0:C->C)` THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k:B ring,c:C ring) (j:B->C))
      (krull_topology(k,c) j) /\
    discrete_group_module integer_ring (galois_group(k,c) j)
      (krull_topology(k,c) j)
      (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
                 DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                 `krull_topology(k:B ring,c:C ring) (j:B->C)`;
                 `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`;
                 `\f x. (f:C->C) x`; `2`]
    SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    last o CONJUNCTS) THEN
  SUBGOAL_THEN `(group_coboundary (galois_group(k:B ring,c:C ring) (j:B->C))
        (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x) 1
        (RESTRICTION (group_tuples (galois_group(k:B ring,c:C ring) (j:B->C)) 1)
        (\t. ring_pow c (alpha:C)
               (group_cyclic_index
                (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))) s
                  (right_coset (galois_group(k,c) j)
                   (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                               c:C ring) I)) (t 0)))))) IN
                    (group_continuous_coboundaries
                     (galois_group(k:B ring,c:C ring) (j:B->C))
        (krull_topology(k,c) j)
        (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)
          2)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 = SUC 1`; group_continuous_coboundaries] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    REWRITE_TAC[IN_GROUP_CONTINUOUS_COCHAINS] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                     `(unit_group (c:C ring),\n x. group_zpow
                       (unit_group c) x n)`;
                     `1`] GROUP_COCHAINS) THEN
      REWRITE_TAC[REWRITE_RULE[group_module]
                  GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [X_GEN_TAC `u:num->C->C` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; FST; UNIT_GROUP; IN_ELIM_THM] THEN
        MATCH_MP_TAC RING_UNIT_POW THEN ASM_SIMP_TAC[FIELD_UNIT];
        MAP_EVERY X_GEN_TAC [`u:num->C->C`; `v:num->C->C`] THEN
        DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`galois_group(k:B ring,c:C ring) (j:B->C)`; `1`;
                       `u:num->C->C`; `v:num->C->C`] GROUP_TUPLES_AGREE) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`] THEN ASM_SMT_TAC[];
          ALL_TAC] THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION]];
      X_GEN_TAC `u:num->C->C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(u:num->C->C) 0 IN
                    group_carrier(galois_group(k:B ring,c:C ring) j)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `(u:num->C->C) IN group_tuples
                     (galois_group(k:B ring,c:C ring)
                       (j:B->C)) 1` THEN
        REWRITE_TAC[IN_GROUP_TUPLES] THEN MESON_TAC[ARITH_RULE `0 < 1`];
        ALL_TAC] THEN
      EXISTS_TAC `\i:num. right_coset (galois_group(k:B ring,c:C ring) (j:B->C))
                    (group_carrier(galois_group(subfield_generated c
                                                (e:C->bool),c:C ring) I))
                      ((u:num->C->C) 0)` THEN
      REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
      CONJ_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ISPECL [`galois_group(k:B ring,c:C ring) (j:B->C)`;
                         `krull_topology(k:B ring,c:C ring) (j:B->C)`;
                         `(u:num->C->C) 0`;
                         `(group_carrier(galois_group(subfield_generated c
                                                      (e:C->bool),c:C ring)
                                         I))`]
            OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
          ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
          DISCH_THEN(fun th -> REWRITE_TAC[th]);
          MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
          ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]];
        X_GEN_TAC `v:num->C->C` THEN STRIP_TAC THEN
        SUBGOAL_THEN `(v:num->C->C) 0 IN
                      group_carrier(galois_group(k:B ring,c:C ring) j)`
        ASSUME_TAC THENL
         [UNDISCH_TAC `(v:num->C->C) IN group_tuples
                       (galois_group(k:B ring,c:C ring)
                         (j:B->C)) 1` THEN
          REWRITE_TAC[IN_GROUP_TUPLES] THEN MESON_TAC[ARITH_RULE `0 < 1`];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        SUBGOAL_THEN
         `right_coset (galois_group(k:B ring,c:C ring) (j:B->C))
          (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                      c:C ring) I))
            ((v:num->C->C) 0) =
          right_coset (galois_group(k,c) j)
            (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                        c:C ring) I)) ((u:num->C->C) 0)`
        (fun th -> REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[RIGHT_COSET_EQ; NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
        UNDISCH_TAC
         `(v:num->C->C) 0 IN right_coset
          (galois_group(k:B ring,c:C ring) (j:B->C))
            (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                        c:C ring) I)) ((u:num->C->C) 0)` THEN
        ASM_SIMP_TAC[IN_RIGHT_COSET; NORMAL_SUBGROUP_IMP_SUBGROUP;
                     SUBGROUP_OF_IMP_SUBSET; group_div]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(RESTRICTION
                 (group_tuples (galois_group(k:B ring,c:C ring) (j:B->C)) 2)
                 (\t. group_carry_cocycle
                  (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) s (j w)
                        (right_coset (galois_group(k,c) j)
                          (group_carrier(galois_group(subfield_generated c
                             (e:C->bool),c) I)) o t))) = group_mul
                               (subgroup_generated
        (FST(group_cochains (galois_group(k:B ring,c:C ring) (j:B->C))
              (unit_group c,\n x. group_zpow (unit_group c) x n) 2))
        (group_continuous_cocycles (galois_group(k,c) j) (krull_topology(k,c) j)
              (unit_group c,\n x. group_zpow (unit_group c) x n)
              (\f x. (f:C->C) x) 2)) (group_inv (subgroup_generated
        (FST(group_cochains (galois_group(k:B ring,c:C ring) (j:B->C))
              (unit_group c,\n x. group_zpow (unit_group c) x n) 2))
        (group_continuous_cocycles (galois_group(k,c) j) (krull_topology(k,c) j)
              (unit_group c,\n x. group_zpow (unit_group c) x n)
              (\f x. (f:C->C) x) 2))
                (RESTRICTION (group_tuples
                              (galois_group(k:B ring,c:C ring) (j:B->C)) 2)
        (\t. ring_pow c (ring_mul c (t 0 (alpha:C)) (ring_inv c alpha))
               (num_of_int((chi:(C->C)->int) (t 1))))))
                 (group_coboundary (galois_group(k:B ring,c:C ring) (j:B->C))
        (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x) 1
        (RESTRICTION (group_tuples (galois_group(k:B ring,c:C ring) (j:B->C)) 1)
        (\t. ring_pow c (alpha:C)
               (group_cyclic_index
                (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))) s
                  (right_coset (galois_group(k,c) j)
                   (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                               c:C ring) I)) (t 0))))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                   `(unit_group (c:C ring),\n x. group_zpow
                     (unit_group c) x n)`;
                   `2`] GROUP_COCHAINS) THEN
    REWRITE_TAC[REWRITE_RULE[group_module] GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[UNIT_GROUP; FST] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `t:num->C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(t:num->C->C) 0 IN group_carrier(galois_group(k:B ring,c:C ring) j) /\
      t 1 IN group_carrier(galois_group(k,c) (j:B->C))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(t:num->C->C) IN group_tuples
                   (galois_group(k:B ring,c:C ring)
                     (j:B->C)) 2` THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN MESON_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    ABBREV_TAC
     `wt = ring_pow c (ring_mul c ((t:num->C->C) 0 alpha) (ring_inv c alpha))
             (num_of_int((chi:(C->C)->int) (t 1)))` THEN
    SUBGOAL_THEN `ring_unit c (wt:C)` ASSUME_TAC THENL
     [EXPAND_TAC "wt" THEN MATCH_MP_TAC RING_UNIT_POW THEN
      USE_THEN "unit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    ABBREV_TAC
     `xx = group_carry_cocycle
      (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) s ((j:B->C) w)
             (right_coset (galois_group(k,c) j)
              (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                          c:C ring) I)) o (t:num->C->C))` THEN
    SUBGOAL_THEN `(xx:C) IN ring_carrier c` ASSUME_TAC THENL
     [EXPAND_TAC "xx" THEN REWRITE_TAC[group_carry_cocycle] THEN
      SUBGOAL_THEN
       `right_coset (galois_group(k:B ring,c:C ring) (j:B->C))
        (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                    c:C ring) I)) o
          (t:num->C->C) IN group_tuples
            (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))) 2`
      (fun th -> REWRITE_TAC[th; RESTRICTION]) THENL
       [REWRITE_TAC[IN_GROUP_TUPLES; o_THM] THEN X_GEN_TAC `i:num` THEN
        DISCH_TAC THEN ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
        EXISTS_TAC `(t:num->C->C) i` THEN REWRITE_TAC[] THEN
        UNDISCH_TAC `(t:num->C->C) IN group_tuples (galois_group(k:B ring,
                       c:C ring) (j:B->C)) 2` THEN
        REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP; RING_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
                 RING_MUL_LINV; RING_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV]);;

let GALOIS_KUMMER_LOG_COCYCLE = prove
 (`!(j:B->C) k c p (r:A ring) actp lgm alpha.
     galois_extension(k,c) j /\ ~(p = 0) /\
     discrete_group_module r (galois_group(k,c) j) (krull_topology(k,c) j)
       (ring_module r) actp /\
     (!g a. g IN group_carrier(galois_group(k,c) j) /\ a IN ring_carrier r
            ==> actp g a = a) /\
     (!g z. g IN group_carrier(galois_group(k,c) j) /\ z IN ring_carrier c /\
            ring_pow c z p = ring_1 c
            ==> g z = z) /\
     group_homomorphism
      (FST(kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n) p),
       ring_additive_group r) lgm /\
     alpha IN ring_carrier c /\ ~(alpha = ring_0 c) /\
     ring_pow c alpha p IN IMAGE j (ring_carrier k)
     ==> RESTRICTION (group_tuples (galois_group(k,c) j) 1)
           (\t. lgm(ring_mul c (t 0 alpha) (ring_inv c alpha))) IN
         group_continuous_cocycles (galois_group(k,c) j) (krull_topology(k,c) j)
           (ring_module r) actp 1 /\
         (!g. g IN group_carrier(galois_group(k,c) j)
              ==> ring_mul c (g alpha) (ring_inv c alpha) IN ring_carrier c /\
                  ring_pow c (ring_mul c (g alpha) (ring_inv c alpha)) p =
                  ring_1 c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k,c) (j:B->C)) (krull_topology(k,c) j) /\
    topological_group (galois_group(k,c) j) (krull_topology(k,c) j) /\
    discrete_group_module integer_ring (galois_group(k,c) j)
      (krull_topology(k,c) j)
      (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
                 TOPOLOGICAL_GROUP_KRULL_TOPOLOGY;
                 DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_group] o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "topological_group")) THEN
  SUBGOAL_THEN
   `group_module r (galois_group(k,c) (j:B->C)) (ring_module r)
      (actp:(C->C)->A->A)`
  ASSUME_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit c (alpha:C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC o
    REWRITE_RULE[IN_IMAGE] o check (fun th ->
      try fst(dest_const(fst(strip_comb(rand(concl th))))) = "IMAGE"
      with Failure _ -> false)) THEN
  SUBGOAL_THEN `ring_unit c ((j:B->C) w)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_pow c alpha p = (j:B->C) w`)) THEN
    ASM_SIMP_TAC[RING_UNIT_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k,c) (j:B->C))
        ==> ring_homomorphism(c,c) g /\ g alpha IN ring_carrier c /\
            ring_pow c (g alpha) p = (j:B->C) w`
  (LABEL_TAC "gal") THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (g:C->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `g:C->C`] RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`alpha:C`; `p:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(g:C->C) IN group_carrier(galois_group(k,c) (j:B->C))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `w:B` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k,c) (j:B->C))
        ==> ring_mul c (g alpha) (ring_inv c alpha) IN ring_carrier c /\
            ring_pow c (ring_mul c (g alpha) (ring_inv c alpha)) p = ring_1 c`
  (LABEL_TAC "val") THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    USE_THEN "gal" (MP_TAC o C MP (ASSUME
      `(g:C->C) IN group_carrier(galois_group(k,c) (j:B->C))`) o
      SPEC `g:C->C`) THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_POW; RING_POW_INV;
                 RING_MUL_RINV];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "val" ACCEPT_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`] KUMMER_ROOTS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!u. u IN ring_carrier c /\ ring_pow c u p = ring_1 c
         ==> (lgm:C->A) u IN ring_carrier r) /\
    (!u v. u IN ring_carrier c /\ ring_pow c u p = ring_1 c /\
           v IN ring_carrier c /\ ring_pow c v p = ring_1 c
           ==> lgm(ring_mul c u v) = ring_add r (lgm u) (lgm v))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (FST(kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n) p),
        ring_additive_group r) (lgm:C->A)` THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                    RING_ADDITIVE_GROUP] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k,c) (j:B->C))
        ==> ?v. open_in (krull_topology(k,c) j) v /\ g IN v /\
                !h. h IN v
                    ==> h IN group_carrier(galois_group(k,c) j) /\
                        ring_mul c (h alpha) (ring_inv c alpha) =
                        ring_mul c (g alpha) (ring_inv c alpha)`
  (LABEL_TAC "loc") THENL
   [MP_TAC(ISPECL [`integer_ring`; `galois_group(k,c) (j:B->C)`;
                   `krull_topology(k,c) (j:B->C)`;
                   `(unit_group (c:C ring),\n x. group_zpow
                     (unit_group c) x n)`;
                   `\f x. (f:C->C) x`]
                     PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
    ASM_REWRITE_TAC[SUBSET; principal_crossed_homomorphisms;
                    FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `alpha:C`) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; IN_CONTINUOUS_CROSSED_HOMOMORPHISMS;
                 FST] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
      MP_TAC(SPEC `g:C->C` (CONJUNCT2 th))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `v:(C->C)->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:C->C) IN group_carrier(galois_group(k,c) (j:B->C))`
    ASSUME_TAC THENL [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:C->C`) THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `galois_group(k,c) (j:B->C)`;
                 `krull_topology(k,c) (j:B->C)`; `ring_module(r:A ring)`;
                 `actp:(C->C)->A->A`;
                 `RESTRICTION (group_tuples (galois_group(k,c) (j:B->C)) 1)
                    (\t. (lgm:C->A)(ring_mul c (t 0 alpha)
                                    (ring_inv c alpha)))`]
    GROUP_CONTINUOUS_COCYCLES_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `galois_group(k,c) (j:B->C)`;
                   `ring_module(r:A ring)`; `1`] GROUP_COCHAINS) THEN
    REWRITE_TAC[MODULE_RING_MODULE] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:num->C->C` THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(u:num->C->C) 0 IN
                    group_carrier(galois_group(k,c) (j:B->C))`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_GROUP_TUPLES; ring_module; FST;
                      RING_ADDITIVE_GROUP] THEN
      USE_THEN "val" (STRIP_ASSUME_TAC o C MP (ASSUME
      `(u:num->C->C) 0 IN group_carrier(galois_group(k,c) (j:B->C))`) o SPEC
        `(u:num->C->C) 0`) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`u:num->C->C`; `v:num->C->C`] THEN
      DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`galois_group(k,c) (j:B->C)`; `1`; `u:num->C->C`;
                     `v:num->C->C`] GROUP_TUPLES_AGREE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier(galois_group(k,c) (j:B->C)))
      (\g. RESTRICTION (group_tuples (galois_group(k,c) j) 1)
             (\t. (lgm:C->A)(ring_mul c (t 0 alpha) (ring_inv c alpha)))
             (\i:num. g)) =
    RESTRICTION (group_carrier(galois_group(k,c) j))
      (\g. lgm(ring_mul c (g alpha) (ring_inv c alpha)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `g:C->C` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; IN_GROUP_TUPLES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
              RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    USE_THEN "val" (STRIP_ASSUME_TAC o C MP (ASSUME
      `g:C->C IN group_carrier(galois_group(k,c) (j:B->C))`) o SPEC
        `g:C->C`) THEN
    ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`g:C->C`; `h:C->C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (galois_group(k,c) (j:B->C)) g h IN
      group_carrier(galois_group(k,c) j)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    USE_THEN "val" (STRIP_ASSUME_TAC o C MP (ASSUME
      `g:C->C IN group_carrier(galois_group(k,c) (j:B->C))`) o SPEC
        `g:C->C`) THEN
    USE_THEN "val" (STRIP_ASSUME_TAC o C MP (ASSUME
      `h:C->C IN group_carrier(galois_group(k,c) (j:B->C))`) o SPEC
        `h:C->C`) THEN
    USE_THEN "gal" (STRIP_ASSUME_TAC o C MP (ASSUME
      `g:C->C IN group_carrier(galois_group(k,c) (j:B->C))`) o SPEC
        `g:C->C`) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
    SUBGOAL_THEN
     `ring_mul c ((g:C->C)(h alpha)) (ring_inv c alpha) =
      ring_mul c (ring_mul c (g alpha) (ring_inv c alpha))
                 (ring_mul c (h alpha) (ring_inv c alpha))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(h:C->C) alpha IN ring_carrier c` ASSUME_TAC THENL
       [USE_THEN "gal" (MP_TAC o C MP (ASSUME
          `(h:C->C) IN group_carrier(galois_group(k,c) (j:B->C))`) o
          SPEC `h:C->C`) THEN SIMP_TAC[];
        ALL_TAC] THEN
      ABBREV_TAC `uh = ring_mul c ((h:C->C) alpha) (ring_inv c alpha)` THEN
      SUBGOAL_THEN `(h:C->C) alpha = ring_mul c uh alpha` SUBST1_TAC THENL
       [EXPAND_TAC "uh" THEN
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
                     RING_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN `(g:C->C) uh = uh` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(g:C->C) (ring_mul c uh alpha) = ring_mul c uh (g alpha)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `g:C->C`]
          RING_HOMOMORPHISM_MUL) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_AC; RING_INV; RING_MUL];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o C MP (ASSUME
      `(g:C->C) IN group_carrier(galois_group(k,c) (j:B->C))`) o
      SPEC `g:C->C`) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:(C->C)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:C->C` THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:C->C`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION]]);;

let GALOIS_KUMMER_POWER_CHARACTER = prove
 (`!(G:(C->C)group) (c:C ring) p z (r:A ring) actp lam.
     prime p /\ ring_unit c z /\ ring_pow c z p = ring_1 c /\
     (!g a. g IN group_carrier G /\ a IN ring_carrier r ==> actp g a = a) /\
     (!g x. g IN group_carrier G /\ x IN ring_carrier c /\
            ring_pow c x p = ring_1 c
            ==> g x = x) /\
     (!a. a IN ring_carrier r ==> lam a IN ring_carrier(integer_mod_ring p)) /\
     (!a b. a IN ring_carrier r /\ b IN ring_carrier r
            ==> lam(ring_add r a b) = (lam a + lam b) rem &p)
     ==> group_module_homomorphism integer_ring G
          ((ring_additive_group r,\a. ring_mul r (ring_of_int r a)),
           (unit_group c,\n x. group_zpow (unit_group c) x n))
          (actp,\f x. f x)
          (\a. ring_pow c z (num_of_int(lam a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ring_pow c (z:C) m IN ring_carrier c /\ ring_unit c (ring_pow c z m) /\
        ring_pow c (ring_pow c z m) p = ring_1 c`
  (LABEL_TAC "zm") THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; RING_UNIT_POW] THEN
    ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r ==> ?m. (lam:A->int) a = &m`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (lam:A->int) a` MP_TAC THENL
     [SUBGOAL_THEN `(lam:A->int) a IN ring_carrier(integer_mod_ring p)` MP_TAC
      THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SIMP_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MESON_TAC[INT_OF_NUM_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (ring_additive_group r,unit_group c)
      (\a. ring_pow c (z:C) (num_of_int((lam:A->int) a)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                RING_ADDITIVE_GROUP; UNIT_GROUP; IN_ELIM_THM] THEN
    CONJ_TAC THENL [USE_THEN "zm" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(X_CHOOSE_TAC `m:num` o C MP (ASSUME `(a:A) IN ring_carrier r`) o
      SPEC `a:A` o check (fun th -> is_forall(concl th) &&
        is_exists(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    FIRST_ASSUM(X_CHOOSE_TAC `n:num` o C MP (ASSUME `(b:A) IN ring_carrier r`) o
      SPEC `b:A` o check (fun th -> is_forall(concl th) &&
        is_exists(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_POW_MOD_ORDER_GEN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN; FST; SND] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:int`; `a:A`] THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV; RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[ring_module] (ISPEC `r:A ring` MODULE_RING_MODULE)) THEN
    DISCH_THEN(MP_TAC o SPECL [`n:int`; `a:A`] o
               MATCH_MP MODULE_OF_INT_SMUL) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`a:A`; `n:int`] o
      MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
    MAP_EVERY X_GEN_TAC [`g:C->C`; `a:A`] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "zm" (fun th -> REWRITE_TAC[th])]);;

let PADIC_GALOIS_H1_CUP_RIGHT_KERNEL = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring) actp y.
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
    discrete_group_module r (galois_group(k,c) j) (krull_topology(k,c) j)
      (ring_module r) actp /\
    (!g a. g IN group_carrier(galois_group(k,c) j) /\ a IN ring_carrier r
           ==> actp g a = a) /\
    (!g x. g IN group_carrier(galois_group(k,c) j) /\ x IN ring_carrier c /\
           ring_pow c x p = ring_1 c
           ==> g x = x) /\
    y IN group_carrier(FST(group_continuous_cohomology (galois_group(k,c) j)
           (krull_topology(k,c) j) (dual_module r (ring_module r))
           (hom_module_action (galois_group(k,c) j) (ring_module r) actp actp)
           1)) /\
    ~(y = group_id(FST(group_continuous_cohomology (galois_group(k,c) j)
           (krull_topology(k,c) j) (dual_module r (ring_module r))
           (hom_module_action (galois_group(k,c) j) (ring_module r) actp actp)
           1)))
    ==> ?x. x IN group_carrier(FST(group_continuous_cohomology
                 (galois_group(k,c) j) (krull_topology(k,c) j)
                 (ring_module r) actp 1)) /\
            ~(group_continuous_cup_product (galois_group(k,c) j)
                (krull_topology(k,c) j) (ring_module r) actp
                (hom_module_action (galois_group(k,c) j) (ring_module r)
                   actp actp)
                (\m f. f m) 1 1 x y =
              group_id(FST(group_continuous_cohomology (galois_group(k,c) j)
                (krull_topology(k,c) j) (ring_module r) actp 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> name_of(fst(strip_comb(concl th))) =
           "field_extension")) THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
    UNDISCH_TAC
     `finite_extension(padic_number_field q,k:B ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
    SIMP_TAC[finite_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_char(k:B ring) = 0`)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `j:B->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow c (z:C) p = ring_1 c` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit c (z:C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_pow c (z:C) p = ring_1 c` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k,c) (j:B->C)) (krull_topology(k,c) j) /\
    topological_group (galois_group(k,c) j) (krull_topology(k,c) j) /\
    discrete_group_module integer_ring (galois_group(k,c) j)
      (krull_topology(k,c) j)
      (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
                 TOPOLOGICAL_GROUP_KRULL_TOPOLOGY;
                 DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module r (galois_group(k,c) (j:B->C)) (ring_module r)
      (actp:(C->C)->A->A)`
  ASSUME_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j) (dual_module r (ring_module r))
      (hom_module_action (galois_group(k,c) j) (ring_module r)
         (actp:(C->C)->A->A) actp)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_MODULE THEN
    ASM_REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[GSYM ring_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g f. g IN group_carrier(galois_group(k,c) (j:B->C)) /\
          f IN group_carrier(FST(dual_module (r:A ring) (ring_module r)))
          ==> hom_module_action (galois_group(k,c) j) (ring_module r)
                (actp:(C->C)->A->A) actp g f = f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[hom_module_action] THEN
    UNDISCH_TAC `(f:A->A) IN
                 group_carrier(FST(dual_module r (ring_module r)))` THEN
    SIMP_TAC[DUAL_MODULE; MODULE_RING_MODULE; IN_ELIM_THM] THEN
    REWRITE_TAC[IN_EXTENSIONAL; ring_module; FST; RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  (* ----- the character of y and the Kummer data ----- *)
  MP_TAC(ISPECL [`galois_group(k,c) (j:B->C)`; `krull_topology(k,c) (j:B->C)`;
                 `p:num`; `r:A ring`; `actp:(C->C)->A->A`;
                 `y:((num->C->C)->A->A)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_DUAL_TRIVIAL_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `yt:(num->C->C)->A->A` (X_CHOOSE_THEN `lam:A->int`
    (X_CHOOSE_THEN `g0:C->C` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `p:num`;
                 `\g:C->C. (lam:A->int)((yt:(num->C->C)->A->A) (\i:num. g)
                                          (ring_1 r))`;
                 `g0:C->C`] PADIC_GALOIS_KUMMER_CHARACTER_NOT_COBOUNDARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` (X_CHOOSE_THEN `alpha:C` STRIP_ASSUME_TAC) o
    BETA_RULE) THEN
  SUBGOAL_THEN `~(alpha:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(w:B = ring_0 k)` THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [ring_monomorphism] o check (fun th ->
        concl th = `ring_monomorphism(k:B ring,c:C ring) j`)) THEN
    ASM_SIMP_TAC[RING_0] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `(j:B->C) w`)) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `z:C`; `r:A ring`]
    KUMMER_ROOTS_LOG_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lgm:C->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `p:num`; `r:A ring`;
                 `actp:(C->C)->A->A`; `lgm:C->A`; `alpha:C`]
    GALOIS_KUMMER_LOG_COCYCLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kval"))] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `z:C`; `r:A ring`; `lgm:C->A`]
    KUMMER_ROOTS_LOG_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "logpow") THEN
  ABBREV_TAC
   `xt = RESTRICTION (group_tuples (galois_group(k,c) (j:B->C)) 1)
           (\t. (lgm:C->A)(ring_mul c (t 0 alpha) (ring_inv c alpha)))` THEN
  EXISTS_TAC
   `right_coset
     (subgroup_generated
       (FST(group_cochains (galois_group(k,c) (j:B->C)) (ring_module r) 1))
       (group_continuous_cocycles (galois_group(k,c) j) (krull_topology(k,c) j)
          (ring_module r) (actp:(C->C)->A->A) 1))
     (group_continuous_coboundaries (galois_group(k,c) j)
        (krull_topology(k,c) j) (ring_module r) actp 1)
     (xt:(num->C->C)->A)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `galois_group(k,c) (j:B->C)`;
                   `krull_topology(k,c) (j:B->C)`; `ring_module(r:A ring)`;
                   `actp:(C->C)->A->A`; `1`]
      CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `xt:(num->C->C)->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ----- the cup product as a class ----- *)
  MP_TAC(ISPECL [`r:A ring`; `galois_group(k,c) (j:B->C)`;
                 `ring_module(r:A ring)`;
                 `actp:(C->C)->A->A`; `actp:(C->C)->A->A`]
    GROUP_MODULE_PAIRING_DUAL_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `galois_group(k,c) (j:B->C)`;
                 `krull_topology(k,c) (j:B->C)`; `ring_module(r:A ring)`;
                 `dual_module (r:A ring) (ring_module r)`;
                 `ring_module(r:A ring)`;
                 `actp:(C->C)->A->A`;
                 `hom_module_action (galois_group(k,c) (j:B->C)) (ring_module r)
                    (actp:(C->C)->A->A) actp`;
                 `actp:(C->C)->A->A`; `\(m:A) (f:A->A). f m`; `1`; `1`]
    GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`xt:(num->C->C)->A`; `yt:(num->C->C)->A->A`] o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 + 1 = 2`] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `galois_group(k,c) (j:B->C)`;
                 `krull_topology(k,c) (j:B->C)`; `ring_module(r:A ring)`;
                 `dual_module (r:A ring) (ring_module r)`;
                 `ring_module(r:A ring)`;
                 `actp:(C->C)->A->A`;
                 `hom_module_action (galois_group(k,c) (j:B->C)) (ring_module r)
                    (actp:(C->C)->A->A) actp`;
                 `actp:(C->C)->A->A`; `\(m:A) (f:A->A). f m`; `1`; `1`;
                 `xt:(num->C->C)->A`; `yt:(num->C->C)->A->A`]
    GROUP_CUP_COCHAIN_CONTINUOUS_COCYCLES) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 + 1 = 2`] THEN
  ABBREV_TAC
   `Z = group_cup_cochain (galois_group(k,c) (j:B->C))
          (hom_module_action (galois_group(k,c) j) (ring_module r)
             (actp:(C->C)->A->A) actp)
          (\(m:A) (f:A->A). f m) 1 1 (xt:(num->C->C)->A)
          (yt:(num->C->C)->A->A)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `galois_group(k,c) (j:B->C)`;
                 `krull_topology(k,c) (j:B->C)`; `ring_module(r:A ring)`;
                 `actp:(C->C)->A->A`; `2`; `Z:(num->C->C)->A`]
    GROUP_CONTINUOUS_COHOMOLOGY_CLASS_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  (* ----- the Z-module form of r(1) and the power character ----- *)
  SUBGOAL_THEN
   `discrete_group_module integer_ring (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j)
      (ring_additive_group r,\a. ring_mul r (ring_of_int (r:A ring) a))
      (actp:(C->C)->A->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `r:A ring`; `ring_of_int (r:A ring)`;
                   `galois_group(k,c) (j:B->C)`; `krull_topology(k,c) (j:B->C)`;
                   `ring_module(r:A ring)`; `actp:(C->C)->A->A`]
      DISCRETE_GROUP_MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    REWRITE_TAC[ring_module; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_cocycles (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j)
      (ring_additive_group r,\a. ring_mul r (ring_of_int (r:A ring) a))
      (actp:(C->C)->A->A) 2 =
    group_continuous_cocycles (galois_group(k,c) j) (krull_topology(k,c) j)
      (ring_module r) actp 2 /\
    group_continuous_coboundaries (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j)
      (ring_additive_group r,\a. ring_mul r (ring_of_int (r:A ring) a))
      (actp:(C->C)->A->A) 2 =
    group_continuous_coboundaries (galois_group(k,c) j) (krull_topology(k,c) j)
      (ring_module r) actp 2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `FST(ring_additive_group r,\a. ring_mul r (ring_of_int (r:A ring) a)) =
      FST(ring_module r)`
    ASSUME_TAC THENL [REWRITE_TAC[ring_module; FST]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. FST(group_cochains (galois_group(k,c) (j:B->C))
            (ring_additive_group r,\a. ring_mul r (ring_of_int (r:A ring) a))
            n) =
          FST(group_cochains (galois_group(k,c) j) (ring_module r) n)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[group_cochains]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. group_coboundary (galois_group(k,c) (j:B->C))
            (ring_additive_group r,\a. ring_mul r (ring_of_int (r:A ring) a))
            (actp:(C->C)->A->A) n =
          group_coboundary (galois_group(k,c) j) (ring_module r) actp n`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM; group_coboundary]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. group_continuous_cochains (galois_group(k,c) (j:B->C))
            (krull_topology(k,c) j)
            (ring_additive_group r,\a. ring_mul r (ring_of_int (r:A ring) a))
            n =
          group_continuous_cochains (galois_group(k,c) j)
            (krull_topology(k,c) j) (ring_module r) n`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[group_continuous_cochains]; ALL_TAC] THEN
    ASM_REWRITE_TAC[group_continuous_cocycles; group_cocycles;
                    ARITH_RULE `2 = SUC 1`; group_continuous_coboundaries];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(k,c) (j:B->C)`; `c:C ring`; `p:num`; `z:C`;
                 `r:A ring`; `actp:(C->C)->A->A`; `lam:A->int`]
    GALOIS_KUMMER_POWER_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,c) (j:B->C)`;
                 `krull_topology(k,c) (j:B->C)`;
                 `(ring_additive_group r,\a. ring_mul r
                   (ring_of_int (r:A ring) a))`;
                 `actp:(C->C)->A->A`;
                 `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`;
                 `\f x. (f:C->C) x`;
                 `\a. ring_pow c (z:C) (num_of_int((lam:A->int) a))`; `2`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
    (MP_TAC o SPEC `Z:(num->C->C)->A`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,c) (j:B->C)`;
                 `krull_topology(k,c) (j:B->C)`;
                 `(ring_additive_group r,\a. ring_mul r
                   (ring_of_int (r:A ring) a))`;
                 `actp:(C->C)->A->A`; `2`; `Z:(num->C->C)->A`]
    GROUP_CONTINUOUS_COHOMOLOGY_CLASS_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I
    [group_homomorphism] (check (fun th ->
      name_of(fst(strip_comb(concl th))) = "group_homomorphism" &&
      can (find_term (fun t -> try fst(dest_const t) =
        "group_continuous_cohomology_map" with Failure _ -> false)) (concl th))
      th)))]) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,c) (j:B->C)`;
                 `krull_topology(k,c) (j:B->C)`;
                 `(ring_additive_group r,\a. ring_mul r
                   (ring_of_int (r:A ring) a))`;
                 `actp:(C->C)->A->A`;
                 `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`;
                 `\f x. (f:C->C) x`;
                 `\a. ring_pow c (z:C) (num_of_int((lam:A->int) a))`; `2`;
                 `Z:(num->C->C)->A`]
    GROUP_CONTINUOUS_COCHAIN_MAP_COCYCLES) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,c) (j:B->C)`;
                 `krull_topology(k,c) (j:B->C)`;
                 `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`;
                 `\f x. (f:C->C) x`; `2`;
                 `group_cochain_map (galois_group(k,c) (j:B->C)) 2
                    (\a. ring_pow c (z:C) (num_of_int((lam:A->int) a)))
                    (Z:(num->C->C)->A)`]
    GROUP_CONTINUOUS_COHOMOLOGY_CLASS_EQ_ID) THEN
  CONV_TAC(RAND_CONV(RAND_CONV SYM_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_cochain_map (galois_group(k,c) (j:B->C)) 2
      (\a. ring_pow c (z:C) (num_of_int((lam:A->int) a))) (Z:(num->C->C)->A) =
    RESTRICTION (group_tuples (galois_group(k,c) j) 2)
     (\t. ring_pow c (ring_mul c (t 0 alpha) (ring_inv c alpha))
           (num_of_int(lam((yt:(num->C->C)->A->A) (\i. t 1) (ring_1 r)))))`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[group_cochain_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->C->C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(t:num->C->C) 0 IN group_carrier(galois_group(k,c) (j:B->C)) /\
    t 1 IN group_carrier(galois_group(k,c) j) /\
    t IN group_tuples (galois_group(k,c) j) 1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->C->C) IN group_tuples
                 (galois_group(k,c) (j:B->C)) 2` THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THEN TRY GEN_TAC THEN TRY DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(yt:(num->C->C)->A->A) (\i. t(1 + i)) = yt (\i. t 1) /\
    yt (\i. t 1) IN group_carrier(FST(dual_module r (ring_module r)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `galois_group(k,c) (j:B->C)`;
                   `krull_topology(k,c) (j:B->C)`;
                   `dual_module (r:A ring) (ring_module r)`;
                   `hom_module_action (galois_group(k,c) (j:B->C))
                      (ring_module r) (actp:(C->C)->A->A) actp`;
                   `yt:(num->C->C)->A->A`] GROUP_CONTINUOUS_COCYCLES_1) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`r:A ring`; `galois_group(k,c) (j:B->C)`;
                   `dual_module (r:A ring) (ring_module r)`; `1`]
      GROUP_COCHAINS) THEN
    ANTS_TAC THENL [SMT_TAC[DUAL_MODULE; MODULE_RING_MODULE]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`] THEN SIMP_TAC[ADD_CLAUSES];
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(yt:(num->C->C)->A->A) (\i. t 1) (ring_1 r) IN ring_carrier r /\
    !x. x IN ring_carrier r
        ==> yt (\i. t 1) x = ring_mul r (yt (\i. t 1) (ring_1 r)) x`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `r:A ring` MODULE_ISOMORPHISM_RING_MODULE_DUAL) THEN
    DISCH_THEN(MP_TAC o SPEC `(yt:(num->C->C)->A->A) (\i. t 1)` o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A` o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "RESTRICTION"
       with Failure _ -> false))) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  EXPAND_TAC "Z" THEN
  REWRITE_TAC[group_cup_cochain; ARITH_RULE `1 + 1 = 2`] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `group_tuple_product (galois_group(k,c) (j:B->C)) 1 t = (t:num->C->C) 0`
  SUBST1_TAC THENL
   [REWRITE_TAC[num_CONV `1`; group_tuple_product] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN EXPAND_TAC "xt" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  USE_THEN "kval" (STRIP_ASSUME_TAC o C MP (ASSUME
    `(t:num->C->C) 0 IN group_carrier(galois_group(k,c) (j:B->C))`) o
    SPEC `(t:num->C->C) 0`) THEN
  MP_TAC(ISPECL [`c:C ring`; `z:C`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_mul c ((t:num->C->C) 0 alpha)
                              (ring_inv c alpha)` o
    GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "logpow" (fun th -> REWRITE_TAC[th]) THEN
  ABBREV_TAC `a = (yt:(num->C->C)->A->A) (\i. t 1) (ring_1 r)` THEN
  ASM_SIMP_TAC[RING_OF_NUM] THEN
  SUBGOAL_THEN `ring_mul r (a:A) (ring_of_num r m) =
                ring_mul r (ring_of_int r (&m)) a`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_INT_OF_NUM] THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&m IN ring_carrier(integer_mod_ring p)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `?n. (lam:A->int) a = &n` (X_CHOOSE_THEN `n:num` SUBST1_TAC)
  THENL
   [SUBGOAL_THEN `(lam:A->int) a IN ring_carrier(integer_mod_ring p)` MP_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
  ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_POW_MOD_ORDER_GEN THEN
  ASM_REWRITE_TAC[]);;

let PADIC_GALOIS_H1_CUP_DUALITY = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring) actp invh.
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
    discrete_group_module r (galois_group(k,c) j) (krull_topology(k,c) j)
      (ring_module r) actp /\
    (!g a. g IN group_carrier(galois_group(k,c) j) /\ a IN ring_carrier r
           ==> actp g a = a) /\
    (!g x. g IN group_carrier(galois_group(k,c) j) /\ x IN ring_carrier c /\
           ring_pow c x p = ring_1 c
           ==> g x = x) /\
    FINITE(group_carrier(FST(group_continuous_cohomology
      (galois_group(k,c) j) (krull_topology(k,c) j) (ring_module r) actp 1))) /\
    module_isomorphism r
     (group_continuous_cohomology (galois_group(k,c) j) (krull_topology(k,c) j)
        (ring_module r) actp 2,
      ring_module r) invh
    ==> module_isomorphism r
         (group_continuous_cohomology (galois_group(k,c) j)
            (krull_topology(k,c) j) (ring_module r) actp 1,
          dual_module r
           (group_continuous_cohomology (galois_group(k,c) j)
              (krull_topology(k,c) j) (dual_module r (ring_module r))
              (hom_module_action (galois_group(k,c) j) (ring_module r)
                 actp actp) 1))
         (\x. RESTRICTION
               (group_carrier(FST(group_continuous_cohomology
                  (galois_group(k,c) j) (krull_topology(k,c) j)
                  (dual_module r (ring_module r))
                  (hom_module_action (galois_group(k,c) j) (ring_module r)
                     actp actp) 1)))
               (\y. invh(group_continuous_cup_product (galois_group(k,c) j)
                     (krull_topology(k,c) j) (ring_module r) actp
                     (hom_module_action (galois_group(k,c) j) (ring_module r)
                        actp actp)
                     (\m f. f m) 1 1 x y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k,c) (j:B->C)) (krull_topology(k,c) j) /\
    topological_group (galois_group(k,c) j) (krull_topology(k,c) j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
                 TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module r (galois_group(k,c) (j:B->C)) (ring_module r)
      (actp:(C->C)->A->A)`
  ASSUME_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j) (dual_module r (ring_module r))
      (hom_module_action (galois_group(k,c) j) (ring_module r)
         (actp:(C->C)->A->A) actp)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_MODULE THEN
    ASM_REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[GSYM ring_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g f. g IN group_carrier(galois_group(k,c) (j:B->C)) /\
          f IN group_carrier(FST(dual_module (r:A ring) (ring_module r)))
          ==> hom_module_action (galois_group(k,c) j) (ring_module r)
                (actp:(C->C)->A->A) actp g f = f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[hom_module_action] THEN
    UNDISCH_TAC `(f:A->A) IN
                 group_carrier(FST(dual_module r (ring_module r)))` THEN
    SIMP_TAC[DUAL_MODULE; MODULE_RING_MODULE; IN_ELIM_THM] THEN
    REWRITE_TAC[IN_EXTENSIONAL; ring_module; FST; RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  (* ----- H^1 of the dual is isomorphic to H^1 ----- *)
  MP_TAC(CONJUNCT1(ISPEC `r:A ring` MODULE_ISOMORPHISM_RING_MODULE_DUAL)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_module_homomorphism r (galois_group(k,c) (j:B->C))
      (ring_module r,dual_module r (ring_module r))
      ((actp:(C->C)->A->A),
       hom_module_action (galois_group(k,c) j) (ring_module r) actp actp)
      (\a. RESTRICTION (ring_carrier r) (\b. ring_mul r a b))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`g:C->C`; `a:A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `(a:A) IN group_carrier(FST(ring_module r))` THEN
      REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) = "hom_module_action"
                               with Failure _ -> false)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o check (fun th ->
        name_of(fst(strip_comb(concl th))) = "module_homomorphism")) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `galois_group(k,c) (j:B->C)`;
                 `krull_topology(k,c) (j:B->C)`; `ring_module(r:A ring)`;
                 `actp:(C->C)->A->A`; `dual_module (r:A ring) (ring_module r)`;
                 `hom_module_action (galois_group(k,c) (j:B->C)) (ring_module r)
                    (actp:(C->C)->A->A) actp`;
                 `\a. RESTRICTION (ring_carrier r)
                  (\b. ring_mul (r:A ring) a b)`;
                 `1`] GROUP_CONTINUOUS_COHOMOLOGY_MAP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(FST(group_continuous_cohomology (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j) (ring_module r) (actp:(C->C)->A->A) 1)) =_c
    group_carrier(FST(group_continuous_cohomology (galois_group(k,c) j)
      (krull_topology(k,c) j) (dual_module r (ring_module r))
      (hom_module_action (galois_group(k,c) j) (ring_module r) actp actp) 1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_GROUP_CARD_EQ THEN
    REWRITE_TAC[isomorphic_group] THEN
    FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN
      MP_TAC th) THEN
    SIMP_TAC[MODULE_ISOMORPHISM_GEN];
    ALL_TAC] THEN
  (* ----- bilinearity ----- *)
  MP_TAC(ISPECL [`r:A ring`; `galois_group(k,c) (j:B->C)`;
                 `krull_topology(k,c) (j:B->C)`; `ring_module(r:A ring)`;
                 `dual_module (r:A ring) (ring_module r)`;
                 `ring_module(r:A ring)`;
                 `actp:(C->C)->A->A`;
                 `hom_module_action (galois_group(k,c) (j:B->C)) (ring_module r)
                    (actp:(C->C)->A->A) actp`;
                 `actp:(C->C)->A->A`; `\(m:A) (f:A->A). f m`; `1`; `1`]
    GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MODULE_PAIRING_DUAL_EVAL THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ARITH_RULE `1 + 1 = 2`]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lin1")
    (CONJUNCTS_THEN2 (LABEL_TAC "lin2") (K ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> rand(concl th) = `invh:(((num->C->C)->A)->bool)->A`)) THEN
  MP_TAC(ISPECL [`r:A ring`;
     `group_continuous_cohomology (galois_group(k,c) (j:B->C))
        (krull_topology(k,c) j) (ring_module r) (actp:(C->C)->A->A) 1`;
     `group_continuous_cohomology (galois_group(k,c) (j:B->C))
        (krull_topology(k,c) j) (dual_module r (ring_module r))
        (hom_module_action (galois_group(k,c) j) (ring_module r)
           (actp:(C->C)->A->A) actp) 1`;
     `\x y. (invh:(((num->C->C)->A)->bool)->A)
              (group_continuous_cup_product (galois_group(k,c) (j:B->C))
                (krull_topology(k,c) j) (ring_module r) (actp:(C->C)->A->A)
                (hom_module_action (galois_group(k,c) j) (ring_module r)
                   actp actp)
                (\m f. f m) 1 1 x y)`] MODULE_PAIRING_PERFECT_CARD) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CARD_FINITE_CONG o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "=_c"
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CARD_FINITE_CONG o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "=_c"
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:((num->C->C)->A->A)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\x. (invh:(((num->C->C)->A)->bool)->A)
            (group_continuous_cup_product (galois_group(k,c) (j:B->C))
              (krull_topology(k,c) j) (ring_module r) (actp:(C->C)->A->A)
              (hom_module_action (galois_group(k,c) j) (ring_module r)
                 actp actp)
              (\m f. f m) 1 1 x y)) =
      invh o (\x. group_continuous_cup_product (galois_group(k,c) j)
              (krull_topology(k,c) j) (ring_module r) actp
              (hom_module_action (galois_group(k,c) j) (ring_module r)
                 actp actp)
              (\m f. f m) 1 1 x y)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `group_continuous_cohomology (galois_group(k,c) (j:B->C))
        (krull_topology(k,c) j) (ring_module r) (actp:(C->C)->A->A) 2` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "lin1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:((num->C->C)->A)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\y. (invh:(((num->C->C)->A)->bool)->A)
            (group_continuous_cup_product (galois_group(k,c) (j:B->C))
              (krull_topology(k,c) j) (ring_module r) (actp:(C->C)->A->A)
              (hom_module_action (galois_group(k,c) j) (ring_module r)
                 actp actp)
              (\m f. f m) 1 1 x y)) =
      invh o (\y. group_continuous_cup_product (galois_group(k,c) j)
              (krull_topology(k,c) j) (ring_module r) actp
              (hom_module_action (galois_group(k,c) j) (ring_module r)
                 actp actp)
              (\m f. f m) 1 1 x y)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `group_continuous_cohomology (galois_group(k,c) (j:B->C))
        (krull_topology(k,c) j) (ring_module r) (actp:(C->C)->A->A) 2` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "lin2" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:((num->C->C)->A->A)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                   `p:num`; `r:A ring`; `actp:(C->C)->A->A`;
                   `y:((num->C->C)->A->A)->bool`]
      PADIC_GALOIS_H1_CUP_RIGHT_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:((num->C->C)->A)->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:((num->C->C)->A)->bool` o check (fun th ->
      try fst(dest_var(fst(dest_forall(concl th)))) = "x" &&
          can (find_term (fun t -> try fst(dest_const t) = "ring_0"
                                   with Failure _ -> false)) (concl th)
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(group_continuous_cup_product (galois_group(k,c) (j:B->C))
          (krull_topology(k,c) j) (ring_module r) (actp:(C->C)->A->A)
          (hom_module_action (galois_group(k,c) j) (ring_module r) actp actp)
          (\m f. f m) 1 1 (x:((num->C->C)->A)->bool) y =
        group_id(FST(group_continuous_cohomology (galois_group(k,c) j)
          (krull_topology(k,c) j) (ring_module r) actp 2)))` THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM o
      CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o
      check (fun th -> rand(concl th) =
             `invh:(((num->C->C)->A)->bool)->A`)) THEN
    REWRITE_TAC[group_monomorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) MATCH_MP_TAC) THEN
    REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun yth -> USE_THEN "lin1" (fun th ->
        MP_TAC(SPEC `x:((num->C->C)->A)->bool`
          (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (MATCH_MP th yth))))) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP]]]);;

let PADIC_GALOIS_H1_CUP_DUALITY_OPEN = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring) S invh.
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
    S subgroup_of galois_group(k,c) j /\ open_in (krull_topology(k,c) j) S /\
    (!g a. g IN S /\ a IN ring_carrier r
           ==> ring_mul r (ring_of_int r (cyclotomic_character c p g)) a = a) /\
    module_isomorphism r
     (group_continuous_cohomology (subgroup_generated (galois_group(k,c) j) S)
        (subtopology (krull_topology(k,c) j) S) (ring_module r)
        (\g a. ring_mul r (ring_of_int r (cyclotomic_character c p g)) a) 2,
      ring_module r) invh
    ==> module_isomorphism r
         (group_continuous_cohomology
            (subgroup_generated (galois_group(k,c) j) S)
            (subtopology (krull_topology(k,c) j) S) (ring_module r)
            (\g a. ring_mul r (ring_of_int r (cyclotomic_character c p g)) a)
            1,
          dual_module r
           (group_continuous_cohomology
              (subgroup_generated (galois_group(k,c) j) S)
              (subtopology (krull_topology(k,c) j) S)
              (dual_module r (ring_module r))
              (hom_module_action (subgroup_generated (galois_group(k,c) j) S)
                 (ring_module r)
                 (\g a. ring_mul r (ring_of_int r (cyclotomic_character c p g))
                                  a)
                 (\g a. ring_mul r (ring_of_int r (cyclotomic_character c p g))
                                  a)) 1))
         (\x. RESTRICTION
               (group_carrier(FST(group_continuous_cohomology
                  (subgroup_generated (galois_group(k,c) j) S)
                  (subtopology (krull_topology(k,c) j) S)
                  (dual_module r (ring_module r))
                  (hom_module_action
                     (subgroup_generated (galois_group(k,c) j) S)
                     (ring_module r)
                     (\g a. ring_mul r
                              (ring_of_int r (cyclotomic_character c p g)) a)
                     (\g a. ring_mul r
                              (ring_of_int r (cyclotomic_character c p g)) a))
                  1)))
               (\y. invh(group_continuous_cup_product
                     (subgroup_generated (galois_group(k,c) j) S)
                     (subtopology (krull_topology(k,c) j) S) (ring_module r)
                     (\g a. ring_mul r
                              (ring_of_int r (cyclotomic_character c p g)) a)
                     (hom_module_action
                        (subgroup_generated (galois_group(k,c) j) S)
                        (ring_module r)
                        (\g a. ring_mul r
                                 (ring_of_int r (cyclotomic_character c p g)) a)
                        (\g a. ring_mul r
                                 (ring_of_int r (cyclotomic_character c p g))
                                   a))
                     (\m f. f m) 1 1 x y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `p:num`; `r:A ring`; `S:(C->C)->bool`]
    PADIC_GALOIS_H1_TWIST_FINITE_OPEN) THEN
  ASM_REWRITE_TAC[GSYM ring_module] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 < p` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 < p`];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> name_of(fst(strip_comb(concl th))) =
           "field_extension")) THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
    UNDISCH_TAC
     `finite_extension(padic_number_field q,k:B ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
    SIMP_TAC[finite_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_char(k:B ring) = 0`)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `j:B->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  (* ----- S fixes the p-th roots of unity ----- *)
  SUBGOAL_THEN
   `!g x. g IN S /\ x IN ring_carrier c /\ ring_pow c x p = ring_1 c
          ==> (g:C->C) x = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:C->C) IN group_carrier(galois_group(k,c) (j:B->C))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
        name_of(fst(strip_comb(concl th))) = "subgroup_of")) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM o
      check (fun th -> concl th =
        `(g:C->C) IN group_carrier(galois_group(k,c) (j:B->C))`)) THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`; `z:C`; `g:C->C`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o SPEC `x:C`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `cyclotomic_character c p (g:C->C) = &1`
      (fun th -> ASM_SIMP_TAC[th; NUM_OF_INT_OF_NUM; RING_POW_1]) THEN
    MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p:int` THEN CONJ_TAC THENL
     [UNDISCH_TAC `&0 <= cyclotomic_character c p (g:C->C)` THEN
      UNDISCH_TAC `cyclotomic_character c p (g:C->C) < &p` THEN
      UNDISCH_TAC `1 < p` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&p:int = &(ring_char(r:A ring))` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM RING_OF_INT_EQ; RING_OF_INT_1] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:C->C`; `ring_1(r:A ring)`] o check
      (fun th -> can (find_term (fun t -> try fst(dest_const t) =
        "cyclotomic_character" with Failure _ -> false)) (concl th) &&
        is_forall(concl th))) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID; RING_OF_INT];
    ALL_TAC] THEN
  (* ----- through the fixed field ----- *)
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
    INFINITE_GALOIS_CORRESPONDENCE_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `S:(C->C)->bool` o CONJUNCT1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `galois_group(k:B ring,c:C ring) j` THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  ABBREV_TAC `e = fixed_field (c:C ring) (S:(C->C)->bool)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sg") (LABEL_TAC "st")) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `S:(C->C)->bool`)) THEN
  REMOVE_THEN "sg" (fun sg -> REMOVE_THEN "st" (fun st ->
    RULE_ASSUM_TAC(REWRITE_RULE[sg; st]) THEN REWRITE_TAC[sg; st])) THEN
  SUBGOAL_THEN
   `finite_extension(k:B ring,subfield_generated c e) (j:B->C) /\
    field_extension(subfield_generated (c:C ring) e,c) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
      OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC PADIC_GALOIS_H1_CUP_DUALITY THEN
  MAP_EVERY EXISTS_TAC
   [`q:num`; `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
    `p:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `k:B ring` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `k:B ring`;
                   `subfield_generated (c:C ring) e`; `c:C ring`]
      ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    ASM_SIMP_TAC[I_O_ID; FINITE_IMP_FIELD_EXTENSION];
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`I:C->C`; `subfield_generated (c:C ring) e`; `c:C ring`;
                   `z:C`; `p:num`; `r:A ring`; `ring_module(r:A ring)`]
      DISCRETE_GROUP_MODULE_CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; MODULE_RING_MODULE;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[ring_module]]);;

(* ------------------------------------------------------------------------- *)
(* Local duality (CFT_LOCAL_DUALITY).                                        *)
(* GROUP_CONTINUOUS_DUALITY_CRITERION of FLT/contduality.ml reduces duality  *)
(* for every finite discrete r-module M of G_K to the open subgroups S of    *)
(* G_K on which r(1) is trivial, where it needs an isomorphism from          *)
(* H^2(S,r(1)) onto r (CFT_LOCAL_H2_TWIST_OPEN_SUBGROUP), the finiteness of  *)
(* H^1(S,r(1)) (PADIC_GALOIS_H1_TWIST_FINITE_OPEN), theta_1 for r(1) over S  *)
(* (PADIC_GALOIS_H1_CUP_DUALITY_OPEN) and the right exactness of H^2(S,-)    *)
(* (PADIC_GALOIS_H2_RIGHT_EXACT_OPEN).                                       *)
(* ------------------------------------------------------------------------- *)

let CFT_LOCAL_DUALITY = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring)
     (M:D group#(A->D->D)) (act:(C->C)->D->D) invf.
     prime q /\ finite_extension(padic_number_field q,k) h /\
     algebraic_extension(k,c) j /\ algebraically_closed_field c /\
     galois_extension(k,c) j /\
     prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
     discrete_group_module r (galois_group(k,c) j) (krull_topology(k,c) j)
       M act /\
     FINITE(group_carrier(FST M)) /\
     module_isomorphism r
       (group_continuous_cohomology (galois_group(k,c) j)
          (krull_topology(k,c) j) (ring_additive_group r,ring_mul r)
          (\g a. ring_mul r (ring_of_int r (cyclotomic_character c p g)) a) 2,
        (ring_additive_group r,ring_mul r)) invf
     ==> !i. i <= 2
             ==> module_isomorphism r
                  (group_continuous_cohomology (galois_group(k,c) j)
                     (krull_topology(k,c) j) M act i,
                   dual_module r
                    (group_continuous_cohomology (galois_group(k,c) j)
                       (krull_topology(k,c) j) (dual_module r M)
                       (hom_module_action (galois_group(k,c) j) M act
                          (\g a. ring_mul r
                                  (ring_of_int r (cyclotomic_character c p g))
                                  a))
                       (2 - i)))
                  (\x. RESTRICTION
                        (group_carrier(FST(group_continuous_cohomology
                           (galois_group(k,c) j) (krull_topology(k,c) j)
                           (dual_module r M)
                           (hom_module_action (galois_group(k,c) j) M act
                              (\g a. ring_mul r
                                      (ring_of_int r
                                        (cyclotomic_character c p g)) a))
                           (2 - i))))
                        (\y. invf(group_continuous_cup_product
                                  (galois_group(k,c) j) (krull_topology(k,c) j)
                                  (ring_additive_group r,ring_mul r)
                                  (\g a. ring_mul r
                                          (ring_of_int r
                                            (cyclotomic_character c p g)) a)
                                  (hom_module_action (galois_group(k,c) j) M
                                     act
                                     (\g a. ring_mul r
                                             (ring_of_int r
                                               (cyclotomic_character c p g))
                                             a))
                                  (\(m:D) (f:D->A). f m) i (2 - i) x y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> name_of(fst(strip_comb(concl th))) =
           "field_extension")) THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
    UNDISCH_TAC
     `finite_extension(padic_number_field q,k:B ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
    SIMP_TAC[finite_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_char(k:B ring) = 0`)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `j:B->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ring_module]) THEN
  REWRITE_TAC[GSYM ring_module] THEN
  SUBGOAL_THEN
   `discrete_group_module (r:A ring) (galois_group(k,c) (j:B->C))
      (krull_topology(k,c) j) (ring_module r)
      (\g a. ring_mul r (ring_of_int r (cyclotomic_character c p g)) a)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `z:C`; `p:num`;
                   `r:A ring`; `ring_module(r:A ring)`]
      DISCRETE_GROUP_MODULE_CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; MODULE_RING_MODULE;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[ring_module];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_DUALITY_CRITERION THEN
  EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION] THEN
  X_GEN_TAC `S:(C->C)->bool` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                   `p:num`; `r:A ring`; `S:(C->C)->bool`]
      CFT_LOCAL_H2_TWIST_OPEN_SUBGROUP) THEN
    ASM_REWRITE_TAC[GSYM ring_module];
    MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                   `p:num`; `r:A ring`; `S:(C->C)->bool`]
      PADIC_GALOIS_H1_TWIST_FINITE_OPEN) THEN
    ASM_REWRITE_TAC[GSYM ring_module];
    X_GEN_TAC `invh:(((num->C->C)->A)->bool)->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC PADIC_GALOIS_H1_CUP_DUALITY_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `h:((num->int->bool)#(num->int->bool)->bool)->B`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PADIC_GALOIS_H2_RIGHT_EXACT_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `h:((num->int->bool)#(num->int->bool)->bool)->B`; `p:num`;
      `r:A ring`] THEN
    ASM_REWRITE_TAC[] THEN TRY CONJ_TAC THEN
    TRY(MATCH_MP_TAC DISCRETE_GROUP_MODULE_SUBGROUP THEN ASM_REWRITE_TAC[] THEN
        NO_TAC) THEN
    REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PADIC_GALOIS_H2_RIGHT_EXACT_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `h:((num->int->bool)#(num->int->bool)->bool)->B`; `p:num`;
      `r:A ring`] THEN
    ASM_REWRITE_TAC[]]);;
