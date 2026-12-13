(* ========================================================================= *)
(* Lemma P of the Ihara-avoidance route:                                     *)
(* MODULE_FREE_POWSER_PATCHING_LIMIT. For a complete noetherian local ring O *)
(* with finite residue field, J = powser_ring O {i | i < r}                  *)
(* and a complete noetherian local ring R with finite residue field: a       *)
(* family of J-algebra structures hs N on R-modules S N, each generated      *)
(* by n elements bs N i with relation ideals js N inside mJ^N, and with      *)
(* D S N inside g S N for every N, has a limit: a local homomorphism         *)
(* f : J -> R and an R-module (G,e) that is free of rank n over J via f      *)
(* with e D G inside e g G. Proof: a subsequence u (finite quotients),       *)
(* f = lim hs (u k), coordinates and actions as adic limits, then the        *)
(* free basis and the D-part (all helpers are local lets).                   *)
(* ========================================================================= *)

needs "FLT/patching.ml";;

let MODULE_FREE_POWSER_PATCHING_LIMIT =
  let ra66_p1a = prove
 (`!r s (h:A->C) (G:B group) (e:C->B->B) j.
        module s (G,e) /\ ring_homomorphism(r,s) h /\ j SUBSET ring_carrier r
        ==> submodule s (G,e)
             (module_ideal_product r (G,\a. e (h a)) j (group_carrier G))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (G:B group,(\a. (e:C->B->B) ((h:A->C) a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (h:A->C) a IN ring_carrier s`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC
   `Rt = module_ideal_product r (G:B group,(\a. (e:C->B->B) ((h:A->C) a)))
           j (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G:B group,(\a. (e:C->B->B) ((h:A->C) a))) Rt`
  ASSUME_TAC THENL
   [EXPAND_TAC "Rt" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:C`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,(\a. (e:C->B->B) ((h:A->C) a)))`;
    `(G:B group,(\a. (e:C->B->B) ((h:A->C) a)))`; `(e:C->B->B) b`;
    `j:A->bool`; `group_carrier G:B->bool`]
   MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; FST] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN CONJ_TAC THENL
     [REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MODULE_ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(h:A->C) a IN ring_carrier s` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(e:C->B->B) (ring_mul s b ((h:A->C) a)) y` THEN
      CONJ_TAC THENL [CONV_TAC SYM_CONV THEN MODULE_ASM_SIMP_TAC[];
                      ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(e:C->B->B) (ring_mul s ((h:A->C) a) b) y` THEN
      CONJ_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_REWRITE_TAC[];
        MODULE_ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(e:C->B->B) b x IN IMAGE (e b)
                  (module_ideal_product r (G,(\a. e ((h:A->C) a)))
                    j (group_carrier G))`
  MP_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> x IN s ==> (x:B) IN t`) THEN
  EXPAND_TAC "Rt" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO_SUBSET THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MODULE_ASM_SIMP_TAC[]) in
  let ra66_p1 = prove
 (`!(J:B ring) mJ (R:A ring) mR n k (hs:B->A) (G:X group) (e:A->X->X)
    (bs:num->X).
        ring_ideal J mJ /\
        FINITE(ring_carrier(quotient_ring J (ideal_pow J mJ k))) /\
        local_ring R /\ maximal_ideal R mR /\ module R (G,e) /\
        ring_homomorphism(J,R) hs /\
        (!i. i < n ==> bs i IN group_carrier G) /\
        (!x. x IN group_carrier G
             ==> ?c. (!i. i < n ==> c i IN ring_carrier J) /\
                     x = group_sum G {i:num | i < n}
                           (\i. e (hs (c i)) (bs i)))
        ==> module_ideal_pow R (G,e) mR
              (CARD(ring_carrier(quotient_ring J (ideal_pow J mJ k))) EXP n)
            SUBSET module_ideal_pow J (G,\a. e (hs a)) mJ k`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Q = ring_carrier(quotient_ring (J:B ring) (ideal_pow J mJ k))`
      THEN
  ABBREV_TAC `th = \c. group_sum (G:X group) {i:num | i < n}
                         (\i. (e:A->X->X) ((hs:B->A) (c i)) ((bs:num->X) i))`
                             THEN
  SUBGOAL_THEN `module (J:B ring) (G:X group,(\a. (e:A->X->X) ((hs:B->A) a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (J:B ring)
      (free_module J {i:num | i < n},
       (G:X group,(\a. (e:A->X->X) ((hs:B->A) a)))) (th:(num->B)->X)`
  ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN
    MP_TAC(ISPECL [`J:B ring`; `{i:num | i < n}`; `G:X group`;
                   `\a. (e:A->X->X) ((hs:B->A) a)`; `bs:num->X`]
      MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (th:(num->B)->X)
      (group_carrier(FST(free_module (J:B ring) {i:num | i < n}))) =
    group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [EXPAND_TAC "th" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_SUM];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:X`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION {i:num | i < n} (c:num->B)` THEN CONJ_TAC THENL
     [EXPAND_TAC "th" THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ideal_pow (J:B ring) mJ k SUBSET ring_carrier J`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:A ring`; `mR:A->bool`; `(G:X group,(e:A->X->X))`;
    `module_ideal_pow (J:B ring) (G:X group,(\a. (e:A->X->X) ((hs:B->A) a)))
       mJ k`;
    `IMAGE (\C. (th:(num->B)->X)
                  (RESTRICTION {i:num | i < n} (\i. @x:B. x IN C i)))
           {C | (!i. i IN {i:num | i < n}
                     ==> C i IN (Q:(B->bool)->bool)) /\
                (!i. ~(i IN {i:num | i < n}) ==> C i = ARB)}`]
   MODULE_IDEAL_POW_SUBSET_FINITE_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FST] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[module_ideal_pow; FST] THEN
      MATCH_MP_TAC ra66_p1a THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_FUNSPACE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      EXPAND_TAC "th" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_SUM];
      ALL_TAC] THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?c. c IN group_carrier(FST(free_module (J:B ring) {i:num | i < n})) /\
          (th:(num->B)->X) c = x`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `IMAGE (th:(num->B)->X)
          (group_carrier(FST(free_module (J:B ring) {i:num | i < n}))) =
        group_carrier G` THEN
      ASM_REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < n ==> (c:num->B) i IN ring_carrier (J:B ring)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{i:num | i < n}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ABBREV_TAC
     `c' = RESTRICTION {i:num | i < n}
             (\i. @x:B. x IN ring_coset (J:B ring) (ideal_pow J mJ k)
                               ((c:num->B) i))` THEN
    SUBGOAL_THEN
     `!i. i < n ==> (c':num->B) i IN ring_carrier J /\
                    ring_sub J (c' i) ((c:num->B) i) IN ideal_pow J mJ k`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "c'" THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC RING_COSET_CHOICE THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    EXISTS_TAC `(th:(num->B)->X) c'` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC
       `RESTRICTION {i:num | i < n}
          (\i. ring_coset (J:B ring) (ideal_pow J mJ k) ((c:num->B) i))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN EXPAND_TAC "c'" THEN
        REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:num` THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN CONJ_TAC THENL
         [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "Q" THEN
          SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
          REWRITE_TAC[IN_ELIM_THM] THEN
          EXISTS_TAC `(c:num->B) i` THEN ASM_SIMP_TAC[];
          SIMP_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(c':num->B) IN
      group_carrier(FST(free_module (J:B ring) {i:num | i < n}))`
    ASSUME_TAC THENL
     [EXPAND_TAC "c'" THEN MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`J:B ring`; `ideal_pow (J:B ring) mJ k`;
                     `(c:num->B) i`] RING_COSET_CHOICE) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    UNDISCH_TAC `(th:(num->B)->X) c = x` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `group_div (G:X group) ((th:(num->B)->X) c) (th c') =
      th (group_div (FST(free_module (J:B ring) {i:num | i < n})) c c')`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`J:B ring`;
                     `free_module (J:B ring) {i:num | i < n}`;
                     `(G:X group,(\a. (e:A->X->X) ((hs:B->A) a)))`;
                     `th:(num->B)->X`]
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
      REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[module_ideal_pow; FST] THEN
    MP_TAC(ISPECL
     [`J:B ring`;
      `free_module (J:B ring) {i:num | i < n}`;
      `(G:X group,(\a. (e:A->X->X) ((hs:B->A) a)))`;
      `th:(num->B)->X`;
      `ideal_pow (J:B ring) mJ k`;
      `group_carrier(FST(free_module (J:B ring) {i:num | i < n}))`]
     MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; SUBSET_REFL; FST] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    SIMP_TAC[MODULE_IDEAL_PRODUCT_FREE_MODULE; RING_IDEAL_IDEAL_POW] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FREE_MODULE_INV_DIV] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`J:B ring`; `(c':num->B) i`; `(c:num->B) i`]
        RING_NEG_SUB) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
               `t SUBSET u ==> u SUBSET s ==> t SUBSET (s:X->bool)`) THEN
  MATCH_MP_TAC MODULE_IDEAL_POW_ANTIMONO THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
  TRANS_TAC LE_TRANS
   `CARD {C | (!i. i IN {i:num | i < n}
                   ==> C i IN (Q:(B->bool)->bool)) /\
              (!i. ~(i IN {i:num | i < n}) ==> C i = ARB)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_LE THEN MATCH_MP_TAC FINITE_FUNSPACE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ASM_SIMP_TAC[CARD_FUNSPACE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL]]) in
  let ra67_fia = prove
 (`!(r:A ring) (R:C ring) (j:A->bool) j1 d (S:num->bool)
    (am:num->C->(num->A)->num->A).
        ring_ideal r j /\ ring_ideal R j1 /\
        FINITE(ring_carrier(quotient_ring r j)) /\
        FINITE(ring_carrier(quotient_ring R j1)) /\
        (!n f c. n IN S /\ f IN ring_carrier R /\
                 c IN group_carrier(FST(free_module r {i:num | i < d}))
                 ==> am n f c IN
                     group_carrier(FST(free_module r {i:num | i < d}))) /\
        (!n f f' c c'.
                 n IN S /\ f IN ring_carrier R /\ f' IN ring_carrier R /\
                 c IN group_carrier(FST(free_module r {i:num | i < d})) /\
                 c' IN group_carrier(FST(free_module r {i:num | i < d})) /\
                 ring_sub R f f' IN j1 /\
                 (!i. i < d ==> ring_sub r (c i) (c' i) IN j)
                 ==> !i. i < d ==> ring_sub r (am n f c i) (am n f' c' i) IN j)
        ==> ?G:num->((C->bool)#(num->A->bool))->(num->A->bool).
                FINITE(IMAGE G S) /\
                !n n'. n IN S /\ n' IN S /\ G n = G n'
                       ==> !f c. f IN ring_carrier R /\
                                 c IN group_carrier(FST(free_module r
                                        {i:num | i < d}))
                                 ==> !i. i < d
                                         ==> ring_sub r (am n f c i)
                                                        (am n' f c i) IN j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] RING_SUB_IDEAL_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c i. c IN group_carrier(FST(free_module r {i:num | i < d})) /\ i < d
          ==> (c:num->A) i IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `F0 =
              group_carrier(FST(free_module (r:A ring) {i:num | i < d}))` THEN
  SUBGOAL_THEN
   `FINITE {f:num->A->bool |
              (!i. i IN {i:num | i < d}
                   ==> f i IN ring_carrier(quotient_ring r (j:A->bool))) /\
              (!i. ~(i IN {i:num | i < d}) ==> f i = ARB)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:num->A. u IN F0
               ==> RESTRICTION {i:num | i < d} (\i. ring_coset r j (u i)) IN
                   {f:num->A->bool |
                     (!i. i IN {i:num | i < d}
                          ==> f i IN ring_carrier(quotient_ring r j)) /\
                     (!i. ~(i IN {i:num | i < d}) ==> f i = ARB)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:num->A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN SIMP_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `(u:num->A) i` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(i:num) IN {i:num | i < d}` THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v:num->A.
      u IN F0 /\ v IN F0 /\
      RESTRICTION {i:num | i < d} (\i. ring_coset r j (u i)) =
      RESTRICTION {i:num | i < d} (\i. ring_coset r j (v i))
      ==> !i. i < d ==> ring_sub r (u i) (v i) IN j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:num->A`; `v:num->A`] THEN STRIP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `i:num` o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `(u:num->A) i`; `(v:num->A) i`]
      RING_COSET_EQ) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{x:C#(num->A) | FST x IN ring_carrier R /\ SND x IN F0}`;
    `\x x':C#(num->A). ring_sub R (FST x) (FST x') IN j1 /\
                       !i. i < d ==> ring_sub r (SND x i) (SND x' i) IN j`;
    `\x:C#(num->A). ring_coset R (j1:C->bool) (FST x),
                    RESTRICTION {i:num | i < d}
                      (\i. ring_coset r (j:A->bool) (SND x i))`;
    `F0:(num->A)->bool`;
    `\u v:num->A. u IN F0 /\ v IN F0 /\
                  !i. i < d ==> ring_sub r (u i) (v i) IN j`;
    `\u:num->A. RESTRICTION {i:num | i < d}
                  (\i. ring_coset r (j:A->bool) (u i))`;
    `S:num->bool`;
    `\n (x:C#(num->A)). (am:num->C->(num->A)->num->A) n (FST x) (SND x)`]
   FINITE_INVARIANT_FAMILY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `ring_carrier(quotient_ring R (j1:C->bool)) CROSS
        {f:num->A->bool |
          (!i. i IN {i:num | i < d}
               ==> f i IN ring_carrier(quotient_ring r (j:A->bool))) /\
          (!i. ~(i IN {i:num | i < d}) ==> f i = ARB)}` THEN
      ASM_SIMP_TAC[FINITE_CROSS] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS; IN_ELIM_THM;
                  FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`f:C`; `c:num->A`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `c:num->A` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `ARB:A->bool`)) (concl th))) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`f:C`; `c:num->A`; `f':C`; `c':num->A`] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`R:C ring`; `j1:C->bool`; `f:C`; `f':C`]
          RING_COSET_EQ) THEN
        ASM_SIMP_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{f:num->A->bool |
          (!i. i IN {i:num | i < d}
               ==> f i IN ring_carrier(quotient_ring r (j:A->bool))) /\
          (!i. ~(i IN {i:num | i < d}) ==> f i = ARB)}` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`u:num->A`; `v:num->A`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`u:num->A`; `v:num->A`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `ring_sub:A ring->A->A->A`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`u:num->A`; `v:num->A`; `w:num->A`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 3 &&
        can (find_term ((=) `ring_sub:A ring->A->A->A`)) (concl th))) THEN
      EXISTS_TAC `(v:num->A) i` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `f:C`; `c:num->A`; `f':C`; `c':num->A`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
      `G:num->((C->bool)#(num->A->bool))->(num->A->bool)` THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `n':num`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`f:C`; `c:num->A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `n':num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`f:C`; `c:num->A`]) THEN
    ASM_SIMP_TAC[]]) in
  let ra67_q2 = prove
 (`!(J:B ring) mJ k (R:A ring) mR (hs:B->A) (G:X group) (e:A->X->X)
    (bs:num->X) n js (crd:X->num->B) x x' c c'.
        ring_ideal J mJ /\
        FINITE(ring_carrier(quotient_ring J (ideal_pow J mJ k))) /\
        local_ring R /\ maximal_ideal R mR /\ module R (G,e) /\
        ring_homomorphism(J,R) hs /\
        (!i. i < n ==> bs i IN group_carrier G) /\
        (!y. y IN group_carrier G
             ==> crd y IN group_carrier(FST(free_module J {i:num | i < n})) /\
                 group_sum G {i:num | i < n} (\i. e (hs (crd y i)) (bs i)) =
                 y) /\
        (!c. (!i. i < n ==> c i IN ring_carrier J)
             ==> (group_sum G {i:num | i < n} (\i. e (hs (c i)) (bs i)) =
                  group_id G <=>
                  !i. i < n ==> c i IN js)) /\
        js SUBSET ideal_pow J mJ k /\
        x IN ring_carrier R /\ x' IN ring_carrier R /\
        ring_sub R x x' IN
        ideal_pow R mR
          (CARD(ring_carrier(quotient_ring J (ideal_pow J mJ k))) EXP n) /\
        c IN group_carrier(FST(free_module J {i:num | i < n})) /\
        c' IN group_carrier(FST(free_module J {i:num | i < n})) /\
        (!i. i < n ==> ring_sub J (c i) (c' i) IN ideal_pow J mJ k)
        ==> !i. i < n
                ==> ring_sub J
                      (crd (e x (group_sum G {i:num | i < n}
                                   (\i. e (hs (c i)) (bs i)))) i)
                      (crd (e x' (group_sum G {i:num | i < n}
                                    (\i. e (hs (c' i)) (bs i)))) i)
                    IN ideal_pow J mJ k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`p = group_sum G {i:num | i < n}
           (\i. (e:A->X->X) (hs ((c:num->B) i)) (bs i))`;
    `p' = group_sum G {i:num | i < n}
           (\i. (e:A->X->X) (hs ((c':num->B) i)) (bs i))`] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(free_module (J:B ring) {i:num | i < n}))
        ==> !i. i < n ==> (y:num->B) i IN ring_carrier J`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < n}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a y. a IN ring_carrier R /\ y IN group_carrier G
          ==> (e:A->X->X) a y IN group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[module_def]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:X) IN group_carrier G /\ (p':X) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "p'"] THEN REWRITE_TAC[GROUP_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `((e:A->X->X) x p) IN group_carrier G /\ ((e:A->X->X) x' p') IN
      group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `module J (G:X group,(\a. (e:A->X->X) ((hs:B->A) a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:B ring`; `{i:num | i < n}`; `G:X group`;
                 `\a. (e:A->X->X) ((hs:B->A) a)`; `bs:num->X`]
         MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ABBREV_TAC `tq = module_ideal_pow J (G:X group,(\a. (e:A->X->X) ((hs:B->A)
      a)))
                    mJ k` THEN
  SUBGOAL_THEN `submodule R (G:X group,e:A->X->X) tq` MP_TAC THENL
   [EXPAND_TAC "tq" THEN REWRITE_TAC[module_ideal_pow; FST] THEN
    MATCH_MP_TAC ra66_p1a THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_IDEAL_IDEAL_POW; ring_ideal];
    REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_pow R (G:X group,e:A->X->X) mR
      (CARD(ring_carrier(quotient_ring (J:B ring) (ideal_pow J (mJ:B->bool)
          k))) EXP n)
    SUBSET tq`
  ASSUME_TAC THENL
   [EXPAND_TAC "tq" THEN MATCH_MP_TAC ra66_p1 THEN
    EXISTS_TAC `bs:num->X` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:X` THEN DISCH_TAC THEN EXISTS_TAC `(crd:X->num->B) y` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->X->X) (ring_sub R x x') p IN tq` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    MP_TAC(ISPECL [`R:A ring`; `(G:X group,e:A->X->X)`; `mR:A->bool`;
      `CARD(ring_carrier(quotient_ring (J:B ring) (ideal_pow J (mJ:B->bool)
          k))) EXP n`;
      `ring_sub R x (x':A)`; `p:X`]
      MODULE_IDEAL_POW_INC) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_div G (p:X) p' IN tq` ASSUME_TAC THENL
   [EXPAND_TAC "tq" THEN MAP_EVERY EXPAND_TAC ["p"; "p'"] THEN
    MP_TAC(ISPECL [`J:B ring`; `G:X group`; `\a. (e:A->X->X) ((hs:B->A) a)`;
      `mJ:B->bool`; `k:num`; `{i:num | i < n}`; `c:num->B`; `c':num->B`;
      `bs:num->X`] MODULE_IDEAL_POW_GROUP_SUM_DIV) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_div G ((e:A->X->X) x p) ((e:A->X->X) x' p') IN tq`
      ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_div G ((e:A->X->X) x p) ((e:A->X->X) x' p') =
      group_mul G (group_div G ((e:A->X->X) x p) (e x' p)) (group_div G (e x'
          p) ((e:A->X->X) x' p'))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_div; GROUP_INV; GROUP_MUL; GSYM GROUP_MUL_ASSOC] THEN
      AP_TERM_TAC THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`R:A ring`; `G:X group`; `e:A->X->X`] MODULE_SUB_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]);
      MP_TAC(ISPECL [`R:A ring`; `G:X group`; `e:A->X->X`] MODULE_SMUL_DIV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div G ((e:A->X->X) x p) ((e:A->X->X) x' p') IN
    module_ideal_product J (G,(\a. (e:A->X->X) ((hs:B->A) a))) (ideal_pow J mJ
        k)
      (group_carrier G)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_div G ((e:A->X->X) x p) ((e:A->X->X) x' p') IN tq` THEN
       EXPAND_TAC "tq" THEN
    REWRITE_TAC[module_ideal_pow; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal J (ideal_pow J (mJ:B->bool) k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\y:num->B. group_sum G {i:num | i < n}
                        (\i. (e:A->X->X) (hs (y i)) (bs i)))
          (group_carrier(FST(free_module (J:B ring) {i:num | i < n}))) =
    group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_SUM; IN_IMAGE] THEN
    X_GEN_TAC `y:X` THEN DISCH_TAC THEN EXISTS_TAC `(crd:X->num->B) y` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(free_module (J:B ring) {i:num | i < n})) /\
        group_sum G {i:num | i < n} (\i. (e:A->X->X) (hs (y i)) (bs i)) =
        group_id G
        ==> !i. i IN {i:num | i < n} ==> (y:num->B) i IN js`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:num->B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:num->B` o check (fun th ->
      can (find_term ((=) `js:B->bool`)) (concl th) &&
      is_forall(concl th) && not(can (find_term ((=) `y:num->B`)) (concl th))))
    THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (FST(free_module (J:B ring) {i:num | i < n}))
      ((crd:X->num->B) ((e:A->X->X) x p)) (crd ((e:A->X->X) x' p')) IN
    group_carrier(FST(free_module (J:B ring) {i:num | i < n}))`
  ASSUME_TAC THENL [MATCH_MP_TAC GROUP_DIV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`J:B ring`; `{i:num | i < n}`; `(G:X group,(\a. (e:A->X->X) ((hs:B->A)
       a)))`;
    `\y:num->B. group_sum G {i:num | i < n}
                  (\i. (e:A->X->X) (hs (y i)) (bs i))`;
    `js:B->bool`; `ideal_pow J (mJ:B->bool) k`;
    `group_div (FST(free_module (J:B ring) {i:num | i < n}))
       ((crd:X->num->B) ((e:A->X->X) x p)) (crd ((e:A->X->X) x' p'))`]
   MODULE_HOMOMORPHISM_FREE_MODULE_IDEAL_PRODUCT) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  SUBGOAL_THEN
   `group_sum G {i:num | i < n}
      (\i. (e:A->X->X) (hs (group_div (FST(free_module (J:B ring) {i:num | i <
          n}))
                     ((crd:X->num->B) ((e:A->X->X) x p)) (crd ((e:A->X->X) x'
                         p')) i)) (bs i)) =
    group_div G ((e:A->X->X) x p) ((e:A->X->X) x' p')`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`J:B ring`; `free_module (J:B ring) {i:num | i < n}`;
      `(G:X group,(\a. (e:A->X->X) ((hs:B->A) a)))`;
      `\y:num->B. group_sum G {i:num | i < n}
                    (\i. (e:A->X->X) (hs (y i)) (bs i))`]
     MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_REWRITE_TAC[FST] THEN
    DISCH_THEN(MP_TAC o SPECL [`(crd:X->num->B) ((e:A->X->X) x p)`;
        `(crd:X->num->B) ((e:A->X->X) x' p')`] o
      MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[group_div; FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
               RESTRICTION; IN_ELIM_THM; ring_sub]) in
  let ra67_q0 = prove
 (`!(J:B ring) (R:A ring) (hs:B->A) (G:X group) (e:A->X->X) (bs:num->X) n
    js c c'.
        module R (G,e) /\ ring_homomorphism(J,R) hs /\
        (!i. i < n ==> bs i IN group_carrier G) /\
        (!c. (!i. i < n ==> c i IN ring_carrier J)
             ==> (group_sum G {i:num | i < n} (\i. e (hs (c i)) (bs i)) =
                  group_id G <=>
                  !i. i < n ==> c i IN js)) /\
        c IN group_carrier(FST(free_module J {i:num | i < n})) /\
        c' IN group_carrier(FST(free_module J {i:num | i < n})) /\
        group_sum G {i:num | i < n} (\i. e (hs (c i)) (bs i)) =
        group_sum G {i:num | i < n} (\i. e (hs (c' i)) (bs i))
        ==> !i. i < n ==> ring_sub J (c i) (c' i) IN js`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module J (G:X group,(\a. (e:A->X->X) ((hs:B->A) a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:B ring`; `{i:num | i < n}`; `G:X group`;
                 `\a. (e:A->X->X) ((hs:B->A) a)`; `bs:num->X`]
         MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`J:B ring`; `free_module (J:B ring) {i:num | i < n}`;
    `(G:X group,(\a. (e:A->X->X) ((hs:B->A) a)))`;
    `\y:num->B. group_sum G {i:num | i < n}
                  (\i. (e:A->X->X) ((hs:B->A) (y i)) (bs i))`]
   MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:num->B`; `c':num->B`] o
    MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  ASM_SIMP_TAC[GROUP_DIV_REFL; GROUP_SUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> group_div (FST(free_module (J:B ring) {i:num | i < n})) c c' i =
            ring_sub J ((c:num->B) i) (c' i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[group_div; FREE_MODULE; SUM_GROUP_CLAUSES;
                 RING_ADDITIVE_GROUP; RESTRICTION; IN_ELIM_THM; ring_sub];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> (c:num->B) i IN ring_carrier J /\ c' i IN ring_carrier J`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < n}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `group_div (FST(free_module (J:B ring) {i:num | i < n})) c c'` o
   check (fun th -> can (find_term ((=) `js:B->bool`)) (concl th) &&
                    is_forall(concl th))) THEN
  ASM_SIMP_TAC[RING_SUB]) in
  let ra67_inv = prove
 (`!(J:B ring) mJ (R:A ring) mR n (js:num->B->bool) (hs:num->B->A)
    (S:num->X group#(A->X->X)) (bs:num->num->X) (crd:num->X->num->B)
    (Yc:num->num->num->B) k.
     ring_ideal J mJ /\
     FINITE(ring_carrier(quotient_ring J (ideal_pow J mJ k))) /\
     local_ring R /\ maximal_ideal R mR /\
     FINITE(ring_carrier(quotient_ring R (ideal_pow R mR k))) /\
     FINITE(ring_carrier(quotient_ring R (ideal_pow R mR
       (CARD(ring_carrier(quotient_ring J (ideal_pow J mJ k))) EXP n)))) /\
     (!N. js N SUBSET ideal_pow J mJ N) /\
     (!N. ring_homomorphism(J,R) (hs N)) /\
     (!N q. q IN mJ ==> hs N q IN mR) /\
     (!N. module R (S N)) /\
     (!N i. i < n ==> bs N i IN group_carrier(FST(S N))) /\
     (!N y. y IN group_carrier(FST(S N))
            ==> crd N y IN group_carrier(FST(free_module J {i:num | i < n})) /\
                group_sum (FST(S N)) {i:num | i < n}
                  (\i. SND(S N) (hs N (crd N y i)) (bs N i)) = y) /\
     (!N c. (!i. i < n ==> c i IN ring_carrier J)
            ==> (group_sum (FST(S N)) {i:num | i < n}
                   (\i. SND(S N) (hs N (c i)) (bs N i)) = group_id(FST(S N)) <=>
                 !i. i < n ==> c i IN js N)) /\
     (!N i. i < n
            ==> Yc N i IN group_carrier(FST(free_module J {i:num | i < n})))
     ==> ?g:num->((B->bool)->(A->bool))#
                 (((A->bool)#(num->B->bool))->(num->B->bool))#
                 (num->num->B->bool).
           FINITE(IMAGE g {N | k <= N}) /\
           !N N'. k <= N /\ k <= N' /\ g N = g N'
                  ==> (!q. q IN ring_carrier J
                           ==> ring_sub R (hs N q) (hs N' q) IN
                               ideal_pow R mR k) /\
                      (!x c. x IN ring_carrier R /\
                             c IN group_carrier
                                    (FST(free_module J {i:num | i < n}))
                             ==> !i. i < n
                                     ==> ring_sub J
                                          (crd N (SND(S N) x
                                            (group_sum (FST(S N))
                                              {i:num | i < n}
                                              (\i. SND(S N) (hs N (c i))
                                                     (bs N i)))) i)
                                          (crd N' (SND(S N') x
                                            (group_sum (FST(S N'))
                                              {i:num | i < n}
                                              (\i. SND(S N') (hs N' (c i))
                                                     (bs N' i)))) i)
                                         IN ideal_pow J mJ k) /\
                      (!i j. i < n /\ j < n
                             ==> ring_sub J (Yc N i j) (Yc N' i j) IN
                                 ideal_pow J mJ k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal R (mR:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N q. q IN ring_carrier J ==> (hs:num->B->A) N q IN ring_carrier R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N:num` o check (fun th ->
      can (find_term ((=)
        `ring_homomorphism:(B ring#A ring)->(B->A)->bool`)) (concl th))) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. module R (FST((S:num->X group#(A->X->X)) N),SND(S N))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N a y. a IN ring_carrier R /\
            y IN group_carrier(FST((S:num->X group#(A->X->X)) N))
            ==> SND(S N) a y IN group_carrier(FST(S N))`
  ASSUME_TAC THENL [ASM_SMT_TAC[module_def]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. k <= N ==> (js:num->B->bool) N SUBSET ideal_pow J mJ k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ideal_pow J (mJ:B->bool) N` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N i j. i < n /\ j < n ==> (Yc:num->num->num->B) N i j IN ring_carrier J`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < n}` THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_carrier (J:B ring)`;
    `\q q':B. ring_sub J q q' IN ideal_pow J mJ k`;
    `ring_coset (J:B ring) (ideal_pow J mJ k)`;
    `ring_carrier (R:A ring)`;
    `\a b:A. a IN ring_carrier R /\ b IN ring_carrier R /\
             ring_sub R a b IN ideal_pow R mR k`;
    `ring_coset (R:A ring) (ideal_pow R mR k)`;
    `{N:num | k <= N}`;
    `hs:num->B->A`] FINITE_INVARIANT_FAMILY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ring_carrier(quotient_ring (J:B ring)
                    (ideal_pow J (mJ:B->bool) k))` THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN SET_TAC[];
      MAP_EVERY X_GEN_TAC [`q:B`; `q':B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`J:B ring`; `ideal_pow J (mJ:B->bool) k`; `q:B`; `q':B`]
        RING_COSET_EQ) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ring_carrier(quotient_ring (R:A ring)
                    (ideal_pow R (mR:A->bool) k))` THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN SET_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`R:A ring`; `ideal_pow R (mR:A->bool) k`; `a:A`; `b:A`]
        RING_COSET_EQ) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      MP_TAC(ISPECL [`R:A ring`; `ideal_pow R (mR:A->bool) k`]
        RING_SUB_IDEAL_EQUIV) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN MESON_TAC[];
      MP_TAC(ISPECL [`R:A ring`; `ideal_pow R (mR:A->bool) k`]
        RING_SUB_IDEAL_EQUIV) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN MESON_TAC[];
      ASM_SIMP_TAC[IN_ELIM_THM];
      MAP_EVERY X_GEN_TAC [`N:num`; `q:B`; `q':B`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`J:B ring`; `R:A ring`; `(hs:num->B->A) N`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
      MP_TAC(ISPECL [`J:B ring`; `R:A ring`; `(hs:num->B->A) N`;
        `mJ:B->bool`; `mR:A->bool`; `k:num`]
        IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]];
    DISCH_THEN(X_CHOOSE_THEN `G1:num->(B->bool)->(A->bool)` STRIP_ASSUME_TAC)]
  THEN
  MP_TAC(ISPECL
   [`J:B ring`; `R:A ring`; `ideal_pow J (mJ:B->bool) k`;
    `ideal_pow R (mR:A->bool)
       (CARD(ring_carrier(quotient_ring J (ideal_pow J (mJ:B->bool) k))) EXP
        n)`;
    `n:num`; `{N:num | k <= N}`;
    `\N x c. (crd:num->X->num->B) N
               (SND((S:num->X group#(A->X->X)) N) x
                 (group_sum (FST(S N)) {i:num | i < n}
                   (\i. SND(S N) ((hs:num->B->A) N (c i)) (bs N i))))`]
   ra67_fia) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`N:num`; `x:A`; `c:num->B`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`N:num`;
        `SND((S:num->X group#(A->X->X)) N) x
           (group_sum (FST(S N)) {i:num | i < n}
             (\i. SND(S N) ((hs:num->B->A) N ((c:num->B) i)) (bs N i)))`] o
       check (fun th -> can (find_term ((=) `crd:num->X->num->B`))
                            (concl th) &&
                        not(can (find_term ((=) `js:num->B->bool`))
                            (concl th)) && is_forall(concl th))) THEN
      ASM_SIMP_TAC[GROUP_SUM];
      MAP_EVERY X_GEN_TAC [`N:num`; `f:A`; `f':A`; `c:num->B`; `c':num->B`] THEN
      STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`J:B ring`; `mJ:B->bool`; `k:num`; `R:A ring`; `mR:A->bool`;
        `(hs:num->B->A) N`; `FST((S:num->X group#(A->X->X)) N)`;
        `SND((S:num->X group#(A->X->X)) N)`; `(bs:num->num->X) N`; `n:num`;
        `(js:num->B->bool) N`; `(crd:num->X->num->B) N`;
        `f:A`; `f':A`; `c:num->B`; `c':num->B`] ra67_q2) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN
      `G2:num->((A->bool)#(num->B->bool))->(num->B->bool)` STRIP_ASSUME_TAC)]
  THEN
  EXISTS_TAC
   `\N. (G1:num->(B->bool)->(A->bool)) N,
        (G2:num->((A->bool)#(num->B->bool))->(num->B->bool)) N,
        RESTRICTION {i:num | i < n}
          (\i. RESTRICTION {j:num | j < n}
                 (\j. ring_coset (J:B ring) (ideal_pow J mJ k)
                        ((Yc:num->num->num->B) N i j)))` THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (G1:num->(B->bool)->(A->bool)) {N:num | k <= N} CROSS
      IMAGE (G2:num->((A->bool)#(num->B->bool))->(num->B->bool))
            {N:num | k <= N} CROSS
      {f:num->num->B->bool |
        (!i. i IN {i:num | i < n}
             ==> f i IN {h:num->B->bool |
                          (!j. j IN {j:num | j < n}
                               ==> h j IN ring_carrier(quotient_ring J
                                            (ideal_pow J (mJ:B->bool) k))) /\
                          (!j. ~(j IN {j:num | j < n}) ==> h j = ARB)}) /\
        (!i. ~(i IN {i:num | i < n}) ==> f i = ARB)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_CROSS THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FINITE_CROSS THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FINITE_FUNSPACE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS] THEN
      X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
      REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN SIMP_TAC[] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      EXISTS_TAC `(Yc:num->num->num->B) N i j` THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`N:num`; `N':num`] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `q:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`N:num`; `N':num`] o check (fun th ->
        can (find_term ((=) `G1:num->(B->bool)->(A->bool)`)) (concl th) &&
        is_forall(concl th))) THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      FIRST_X_ASSUM(MP_TAC o SPECL [`N:num`; `N':num`] o check (fun th ->
        can (find_term ((=)
          `G2:num->((A->bool)#(num->B->bool))->(num->B->bool)`)) (concl th) &&
        is_forall(concl th))) THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `j:num` o C AP_THM `i:num` o
        check (fun th -> is_eq(concl th) &&
                         can (find_term ((=) `Yc:num->num->num->B`))
                             (concl th))) THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`J:B ring`; `ideal_pow J (mJ:B->bool) k`;
        `(Yc:num->num->num->B) N i j`; `(Yc:num->num->num->B) N' i j`]
        RING_COSET_EQ) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]]]) in
  let ra67_seq = prove
 (`!(J:B ring) mJ (R:A ring) mR n (js:num->B->bool) (hs:num->B->A)
    (S:num->X group#(A->X->X)) (bs:num->num->X) (crd:num->X->num->B)
    (Yc:num->num->num->B).
     ring_ideal J mJ /\
     (!k. FINITE(ring_carrier(quotient_ring J (ideal_pow J mJ k)))) /\
     local_ring R /\ maximal_ideal R mR /\
     (!k. FINITE(ring_carrier(quotient_ring R (ideal_pow R mR k)))) /\
     (!N. js N SUBSET ideal_pow J mJ N) /\
     (!N. ring_homomorphism(J,R) (hs N)) /\
     (!N q. q IN mJ ==> hs N q IN mR) /\
     (!N. module R (S N)) /\
     (!N i. i < n ==> bs N i IN group_carrier(FST(S N))) /\
     (!N y. y IN group_carrier(FST(S N))
            ==> crd N y IN group_carrier(FST(free_module J {i:num | i < n})) /\
                group_sum (FST(S N)) {i:num | i < n}
                  (\i. SND(S N) (hs N (crd N y i)) (bs N i)) = y) /\
     (!N c. (!i. i < n ==> c i IN ring_carrier J)
            ==> (group_sum (FST(S N)) {i:num | i < n}
                   (\i. SND(S N) (hs N (c i)) (bs N i)) = group_id(FST(S N)) <=>
                 !i. i < n ==> c i IN js N)) /\
     (!N i. i < n
            ==> Yc N i IN group_carrier(FST(free_module J {i:num | i < n})))
     ==> ?u. (!k. k <= u k) /\
             !k k'. k <= k' ==> (!q. q IN ring_carrier J
                           ==> ring_sub R (hs (u k) q) (hs (u k') q) IN
                               ideal_pow R mR k) /\
                      (!x c. x IN ring_carrier R /\
                             c IN group_carrier
                                    (FST(free_module J {i:num | i < n}))
                             ==> !i. i < n
                                     ==> ring_sub J
                                          (crd (u k) (SND(S (u k)) x
                                            (group_sum (FST(S (u k)))
                                              {i:num | i < n}
                                              (\i. SND(S (u k)) (hs (u k) (c i))
                                                     (bs (u k) i)))) i)
                                          (crd (u k') (SND(S (u k')) x
                                            (group_sum (FST(S (u k')))
                                              {i:num | i < n}
                                    (\i. SND(S (u k')) (hs (u k') (c i))
                                                     (bs (u k') i)))) i)
                                         IN ideal_pow J mJ k) /\
                      (!i j. i < n /\ j < n
                             ==> ring_sub J (Yc (u k) i j) (Yc (u k') i j) IN
                                 ideal_pow J mJ k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal R (mR:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N q. q IN ring_carrier J ==> (hs:num->B->A) N q IN ring_carrier R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N:num` o check (fun th ->
      can (find_term ((=)
        `ring_homomorphism:(B ring#A ring)->(B->A)->bool`)) (concl th))) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. module R (FST((S:num->X group#(A->X->X)) N),SND(S N))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N a y. a IN ring_carrier R /\
            y IN group_carrier(FST((S:num->X group#(A->X->X)) N))
            ==> SND(S N) a y IN group_carrier(FST(S N))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[module_def]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N x c i. x IN ring_carrier R /\
              c IN group_carrier(FST(free_module J {i:num | i < n})) /\ i < n
              ==> (crd:num->X->num->B) N
                    (SND((S:num->X group#(A->X->X)) N) x
                      (group_sum (FST(S N)) {i:num | i < n}
                        (\i. SND(S N) ((hs:num->B->A) N (c i)) (bs N i)))) i
                  IN ring_carrier J`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < n}` THEN ASM_SIMP_TAC[IN_ELIM_THM; GROUP_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N i j. i < n /\ j < n ==> (Yc:num->num->num->B) N i j IN ring_carrier J`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < n}` THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  (fun ttac -> ttac(prove
   (`(!r j x:Z. ring_ideal r j /\ x IN ring_carrier r ==> ring_sub r x x IN j)
       /\
     (!r j x y:Z. ring_ideal r j /\ x IN ring_carrier r /\
                  y IN ring_carrier r /\ ring_sub r x y IN j
                  ==> ring_sub r y x IN j) /\
     (!r j x y z:Z. ring_ideal r j /\ x IN ring_carrier r /\
                    y IN ring_carrier r /\ z IN ring_carrier r /\
                    ring_sub r x y IN j /\ ring_sub r y z IN j
                    ==> ring_sub r x z IN j) /\
     (!r j x:Z k. ring_ideal r j /\ x IN ideal_pow r j (SUC k)
                  ==> x IN ideal_pow r j k)`,
    MESON_TAC[RING_SUB_IDEAL_EQUIV; IDEAL_POW_SUC_SUBSET; SUBSET]))) (fun th ->
    let [rf; sy; tr; sc] = CONJUNCTS th in
    MP_TAC(ISPEC `\(k:num) (N:num) (N':num). (!q. q IN ring_carrier (J:B ring)
                           ==> ring_sub R ((hs:num->B->A) N q) (hs N' q) IN
                               ideal_pow (R:A ring) (mR:A->bool) k) /\
                      (!x c. x IN ring_carrier R /\
                             c IN group_carrier
                                    (FST(free_module J {i:num | i < n}))
                             ==> !i. i < n
                                     ==> ring_sub J
                                    ((crd:num->X->num->B) N (SND((S:num->X
                                        group#(A->X->X)) N) x
                                            (group_sum (FST(S N))
                                              {i:num | i < n}
                                              (\i. SND(S N) (hs N (c i))
                                    ((bs:num->num->X) N i)))) i)
                                          (crd N' (SND(S N') x
                                            (group_sum (FST(S N'))
                                              {i:num | i < n}
                                              (\i. SND(S N') (hs N' (c i))
                                                     (bs N' i)))) i)
                                         IN ideal_pow J (mJ:B->bool) k) /\
                      (!i j. i < n /\ j < n
                             ==> ring_sub J ((Yc:num->num->num->B) N i j) (Yc
                                 N' i j) IN
                                 ideal_pow J mJ k)`
     (INST_TYPE
         [`:((B->bool)->(A->bool))#(((A->bool)#(num->B->bool))->(num->B->bool))
             #(num->num->B->bool)`,`:A`]
                 FINITE_INVARIANTS_COMPATIBLE_SEQUENCE)) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`k:num`; `N1:num`; `N2:num`] THEN
      STRIP_TAC THEN REPEAT STRIP_TAC THEN
      (MATCH_MP_TAC(ISPEC `R:A ring` sy) ORELSE MATCH_MP_TAC(ISPEC `J:B ring`
          sy))
      THEN ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      MAP_EVERY X_GEN_TAC [`k:num`; `N1:num`; `N2:num`; `N3:num`] THEN
      STRIP_TAC THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC(ISPEC `R:A ring` tr) THEN
        EXISTS_TAC `(hs:num->B->A) N2 q`;
        MATCH_MP_TAC(ISPEC `J:B ring` tr) THEN
        EXISTS_TAC
         `(crd:num->X->num->B) N2
            (SND((S:num->X group#(A->X->X)) N2) x
              (group_sum (FST(S N2)) {i:num | i < n}
                (\i. SND(S N2) ((hs:num->B->A) N2 (c i)) (bs N2 i)))) i`;
        MATCH_MP_TAC(ISPEC `J:B ring` tr) THEN
        EXISTS_TAC `(Yc:num->num->num->B) N2 i j`] THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      MAP_EVERY X_GEN_TAC [`k:num`; `N1:num`] THEN DISCH_TAC THEN
      REPEAT STRIP_TAC THEN
      (MATCH_MP_TAC(ISPEC `R:A ring` rf) ORELSE MATCH_MP_TAC(ISPEC `J:B ring`
          rf))
      THEN ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      MAP_EVERY X_GEN_TAC [`k:num`; `N1:num`; `N2:num`] THEN
      STRIP_TAC THEN REPEAT STRIP_TAC THEN
      (MATCH_MP_TAC(ISPEC `R:A ring` sc) ORELSE MATCH_MP_TAC(ISPEC `J:B ring`
          sc))
      THEN ASM_SIMP_TAC[];
      X_GEN_TAC `k:num` THEN
      MP_TAC(SPECL [`J:B ring`; `mJ:B->bool`; `R:A ring`; `mR:A->bool`;
        `n:num`; `js:num->B->bool`; `hs:num->B->A`;
        `S:num->X group#(A->X->X)`; `bs:num->num->X`;
        `crd:num->X->num->B`; `Yc:num->num->num->B`; `k:num`] ra67_inv) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC])) in
  let ra68_cl = prove
 (`!r j (s:E->bool) (a:num->E->A).
        ring_ideal r j /\ adically_complete r j /\
        (!k e. e IN s ==> a k e IN ring_carrier r) /\
        (!k k' e. e IN s /\ k <= k'
                  ==> ring_sub r (a k e) (a k' e) IN ideal_pow r j k)
        ==> ?z. !e. e IN s
                    ==> z e IN ring_carrier r /\
                        !k. ring_sub r (z e) (a k e) IN ideal_pow r j k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `s:E->bool`;
                 `\(e:E) (k:num). (a:num->E->A) k e`]
         ADICALLY_COMPLETE_LIMIT_FAMILY) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`e:E`; `k:num`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) k`]
         RING_SUB_IDEAL_EQUIV) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ASM_SIMP_TAC[ARITH_RULE `k <= SUC k`]) in
  let ra68_fl = prove
 (`!(J:B ring) (mJ:B->bool) (R:A ring) (mR:A->bool) (h:num->B->A).
        ring_ideal R mR /\ adically_complete R mR /\ ring_ideal J mJ /\
        (!k. ring_homomorphism(J,R) (h k)) /\
        (!k q. q IN mJ ==> h k q IN mR) /\
        (!k k' q. q IN ring_carrier J /\ k <= k'
                  ==> ring_sub R (h k q) (h k' q) IN ideal_pow R mR k)
        ==> ?f. ring_homomorphism(J,R) f /\
                (!q. q IN mJ ==> f q IN mR) /\
                !q k. q IN ring_carrier J
                      ==> ring_sub R (f q) (h k q) IN ideal_pow R mR k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k q. q IN ring_carrier J ==> (h:num->B->A) k q IN ring_carrier
      R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
      can (find_term ((=)
        `ring_homomorphism:(B ring#A ring)->(B->A)->bool`)) (concl th))) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:A ring`; `mR:A->bool`; `ring_carrier(J:B ring)`;
                 `h:num->B->A`] ra68_cl) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:B->A`) THEN
  EXISTS_TAC `f:B->A` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_ADIC_LIMIT THEN
    MAP_EVERY EXISTS_TAC [`mR:A->bool`; `h:num->B->A`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:B) IN ring_carrier J` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->A) q IN ring_carrier R /\
                ring_sub R (f q) ((h:num->B->A) 1 q) IN mR`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IDEAL_POW_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->A) q = ring_add R (ring_sub R (f q) ((h:num->B->A) 1 q))
                                        (h 1 q)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`R:A ring`; `(f:B->A) q`; `(h:num->B->A) 1 q`]
           (prove(`!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                             ==> ring_add r (ring_sub r x y) y = x`,
                  REPEAT STRIP_TAC THEN RING_TAC))) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[]]) in
  let ra68_lv = prove
 (`!(J:B ring) (R:A ring) (hs:B->A) (G:X group) (e:A->X->X) (bs:num->X) n
    (js:B->bool) (crd:X->num->B).
     module R (G,e) /\ ring_homomorphism(J,R) hs /\
     (!i. i < n ==> bs i IN group_carrier G) /\
     (!y. y IN group_carrier G ==> crd y IN group_carrier(FST(free_module J
         {i:num | i < n})) /\ group_sum (G:X group) {i:num | i < n} (\i.
             (e:A->X->X) ((hs:B->A) ((crd y) i)) ((bs:num->X) i)) = y) /\
     (!c. (!i. i < n ==> c i IN ring_carrier J)
          ==> (group_sum (G:X group) {i:num | i < n} (\i. (e:A->X->X)
              ((hs:B->A) ((c) i)) ((bs:num->X) i)) = group_id G <=> !i. i < n
                  ==> c i IN js))
     ==> (!x c. x IN ring_carrier R /\ c IN group_carrier(FST(free_module J
         {i:num | i < n})) ==> ((crd:X->num->B) ((e:A->X->X) (x) (group_sum
             (G:X group) {i:num | i < n} (\i. (e:A->X->X) ((hs:B->A) ((c) i))
                 ((bs:num->X) i))))) IN group_carrier(FST(free_module J {i:num
                     | i < n}))) /\
         (!c. c IN group_carrier(FST(free_module J {i:num | i < n}))
              ==> !i. i < n ==> ring_sub J (((crd:X->num->B) ((e:A->X->X)
                  (ring_1 R) (group_sum (G:X group) {i:num | i < n} (\i.
                      (e:A->X->X) ((hs:B->A) ((c) i)) ((bs:num->X) i))))) i) (c
                          i) IN js) /\
         (!x y c. x IN ring_carrier R /\ y IN ring_carrier R /\ c IN
             group_carrier(FST(free_module J {i:num | i < n}))
                  ==> ((crd:X->num->B) ((e:A->X->X) (ring_mul R x y) (group_sum
                      (G:X group) {i:num | i < n} (\i. (e:A->X->X) ((hs:B->A)
                          ((c) i)) ((bs:num->X) i))))) = ((crd:X->num->B)
                              ((e:A->X->X) (x) (group_sum (G:X group) {i:num |
                                  i < n} (\i. (e:A->X->X) ((hs:B->A)
                                      ((((crd:X->num->B) ((e:A->X->X) (y)
                                        (group_sum (G:X group) {i:num | i < n}
                                        (\i. (e:A->X->X) ((hs:B->A) ((c) i))
                                        ((bs:num->X) i)))))) i)) ((bs:num->X)
                                        i)))))) /\
         (!x y c. x IN ring_carrier R /\ y IN ring_carrier R /\ c IN
             group_carrier(FST(free_module J {i:num | i < n}))
                  ==> !i. i < n
                          ==> ring_sub J (((crd:X->num->B) ((e:A->X->X)
                              (ring_add R x y) (group_sum (G:X group) {i:num |
                                  i < n} (\i. (e:A->X->X) ((hs:B->A) ((c) i))
                                      ((bs:num->X) i))))) i)
                                (ring_add J (((crd:X->num->B) ((e:A->X->X) (x)
                                    (group_sum (G:X group) {i:num | i < n} (\i.
                                        (e:A->X->X) ((hs:B->A) ((c) i))
                                        ((bs:num->X) i))))) i)
                                        (((crd:X->num->B) ((e:A->X->X) (y)
                                        (group_sum (G:X group) {i:num | i < n}
                                        (\i. (e:A->X->X) ((hs:B->A) ((c) i))
                                        ((bs:num->X) i))))) i)) IN js) /\
         (!x c c'. x IN ring_carrier R /\ c IN group_carrier(FST(free_module J
             {i:num | i < n})) /\ c' IN group_carrier(FST(free_module J {i:num
                 | i < n}))
                   ==> !i. i < n
                           ==> ring_sub J (((crd:X->num->B) ((e:A->X->X) (x)
                               (group_sum (G:X group) {i:num | i < n} (\i.
                                   (e:A->X->X) ((hs:B->A) ((group_mul
                                       (FST(free_module J {i:num | i < n})) c
                                        c') i)) ((bs:num->X) i))))) i)
                                 (ring_add J (((crd:X->num->B) ((e:A->X->X) (x)
                                     (group_sum (G:X group) {i:num | i < n}
                                        (\i. (e:A->X->X) ((hs:B->A) ((c) i))
                                        ((bs:num->X) i))))) i)
                                        (((crd:X->num->B) ((e:A->X->X) (x)
                                        (group_sum (G:X group) {i:num | i < n}
                                        (\i. (e:A->X->X) ((hs:B->A) ((c') i))
                                        ((bs:num->X) i))))) i)) IN js) /\
         (!a c. a IN ring_carrier J /\ c IN group_carrier(FST(free_module J
             {i:num | i < n}))
                ==> !i. i < n
                        ==> ring_sub J (((crd:X->num->B) ((e:A->X->X) (hs a)
                            (group_sum (G:X group) {i:num | i < n} (\i.
                                (e:A->X->X) ((hs:B->A) ((c) i)) ((bs:num->X)
                                    i))))) i) (ring_mul J a (c i)) IN js)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`J:B ring`; `R:A ring`; `hs:B->A`; `G:X group`; `e:A->X->X`;
                 `bs:num->X`; `n:num`; `js:B->bool`] ra67_q0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun uq ->
  SUBGOAL_THEN `!a. a IN ring_carrier J ==> (hs:B->A) a IN ring_carrier R`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
       THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `module J (G:X group,(\a. (e:A->X->X) ((hs:B->A) a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:B ring`; `{i:num | i < n}`; `G:X group`;
                 `\a. (e:A->X->X) ((hs:B->A) a)`; `bs:num->X`]
         MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (prove
   (`!r (M:Y group#(Z->Y->Y)) (N:W group#(Z->W->W)) f.
       module_homomorphism r (M,N) f
       ==> group_homomorphism(FST M,FST N) f /\
           !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                 ==> f(SND M a x) = SND N a (f x)`,
    REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism; FST; SND] THEN
    MESON_TAC[]))) THEN
  REWRITE_TAC[FST; SND; group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `module (R:A ring) (G:X group,e:A->X->X)`) THEN
  GEN_REWRITE_TAC LAND_CONV [module_def] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!a b:num->B i. i < n ==> group_mul (FST(free_module J {i:num | i < n})) a
       b i = ring_add J (a i) (b i)) /\
    (!a (c:num->B) i. i < n ==> (SND(free_module J {i:num | i < n})) a c i =
        ring_mul J a (c i))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
                RESTRICTION; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a (c:num->B). a IN ring_carrier J /\ c IN
      group_carrier(FST(free_module J {i:num | i < n})) ==> (SND(free_module J
          {i:num | i < n})) a c IN group_carrier(FST(free_module J {i:num | i <
              n}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(prove
     (`!r (M:Y group#(Z->Y->Y)). module r M
         ==> !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                   ==> SND M a x IN group_carrier(FST M)`,
      REWRITE_TAC[FORALL_PAIR_THM; module_def; FST; SND] THEN MESON_TAC[])) THEN
    REWRITE_TAC[MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x (c:num->B). x IN ring_carrier R /\ c IN
      group_carrier(FST(free_module J {i:num | i < n}))
                ==> (e:A->X->X) x (group_sum (G:X group) {i:num | i < n} (\i.
                    (e:A->X->X) ((hs:B->A) ((c) i)) ((bs:num->X) i))) IN
                        group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x (c:num->B). x IN ring_carrier R /\ c IN
      group_carrier(FST(free_module J {i:num | i < n})) ==> ((crd:X->num->B)
          ((e:A->X->X) (x) (group_sum (G:X group) {i:num | i < n} (\i.
              (e:A->X->X) ((hs:B->A) ((c) i)) ((bs:num->X) i))))) IN
                  group_carrier(FST(free_module J {i:num | i < n}))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x (c:num->B). x IN ring_carrier R /\ c IN
      group_carrier(FST(free_module J {i:num | i < n}))
                ==> group_sum (G:X group) {i:num | i < n} (\i. (e:A->X->X)
                    ((hs:B->A) ((((crd:X->num->B) ((e:A->X->X) (x) (group_sum
                        (G:X group) {i:num | i < n} (\i. (e:A->X->X) ((hs:B->A)
                            ((c) i)) ((bs:num->X) i)))))) i)) ((bs:num->X) i))
                                = (e:A->X->X) x (group_sum (G:X group) {i:num |
                                    i < n} (\i. (e:A->X->X) ((hs:B->A) ((c) i))
                                        ((bs:num->X) i)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
   REPEAT CONJ_TAC THENL
    [ASM_SIMP_TAC[];
     X_GEN_TAC `c:num->B` THEN DISCH_TAC THEN MATCH_MP_TAC uq THEN
     ASM_SIMP_TAC[RING_1; ETA_AX; GROUP_SUM];
     REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL];
     REPEAT GEN_TAC THEN STRIP_TAC THEN
     MP_TAC(SPECL [`((crd:X->num->B) ((e:A->X->X) (ring_add R x y) (group_sum
         (G:X group) {i:num | i < n} (\i. (e:A->X->X) ((hs:B->A) ((c) i))
             ((bs:num->X) i)))))`; `group_mul (FST(free_module J {i:num | i <
                 n})) (((crd:X->num->B) ((e:A->X->X) (x) (group_sum (G:X group)
                     {i:num | i < n} (\i. (e:A->X->X) ((hs:B->A) ((c) i))
                         ((bs:num->X) i)))))) (((crd:X->num->B) ((e:A->X->X)
                             (y) (group_sum (G:X group) {i:num | i < n} (\i.
                                 (e:A->X->X) ((hs:B->A) ((c) i)) ((bs:num->X)
                                     i))))))`] uq) THEN
     ASM_SIMP_TAC[RING_ADD; GROUP_MUL];
     REPEAT GEN_TAC THEN STRIP_TAC THEN
     MP_TAC(SPECL [`((crd:X->num->B) ((e:A->X->X) (x) (group_sum (G:X group)
         {i:num | i < n} (\i. (e:A->X->X) ((hs:B->A) ((group_mul
             (FST(free_module J {i:num | i < n})) c c') i)) ((bs:num->X)
                 i)))))`; `group_mul (FST(free_module J {i:num | i < n}))
                     (((crd:X->num->B) ((e:A->X->X) (x) (group_sum (G:X group)
                         {i:num | i < n} (\i. (e:A->X->X) ((hs:B->A) ((c) i))
                             ((bs:num->X) i)))))) (((crd:X->num->B)
                                 ((e:A->X->X) (x) (group_sum (G:X group) {i:num
                                     | i < n} (\i. (e:A->X->X) ((hs:B->A) ((c')
                                        i)) ((bs:num->X) i))))))`] uq) THEN
     ASM_SIMP_TAC[GROUP_MUL];
     REPEAT GEN_TAC THEN STRIP_TAC THEN
     MP_TAC(SPECL [`((crd:X->num->B) ((e:A->X->X) ((hs:B->A) a) (group_sum (G:X
         group) {i:num | i < n} (\i. (e:A->X->X) ((hs:B->A) ((c) i))
             ((bs:num->X) i)))))`; `(SND(free_module J {i:num | i < n})) a
                 (c:num->B)`] uq) THEN
     ASM_SIMP_TAC[]])) in
  let ra68_eqv = prove
 (`(!r j x:Z. ring_ideal r j /\ x IN ring_carrier r ==> ring_sub r x x IN j) /\
   (!r j x y:Z. ring_ideal r j /\ x IN ring_carrier r /\ y IN ring_carrier r /\
                ring_sub r x y IN j ==> ring_sub r y x IN j) /\
   (!r j x y z:Z. ring_ideal r j /\ x IN ring_carrier r /\
                  y IN ring_carrier r /\ z IN ring_carrier r /\
                  ring_sub r x y IN j /\ ring_sub r y z IN j
                  ==> ring_sub r x z IN j) /\
   (!r j x y x' y':Z. ring_ideal r j /\ x IN ring_carrier r /\
                      y IN ring_carrier r /\ x' IN ring_carrier r /\
                      y' IN ring_carrier r /\
                      ring_sub r x x' IN j /\ ring_sub r y y' IN j
                      ==> ring_sub r (ring_add r x y) (ring_add r x' y') IN j)`,
  REPEAT CONJ_TAC THENL
   [MESON_TAC[RING_SUB_IDEAL_EQUIV]; MESON_TAC[RING_SUB_IDEAL_EQUIV];
    MESON_TAC[RING_SUB_IDEAL_EQUIV];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_sub r (ring_add r x y) (ring_add r x' y') =
                  ring_add r (ring_sub r x x') (ring_sub r y (y':Z))`
    SUBST1_TAC THENL
     [RING_TAC; MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]]]) in
  let ra68_rf = el 0 (CONJUNCTS ra68_eqv) in
  let ra68_sy = el 1 (CONJUNCTS ra68_eqv) in
  let ra68_tr = el 2 (CONJUNCTS ra68_eqv) in
  let ra68_ad = el 3 (CONJUNCTS ra68_eqv) in
  let ra68_sep = prove
 (`!(J:B ring) mJ n a b.
        ring_ideal J mJ /\ adically_complete J mJ /\
        a IN group_carrier(FST(free_module J {i:num | i < n})) /\
        b IN group_carrier(FST(free_module J {i:num | i < n})) /\
        (!i k. i < n ==> ring_sub J (a i) (b i) IN ideal_pow J mJ k)
        ==> a = b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `{i:num | i < n}` THEN
  SUBGOAL_THEN `!c:num->B. c IN group_carrier(FST(free_module J {i:num | i <
      n}))
                ==> c IN EXTENSIONAL {i:num | i < n}`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN REWRITE_TAC[IN] THEN
    MESON_TAC[];
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC ADICALLY_COMPLETE_SEPARATED_EQ THEN
    MAP_EVERY EXISTS_TAC [`J:B ring`; `mJ:B->bool`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < n}` THEN ASM_REWRITE_TAC[IN_ELIM_THM]]) in
  let ra68_mod = prove
 (`!(J:B ring) mJ (R:A ring) mR n (js:num->B->bool) (hs:num->B->A)
    (S:num->X group#(A->X->X)) (bs:num->num->X) (crd:num->X->num->B)
    (u:num->num) (f:B->A) (Ac:A->(num->B)->num->B).
     ring_ideal J mJ /\ adically_complete J mJ /\
     (!k. FINITE(ring_carrier(quotient_ring J (ideal_pow J mJ k)))) /\
     local_ring R /\ maximal_ideal R mR /\
     (!N. js N SUBSET ideal_pow J mJ N) /\
     (!N. ring_homomorphism(J,R) (hs N)) /\
     (!N. module R (S N)) /\
     (!N i. i < n ==> bs N i IN group_carrier(FST(S N))) /\
     (!N y. y IN group_carrier(FST(S N))
            ==> crd N y IN group_carrier(FST(free_module J {i:num | i < n})) /\
                group_sum (FST((S:num->X group#(A->X->X)) (N))) {i:num | i < n}
                    (\i. SND(S (N)) ((hs:num->B->A) (N) ((crd N y) i))
                        ((bs:num->num->X) (N) i)) = y) /\
     (!N c. (!i. i < n ==> c i IN ring_carrier J)
            ==> (group_sum (FST((S:num->X group#(A->X->X)) (N))) {i:num | i <
                n} (\i. SND(S (N)) ((hs:num->B->A) (N) ((c) i))
                    ((bs:num->num->X) (N) i)) = group_id(FST(S N)) <=> !i. i <
                        n ==> c i IN js N)) /\
     (!k. k <= u k) /\
     (!q. q IN ring_carrier J ==> f q IN ring_carrier R) /\
     (!q k. q IN ring_carrier J
            ==> ring_sub R (f q) (hs (u k) q) IN ideal_pow R mR k) /\
     (!x c i. x IN ring_carrier R /\ c IN group_carrier(FST(free_module J
         {i:num | i < n})) /\ i < n
              ==> Ac x c i IN ring_carrier J /\
                  !k. ring_sub J (Ac x c i) (((crd:num->X->num->B) (u k) (SND(S
                      (u k)) (x) (group_sum (FST((S:num->X group#(A->X->X)) (u
                          k))) {i:num | i < n} (\i. SND(S (u k))
                              ((hs:num->B->A) (u k) ((c) i)) ((bs:num->num->X)
                                  (u k) i))))) i) IN ideal_pow J mJ k)
     ==> module R ((FST(free_module J {i:num | i < n})),(\x c. RESTRICTION
         {i:num | i < n} (Ac x c))) /\
         !a c. a IN ring_carrier J /\ c IN group_carrier(FST(free_module J
             {i:num | i < n}))
               ==> RESTRICTION {i:num | i < n} (Ac (f a) c) = (SND(free_module
                   J {i:num | i < n})) a c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
MP_TAC(GEN `N:num` (ISPECL [`J:B ring`; `R:A ring`; `(hs:num->B->A) N`;
    `FST((S:num->X group#(A->X->X)) N)`; `SND((S:num->X group#(A->X->X)) N)`;
    `(bs:num->num->X) N`; `n:num`; `(js:num->B->bool) N`;
    `(crd:num->X->num->B) N`] ra68_lv)) THEN
  ASM_REWRITE_TAC[PAIR] THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
SUBGOAL_THEN `ring_ideal R (mR:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
SUBGOAL_THEN `!k K. k <= K ==> ideal_pow J (mJ:B->bool) K SUBSET ideal_pow J mJ
    k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
SUBGOAL_THEN `!k K x. k <= K /\ x IN (js:num->B->bool) ((u:num->num) K)
                ==> x IN ideal_pow J mJ k` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `k <= (u:num->num) K` ASSUME_TAC THENL
     [ASM_SMT_TAC[LE_TRANS]; ASM_SMT_TAC[SUBSET]]; ALL_TAC] THEN
SUBGOAL_THEN `!c i. c IN group_carrier(FST(free_module J {i:num | i < n})) /\ i
    < n ==> (c:num->B) i IN ring_carrier J`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < n}` THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC]
        THEN
SUBGOAL_THEN
   `(!a b:num->B i. i < n ==> group_mul (FST(free_module J {i:num | i < n})) a
       b i = ring_add J (a i) (b i)) /\
    (!a (c:num->B) i. i < n ==> (SND(free_module J {i:num | i < n})) a c i =
        ring_mul J a (c i)) /\
    (!w:num->B i. i < n ==> RESTRICTION {i:num | i < n} w i = w i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
                RESTRICTION; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
SUBGOAL_THEN `!x c. x IN ring_carrier R /\ c IN group_carrier(FST(free_module J
    {i:num | i < n}))
                ==> RESTRICTION {i:num | i < n} ((Ac:A->(num->B)->num->B) x c)
                    IN group_carrier(FST(free_module J {i:num | i < n}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
SUBGOAL_THEN `!N x c i. x IN ring_carrier R /\ c IN
    group_carrier(FST(free_module J {i:num | i < n})) /\ i < n
                ==> ((crd:num->X->num->B) (N) (SND(S (N)) (x) (group_sum
                    (FST((S:num->X group#(A->X->X)) (N))) {i:num | i < n} (\i.
                        SND(S (N)) ((hs:num->B->A) (N) ((c) i))
                            ((bs:num->num->X) (N) i))))) i IN ring_carrier J`
                                ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
SUBGOAL_THEN `!x c i k. x IN ring_carrier R /\ c IN
    group_carrier(FST(free_module J {i:num | i < n})) /\ i < n
                ==> ring_sub J (((crd:num->X->num->B) ((u:num->num) k) (SND(S
                    ((u:num->num) k)) (x) (group_sum (FST((S:num->X
                        group#(A->X->X)) ((u:num->num) k))) {i:num | i < n}
                            (\i. SND(S ((u:num->num) k)) ((hs:num->B->A)
                                ((u:num->num) k) ((c) i)) ((bs:num->num->X)
                                    ((u:num->num) k) i))))) i) (Ac x c i) IN
                                        ideal_pow J mJ k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `J:B ring` ra68_sy) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  CONJ_TAC THENL
  [REWRITE_TAC[module_def] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(prove(`!r (M:Y group#(Z->Y->Y)). module r M ==>
       abelian_group(FST M)`,
        REWRITE_TAC[FORALL_PAIR_THM; module_def; FST] THEN MESON_TAC[])) THEN
      EXISTS_TAC `J:B ring` THEN REWRITE_TAC[MODULE_FREE_MODULE];
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ra68_sep THEN
      MAP_EVERY EXISTS_TAC [`J:B ring`; `mJ:B->bool`; `n:num`] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      MATCH_MP_TAC(ISPEC `J:B ring` ra68_tr) THEN
      EXISTS_TAC `((crd:num->X->num->B) ((u:num->num) k) (SND(S ((u:num->num)
          k)) (a) (group_sum (FST((S:num->X group#(A->X->X)) ((u:num->num) k)))
              {i:num | i < n} (\i. SND(S ((u:num->num) k)) ((hs:num->B->A)
                  ((u:num->num) k) ((group_mul (FST(free_module J {i:num | i <
                      n})) x y) i)) ((bs:num->num->X) ((u:num->num) k) i)))))
                          i` THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; GROUP_MUL; RING_ADD; ETA_AX] THEN
      MATCH_MP_TAC(ISPEC `J:B ring` ra68_tr) THEN
      EXISTS_TAC `ring_add J (((crd:num->X->num->B) ((u:num->num) k) (SND(S
          ((u:num->num) k)) (a) (group_sum (FST((S:num->X group#(A->X->X))
              ((u:num->num) k))) {i:num | i < n} (\i. SND(S ((u:num->num) k))
                  ((hs:num->B->A) ((u:num->num) k) ((x) i)) ((bs:num->num->X)
                      ((u:num->num) k) i))))) i) (((crd:num->X->num->B)
                          ((u:num->num) k) (SND(S ((u:num->num) k)) (a)
                              (group_sum (FST((S:num->X group#(A->X->X))
                                  ((u:num->num) k))) {i:num | i < n} (\i. SND(S
                                      ((u:num->num) k)) ((hs:num->B->A)
                                        ((u:num->num) k) ((y) i))
                                        ((bs:num->num->X) ((u:num->num) k)
                                        i))))) i)` THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; GROUP_MUL; RING_ADD; ETA_AX] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `js:num->B->bool`)) (concl th) &&
          can (find_term ((=) `u:num->num`)) (concl th))) THEN
        EXISTS_TAC `k:num` THEN ASM_SIMP_TAC[LE_REFL; ETA_AX];
        MATCH_MP_TAC(ISPEC `J:B ring` ra68_ad) THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; ETA_AX]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ra68_sep THEN
      MAP_EVERY EXISTS_TAC [`J:B ring`; `mJ:B->bool`; `n:num`] THEN
      ASM_SIMP_TAC[GROUP_MUL; RING_ADD] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; RING_ADD] THEN
      MATCH_MP_TAC(ISPEC `J:B ring` ra68_tr) THEN
      EXISTS_TAC `((crd:num->X->num->B) ((u:num->num) k) (SND(S ((u:num->num)
          k)) (ring_add R a b) (group_sum (FST((S:num->X group#(A->X->X))
              ((u:num->num) k))) {i:num | i < n} (\i. SND(S ((u:num->num) k))
                  ((hs:num->B->A) ((u:num->num) k) ((x) i)) ((bs:num->num->X)
                      ((u:num->num) k) i))))) i` THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; GROUP_MUL; RING_ADD; ETA_AX] THEN
      MATCH_MP_TAC(ISPEC `J:B ring` ra68_tr) THEN
      EXISTS_TAC `ring_add J (((crd:num->X->num->B) ((u:num->num) k) (SND(S
          ((u:num->num) k)) (a) (group_sum (FST((S:num->X group#(A->X->X))
              ((u:num->num) k))) {i:num | i < n} (\i. SND(S ((u:num->num) k))
                  ((hs:num->B->A) ((u:num->num) k) ((x) i)) ((bs:num->num->X)
                      ((u:num->num) k) i))))) i) (((crd:num->X->num->B)
                          ((u:num->num) k) (SND(S ((u:num->num) k)) (b)
                              (group_sum (FST((S:num->X group#(A->X->X))
                                  ((u:num->num) k))) {i:num | i < n} (\i. SND(S
                                      ((u:num->num) k)) ((hs:num->B->A)
                                        ((u:num->num) k) ((x) i))
                                        ((bs:num->num->X) ((u:num->num) k)
                                        i))))) i)` THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; GROUP_MUL; RING_ADD; ETA_AX] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `js:num->B->bool`)) (concl th) &&
          can (find_term ((=) `u:num->num`)) (concl th))) THEN
        EXISTS_TAC `k:num` THEN ASM_SIMP_TAC[LE_REFL; ETA_AX];
        MATCH_MP_TAC(ISPEC `J:B ring` ra68_ad) THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; ETA_AX]];
    SUBGOAL_THEN `!k. (js:num->B->bool) ((u:num->num) k) SUBSET ideal_pow J mJ
        k`
      ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `js:num->B->bool`)) (concl th) &&
          can (find_term ((=) `u:num->num`)) (concl th))) THEN
        EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[LE_REFL];
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ra68_sep THEN
      MAP_EVERY EXISTS_TAC [`J:B ring`; `mJ:B->bool`; `n:num`] THEN
      ASM_SIMP_TAC[RING_MUL] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL]
          THEN
      MATCH_MP_TAC(ISPEC `J:B ring` ra68_tr) THEN
      EXISTS_TAC `((crd:num->X->num->B) ((u:num->num) k) (SND(S ((u:num->num)
          k)) (ring_mul R a b) (group_sum (FST((S:num->X group#(A->X->X))
              ((u:num->num) k))) {i:num | i < n} (\i. SND(S ((u:num->num) k))
                  ((hs:num->B->A) ((u:num->num) k) ((x) i)) ((bs:num->num->X)
                      ((u:num->num) k) i))))) i` THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL; ETA_AX] THEN
      MATCH_MP_TAC(ISPEC `J:B ring` ra68_tr) THEN
      EXISTS_TAC `((crd:num->X->num->B) ((u:num->num) k) (SND(S ((u:num->num)
          k)) (a) (group_sum (FST((S:num->X group#(A->X->X)) ((u:num->num) k)))
              {i:num | i < n} (\i. SND(S ((u:num->num) k)) ((hs:num->B->A)
                  ((u:num->num) k) ((RESTRICTION {i:num | i < n}
                     ((Ac:A->(num->B)->num->B) b x)) i)) ((bs:num->num->X)
                         ((u:num->num) k) i))))) i` THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; ETA_AX] THEN
      MP_TAC(ISPECL [`J:B ring`; `mJ:B->bool`; `k:num`; `R:A ring`;
          `mR:A->bool`;
        `(hs:num->B->A) ((u:num->num) k)`; `FST((S:num->X group#(A->X->X))
            ((u:num->num) k))`;
        `SND((S:num->X group#(A->X->X)) ((u:num->num) k))`; `(bs:num->num->X)
            ((u:num->num) k)`;
        `n:num`; `(js:num->B->bool) ((u:num->num) k)`; `(crd:num->X->num->B)
            ((u:num->num) k)`;
        `a:A`; `a:A`; `((crd:num->X->num->B) ((u:num->num) k) (SND(S
            ((u:num->num) k)) (b) (group_sum (FST((S:num->X group#(A->X->X))
                ((u:num->num) k))) {i:num | i < n} (\i. SND(S ((u:num->num) k))
                    ((hs:num->B->A) ((u:num->num) k) ((x) i)) ((bs:num->num->X)
                        ((u:num->num) k) i)))))`;
        `RESTRICTION {i:num | i < n} ((Ac:A->(num->B)->num->B) b x)`] ra67_q2)
            THEN
      ASM_SIMP_TAC[PAIR; ETA_AX; RING_IDEAL_IDEAL_POW; ISPEC `R:A ring` ra68_rf;
                   ISPEC `J:B ring` ra68_rf];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ra68_sep THEN
      MAP_EVERY EXISTS_TAC [`J:B ring`; `mJ:B->bool`; `n:num`] THEN
      ASM_SIMP_TAC[RING_1] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_1] THEN
      MATCH_MP_TAC(ISPEC `J:B ring` ra68_tr) THEN
      EXISTS_TAC `((crd:num->X->num->B) ((u:num->num) k) (SND(S ((u:num->num)
          k)) (ring_1 R) (group_sum (FST((S:num->X group#(A->X->X))
              ((u:num->num) k))) {i:num | i < n} (\i. SND(S ((u:num->num) k))
                  ((hs:num->B->A) ((u:num->num) k) ((x) i)) ((bs:num->num->X)
                      ((u:num->num) k) i))))) i` THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_1; ETA_AX] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `js:num->B->bool`)) (concl th) &&
        can (find_term ((=) `u:num->num`)) (concl th))) THEN
      EXISTS_TAC `k:num` THEN ASM_SIMP_TAC[LE_REFL; ETA_AX; RING_1]];
   SUBGOAL_THEN `!N q. q IN ring_carrier J ==> (hs:num->B->A) N q IN
       ring_carrier R`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `N:num` o check (fun th ->
          can (find_term ((=)
            `ring_homomorphism:(B ring#A ring)->(B->A)->bool`)) (concl th)))
                THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
            ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(SND(free_module J {i:num | i < n})) a (c:num->B) IN
          group_carrier(FST(free_module J {i:num | i < n}))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`J:B ring`; `{i:num | i < n}`] MODULE_FREE_MODULE) THEN
        REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP (prove
         (`!r (M:Y group#(Z->Y->Y)). module r M
             ==> !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                       ==> SND M a x IN group_carrier(FST M)`,
          REWRITE_TAC[FORALL_PAIR_THM; module_def; FST; SND] THEN
              MESON_TAC[]))) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC ra68_sep THEN
      MAP_EVERY EXISTS_TAC [`J:B ring`; `mJ:B->bool`; `n:num`] THEN
      ASM_SIMP_TAC[] THEN MAP_EVERY X_GEN_TAC [`i:num`; `k:num`] THEN DISCH_TAC
          THEN
      ASM_SIMP_TAC[] THEN
      ABBREV_TAC `KK = k + CARD(ring_carrier(quotient_ring (J:B ring)
          (ideal_pow J mJ k))) EXP n` THEN
      SUBGOAL_THEN `k <= KK /\
                    CARD(ring_carrier(quotient_ring (J:B ring) (ideal_pow J mJ
                        k))) EXP n <= KK`
      STRIP_ASSUME_TAC THENL [EXPAND_TAC "KK" THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(js:num->B->bool) ((u:num->num) KK) SUBSET ideal_pow J mJ k`
      ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `js:num->B->bool`)) (concl th) &&
          can (find_term ((=) `u:num->num`)) (concl th))) THEN
        EXISTS_TAC `KK:num` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(ISPEC `J:B ring` ra68_tr) THEN
      EXISTS_TAC `((crd:num->X->num->B) ((u:num->num) KK) (SND(S ((u:num->num)
          KK)) ((f:B->A) a) (group_sum (FST((S:num->X group#(A->X->X))
              ((u:num->num) KK))) {i:num | i < n} (\i. SND(S ((u:num->num) KK))
                  ((hs:num->B->A) ((u:num->num) KK) ((c) i)) ((bs:num->num->X)
                      ((u:num->num) KK) i))))) i` THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL; ETA_AX] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(SET_RULE `!s t (x:B). x IN s /\ s SUBSET t ==> x IN t`)
           THEN
        EXISTS_TAC `ideal_pow (J:B ring) mJ KK` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(ISPEC `J:B ring` ra68_tr) THEN
      EXISTS_TAC `((crd:num->X->num->B) ((u:num->num) KK) (SND(S ((u:num->num)
          KK)) ((hs:num->B->A) (u KK) a) (group_sum (FST((S:num->X
              group#(A->X->X)) ((u:num->num) KK))) {i:num | i < n} (\i. SND(S
                  ((u:num->num) KK)) ((hs:num->B->A) ((u:num->num) KK) ((c) i))
                      ((bs:num->num->X) ((u:num->num) KK) i))))) i` THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL; ETA_AX] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`J:B ring`; `mJ:B->bool`; `k:num`; `R:A ring`;
           `mR:A->bool`;
          `(hs:num->B->A) ((u:num->num) KK)`; `FST((S:num->X group#(A->X->X))
              ((u:num->num) KK))`;
          `SND((S:num->X group#(A->X->X)) ((u:num->num) KK))`;
              `(bs:num->num->X) ((u:num->num) KK)`;
          `n:num`; `(js:num->B->bool) ((u:num->num) KK)`; `(crd:num->X->num->B)
              ((u:num->num) KK)`;
          `(f:B->A) a`; `(hs:num->B->A) ((u:num->num) KK) a`; `c:num->B`;
              `c:num->B`] ra67_q2) THEN
        ASM_SIMP_TAC[PAIR; ETA_AX; RING_IDEAL_IDEAL_POW; ISPEC `J:B ring`
            ra68_rf] THEN
        ANTS_TAC THENL [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
            ASM_REWRITE_TAC[]] THEN
        MATCH_MP_TAC(SET_RULE `!s t (x:A). x IN s /\ s SUBSET t ==> x IN t`)
            THEN
        EXISTS_TAC `ideal_pow (R:A ring) mR KK` THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
            ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `js:num->B->bool`)) (concl th) &&
          can (find_term ((=) `u:num->num`)) (concl th) && is_forall (concl th)
              &&
          not (can (find_term ((=) `(SUBSET):(B->bool)->(B->bool)->bool`))
              (concl th)))) THEN
        EXISTS_TAC `KK:num` THEN ASM_SIMP_TAC[ETA_AX]]]) in
  let ra68_bas = prove
 (`!(J:B ring) n (h:B->(num->B)->num->B).
     ~(ring_1 J = ring_0 J) /\
     (!a c. a IN ring_carrier J /\ c IN group_carrier(FST(free_module J {i:num
         | i < n})) ==> h a c = (SND(free_module J {i:num | i < n})) a c)
     ==> module_basis J ((FST(free_module J {i:num | i < n})),h)
           (IMAGE (free_module_basis J {i:num | i < n}) {i:num | i < n}) /\
         FINITE(IMAGE (free_module_basis J {i:num | i < n}) {i:num | i < n}) /\
         CARD(IMAGE (free_module_basis J {i:num | i < n}) {i:num | i < n}) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`J:B ring`; `{i:num | i < n}`] CARD_IMAGE_FREE_MODULE_BASIS)
      THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; HAS_SIZE; CARD_NUMSEG_LT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module_span J ((FST(free_module J {i:num | i < n})),(h:B->(num->B)->num->B))
      (IMAGE (free_module_basis J {i:num | i < n}) {i:num | i < n}) =
    module_span J (free_module J {i:num | i < n})
      (IMAGE (free_module_basis J {i:num | i < n}) {i:num | i < n})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_EQ_SMUL THEN ASM_SIMP_TAC[FST; SND]; ALL_TAC] THEN
  MP_TAC(ISPECL [`J:B ring`; `{i:num | i < n}`] MODULE_BASIS_FREE_MODULE) THEN
  REWRITE_TAC[prove
   (`!r (M:Y group#(Z->Y->Y)) s.
       module_basis r M s <=>
       module_independent r M s /\ module_span r M s = group_carrier(FST M)`,
    REWRITE_TAC[FORALL_PAIR_THM; module_basis; FST])] THEN
  REWRITE_TAC[prove
   (`!r (M:Y group#(Z->Y->Y)) s.
       module_independent r M s <=>
       s SUBSET group_carrier(FST M) /\
       !t c. FINITE t /\ t SUBSET s /\
             (!x. x IN t ==> c x IN ring_carrier r) /\
             group_sum (FST M) t (\x. SND M (c x) x) = group_id(FST M)
             ==> !x. x IN t ==> c x = ring_0 r`,
    REWRITE_TAC[FORALL_PAIR_THM; module_independent; FST; SND])] THEN
  REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (find_term ((=) `ring_0 (J:B ring)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `group_sum (FST(free_module J {i:num | i < n})) t (\x.
      (h:B->(num->B)->num->B) (c x) x)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:num->B` THEN DISCH_TAC THEN
  BETA_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[SUBSET]) in
  let ra69_dsp = prove
 (`!(J:B ring) (R:A ring) (G:X group) (E:A->X->X) (f:B->A) (D:A) (g:A) b.
     module R (G,E) /\ (!q. q IN ring_carrier J ==> f q IN ring_carrier R) /\
     D IN ring_carrier R /\ g IN ring_carrier R /\
     module_span J (G,(\a. E (f a))) b = group_carrier G /\
     (!x. x IN b ==> ?y. y IN group_carrier G /\ E D x = E g y)
     ==> !x. x IN group_carrier G ==> ?y. y IN group_carrier G /\ E D x = E g
         y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t th))
    [MODULE_SMUL; MODULE_SMUL_ID; MODULE_SMUL_INV; MODULE_SMUL_MUL]) THEN
  SUBGOAL_THEN
   `submodule (J:B ring) (G:X group,(\a. (E:A->X->X) (f a)))
      {x | x IN group_carrier G /\
           ?y. y IN group_carrier G /\ E (D:A) x = E (g:A) y}`
  MP_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM; GROUP_ID] THEN
    BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [MESON_TAC[];
      EXISTS_TAC `group_id G:X` THEN
      ASM_SIMP_TAC[GROUP_ID];
      GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
      EXISTS_TAC `group_inv G (y:X)` THEN ASM_SIMP_TAC[GROUP_INV];
      MAP_EVERY X_GEN_TAC [`x1:X`; `x2:X`] THEN DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y1:X` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y2:X` STRIP_ASSUME_TAC)))
           THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN EXISTS_TAC `group_mul G (y1:X) y2` THEN
      ASM_SIMP_TAC[GROUP_MUL];
      MAP_EVERY X_GEN_TAC [`a:B`; `x:X`] THEN DISCH_THEN(CONJUNCTS_THEN2
       ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:X` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `(E:A->X->X) (f(a:B)) (y:X)` THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`D:A`; `(f:B->A) a`; `x:X`] (MATCH_MP MODULE_SMUL_SMUL_SYM
        (ASSUME `module (R:A ring) (G:X group,E:A->X->X)`))) THEN
      MP_TAC(ISPECL [`g:A`; `(f:B->A) a`; `y:X`] (MATCH_MP MODULE_SMUL_SMUL_SYM
        (ASSUME `module (R:A ring) (G:X group,E:A->X->X)`))) THEN
      ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `b:X->bool` o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] MODULE_SPAN_MINIMAL)) THEN
    ASM_REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]) in
  let ra69_s1 = prove
 (`!(J:B ring) mJ (R:A ring) mR n (js:num->B->bool) (hs:num->B->A)
    (S:num->X group#(A->X->X)) (bs:num->num->X) (crd:num->X->num->B)
    (u:num->num) (Ac:A->(num->B)->num->B) (D:A) (g:A) (Y:num->num->B)
    (Yc:num->num->num->B).
     ring_ideal J mJ /\ adically_complete J mJ /\
     (!k. FINITE(ring_carrier(quotient_ring J (ideal_pow J mJ k)))) /\
     local_ring R /\ maximal_ideal R mR /\
     (!N. js N SUBSET ideal_pow J mJ N) /\
     (!N. ring_homomorphism(J,R) (hs N)) /\
     (!N. module R (S N)) /\
     (!N i. i < n ==> bs N i IN group_carrier(FST(S N))) /\
     (!N y. y IN group_carrier(FST(S N))
            ==> crd N y IN group_carrier(FST(free_module J {i:num | i < n})) /\
                group_sum (FST((S:num->X group#(A->X->X)) (N))) {i:num | i < n}
                    (\i. SND(S (N)) ((hs:num->B->A) (N) ((crd N y) i))
                        ((bs:num->num->X) (N) i)) = y) /\
     (!N c. (!i. i < n ==> c i IN ring_carrier J)
            ==> (group_sum (FST((S:num->X group#(A->X->X)) (N))) {i:num | i <
                n} (\i. SND(S (N)) ((hs:num->B->A) (N) ((c) i))
                    ((bs:num->num->X) (N) i)) = group_id(FST(S N)) <=> !i. i <
                        n ==> c i IN js N)) /\
     (!k. k <= u k) /\ D IN ring_carrier R /\ g IN ring_carrier R /\
     (!x c i. x IN ring_carrier R /\ c IN group_carrier(FST(free_module J
         {i:num | i < n})) /\ i < n
              ==> Ac x c i IN ring_carrier J /\
                  !k. ring_sub J (Ac x c i) (((crd:num->X->num->B) (u k) (SND(S
                      (u k)) (x) (group_sum (FST((S:num->X group#(A->X->X)) (u
                          k))) {i:num | i < n} (\i. SND(S (u k))
                              ((hs:num->B->A) (u k) ((c) i)) ((bs:num->num->X)
                                  (u k) i))))) i) IN ideal_pow J mJ k) /\
     (!N p. p < n ==> Yc N p IN group_carrier(FST(free_module J {i:num | i <
         n}))) /\
     (!N p. p < n ==> SND(S N) D (bs N p) = SND(S N) g (group_sum
         (FST((S:num->X group#(A->X->X)) (N))) {i:num | i < n} (\i. SND(S (N))
             ((hs:num->B->A) (N) ((Yc N p) i)) ((bs:num->num->X) (N) i)))) /\
     (!p i. p < n /\ i < n
            ==> Y p i IN ring_carrier J /\
                !k. ring_sub J (Y p i) (Yc (u k) p i) IN ideal_pow J mJ k)
     ==> !p. p < n
             ==> RESTRICTION {i:num | i < n}
                   (Ac D (free_module_basis (J:B ring) {i:num | i < n} p)) =
                 RESTRICTION {i:num | i < n}
                   (Ac g (RESTRICTION {i:num | i < n} (Y p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN `N:num` (ISPECL [`J:B ring`; `R:A ring`; `(hs:num->B->A) N`;
    `FST((S:num->X group#(A->X->X)) N)`; `SND((S:num->X group#(A->X->X)) N)`;
    `(bs:num->num->X) N`; `n:num`; `(js:num->B->bool) N`;
    `(crd:num->X->num->B) N`] ra68_lv)) THEN
  ASM_REWRITE_TAC[PAIR] THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal R (mR:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!c i. c IN group_carrier(FST(free_module J {i:num | i < n})) /\
      i < n ==> (c:num->B) i IN ring_carrier J`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < n}` THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC]
        THEN
  SUBGOAL_THEN `!w:num->B i. i < n ==> RESTRICTION {i:num | i < n} w i = w i`
  ASSUME_TAC THENL [SIMP_TAC[RESTRICTION; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:num->B. (!i. i < n ==> w i IN ring_carrier J)
                  ==> RESTRICTION {i:num | i < n} w IN
                      group_carrier(FST(free_module J {i:num | i < n}))`
                          ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N x c i. x IN ring_carrier R /\ c IN
      group_carrier(FST(free_module J {i:num | i < n})) /\ i < n
                ==> ((crd:num->X->num->B) (N) (SND(S (N)) (x) (group_sum
                    (FST((S:num->X group#(A->X->X)) (N))) {i:num | i < n} (\i.
                        SND(S (N)) ((hs:num->B->A) (N) ((c) i))
                            ((bs:num->num->X) (N) i))))) i IN ring_carrier J`
                                ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. p < n ==> free_module_basis (J:B ring) {i:num | i < n} p IN
      group_carrier(FST(free_module J {i:num | i < n}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!N p. p < n
                  ==> group_sum (FST((S:num->X group#(A->X->X)) (N))) {i:num |
                      i < n} (\i. SND(S (N)) ((hs:num->B->A) (N)
                          ((free_module_basis (J:B ring) {i:num | i < n} p) i))
                              ((bs:num->num->X) (N) i)) = bs N p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`J:B ring`; `{i:num | i < n}`;
      `FST((S:num->X group#(A->X->X)) N)`;
      `\a:B. SND((S:num->X group#(A->X->X)) N) ((hs:num->B->A) N a)`;
      `(bs:num->num->X) N`; `p:num`] GROUP_SUM_FREE_MODULE_BASIS) THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:A ring` THEN
      ASM_REWRITE_TAC[PAIR; ETA_AX];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. (js:num->B->bool) ((u:num->num) k) SUBSET ideal_pow J mJ k`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ideal_pow J (mJ:B->bool) ((u:num->num) k)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p i k. p < n /\ i < n
            ==> ring_sub J ((Yc:num->num->num->B) ((u:num->num) k) p i)
                  (RESTRICTION {i:num | i < n} ((Y:num->num->B) p) i) IN
                ideal_pow J mJ k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(ISPEC `J:B ring` ra68_sy) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. p < n ==> RESTRICTION {i:num | i < n} ((Y:num->num->B) p)
      IN group_carrier(FST(free_module J {i:num | i < n}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N x p i. x IN ring_carrier R /\ p < n /\ i < n
      ==> ((crd:num->X->num->B) (N) (SND(S (N)) (x) (group_sum (FST((S:num->X
          group#(A->X->X)) (N))) {i:num | i < n} (\i. SND(S (N))
              ((hs:num->B->A) (N) ((RESTRICTION {i:num | i < n}
                  ((Y:num->num->B) p)) i)) ((bs:num->num->X) (N) i))))) i IN
          ring_carrier J` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC ra68_sep THEN
  MAP_EVERY EXISTS_TAC [`J:B ring`; `mJ:B->bool`; `n:num`] THEN
  ASM_SIMP_TAC[] THEN MAP_EVERY X_GEN_TAC [`i:num`; `k:num`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(ISPEC `J:B ring` ra68_tr) THEN
  EXISTS_TAC `((crd:num->X->num->B) ((u:num->num) k) (SND(S ((u:num->num) k))
      (g) (group_sum (FST((S:num->X group#(A->X->X)) ((u:num->num) k))) {i:num
          | i < n} (\i. SND(S ((u:num->num) k)) ((hs:num->B->A) ((u:num->num)
              k) (((Yc:num->num->num->B) ((u:num->num) k) p) i))
                  ((bs:num->num->X) ((u:num->num) k) i))))) i` THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; ETA_AX] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `((crd:num->X->num->B) ((u:num->num) k) (SND(S ((u:num->num)
       k)) (D) (group_sum (FST((S:num->X group#(A->X->X)) ((u:num->num) k)))
           {i:num | i < n} (\i. SND(S ((u:num->num) k)) ((hs:num->B->A)
               ((u:num->num) k) ((free_module_basis (J:B ring) {i:num | i < n}
                   p) i)) ((bs:num->num->X) ((u:num->num) k) i))))) =
                     ((crd:num->X->num->B) ((u:num->num) k) (SND(S
                         ((u:num->num) k)) (g) (group_sum (FST((S:num->X
                             group#(A->X->X)) ((u:num->num) k))) {i:num | i <
                                 n} (\i. SND(S ((u:num->num) k))
                                     ((hs:num->B->A) ((u:num->num) k)
                                        (((Yc:num->num->num->B) ((u:num->num)
                                        k) p) i)) ((bs:num->num->X)
                                        ((u:num->num) k) i)))))`
        (fun th -> REWRITE_TAC[GSYM th]) THENL
        [ASM_SIMP_TAC[];
         FIRST_ASSUM(MP_TAC o SPECL [`D:A`;
           `free_module_basis (J:B ring) {i:num | i < n} p`; `i:num`] o
           check (fun th -> is_forall(concl th) &&
             can (find_term ((=) `Ac:A->(num->B)->num->B`)) (concl th))) THEN
         ANTS_TAC THENL
          [ASM_SIMP_TAC[];
           DISCH_THEN(MP_TAC o SPEC `k:num` o CONJUNCT2) THEN REWRITE_TAC[]]];
    MATCH_MP_TAC(ISPEC `J:B ring` ra68_tr) THEN
    EXISTS_TAC `((crd:num->X->num->B) ((u:num->num) k) (SND(S ((u:num->num) k))
        (g) (group_sum (FST((S:num->X group#(A->X->X)) ((u:num->num) k)))
            {i:num | i < n} (\i. SND(S ((u:num->num) k)) ((hs:num->B->A)
                ((u:num->num) k) ((RESTRICTION {i:num | i < n}
                  ((Y:num->num->B) p)) i)) ((bs:num->num->X) ((u:num->num) k)
                      i))))) i` THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; ETA_AX] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`J:B ring`; `mJ:B->bool`; `k:num`; `R:A ring`;
         `mR:A->bool`;
        `(hs:num->B->A) ((u:num->num) k)`;
        `FST((S:num->X group#(A->X->X)) ((u:num->num) k))`;
        `SND((S:num->X group#(A->X->X)) ((u:num->num) k))`;
        `(bs:num->num->X) ((u:num->num) k)`;
        `n:num`; `(js:num->B->bool) ((u:num->num) k)`;
        `(crd:num->X->num->B) ((u:num->num) k)`;
        `g:A`; `g:A`; `(Yc:num->num->num->B) ((u:num->num) k) p`;
        `RESTRICTION {i:num | i < n} ((Y:num->num->B) p)`] ra67_q2) THEN
      ASM_SIMP_TAC[PAIR; ETA_AX; RING_IDEAL_IDEAL_POW; ISPEC `R:A ring` ra68_rf;
                   ISPEC `J:B ring` ra68_rf];
      MATCH_MP_TAC(ISPEC `J:B ring` ra68_sy) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]]]) in
  let ra69_asm = prove
 (`!(J:B ring) mJ (R:A ring) mR n (js:num->B->bool) (hs:num->B->A)
    (S:num->X group#(A->X->X)) (bs:num->num->X) (crd:num->X->num->B)
    (Yc:num->num->num->B) (D:A) (g:A).
     ring_ideal J mJ /\ adically_complete J mJ /\
     (!k. FINITE(ring_carrier(quotient_ring J (ideal_pow J mJ k)))) /\
     ~(ring_1 J = ring_0 J) /\
     local_ring R /\ maximal_ideal R mR /\ adically_complete R mR /\
     (!k. FINITE(ring_carrier(quotient_ring R (ideal_pow R mR k)))) /\
     D IN ring_carrier R /\ g IN ring_carrier R /\
     (!N. js N SUBSET ideal_pow J mJ N) /\
     (!N. ring_homomorphism(J,R) (hs N)) /\
     (!N q. q IN mJ ==> hs N q IN mR) /\
     (!N. module R (S N)) /\
     (!N i. i < n ==> bs N i IN group_carrier(FST(S N))) /\
     (!N y. y IN group_carrier(FST(S N))
            ==> crd N y IN group_carrier(FST(free_module J {i:num | i < n})) /\
                group_sum (FST((S:num->X group#(A->X->X)) (N))) {i:num | i < n}
                    (\i. SND(S (N)) ((hs:num->B->A) (N) ((crd N y) i))
                        ((bs:num->num->X) (N) i)) = y) /\
     (!N c. (!i. i < n ==> c i IN ring_carrier J)
            ==> (group_sum (FST((S:num->X group#(A->X->X)) (N))) {i:num | i <
                n} (\i. SND(S (N)) ((hs:num->B->A) (N) ((c) i))
                    ((bs:num->num->X) (N) i)) = group_id(FST(S N)) <=> !i. i <
                        n ==> c i IN js N)) /\
     (!N p. p < n ==> Yc N p IN group_carrier(FST(free_module J {i:num | i <
         n}))) /\
     (!N p. p < n ==> SND(S N) D (bs N p) = SND(S N) g (group_sum
         (FST((S:num->X group#(A->X->X)) (N))) {i:num | i < n} (\i. SND(S (N))
             ((hs:num->B->A) (N) ((Yc N p) i)) ((bs:num->num->X) (N) i))))
     ==> ?f G (e:A->(num->B)->(num->B)) b.
           ring_homomorphism(J,R) f /\ (!q. q IN mJ ==> f q IN mR) /\
           module R (G,e) /\ module_basis J (G,\a. e (f a)) b /\
           FINITE b /\ CARD b = n /\
           !x. x IN group_carrier G ==> ?y. y IN group_carrier G /\ e D x = e g
               y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal R (mR:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(GEN `N:num` (ISPECL [`J:B ring`; `R:A ring`; `(hs:num->B->A) N`;
    `FST((S:num->X group#(A->X->X)) N)`; `SND((S:num->X group#(A->X->X)) N)`;
    `(bs:num->num->X) N`; `n:num`; `(js:num->B->bool) N`;
    `(crd:num->X->num->B) N`] ra68_lv)) THEN
  ASM_REWRITE_TAC[PAIR] THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c i. c IN group_carrier(FST(free_module J {i:num | i < n})) /\
      i < n ==> (c:num->B) i IN ring_carrier J`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < n}` THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC]
        THEN
  SUBGOAL_THEN `!N x c i. x IN ring_carrier R /\ c IN
      group_carrier(FST(free_module J {i:num | i < n})) /\ i < n
                ==> ((crd:num->X->num->B) (N) (SND(S (N)) (x) (group_sum
                    (FST((S:num->X group#(A->X->X)) (N))) {i:num | i < n} (\i.
                        SND(S (N)) ((hs:num->B->A) (N) ((c) i))
                            ((bs:num->num->X) (N) i))))) i IN ring_carrier J`
                                ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`J:B ring`; `mJ:B->bool`; `R:A ring`; `mR:A->bool`; `n:num`;
    `js:num->B->bool`; `hs:num->B->A`; `S:num->X group#(A->X->X)`;
    `bs:num->num->X`; `crd:num->X->num->B`; `Yc:num->num->num->B`] ra67_seq)
        THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`J:B ring`; `mJ:B->bool`; `R:A ring`; `mR:A->bool`;
    `\k. (hs:num->B->A) ((u:num->num) k)`] ra68_fl) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!q. q IN ring_carrier J ==> (f:B->A) q IN ring_carrier R`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
       THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?Ac:A->(num->B)->num->B.
      !x c i. x IN ring_carrier R /\ c IN group_carrier(FST(free_module J
          {i:num | i < n})) /\ i < n
              ==> Ac x c i IN ring_carrier J /\
                  !k. ring_sub J (Ac x c i) (((crd:num->X->num->B)
                      ((u:num->num) k) (SND(S ((u:num->num) k)) (x) (group_sum
                          (FST((S:num->X group#(A->X->X)) ((u:num->num) k)))
                              {i:num | i < n} (\i. SND(S ((u:num->num) k))
                                  ((hs:num->B->A) ((u:num->num) k) ((c) i))
                                      ((bs:num->num->X) ((u:num->num) k) i)))))
                                        i) IN
                      ideal_pow J mJ k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`J:B ring`; `mJ:B->bool`;
      `{e | FST e IN ring_carrier R /\ FST(SND e) IN
          group_carrier(FST(free_module J {i:num | i < n})) /\ SND(SND e) < n}
       :A#(num->B)#num->bool`;
      `\k (e:A#(num->B)#num).
         ((crd:num->X->num->B) ((u:num->num) k) (SND(S ((u:num->num) k)) (FST
             e) (group_sum (FST((S:num->X group#(A->X->X)) ((u:num->num) k)))
                 {i:num | i < n} (\i. SND(S ((u:num->num) k)) ((hs:num->B->A)
                     ((u:num->num) k) ((FST(SND e)) i)) ((bs:num->num->X)
                         ((u:num->num) k) i))))) (SND(SND e))`] ra68_cl) THEN
    REWRITE_TAC[IN_ELIM_THM; FORALL_PAIR_THM] THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `z:A#(num->B)#num->B`) THEN
    EXISTS_TAC `\x c i. (z:A#(num->B)#num->B) (x,c,i)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Y:num->num->B.
      !p i. p < n /\ i < n
            ==> Y p i IN ring_carrier J /\
                !k. ring_sub J (Y p i) (Yc ((u:num->num) k) p i) IN
                    ideal_pow J mJ k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`J:B ring`; `mJ:B->bool`;
      `{e | FST e < n /\ SND e < n}:num#num->bool`;
      `\k (e:num#num). (Yc:num->num->num->B) ((u:num->num) k) (FST e) (SND e)`]
      ra68_cl) THEN
    REWRITE_TAC[IN_ELIM_THM; FORALL_PAIR_THM] THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `w:num#num->B`) THEN
    EXISTS_TAC `\p i. (w:num#num->B) (p,i)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:B ring`; `mJ:B->bool`; `R:A ring`; `mR:A->bool`; `n:num`;
    `js:num->B->bool`; `hs:num->B->A`; `S:num->X group#(A->X->X)`;
    `bs:num->num->X`; `crd:num->X->num->B`; `u:num->num`; `f:B->A`;
    `Ac:A->(num->B)->num->B`] ra68_mod) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`J:B ring`; `n:num`;
    `\a c. RESTRICTION {i:num | i < n} ((Ac:A->(num->B)->num->B) ((f:B->A) a)
        c)`]
    ra68_bas) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`J:B ring`; `mJ:B->bool`; `R:A ring`; `mR:A->bool`; `n:num`;
    `js:num->B->bool`; `hs:num->B->A`; `S:num->X group#(A->X->X)`;
    `bs:num->num->X`; `crd:num->X->num->B`; `u:num->num`;
    `Ac:A->(num->B)->num->B`; `D:A`; `g:A`; `Y:num->num->B`;
    `Yc:num->num->num->B`] ra69_s1) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`J:B ring`; `R:A ring`;
    `FST(free_module (J:B ring) {i:num | i < n})`;
    `\x c. RESTRICTION {i:num | i < n} ((Ac:A->(num->B)->num->B) x c)`;
    `f:B->A`; `D:A`; `g:A`;
    `IMAGE (free_module_basis (J:B ring) {i:num | i < n}) {i:num | i < n}`]
    ra69_dsp) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN BETA_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[module_basis]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
    DISCH_TAC THEN
    EXISTS_TAC `RESTRICTION {i:num | i < n} ((Y:num->num->B) p)` THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`f:B->A`; `FST(free_module (J:B ring) {i:num | i < n})`;
    `\x c. RESTRICTION {i:num | i < n} ((Ac:A->(num->B)->num->B) x c)`;
    `IMAGE (free_module_basis (J:B ring) {i:num | i < n}) {i:num | i < n}`] THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN ASM_REWRITE_TAC[]) in
  prove
 (`!(O:L ring) mO (R:A ring) mR r n (js:num->((num->num)->L)->bool)
   (hs:num->((num->num)->L)->A) (S:num->X group#(A->X->X)) (bs:num->num->X)
   (D:A) (g:A).
        local_ring O /\ noetherian_ring O /\ maximal_ideal O mO /\
        adically_complete O mO /\ FINITE(ring_carrier(quotient_ring O mO)) /\
        local_ring R /\ noetherian_ring R /\ maximal_ideal R mR /\
        adically_complete R mR /\ FINITE(ring_carrier(quotient_ring R mR)) /\
        D IN ring_carrier R /\ g IN ring_carrier R /\
        (!N. ring_ideal (powser_ring O {i:num | i < r}) (js N) /\
             js N SUBSET
             ideal_pow (powser_ring O {i:num | i < r})
               {q | q IN ring_carrier(powser_ring O {i:num | i < r}) /\
                    q monomial_1 IN mO} N) /\
        (!N. ring_homomorphism(powser_ring O {i:num | i < r},R) (hs N)) /\
        (!N q. q IN ring_carrier(powser_ring O {i:num | i < r}) /\
               q monomial_1 IN mO
               ==> hs N q IN mR) /\
        (!N. module R (S N)) /\
        (!N i. i < n ==> bs N i IN group_carrier(FST(S N))) /\
        (!N x. x IN group_carrier(FST(S N))
               ==> ?c. (!i. i < n
                            ==> c i IN ring_carrier
                                  (powser_ring O {i:num | i < r})) /\
                       x = group_sum (FST(S N)) {i:num | i < n}
                             (\i. SND(S N) (hs N (c i)) (bs N i))) /\
        (!N c. (!i. i < n
                    ==> c i IN ring_carrier(powser_ring O {i:num | i < r}))
               ==> (group_sum (FST(S N)) {i:num | i < n}
                      (\i. SND(S N) (hs N (c i)) (bs N i)) =
                    group_id(FST(S N)) <=>
                    !i. i < n ==> c i IN js N)) /\
        (!N x. x IN group_carrier(FST(S N))
               ==> ?y. y IN group_carrier(FST(S N)) /\
                       SND(S N) D x = SND(S N) g y)
        ==> ?f G (e:A->(num->(num->num)->L)->(num->(num->num)->L)) b.
              ring_homomorphism(powser_ring O {i:num | i < r},R) f /\
              (!q. q IN ring_carrier(powser_ring O {i:num | i < r}) /\
                   q monomial_1 IN mO
                   ==> f q IN mR) /\
              module R (G,e) /\
              module_basis (powser_ring O {i:num | i < r}) (G,\a. e (f a)) b /\
              FINITE b /\ CARD b = n /\
              !x. x IN group_carrier G
                  ==> ?y. y IN group_carrier G /\ e D x = e g y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:L ring`; `mO:L->bool`; `{i:num | i < r}`]
    POWSER_RING_COMPLETE_LOCAL_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?crd:num->X->num->((num->num)->L).
      !N y. y IN group_carrier(FST((S:num->X group#(A->X->X)) N))
            ==> crd N y IN group_carrier(FST(free_module
                  (powser_ring (O:L ring) {i:num | i < r}) {i:num | i < n})) /\
                group_sum (FST(S N)) {i:num | i < n}
                  (\i. SND(S N) ((hs:num->((num->num)->L)->A) N (crd N y i))
                         ((bs:num->num->X) N i)) = y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    MAP_EVERY X_GEN_TAC [`N:num`; `y:X`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`N:num`; `y:X`] o check (fun th ->
      is_forall(concl th) && can (find_term is_exists) (concl th) &&
      not(can (find_term ((=) `D:A`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->((num->num)->L)` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION {i:num | i < n} (c:num->((num->num)->L))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `y:X`)) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?yD:num->X->X.
      !N x. x IN group_carrier(FST((S:num->X group#(A->X->X)) N))
            ==> yD N x IN group_carrier(FST(S N)) /\
                SND(S N) (D:A) x = SND(S N) (g:A) (yD N x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (O:L ring) {i:num | i < r}`;
    `{q | q IN ring_carrier(powser_ring (O:L ring) {i:num | i < r}) /\
          q monomial_1 IN mO}`;
    `R:A ring`; `mR:A->bool`; `n:num`; `js:num->((num->num)->L)->bool`;
    `hs:num->((num->num)->L)->A`; `S:num->X group#(A->X->X)`;
    `bs:num->num->X`; `crd:num->X->num->((num->num)->L)`;
    `\N p. (crd:num->X->num->((num->num)->L)) N
             ((yD:num->X->X) N ((bs:num->num->X) N p))`;
    `D:A`; `g:A`] ra69_asm) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; FINITE_QUOTIENT_RING_IDEAL_POW;
                 GSYM TRIVIAL_RING_10; LOCAL_IMP_NONTRIVIAL_RING; IN_ELIM_THM];
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;
