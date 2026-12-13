(* ========================================================================= *)
(* Hecke eigenclasses over fields of characteristic zero.                    *)
(* Let M be nonzero, let S contain every prime divisor of M and assume the   *)
(* genus bound gamma0_genus_formula_le_dim_s2 M.                             *)
(* A nonzero parabolic eigenvector z over a field F of characteristic zero   *)
(* gives a ring homomorphism chi from the Gamma0 Hecke algebra to F with     *)
(* chi(T_l) = a l; for every field K of characteristic zero and every ring   *)
(* homomorphism psi with the same kernel as chi there is a nonzero parabolic *)
(* eigenvector over K with eigenvalues psi(T_l). The proof writes z in the   *)
(* cast of an integral basis of the parabolic homs, moves the linear eigen   *)
(* equations through the common kernel and recombines the coordinates over   *)
(* K. The clause on the U_q operators (primes dividing the level) is         *)
(* vacuous here, since S holds every such prime, and is left out.            *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "Library/representations.ml";;
needs "FLT/cohheckemf.ml";;
needs "FLT/cohparabolicbasis.ml";;

let COHCARRIER_HECKE_EIGENCLASS_RINGHOM_OF_KER_EQ =
  let QPI_LINCOMB = prove
   (`!(r:C ring) (s:J->bool) p q (f:J->C) g w.
        FINITE s /\ p IN ring_carrier r /\ q IN ring_carrier r /\
        (!i. i IN s ==> f i IN ring_carrier r /\ g i IN ring_carrier r /\
                        w i IN ring_carrier r)
        ==> ring_sum r s (\i. ring_mul r (ring_sub r (ring_mul r p (f i))
                                                   (ring_mul r q (g i))) (w i))
                                                       =
            ring_sub r (ring_mul r p (ring_sum r s (\i. ring_mul r (f i) (w
                i))))
                       (ring_mul r q (ring_sum r s (\i. ring_mul r (g i) (w
                           i))))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[TAUT `(a ==> b /\ c) <=> (a ==> b) /\ (a ==> c)`;
                FORALL_AND_THM] THEN
    STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r s (\i. ring_sub r (ring_mul r p (ring_mul r ((f:J->C) i) (w
         i)))
                                   (ring_mul r q (ring_mul r (g i) (w i))))`
                                       THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:C ring`; `p:C`; `q:C`; `(f:J->C) i`; `(g:J->C) i`;
                     `(w:J->C) i`]
       (RING_RULE `!r p q u v z:C.
         ring_mul r (ring_sub r (ring_mul r p u) (ring_mul r q v)) z =
         ring_sub r (ring_mul r p (ring_mul r u z))
                    (ring_mul r q (ring_mul r v z))`)) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`r:C ring`;
                     `\i. ring_mul r p (ring_mul r ((f:J->C) i) (w i))`;
                     `\i. ring_mul r q (ring_mul r ((g:J->C) i) (w i))`;
                     `s:J->bool`] RING_SUM_SUB) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(K ALL_TAC) THEN
      ASM_SIMP_TAC[RING_SUM_LMUL; RING_MUL]]) in
  let QPI_LINEQ_TRANSFER = prove
   (`!(ix:J->bool). FINITE ix
     ==> !(rr:T ring) (rf:A ring) (kf:B ring) (chi:T->A) (psi:T->B)
          (eqs:(J->T)->bool) (x:J->A).
          integral_domain rf /\ field kf /\
          ring_homomorphism(rr,rf) chi /\ ring_homomorphism(rr,kf) psi /\
          (!t. t IN ring_carrier rr
               ==> (chi t = ring_0 rf <=> psi t = ring_0 kf)) /\
          (!c i. c IN eqs /\ i IN ix ==> c i IN ring_carrier rr) /\
          (!i. i IN ix ==> x i IN ring_carrier rf) /\
          (?i. i IN ix /\ ~(x i = ring_0 rf)) /\
          (!c. c IN eqs
               ==> ring_sum rf ix (\i. ring_mul rf (chi(c i)) (x i)) =
                   ring_0 rf)
          ==> ?y. (!i. i IN ix ==> y i IN ring_carrier kf) /\
                  (?i. i IN ix /\ ~(y i = ring_0 kf)) /\
                  (!c. c IN eqs
                       ==> ring_sum kf ix (\i. ring_mul kf (psi(c i)) (y i)) =
                           ring_0 kf)`,
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`u:J`; `s:J->bool`] THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "same") (CONJUNCTS_THEN2 (LABEL_TAC "cin")
     (CONJUNCTS_THEN2 (LABEL_TAC "xin") (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `i0:J` STRIP_ASSUME_TAC) (LABEL_TAC "xeq"))))))))) THEN
    SUBGOAL_THEN
     `(!t. t IN ring_carrier rr ==> (chi:T->A) t IN ring_carrier rf) /\
      (!t. t IN ring_carrier rr ==> (psi:T->B) t IN ring_carrier kf)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
         THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!a b. a IN ring_carrier rr /\ b IN ring_carrier rr
             ==> (chi:T->A)(ring_sub rr a b) = ring_sub rf (chi a) (chi b) /\
                 chi(ring_mul rr a b) = ring_mul rf (chi a) (chi b)) /\
      (!a b. a IN ring_carrier rr /\ b IN ring_carrier rr
             ==> (psi:T->B)(ring_sub rr a b) = ring_sub kf (psi a) (psi b) /\
                 psi(ring_mul rr a b) = ring_mul kf (psi a) (psi b))`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!c:J->T. c IN eqs ==> c u IN ring_carrier rr) /\
      (!(c:J->T) i. c IN eqs /\ i IN s ==> c i IN ring_carrier rr) /\
      (x:J->A) u IN ring_carrier rf /\
      (!i. i IN s ==> (x:J->A) i IN ring_carrier rf)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!(p:J->B) a (y:J->B).
        a IN ring_carrier kf /\ p u IN ring_carrier kf
        ==> ring_sum kf (u INSERT s)
              (\i. ring_mul kf (p i) (if i = u then a else y i)) =
            ring_add kf (ring_mul kf (p u) a)
                     (ring_sum kf s (\i. ring_mul kf (p i) (y i)))`
    (LABEL_TAC "insy") THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:J` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:J->T. c IN eqs
               ==> ring_add rf (ring_mul rf ((chi:T->A)(c u)) ((x:J->A) u))
                     (ring_sum rf s (\i. ring_mul rf (chi(c i)) (x i))) =
                   ring_0 rf`
    (LABEL_TAC "xe") THENL
     [X_GEN_TAC `c:J->T` THEN DISCH_TAC THEN
      REMOVE_THEN "xeq" (MP_TAC o SPEC `c:J->T`) THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL];
      ALL_TAC] THEN
    ASM_CASES_TAC `?c0:J->T. c0 IN eqs /\ ~((chi:T->A)(c0 u) = ring_0 rf)` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `c0:J->T` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `~((psi:T->B)((c0:J->T) u) = ring_0 kf)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "ih" (MP_TAC o SPECL
       [`rr:T ring`; `rf:A ring`; `kf:B ring`; `chi:T->A`; `psi:T->B`;
        `IMAGE (\(c:J->T) (i:J). ring_sub rr (ring_mul rr (c0 u) (c i))
                                           (ring_mul rr (c u) (c0 i))) eqs`;
        `x:J->A`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
          REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_MUL];
          REWRITE_TAC[MESON[] `(?i:J. i IN s /\ ~(x i = z:A)) <=>
                               ~(!i. i IN s ==> x i = z)`] THEN
          DISCH_TAC THEN
          SUBGOAL_THEN `ring_sum rf s (\i. ring_mul rf ((chi:T->A)((c0:J->T) i))
                                         ((x:J->A) i)) = ring_0 rf`
          ASSUME_TAC THENL
           [MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[RING_MUL_RZERO];
            ALL_TAC] THEN
          SUBGOAL_THEN `(x:J->A) u = ring_0 rf` ASSUME_TAC THENL
           [REMOVE_THEN "xe" (MP_TAC o SPEC `c0:J->T`) THEN ASM_REWRITE_TAC[]
               THEN
            SUBGOAL_THEN `(chi:T->A)((c0:J->T) u) IN ring_carrier rf`
            ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
            ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0];
            ASM_MESON_TAC[IN_INSERT]];
          REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `c:J->T` THEN
          DISCH_TAC THEN
          TRANS_TAC EQ_TRANS
           `ring_sum rf s (\i. ring_mul rf
              (ring_sub rf (ring_mul rf ((chi:T->A)((c0:J->T) u)) (chi((c:J->T)
                  i)))
                           (ring_mul rf (chi(c u)) (chi(c0 i)))) ((x:J->A) i))`
                               THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
            ASM_SIMP_TAC[RING_MUL];
            ALL_TAC] THEN
          MP_TAC(ISPECL [`rf:A ring`; `s:J->bool`; `(chi:T->A)((c0:J->T) u)`;
                         `(chi:T->A)((c:J->T) u)`; `\i:J. (chi:T->A)((c:J->T)
                             i)`;
                         `\i:J. (chi:T->A)((c0:J->T) i)`; `x:J->A`]
                             QPI_LINCOMB) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o BETA_RULE)]
              THEN
          MATCH_MP_TAC(RING_RULE
           `!r a b xu sc s0:A.
              a IN ring_carrier r /\ b IN ring_carrier r /\
              xu IN ring_carrier r /\ sc IN ring_carrier r /\
              s0 IN ring_carrier r /\
              ring_add r (ring_mul r a xu) s0 = ring_0 r /\
              ring_add r (ring_mul r b xu) sc = ring_0 r
              ==> ring_sub r (ring_mul r a sc) (ring_mul r b s0) = ring_0 r`)
                  THEN
          EXISTS_TAC `(x:J->A) u` THEN ASM_SIMP_TAC[RING_SUM]];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:J->B` (CONJUNCTS_THEN2 (LABEL_TAC "yin")
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `j:J` STRIP_ASSUME_TAC)
                         (LABEL_TAC "yeq")))) THEN
      ABBREV_TAC `t0 = ring_sum kf s (\i. ring_mul kf ((psi:T->B)((c0:J->T) i))
                                            ((y:J->B) i))` THEN
      SUBGOAL_THEN `(t0:B) IN ring_carrier kf` ASSUME_TAC THENL
       [EXPAND_TAC "t0" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
      SUBGOAL_THEN `(psi:T->B)((c0:J->T) u) IN ring_carrier kf` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv kf ((psi:T->B)((c0:J->T) u)) IN ring_carrier kf`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_neg kf (ring_mul kf (ring_inv kf ((psi:T->B)((c0:J->T)
          u)))
                      t0) IN ring_carrier kf`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
      EXISTS_TAC `\i:J. if i = u
                        then ring_neg kf (ring_mul kf
                               (ring_inv kf ((psi:T->B)((c0:J->T) u))) t0)
                        else (y:J->B) i` THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `i:J` THEN REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN ASM_SIMP_TAC[];
        EXISTS_TAC `j:J` THEN ASM_REWRITE_TAC[IN_INSERT] THEN
        COND_CASES_TAC THEN ASM_MESON_TAC[];
        X_GEN_TAC `c:J->T` THEN DISCH_TAC THEN
        USE_THEN "yeq" (MP_TAC o SPEC
         `\i:J. ring_sub rr (ring_mul rr ((c0:J->T) u) ((c:J->T) i))
                            (ring_mul rr (c u) (c0 i))`) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `c:J->T` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `ring_sum kf s (\i. ring_mul kf ((psi:T->B)(ring_sub rr
             (ring_mul rr ((c0:J->T) u) ((c:J->T) i)) (ring_mul rr (c u) (c0
                 i))))
             ((y:J->B) i)) =
          ring_sub kf (ring_mul kf (psi(c0 u))
                         (ring_sum kf s (\i. ring_mul kf (psi(c i)) (y i))))
                      (ring_mul kf (psi(c u)) t0)`
        SUBST1_TAC THENL
         [EXPAND_TAC "t0" THEN
          TRANS_TAC EQ_TRANS
           `ring_sum kf s (\i. ring_mul kf
              (ring_sub kf (ring_mul kf ((psi:T->B)((c0:J->T) u)) (psi((c:J->T)
                  i)))
                           (ring_mul kf (psi(c u)) (psi(c0 i)))) ((y:J->B) i))`
                               THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
            ASM_SIMP_TAC[RING_MUL];
            MP_TAC(ISPECL [`kf:B ring`; `s:J->bool`; `(psi:T->B)((c0:J->T) u)`;
                           `(psi:T->B)((c:J->T) u)`; `\i:J. (psi:T->B)((c:J->T)
                               i)`;
                           `\i:J. (psi:T->B)((c0:J->T) i)`; `y:J->B`]
                               QPI_LINCOMB) THEN
            ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o
                BETA_RULE)]];
          ALL_TAC] THEN
        DISCH_TAC THEN
        USE_THEN "insy" (MP_TAC o BETA_RULE o ISPECL
         [`\i:J. (psi:T->B)((c:J->T) i)`;
          `ring_neg kf (ring_mul kf (ring_inv kf ((psi:T->B)((c0:J->T) u)))
              t0)`;
          `y:J->B`]) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC(RING_RULE
         `!r p0 pc tc t0 v:B.
            p0 IN ring_carrier r /\ pc IN ring_carrier r /\
            tc IN ring_carrier r /\ t0 IN ring_carrier r /\
            v IN ring_carrier r /\ ring_mul r v p0 = ring_1 r /\
            ring_sub r (ring_mul r p0 tc) (ring_mul r pc t0) = ring_0 r
            ==> ring_add r (ring_mul r pc (ring_neg r (ring_mul r v t0))) tc =
                ring_0 r`) THEN
        EXISTS_TAC `(psi:T->B)((c0:J->T) u)` THEN
        ASM_SIMP_TAC[RING_SUM; RING_INV; FIELD_MUL_LINV]];
      EXISTS_TAC `\i:J. if i = u then ring_1 (kf:B ring) else ring_0 kf` THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0;
           RING_1];
        EXISTS_TAC `u:J` THEN ASM_SIMP_TAC[IN_INSERT; FIELD_NONTRIVIAL];
        X_GEN_TAC `c:J->T` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(psi:T->B)((c:J->T) u) = ring_0 kf` ASSUME_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        USE_THEN "insy" (MP_TAC o BETA_RULE o ISPECL
         [`\i:J. (psi:T->B)((c:J->T) i)`; `ring_1 kf:B`; `\i:J. ring_0 kf:B`])
             THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_0; RING_1]; DISCH_THEN SUBST1_TAC]
            THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_1; RING_ADD_LZERO; RING_SUM] THEN
        MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[RING_MUL_RZERO]]]) in
  let QPI_EVAL = prove
   (`!(k:A ring) (G:K->bool) (P:(K->A)->bool) (s:num->bool) (c:num->A)
      (h:num->K->A).
       P subgroup_of product_group G (\g. ring_additive_group k) /\ FINITE s /\
       (!a f. a IN ring_carrier k /\ f IN P
              ==> RESTRICTION G (\i. ring_mul k a (f i)) IN P) /\
       (!i. i IN s ==> c i IN ring_carrier k /\ h i IN P)
       ==> group_sum (subgroup_generated (FST(product_module G (\g. ring_module
           k)))
                      P) s
             (\i. SND(product_module G (\g. ring_module k)) (c i) (h i)) =
           RESTRICTION G (\g. ring_sum k s (\i. ring_mul k (c i) (h i g)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[product_module; ring_module] THEN
    REWRITE_TAC[TAUT `(a ==> b /\ c) <=> (a ==> b) /\ (a ==> c)`;
                FORALL_AND_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`product_group G (\g:K. ring_additive_group (k:A ring))`;
                   `P:(K->A)->bool`; `s:num->bool`;
                   `\i. RESTRICTION G (\j:K. ring_mul k ((c:num->A) i)
                                                  ((h:num->K->A) i j))`]
                  GROUP_SUM_SUBGROUP_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_PRODUCT_GROUP; ABELIAN_RING_ADDITIVE_GROUP] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[ETA_AX];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:K` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN `group_homomorphism
                     (product_group G (\g:K. ring_additive_group (k:A ring)),
                      ring_additive_group k) (\x:K->A. x g)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`\g:K. ring_additive_group (k:A ring)`; `G:K->bool`;
                       `g:K`] GROUP_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`product_group G (\g:K. ring_additive_group (k:A ring))`;
                     `ring_additive_group (k:A ring)`; `\x:K->A. x g`;
                     `s:num->bool`;
                     `\i. RESTRICTION G (\j:K. ring_mul k ((c:num->A) i)
                                                    ((h:num->K->A) i j))`]
        GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[ABELIAN_PRODUCT_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
                   FINITE_RESTRICT; o_DEF; RESTRICTION;
                   GROUP_SUM_RING_ADDITIVE_GROUP] THEN
      ANTS_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `RESTRICTION G (\j:K. ring_mul k ((c:num->A) i)
                                          ((h:num->K->A) i j)) IN P`
        MP_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN MESON_TAC[];
        SIMP_TAC[]];
      MP_TAC(ISPECL [`product_group G (\g:K. ring_additive_group (k:A ring))`;
                     `s:num->bool`;
                     `\i. RESTRICTION G (\j:K. ring_mul k ((c:num->A) i)
                                                    ((h:num->K->A) i j))`]
        GROUP_SUM) THEN
      REWRITE_TAC[PRODUCT_GROUP; cartesian_product; IN_ELIM_THM;
                  EXTENSIONAL] THEN
      ASM_MESON_TAC[]]) in
  let QPI_COORDS_SPAN = prove
   (`!(k:A ring) (G:K->bool) (P:(K->A)->bool) (n:num) (bk:num->K->A) (z:K->A).
       P subgroup_of product_group G (\g. ring_additive_group k) /\
       (!a f. a IN ring_carrier k /\ f IN P
              ==> RESTRICTION G (\i. ring_mul k a (f i)) IN P) /\
       module_basis k
         (subgroup_generated (FST(product_module G (\g. ring_module k))) P,
          SND(product_module G (\g. ring_module k)))
         (IMAGE bk (1..n)) /\
       z IN P
       ==> ?x. (!i. i IN 1..n ==> x i IN ring_carrier k) /\
               z = RESTRICTION G
                     (\g. ring_sum k (1..n) (\i. ring_mul k (x i) (bk i g)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[module_basis; module_independent] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K->bool`; `\g:K. ring_module (k:A ring)`]
      MODULE_PRODUCT_MODULE) THEN
    REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `module (k:A ring)
        (subgroup_generated (FST(product_module (G:K->bool)
           (\g. ring_module k))) (P:(K->A)->bool),
         SND(product_module G (\g. ring_module k)))` ASSUME_TAC THENL
    [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR] THEN
     REWRITE_TAC[product_module; ring_module; submodule] THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier (subgroup_generated (FST(product_module (G:K->bool)
        (\g. ring_module (k:A ring)))) (P:(K->A)->bool)) = P`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
    [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
     REWRITE_TAC[product_module; ring_module] THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN 1..n ==> (bk:num->K->A) i IN P` ASSUME_TAC THENL
    [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i g. i IN 1..n /\ g IN G ==> (bk:num->K->A) i g IN ring_carrier k`
     ASSUME_TAC THENL
    [REPEAT STRIP_TAC THEN
     SUBGOAL_THEN `(bk:num->K->A) i IN group_carrier
       (product_group G (\g:K. ring_additive_group (k:A ring)))` MP_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; RING_ADDITIVE_GROUP] THEN
      ASM_SIMP_TAC[]];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `subgroup_generated (FST(product_module (G:K->bool)
         (\g. ring_module (k:A ring)))) (P:(K->A)->bool)`;
      `SND(product_module (G:K->bool) (\g. ring_module (k:A ring)))`;
      `bk:num->K->A`; `1..n`; `z:K->A`] MODULE_SPAN_IMAGE_GROUP_SUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:num->bool`; `c:num->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K->bool`; `P:(K->A)->bool`; `s:num->bool`;
                   `c:num->A`; `bk:num->K->A`] QPI_EVAL) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `\i. if i IN s then (c:num->A) i else ring_0 k` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
    [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum k s (\i. ring_mul k
      (if i IN s then (c:num->A) i else ring_0 k) ((bk:num->K->A) i g))` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
     X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO];
     MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[]]) in
  let QPI_COORDS_IN = prove
   (`!(k:A ring) (G:K->bool) (P:(K->A)->bool) (n:num) (bk:num->K->A)
      (x:num->A).
       P subgroup_of product_group G (\g. ring_additive_group k) /\
       (!a f. a IN ring_carrier k /\ f IN P
              ==> RESTRICTION G (\i. ring_mul k a (f i)) IN P) /\
       (!i. i IN 1..n ==> bk i IN P) /\
       (!i. i IN 1..n ==> x i IN ring_carrier k)
       ==> RESTRICTION G
             (\g. ring_sum k (1..n) (\i. ring_mul k (x i) (bk i g))) IN P`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K->bool`; `P:(K->A)->bool`; `1..n`;
                   `x:num->A`; `bk:num->K->A`] QPI_EVAL) THEN
    ANTS_TAC THENL
    [ASM_SIMP_TAC[FINITE_NUMSEG]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (FST(product_module (G:K->bool)
         (\g. ring_module (k:A ring)))) (P:(K->A)->bool)`; `1..n`;
      `\i. SND(product_module (G:K->bool) (\g. ring_module (k:A ring)))
             ((x:num->A) i) ((bk:num->K->A) i)`] GROUP_SUM) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    REWRITE_TAC[product_module; ring_module] THEN ASM_REWRITE_TAC[]) in
  let QPI_COORDS_INDEP = prove
   (`!(k:A ring) (G:K->bool) (P:(K->A)->bool) (n:num) (bk:num->K->A)
      (x:num->A).
       P subgroup_of product_group G (\g. ring_additive_group k) /\
       (!a f. a IN ring_carrier k /\ f IN P
              ==> RESTRICTION G (\i. ring_mul k a (f i)) IN P) /\
       (!i j. i IN 1..n /\ j IN 1..n /\ bk i = bk j ==> i = j) /\
       module_basis k
         (subgroup_generated (FST(product_module G (\g. ring_module k))) P,
          SND(product_module G (\g. ring_module k)))
         (IMAGE bk (1..n)) /\
       (!i. i IN 1..n ==> x i IN ring_carrier k) /\
       (!g. g IN G
            ==> ring_sum k (1..n) (\i. ring_mul k (x i) (bk i g)) = ring_0 k)
       ==> !i. i IN 1..n ==> x i = ring_0 k`,
    REPEAT GEN_TAC THEN REWRITE_TAC[module_basis; module_independent] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `group_carrier (subgroup_generated (FST(product_module (G:K->bool)
        (\g. ring_module (k:A ring)))) (P:(K->A)->bool)) = P`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
    [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
     REWRITE_TAC[product_module; ring_module] THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN 1..n ==> (bk:num->K->A) i IN P` ASSUME_TAC THENL
    [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i IN 1..n ==> (@j. j IN 1..n /\ (bk:num->K->A) j = bk i) = i`
     ASSUME_TAC THENL
    [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[];
     ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`IMAGE (bk:num->K->A) (1..n)`;
      `\v:K->A. (x:num->A) (@j. j IN 1..n /\ bk j = v)`]) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; SUBSET_REFL] THEN
    UNDISCH_THEN
     `!i j. i IN 1..n /\ j IN 1..n /\ (bk:num->K->A) i = bk j ==> i = j`
     (fun th -> ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
                ASSUME_TAC th) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    W(MP_TAC o PART_MATCH (lhs o rand) GROUP_SUM_IMAGE o lhs o snd) THEN
    ANTS_TAC THENL
    [CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
      REWRITE_TAC[product_module; ring_module; ABELIAN_PRODUCT_GROUP;
                  ABELIAN_RING_ADDITIVE_GROUP];
      FIRST_ASSUM ACCEPT_TAC];
     DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `group_sum (subgroup_generated (FST(product_module (G:K->bool)
        (\g. ring_module (k:A ring)))) (P:(K->A)->bool)) (1..n)
        (\i. SND(product_module G (\g. ring_module k)) ((x:num->A) i)
               ((bk:num->K->A) i))` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K->bool`; `P:(K->A)->bool`; `1..n`;
                   `x:num->A`; `bk:num->K->A`] QPI_EVAL) THEN
    ANTS_TAC THENL
    [ASM_SIMP_TAC[FINITE_NUMSEG]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; product_module; ring_module;
                PRODUCT_GROUP; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[]) in
  let QPI_SUM_COMB = prove
   (`!(k:A ring) (G:K->bool) (cs:L->bool) (p:L->K) (n:num) (x:num->A)
      (b:num->K->int).
       FINITE cs /\ (!X. X IN cs ==> p X IN G) /\
       (!i. i IN 1..n ==> x i IN ring_carrier k)
       ==> ring_sum k cs
             (\X. RESTRICTION G
                    (\g. ring_sum k (1..n)
                           (\i. ring_mul k (x i) (ring_of_int k (b i g))))
                    (p X)) =
           ring_sum k (1..n)
             (\i. ring_mul k (x i)
                    (ring_of_int k (ring_sum integer_ring cs (\X. b i (p
                        X)))))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum k (cs:L->bool) (\X. ring_sum k (1..n)
      (\i. ring_mul k ((x:num->A) i)
             (ring_of_int k ((b:num->K->int) i ((p:L->K) X)))))` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) RING_SUM_SWAP o lhs o snd) THEN
    ANTS_TAC THENL
    [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_OF_INT];
     DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUM_LMUL; RING_OF_INT] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`\X:L. (b:num->K->int) i ((p:L->K) X)`; `cs:L->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ISPEC `k:A ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT))) THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF]) in
  let QPI_HECKE_COMB = prove
   (`!M (H:int->bool) l (k:A ring) n (x:num->A) (b:num->int^2^2->int) g.
       ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
       (!i. i IN 1..n ==> x i IN ring_carrier k) /\
       g IN cohcarrier_gamma_h M H
       ==> cohcarrier_hecke_t M H l (ring_module k)
             (RESTRICTION (cohcarrier_gamma_h M H)
                (\g. ring_sum k (1..n)
                       (\i. ring_mul k (x i) (ring_of_int k (b i g))))) g =
           ring_sum k (1..n)
             (\i. ring_mul k (x i)
                    (ring_of_int k
                       (cohcarrier_hecke_t M H l (ring_module integer_ring)
                          (b i) g)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
      COHCARRIER_HECKE_T_COSETS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY; ring_module;
                 GROUP_SUM_RING_ADDITIVE_GROUP] THEN
    W(fun (_,w) ->
      let tl = lhs w in
      let cs = rand(rator tl) and f = rand tl in
      let xv,bd = dest_abs f in
      MP_TAC(ISPECL [`k:A ring`; `cohcarrier_gamma_h (M:num) (H:int->bool)`;
                     cs; mk_abs(xv,rand bd); `n:num`; `x:num->A`;
                     `b:num->int^2^2->int`] QPI_SUM_COMB)) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
    [ASM_SIMP_TAC[]; DISCH_THEN MATCH_ACCEPT_TAC]) in
  let QPI_GAMMA_TOP_COSETS = prove
   (`!M. ~(M = 0)
         ==> cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring
             M)))
               subgroup_of special_linear_group integer_ring /\
             FINITE {left_coset (special_linear_group integer_ring) x
                       (cohcarrier_gamma_h M
                         (group_carrier(unit_group(integer_mod_ring M)))) |x|
                     x IN group_carrier (special_linear_group integer_ring)}`,
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[COHCARRIER_GAMMA_H_TOP] THEN
    SUBGOAL_THEN
     `congruence_subgroup_0 (M:num) subgroup_of special_linear_group
         integer_ring`
     ASSUME_TAC THENL [MESON_TAC[CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_SUPERSET THEN
    EXISTS_TAC `principal_congruence_subgroup (M:num)` THEN
    ASM_SIMP_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP; NORMAL_SUBGROUP_IMP_SUBGROUP;
                 SUBSET_REFL; INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT] THEN
    MESON_TAC[CONGRUENCE_SUBGROUPS_SUBSET; SUBSET_TRANS]) in
  let QPI_PP_FACTS = prove
   (`!M (H:int->bool) (k:A ring).
       H subgroup_of unit_group(integer_mod_ring M)
       ==> period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module k)
             subgroup_of product_group (cohcarrier_gamma_h M H)
                           (\g. ring_additive_group k) /\
           (!a f. a IN ring_carrier k /\
                  f IN period_parabolic_homs (cohcarrier_gamma_h M H)
                         (ring_module k)
                  ==> RESTRICTION (cohcarrier_gamma_h M H)
                        (\i. ring_mul k a (f i)) IN
                      period_parabolic_homs (cohcarrier_gamma_h M H)
                        (ring_module k))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `M:num`; `H:int->bool`;
                   `ring_additive_group (k:A ring)`; `ring_mul (k:A ring)`]
      SUBMODULE_PERIOD_PARABOLIC_HOMS) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    REWRITE_TAC[cohcarrier_h1; submodule] THEN STRIP_TAC THEN CONJ_TAC THENL
    [FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_SUBGROUP_GENERATED_REV) THEN
     REWRITE_TAC[product_module; ring_module] THEN DISCH_THEN ACCEPT_TAC;
     REPEAT STRIP_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `f:int^2^2->A`]) THEN
     ASM_REWRITE_TAC[product_module; ring_module]]) in
  let QPI_ROW = prove
   (`!(r:C ring) (s:J->bool) t (p:J->C) q w.
        FINITE s /\ t IN ring_carrier r /\
        (!i. i IN s ==> p i IN ring_carrier r /\ q i IN ring_carrier r /\
                        w i IN ring_carrier r)
        ==> ring_sum r s (\i. ring_mul r (ring_sub r (p i) (ring_mul r t (q i)))
                                       (w i)) =
            ring_sub r (ring_sum r s (\i. ring_mul r (w i) (p i)))
                       (ring_mul r t (ring_sum r s (\i. ring_mul r (w i) (q
                           i))))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum r s (\i. ring_mul r (ring_sub r
       (ring_mul r (ring_1 r) ((p:J->C) i)) (ring_mul r (t:C) ((q:J->C) i)))
       ((w:J->C) i))` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_LID]; ALL_TAC] THEN
    ASM_SIMP_TAC[QPI_LINCOMB; RING_1; RING_MUL_LID; RING_SUM] THEN
    BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_SYM]) in
  let QPI_CAST_BASIS = prove
   (`!M (k:A ring) n (b:num->int^2^2->int).
       ~(M = 0) /\ field k /\ ring_char k = 0 /\
       (!i j. i IN 1..n /\ j IN 1..n /\ b i = b j ==> i = j) /\
       module_basis integer_ring
        ((subgroup_generated
           (FST(product_module (cohcarrier_gamma_h M
               (group_carrier(unit_group(integer_mod_ring M)))) (\g:int^2^2.
               ring_module integer_ring)))
           (period_parabolic_homs (cohcarrier_gamma_h M
               (group_carrier(unit_group(integer_mod_ring M)))) (ring_module
               integer_ring))),
         SND(product_module (cohcarrier_gamma_h M
             (group_carrier(unit_group(integer_mod_ring M)))) (\g:int^2^2.
             ring_module integer_ring)))
        (IMAGE b (1..n))
       ==> (!z. z IN period_parabolic_homs (cohcarrier_gamma_h M
           (group_carrier(unit_group(integer_mod_ring M)))) (ring_module k)
                ==> ?x. (!i. i IN 1..n ==> x i IN ring_carrier k) /\
                        z = RESTRICTION (cohcarrier_gamma_h M
                            (group_carrier(unit_group(integer_mod_ring M))))
                              (\g. ring_sum k (1..n)
                                     (\i. ring_mul k (x i)
                                            (ring_of_int k (b i g))))) /\
           (!x. (!i. i IN 1..n ==> x i IN ring_carrier k)
                ==> RESTRICTION (cohcarrier_gamma_h M
                    (group_carrier(unit_group(integer_mod_ring M))))
                      (\g. ring_sum k (1..n)
                             (\i. ring_mul k (x i) (ring_of_int k (b i g)))) IN
                    period_parabolic_homs (cohcarrier_gamma_h M
                        (group_carrier(unit_group(integer_mod_ring M))))
                        (ring_module k)) /\
           (!x. (!i. i IN 1..n ==> x i IN ring_carrier k) /\
                (!g. g IN (cohcarrier_gamma_h M
                    (group_carrier(unit_group(integer_mod_ring M))))
                     ==> ring_sum k (1..n)
                           (\i. ring_mul k (x i) (ring_of_int k (b i g))) =
                         ring_0 k)
                ==> !i. i IN 1..n ==> x i = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_THEN
     `!i j. i IN 1..n /\ j IN 1..n /\ (b:num->int^2^2->int) i = b j ==> i = j`
     (LABEL_TAC "binj" o EQT_INTRO) THEN
    MP_TAC(ISPECL [`n:num`; `b:num->int^2^2->int`; `k:A ring`]
      (CONJUNCT2(MATCH_MP PERIOD_PARABOLIC_HOMS_INT_BASIS_CAST
        (UNDISCH(SPEC `M:num` QPI_GAMMA_TOP_COSETS))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cinj" o EQT_INTRO) ASSUME_TAC) THEN
    MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
                   `k:A ring`] QPI_PP_FACTS) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN STRIP_TAC THEN
    SUBGOAL_THEN `FST(product_module (cohcarrier_gamma_h (M:num)
        (group_carrier(unit_group(integer_mod_ring M)))) (\g:int^2^2.
        ring_module (k:A ring))) =
       product_group (cohcarrier_gamma_h (M:num)
           (group_carrier(unit_group(integer_mod_ring M)))) (\g.
           ring_additive_group k)` ASSUME_TAC THENL
    [REWRITE_TAC[product_module; ring_module]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN 1..n ==> RESTRICTION (cohcarrier_gamma_h (M:num)
        (group_carrier(unit_group(integer_mod_ring M))))
       (\y. ring_of_int (k:A ring) ((b:num->int^2^2->int) i y)) IN
           (period_parabolic_homs (cohcarrier_gamma_h (M:num)
           (group_carrier(unit_group(integer_mod_ring M)))) (ring_module (k:A
           ring)))`
     ASSUME_TAC THENL
    [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT1 o
       REWRITE_RULE[module_basis; module_independent] o
       check (fun th -> (try fst(dest_const(fst(strip_comb(concl th)))) =
                             "module_basis" with Failure _ -> false) &&
                        free_in `k:A ring` (concl th))) THEN
     ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
     REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN ACCEPT_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN `!(x:num->A) g. g IN (cohcarrier_gamma_h (M:num)
        (group_carrier(unit_group(integer_mod_ring M)))) ==> ring_sum k (1..n)
        (\i. ring_mul k ((x:num->A) i) (RESTRICTION (cohcarrier_gamma_h (M:num)
        (group_carrier(unit_group(integer_mod_ring M)))) (\y. ring_of_int (k:A
        ring) ((b:num->int^2^2->int) i y)) g)) =
       ring_sum k (1..n) (\i. ring_mul k ((x:num->A) i) (ring_of_int (k:A ring)
           ((b:num->int^2^2->int) i g)))` ASSUME_TAC THENL
    [SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:num->A. RESTRICTION (cohcarrier_gamma_h (M:num)
        (group_carrier(unit_group(integer_mod_ring M)))) (\g. ring_sum k (1..n)
        (\i. ring_mul k ((x:num->A) i) (RESTRICTION (cohcarrier_gamma_h (M:num)
        (group_carrier(unit_group(integer_mod_ring M)))) (\y. ring_of_int (k:A
        ring) ((b:num->int^2^2->int) i y)) g))) =
       RESTRICTION (cohcarrier_gamma_h (M:num)
           (group_carrier(unit_group(integer_mod_ring M)))) (\g. ring_sum k
           (1..n) (\i. ring_mul k ((x:num->A) i) (ring_of_int (k:A ring)
           ((b:num->int^2^2->int) i g))))` ASSUME_TAC THENL
    [REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
    [X_GEN_TAC `z:int^2^2->A` THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`k:A ring`; `(cohcarrier_gamma_h (M:num)
         (group_carrier(unit_group(integer_mod_ring M))))`;
         `(period_parabolic_homs (cohcarrier_gamma_h (M:num)
         (group_carrier(unit_group(integer_mod_ring M)))) (ring_module (k:A
         ring)))`; `n:num`; `\l. RESTRICTION (cohcarrier_gamma_h (M:num)
         (group_carrier(unit_group(integer_mod_ring M)))) (\y. ring_of_int (k:A
         ring) ((b:num->int^2^2->int) l y))`; `z:int^2^2->A`]
       QPI_COORDS_SPAN) THEN
     ASM_REWRITE_TAC[];
     X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`k:A ring`; `(cohcarrier_gamma_h (M:num)
         (group_carrier(unit_group(integer_mod_ring M))))`;
         `(period_parabolic_homs (cohcarrier_gamma_h (M:num)
         (group_carrier(unit_group(integer_mod_ring M)))) (ring_module (k:A
         ring)))`; `n:num`; `\l. RESTRICTION (cohcarrier_gamma_h (M:num)
         (group_carrier(unit_group(integer_mod_ring M)))) (\y. ring_of_int (k:A
         ring) ((b:num->int^2^2->int) l y))`; `x:num->A`]
       QPI_COORDS_IN) THEN
     ASM_REWRITE_TAC[];
     X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
     MP_TAC(ISPECL [`k:A ring`; `(cohcarrier_gamma_h (M:num)
         (group_carrier(unit_group(integer_mod_ring M))))`;
         `(period_parabolic_homs (cohcarrier_gamma_h (M:num)
         (group_carrier(unit_group(integer_mod_ring M)))) (ring_module (k:A
         ring)))`; `n:num`; `\l. RESTRICTION (cohcarrier_gamma_h (M:num)
         (group_carrier(unit_group(integer_mod_ring M)))) (\y. ring_of_int (k:A
         ring) ((b:num->int^2^2->int) l y))`; `x:num->A`]
       QPI_COORDS_INDEP) THEN
     ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN USE_THEN "cinj" (ACCEPT_TAC o EQT_ELIM);
      DISCH_THEN ACCEPT_TAC]]) in
   prove
   (`!M S (F:A ring) (z:int^2^2->A) (a:num->A).
      ~(M = 0) /\ (!q. prime q /\ q divides M ==> q IN S) /\
      gamma0_genus_formula_le_dim_s2 M /\ field F /\ ring_char F = 0 /\
      z IN period_parabolic_homs
            (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring
                M))))
            (ring_module F) /\
      (?g. g IN cohcarrier_gamma_h M
                  (group_carrier(unit_group(integer_mod_ring M))) /\
           ~(z g = ring_0 F)) /\
      (!l. prime l /\ ~(l IN S)
           ==> a l IN ring_carrier F /\
               !g. g IN cohcarrier_gamma_h M
                          (group_carrier(unit_group(integer_mod_ring M)))
                   ==> cohcarrier_hecke_t M
                         (group_carrier(unit_group(integer_mod_ring M))) l
                         (ring_module F) z g = ring_mul F (a l) (z g))
      ==> ?chi. ring_homomorphism (gamma0_hecke_algebra M S,F) chi /\
                (!l. prime l /\ ~(l divides M) /\ ~(l IN S)
                     ==> chi (heckerest M (hecke l 2)) = a l) /\
                !(K:B ring) psi.
                   field K /\ ring_char K = 0 /\
                   ring_homomorphism (gamma0_hecke_algebra M S,K) psi /\
                   (!t. t IN ring_carrier(gamma0_hecke_algebra M S)
                        ==> (chi t = ring_0 F <=> psi t = ring_0 K))
                   ==> ?z'. z' IN period_parabolic_homs
                               (cohcarrier_gamma_h M
                                 (group_carrier(unit_group(integer_mod_ring
                                     M))))
                               (ring_module K) /\
                            (?g. g IN cohcarrier_gamma_h M
                                   (group_carrier(unit_group(integer_mod_ring
                                       M))) /\
                                 ~(z' g = ring_0 K)) /\
                            !l. prime l /\ ~(l divides M) /\ ~(l IN S)
                                ==> !g. g IN cohcarrier_gamma_h M
                                         (group_carrier(unit_group
                                           (integer_mod_ring M)))
                                        ==> cohcarrier_hecke_t M
                                             (group_carrier(unit_group
                                               (integer_mod_ring M))) l
                                             (ring_module K) z' g =
                                            ring_mul K
                                             (psi (heckerest M (hecke l 2)))
                                             (z' g)`,
    MAP_EVERY X_GEN_TAC [`M:num`; `S:num->bool`; `ff:A ring`; `z:int^2^2->A`;
                         `a:num->A`] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    MP_TAC(ISPECL [`M:num`; `S:num->bool`; `ff:A ring`; `z:int^2^2->A`;
        `a:num->A`]
      GAMMA0_HECKE_ALGEBRA_POINT_OF_PARABOLIC_EIGENVECTOR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
        ASM_MESON_TAC[];
                    ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `chi:((real^2->real^2)->real^2->real^2)->A`
        STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `chi:((real^2->real^2)->real^2->real^2)->A` THEN
        ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`kk:B ring`;
        `psi:((real^2->real^2)->real^2->real^2)->B`] THEN STRIP_TAC THEN
    MP_TAC(CONJUNCT1(MATCH_MP PERIOD_PARABOLIC_HOMS_INT_BASIS_CAST
      (UNDISCH(SPEC `M:num` QPI_GAMMA_TOP_COSETS)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:num->int^2^2->int`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`M:num`; `ff:A ring`; `n:num`; `b:num->int^2^2->int`]
      QPI_CAST_BASIS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:num`; `kk:B ring`; `n:num`; `b:num->int^2^2->int`]
      QPI_CAST_BASIS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:int^2^2->A` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:int^2^2->A`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num->A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `?i. i IN 1..n /\ ~((x:num->A) i = ring_0 ff)` ASSUME_TAC THENL
    [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
     DISCH_THEN(ASSUME_TAC o REWRITE_RULE
       [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
     FIRST_X_ASSUM(CHOOSE_THEN MP_TAC o check (is_exists o concl)) THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
     ASM_SIMP_TAC[RESTRICTION; RING_SUM_EQ_0; RING_MUL_LZERO; RING_OF_INT];
     ALL_TAC] THEN
     MP_TAC(ISPECL [`(gamma0_hecke_algebra (M:num) (S:num->bool))`; `ff:A
         ring`; `kk:B ring`; `chi:((real^2->real^2)->real^2->real^2)->A`;
         `psi:((real^2->real^2)->real^2->real^2)->B`;
                   `{c:num->((real^2->real^2)->real^2->real^2) | ?l g. prime l
                       /\ ~(l divides M) /\ ~(l IN S) /\ g IN
                       (cohcarrier_gamma_h (M:num)
                       (group_carrier(unit_group(integer_mod_ring (M:num)))))
                       /\ c = (\i. ring_sub (gamma0_hecke_algebra (M:num)
                       (S:num->bool)) (ring_of_int (gamma0_hecke_algebra
                       (M:num) (S:num->bool)) (cohcarrier_hecke_t M
                       (group_carrier(unit_group(integer_mod_ring (M:num)))) l
                       (ring_module integer_ring) ((b:num->int^2^2->int) i) g))
                       (ring_mul (gamma0_hecke_algebra (M:num) (S:num->bool))
                       (heckerest M (hecke l 2)) (ring_of_int
                       (gamma0_hecke_algebra (M:num) (S:num->bool)) (b i
                       g))))}`; `x:num->A`]
      (MATCH_MP QPI_LINEQ_TRANSFER (SPECL [`1`; `n:num`] FINITE_NUMSEG))) THEN
    ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
      [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
       FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM ACCEPT_TAC;
       REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
           DISCH_THEN(CONJUNCTS_THEN2
         (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) ASSUME_TAC) THEN
       ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_INT; GAMMA0_HECKE_ALGEBRA_T];
       FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
       REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
     FIRST_X_ASSUM SUBST1_TAC THEN BETA_TAC THEN
     SUBGOAL_THEN `heckerest M (hecke l 2) IN ring_carrier(gamma0_hecke_algebra
         (M:num) (S:num->bool))`
       ASSUME_TAC THENL
      [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN `(chi:((real^2->real^2)->real^2->real^2)->A) (heckerest M
         (hecke l 2)) = (a:num->A) l`
       ASSUME_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     MP_TAC(ISPECL [`(gamma0_hecke_algebra (M:num) (S:num->bool))`; `ff:A
         ring`; `chi:((real^2->real^2)->real^2->real^2)->A`]
         RING_HOMOMORPHISM_SUB) THEN
     MP_TAC(ISPECL [`(gamma0_hecke_algebra (M:num) (S:num->bool))`; `ff:A
         ring`; `chi:((real^2->real^2)->real^2->real^2)->A`]
         RING_HOMOMORPHISM_MUL) THEN
     MP_TAC(ISPECL [`(gamma0_hecke_algebra (M:num) (S:num->bool))`; `ff:A
         ring`; `chi:((real^2->real^2)->real^2->real^2)->A`]
         RING_HOMOMORPHISM_RING_OF_INT) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
       SIMP_TAC[th1; th2; th3; RING_OF_INT; RING_MUL;
         ASSUME `heckerest M (hecke l 2) IN ring_carrier(gamma0_hecke_algebra
             (M:num) (S:num->bool))`;
         ASSUME `(chi:((real^2->real^2)->real^2->real^2)->A) (heckerest M
             (hecke l 2)) = (a:num->A) l`]))) THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `l:num` o check (fun th -> is_forall(concl th)
         &&
       is_imp(snd(dest_forall(concl th))) &&
       is_conj(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `g:int^2^2`)) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`ff:A ring`; `1..n`; `(a:num->A) l`;
       `\i. ring_of_int (ff:A ring) (cohcarrier_hecke_t M
           (group_carrier(unit_group(integer_mod_ring (M:num)))) l (ring_module
           integer_ring) ((b:num->int^2^2->int) i) g)`;
       `\i. ring_of_int (ff:A ring) ((b:num->int^2^2->int) i g)`; `x:num->A`]
           QPI_ROW) THEN
     ANTS_TAC THENL
      [SIMP_TAC[FINITE_NUMSEG; RING_OF_INT] THEN ASM_REWRITE_TAC[];
       DISCH_THEN(fun th -> REWRITE_TAC[BETA_RULE th])] THEN
     MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring
         (M:num)))`; `l:num`;
       `ff:A ring`; `n:num`; `x:num->A`; `b:num->int^2^2->int`; `g:int^2^2`]
           QPI_HECKE_COMB) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
       DISCH_THEN(SUBST1_TAC o SYM)] THEN
     FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[RESTRICTION] THEN
     ASM_REWRITE_TAC[] THEN BETA_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
     MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[RING_SUM]];
     ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION (cohcarrier_gamma_h (M:num)
        (group_carrier(unit_group(integer_mod_ring (M:num))))) (\g. ring_sum
        (kk:B ring) (1..n) (\i. ring_mul kk ((y:num->B) i) (ring_of_int kk
        ((b:num->int^2^2->int) i g))))` THEN
    REPEAT CONJ_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
     DISCH_THEN(ASSUME_TAC o REWRITE_RULE
       [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `y:num->B`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN TRY(X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN
            ASM_REWRITE_TAC[RESTRICTION]);
      ASM_MESON_TAC[]];
     X_GEN_TAC `l:num` THEN STRIP_TAC THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC
         THEN
     SUBGOAL_THEN `heckerest M (hecke l 2) IN ring_carrier(gamma0_hecke_algebra
         (M:num) (S:num->bool))` ASSUME_TAC THENL
      [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN `(psi:((real^2->real^2)->real^2->real^2)->B) (heckerest M
         (hecke l 2)) IN ring_carrier kk` ASSUME_TAC THENL
      [UNDISCH_TAC `ring_homomorphism ((gamma0_hecke_algebra (M:num)
          (S:num->bool)),kk:B ring)
          (psi:((real^2->real^2)->real^2->real^2)->B)` THEN
       REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
       DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]; ALL_TAC]
           THEN
     MP_TAC(ISPECL [`M:num`; `group_carrier(unit_group(integer_mod_ring
         (M:num)))`; `l:num`;
       `kk:B ring`; `n:num`; `y:num->B`; `b:num->int^2^2->int`; `g:int^2^2`]
           QPI_HECKE_COMB) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
       DISCH_THEN SUBST1_TAC] THEN
     REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `(\i. ring_sub (gamma0_hecke_algebra (M:num)
         (S:num->bool)) (ring_of_int (gamma0_hecke_algebra (M:num)
         (S:num->bool)) (cohcarrier_hecke_t M
         (group_carrier(unit_group(integer_mod_ring (M:num)))) l (ring_module
         integer_ring) ((b:num->int^2^2->int) i) g)) (ring_mul
         (gamma0_hecke_algebra (M:num) (S:num->bool)) (heckerest M (hecke l 2))
         (ring_of_int (gamma0_hecke_algebra (M:num) (S:num->bool)) (b i g))))`
         o check (fun th -> is_forall(concl th) &&
       type_of(fst(dest_forall(concl th))) =
           `:num->((real^2->real^2)->real^2->real^2)`)) THEN
     REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
      [MAP_EVERY EXISTS_TAC [`l:num`; `g:int^2^2`] THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
     BETA_TAC THEN
     MP_TAC(ISPECL [`(gamma0_hecke_algebra (M:num) (S:num->bool))`; `kk:B
         ring`; `psi:((real^2->real^2)->real^2->real^2)->B`]
         RING_HOMOMORPHISM_SUB) THEN
     MP_TAC(ISPECL [`(gamma0_hecke_algebra (M:num) (S:num->bool))`; `kk:B
         ring`; `psi:((real^2->real^2)->real^2->real^2)->B`]
         RING_HOMOMORPHISM_MUL) THEN
     MP_TAC(ISPECL [`(gamma0_hecke_algebra (M:num) (S:num->bool))`; `kk:B
         ring`; `psi:((real^2->real^2)->real^2->real^2)->B`]
         RING_HOMOMORPHISM_RING_OF_INT) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
       SIMP_TAC[th1; th2; th3; RING_OF_INT; RING_MUL;
         ASSUME `heckerest M (hecke l 2) IN ring_carrier(gamma0_hecke_algebra
             (M:num) (S:num->bool))`]))) THEN
     MP_TAC(ISPECL [`kk:B ring`; `1..n`;
         `(psi:((real^2->real^2)->real^2->real^2)->B) (heckerest M (hecke l
         2))`;
       `\i. ring_of_int (kk:B ring) (cohcarrier_hecke_t M
           (group_carrier(unit_group(integer_mod_ring (M:num)))) l (ring_module
           integer_ring) ((b:num->int^2^2->int) i) g)`;
       `\i. ring_of_int (kk:B ring) ((b:num->int^2^2->int) i g)`; `y:num->B`]
           QPI_ROW) THEN
     ANTS_TAC THENL
      [SIMP_TAC[FINITE_NUMSEG; RING_OF_INT] THEN ASM_REWRITE_TAC[];
       DISCH_THEN(fun th -> REWRITE_TAC[BETA_RULE th])] THEN
     SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_SUM;
       ASSUME `(psi:((real^2->real^2)->real^2->real^2)->B) (heckerest M (hecke
           l 2)) IN ring_carrier kk`]]);;
