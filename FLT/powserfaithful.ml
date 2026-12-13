(* ========================================================================= *)
(* The faithfulness lemma over power series rings.                           *)
(* MODULE_ANNIHILATOR_FREE_POWSER_RING: let O be a noetherian local ring, R  *)
(* a domain finite over O[[sw]], and f a ring homomorphism from O[[sy]] to   *)
(* R, CARD sy = CARD sw. Then an R-module that is free of finite nonzero     *)
(* rank over O[[sy]] via f is faithful. Proof by Krull dimension: for I the  *)
(* annihilator, R/I is integral over O[[sy]] and contains it, so dim R/I =   *)
(* dim O + CARD sy = dim O[[sw]] >= dim R; and                               *)
(* a nonzero ideal of the domain R drops the dimension.                      *)
(* MODULE_DETERMINANT_TRICK_FREE_POWSER_RING: if moreover d e x lies in j G  *)
(* for every x in G, for an ideal j of R, then d^(CARD b) lies in j. Proof:  *)
(* the basis b also spans G over R, so MODULE_ANNIHILATOR_FREE_POWSER_RING   *)
(* gives the faithfulness that MODULE_DETERMINANT_TRICK_POWER_FAITHFUL       *)
(* needs.                                                                    *)
(* ========================================================================= *)

needs "Algebra/dimension.ml";;
needs "FLT/dettrickpow.ml";;


let MODULE_ANNIHILATOR_FREE_POWSER_RING = prove
 (`!(O:A ring) (sy:V->bool) (sw:W->bool) (R:B ring) hp f G (e:B->C->C) b.
        noetherian_ring O /\ local_ring O /\
        FINITE sy /\ FINITE sw /\ CARD sy = CARD sw /\
        integral_domain R /\ finite_algebra(powser_ring O sw,R) hp /\
        ring_homomorphism(powser_ring O sy,R) f /\ module R (G,e) /\
        FINITE b /\ ~(b = {}) /\
        module_basis (powser_ring O sy) (G,\a. e (f a)) b
        ==> module_annihilator R (G,e) = {ring_0 R}`,
  let paf_dimquot = prove
   (`!r j:A->bool.
          integral_domain r /\ ring_ideal r j /\ proper_ideal r j /\
          ~(j = {ring_0 r}) /\ finite_krull_dim r
          ==> krull_dim(quotient_ring r j) < krull_dim r`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] KRULL_DIM_QUOTIENT_RING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `quotient_ring r (j:A->bool)` KRULL_DIM) THEN
    ASM_SIMP_TAC[TRIVIAL_QUOTIENT_RING] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:num->(A->bool)->bool` o CONJUNCT2) THEN
    ABBREV_TAC `D = \i. {x | x IN ring_carrier r /\
                           ring_coset r j x IN (c:num->(A->bool)->bool) i}` THEN
    ABBREV_TAC `d = krull_dim(quotient_ring r (j:A->bool))` THEN
    SUBGOAL_THEN `prime_chain r (D:num->A->bool) d` ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN MATCH_MP_TAC PRIME_CHAIN_EPIMORPHIC_PREIMAGE THEN
      EXISTS_TAC `quotient_ring r (j:A->bool)` THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 r IN (j:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_RING_IDEAL_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(j:A->bool) SUBSET D 0` ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_coset r j (x:A) = ring_0(quotient_ring r j)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
        ASM_SMT_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      ASM_SMT_TAC[prime_chain; LE_0; PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `\i. if i = 0 then {ring_0 r} else (D:num->A->bool) 0`;
                   `D:num->A->bool`; `1`; `d:num`] PRIME_CHAIN_CONCAT) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ARITH_RULE `~(1 = 0)`; SUBSET_REFL] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[prime_chain] THEN CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[PRIME_IDEAL_0] THEN
        ASM_SMT_TAC[prime_chain; LE_0];
        GEN_TAC THEN DISCH_TAC THEN
        SUBGOAL_THEN `i = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[ARITH_RULE `~(SUC 0 = 0)`] THEN ASM SET_TAC[]];
      DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1(MATCH_MP KRULL_DIM
        (ASSUME `finite_krull_dim (r:A ring)`)))) THEN
      ARITH_TAC]) in
  let paf_integral = prove
   (`!j r (f:A->B) G (e:B->C->C) b.
          ring_homomorphism(j,r) f /\ module r (G,e) /\
          FINITE b /\ b SUBSET group_carrier G /\
          module_span j (G,\a. e (f a)) b = group_carrier G
          ==> integral_extension
               (j,quotient_ring r (module_annihilator r (G,e)))
               (ring_coset r (module_annihilator r (G,e)) o f)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `ann = module_annihilator r (G:C group,e:B->C->C)` THEN
    SUBGOAL_THEN `ring_ideal r (ann:B->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "ann" THEN MATCH_MP_TAC RING_IDEAL_MODULE_ANNIHILATOR THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a x. a IN ann /\ x IN group_carrier G
            ==> (e:B->C->C) a x = group_id G`
    ASSUME_TAC THENL
     [EXPAND_TAC "ann" THEN REWRITE_TAC[module_annihilator; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a x. a IN ring_carrier r /\ x IN group_carrier G
            ==> coset_action (e:B->C->C) (ring_coset r ann a) x = e a x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:B ring`; `ann:B->bool`; `G:C group`; `e:B->C->C`;
                     `a:B`; `x:C`] COSET_ACTION_RING_COSET) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_EXTENSION_FAITHFUL_MODULE THEN
    MAP_EVERY EXISTS_TAC [`G:C group`; `coset_action (e:B->C->C)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `r:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      MATCH_MP_TAC MODULE_COSET_ACTION THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `c:B->bool` THEN
      REWRITE_TAC[IN_SING] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
      REWRITE_TAC[module_annihilator; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)
          MP_TAC) THEN
        ASM_SIMP_TAC[RING_COSET_EQ_IDEAL] THEN DISCH_TAC THEN
        EXPAND_TAC "ann" THEN REWRITE_TAC[module_annihilator; IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
         [EXISTS_TAC `ring_0 r:B` THEN REWRITE_TAC[RING_0] THEN
          CONV_TAC SYM_CONV THEN
          ASM_SIMP_TAC[RING_0; RING_COSET_EQ_IDEAL; IN_RING_IDEAL_0];
          X_GEN_TAC `x:C` THEN DISCH_TAC THEN REWRITE_TAC[coset_action] THEN
          BETA_TAC THEN
          SUBGOAL_THEN `(@a:B. a IN ann) IN ann` ASSUME_TAC THENL
           [CONV_TAC SELECT_CONV THEN EXISTS_TAC `ring_0 r:B` THEN
            ASM_SIMP_TAC[IN_RING_IDEAL_0];
            ASM_SIMP_TAC[]]]];
      REWRITE_TAC[finitely_generated_module] THEN EXISTS_TAC `b:C->bool` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `module_span (j:A ring) (G,\a. (e:B->C->C) ((f:A->B) a)) b =
        group_carrier G` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC MODULE_SPAN_EQ_SMUL THEN REWRITE_TAC[o_THM; FST; SND] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]) in
  let paf_mono = prove
   (`!j r (f:A->B) G (e:B->C->C) b.
          ring_homomorphism(j,r) f /\ module r (G,e) /\
          module_basis j (G,\a. e (f a)) b /\ ~(b = {})
          ==> ring_monomorphism
               (j,quotient_ring r (module_annihilator r (G,e)))
               (ring_coset r (module_annihilator r (G,e)) o f)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `ann = module_annihilator r (G:C group,e:B->C->C)` THEN
    SUBGOAL_THEN `ring_ideal r (ann:B->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "ann" THEN MATCH_MP_TAC RING_IDEAL_MODULE_ANNIHILATOR THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `r:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      ALL_TAC] THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `b0:C` o
      REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    SUBGOAL_THEN `(f:A->B) a IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:A->B) a IN ann` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(ring_coset r ann o (f:A->B)) a = ring_0(quotient_ring r ann)` THEN
      ASM_SIMP_TAC[o_THM; QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [module_basis]) THEN
    REWRITE_TAC[module_independent] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPECL [`{b0:C}`; `\x:C. (a:A)`])) THEN
    SUBGOAL_THEN `(b0:C) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:B->C->C) (f(a:A)) b0 = group_id G` ASSUME_TAC THENL
     [UNDISCH_TAC `(f:A->B) a IN ann` THEN EXPAND_TAC "ann" THEN
      REWRITE_TAC[module_annihilator; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_SING; GROUP_SUM_SING;
                    GROUP_ID; FORALL_UNWIND_THM2] THEN
    MESON_TAC[]) in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `ann = module_annihilator (R:B ring) (G:C group,e:B->C->C)` THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal R (ann:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ann" THEN MATCH_MP_TAC RING_IDEAL_MODULE_ANNIHILATOR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `b SUBSET group_carrier G /\
    module_span (powser_ring (O:A ring) (sy:V->bool))
      (G,\a. (e:B->C->C) (f a)) b = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[module_basis; module_independent]; ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (O:A ring) (sy:V->bool)`; `R:B ring`;
                 `f:((V->num)->A)->B`; `G:C group`; `e:B->C->C`;
                 `b:C->bool`] paf_integral) THEN
  MP_TAC(ISPECL [`powser_ring (O:A ring) (sy:V->bool)`; `R:B ring`;
                 `f:((V->num)->A)->B`; `G:C group`; `e:B->C->C`;
                 `b:C->bool`] paf_mono) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`powser_ring (O:A ring) (sy:V->bool)`;
                 `quotient_ring (R:B ring) ann`;
                 `ring_coset (R:B ring) ann o (f:((V->num)->A)->B)`]
    KRULL_DIM_INTEGRAL_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`powser_ring (O:A ring) (sw:W->bool)`; `R:B ring`;
                 `hp:((W->num)->A)->B`] KRULL_DIM_INTEGRAL_EXTENSION_LE) THEN
  ASM_SIMP_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION;
               FINITE_KRULL_DIM_NOETHERIAN_LOCAL; NOETHERIAN_POWSER_RING;
               LOCAL_POWSER_RING] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `krull_dim(powser_ring (O:A ring) (sy:V->bool)) = krull_dim O + CARD sy /\
    krull_dim(powser_ring O (sw:W->bool)) = krull_dim O + CARD sw`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[KRULL_DIM_POWSER_RING_LOCAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 R IN (ann:B->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`powser_ring (O:A ring) (sy:V->bool)`; `R:B ring`;
                   `f:((V->num)->A)->B`] RING_HOMOMORPHISM_1) THEN
    MP_TAC(ISPECL [`powser_ring (O:A ring) (sy:V->bool)`; `R:B ring`;
                   `f:((V->num)->A)->B`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `ring_1(powser_ring (O:A ring) (sy:V->bool))` o CONJUNCT2 o
      GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT]) THEN
    ASM_SIMP_TAC[RING_1; o_THM; QUOTIENT_RING_0; RING_COSET_EQ_IDEAL] THEN
    ASM_SMT_TAC[integral_domain];
    ALL_TAC] THEN
  SUBGOAL_THEN `proper_ideal R (ann:B->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[proper_ideal; PSUBSET_ALT] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
    EXISTS_TAC `ring_1 R:B` THEN ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `ann:B->bool`] paf_dimquot) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let MODULE_DETERMINANT_TRICK_FREE_POWSER_RING = prove
 (`!(O:A ring) (sy:V->bool) (sw:W->bool) (R:B ring) hp f G (e:B->C->C) b j d.
        noetherian_ring O /\ local_ring O /\
        FINITE sy /\ FINITE sw /\ CARD sy = CARD sw /\
        integral_domain R /\ finite_algebra(powser_ring O sw,R) hp /\
        ring_homomorphism(powser_ring O sy,R) f /\ module R (G,e) /\
        FINITE b /\ ~(b = {}) /\
        module_basis (powser_ring O sy) (G,\a. e (f a)) b /\
        ring_ideal R j /\ d IN ring_carrier R /\
        (!x. x IN group_carrier G
             ==> e d x IN module_ideal_product R (G,e) j (group_carrier G))
        ==> ring_pow R d (CARD b) IN j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`O:A ring`; `sy:V->bool`; `sw:W->bool`; `R:B ring`;
                 `hp:((W->num)->A)->B`; `f:((V->num)->A)->B`; `G:C group`;
                 `e:B->C->C`; `b:C->bool`]
         MODULE_ANNIHILATOR_FREE_POWSER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(b:C->bool) SUBSET group_carrier G /\
    module_span (powser_ring (O:A ring) (sy:V->bool))
     (G,\a. (e:B->C->C) ((f:((V->num)->A)->B) a)) b = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[module_basis; module_independent]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_DETERMINANT_TRICK_POWER_FAITHFUL THEN
  MAP_EVERY EXISTS_TAC [`G:C group`; `e:B->C->C`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[SUBSET]] THEN
  GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN
  ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN] THEN
  MATCH_MP_TAC SUBMODULE_RESTRICT_SCALARS THEN
  EXISTS_TAC `R:B ring` THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]);;
