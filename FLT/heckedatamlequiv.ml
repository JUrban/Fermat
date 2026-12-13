(* ========================================================================= *)
(* Hecke data, localized modules (heckedata.ml, heckedatamlfree.ml): for a   *)
(* module V over a noetherian local ring r with commuting endomorphisms op g *)
(* (g IN gens) and a point thetabar of the polynomial ring over the residue  *)
(* field k, ML = cohcarrier_heckedata_ml is the localization of V at the     *)
(* maximal ideal mtheta. Adding one more commuting operator op' h0 whose     *)
(* action is congruent mod m to that of a polynomial z0 in the op g leaves   *)
(* ML unchanged up to an r-linear isomorphism compatible with the op g, and  *)
(* that congruence follows from an eigenvalue test over an algebraically     *)
(* closed field.                                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

needs "FLT/eigenchar.ml";;
needs "FLT/heckedata.ml";;
needs "FLT/heckedatamlfree.ml";;
needs "FLT/exterior.ml";;
needs "FLT/twcores.ml";;

(* ========================================================================= *)
(* Basic facts on ML: the complement S of mtheta is a multiplicative system, *)
(* V (through op_alg_hom) and ML are modules over the polynomial ring, and   *)
(* to_ml is a homomorphism that makes ML the localization of V at S          *)
(* (COHCARRIER_HECKEDATA_ML_BASICS).                                         *)
(* ========================================================================= *)
let COHCARRIER_HECKEDATA_ML_BASICS =
  let HDE_MODULE_UNIT_SMUL_BIJECTIVE =
  prove
   (`!(l:L ring) (H:C group) (t:L->C->C) u.
          module l (H,t) /\ ring_unit l u
          ==> !y. y IN group_carrier H
                  ==> ?!z. z IN group_carrier H /\ t u z = y`,
    (* Library/modules.ml *)
    ACCEPT_TAC MODULE_UNIT_SMUL_BIJECTIVE) in
  let HDE_MODULE_FRACTIONATE_IS_LOCALIZED_MODULE =
  prove
   (`!(r:A ring) s (G:B group) (e:A->B->B).
          ring_multsys r s /\ module r (G,e)
          ==> is_localized_module r s (G,e)
               (FST(module_localization r s (G,e)),
                \c. SND(module_localization r s (G,e)) (ring_fractionate r s c))
               (module_fractionate r s (G,e))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[is_localized_module] THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[ring_multsys];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_localization (r:A ring) s`;
                     `FST(module_localization r s (G:B group,e:A->B->B))`;
                     `SND(module_localization r s (G:B group,e:A->B->B))`;
                     `ring_fractionate (r:A ring) s a`]
        HDE_MODULE_UNIT_SMUL_BIJECTIVE) THEN
      ASM_SIMP_TAC[PAIR; MODULE_MODULE_LOCALIZATION; RING_UNIT_FRACTIONATE];
      X_GEN_TAC `w:(B#A->bool)` THEN
      ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `b:A`] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `b:A`] THEN
      ASM_SIMP_TAC[ring_fractionate; module_fractionate] THEN
      SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
      ASM_SIMP_TAC[MODULE_LOCALIZATION; RING_MULTSYS; RING_1] THEN
      MATCH_MP_TAC MODULE_LOCALEQUIV_EQ_CROSS THEN
      ASM_SIMP_TAC[RING_MULTSYS; MODULE_SMUL; RING_MUL; RING_1; SND] THEN
      ASM_SIMP_TAC[RING_MUL_LID] THEN ASM_SMT_TAC[module_def];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `(y:B,ring_1 r:A)` o
        REWRITE_RULE[module_fractionate]) THEN
      ASM_SIMP_TAC[MODULE_LOCALEQUIV_REFL; RING_MULTSYS] THEN
      REWRITE_TAC[module_localequiv; SND] THEN
      STRIP_TAC THEN EXISTS_TAC `u:A` THEN
      SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
      UNDISCH_TAC `(e:A->B->B) (ring_mul r u (ring_1 r)) x =
                   e (ring_mul r u (ring_1 r)) y` THEN
      ASM_SIMP_TAC[RING_MUL_RID]]) in
  prove
   (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
      thetabar.
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k)
          ==> ring_multsys (poly_ring r gens)
               (ring_carrier(poly_ring r gens) DIFF
                cohcarrier_heckedata_mtheta r gens k alg thetabar) /\
              module (poly_ring r gens)
               (V,cohcarrier_heckedata_op_alg_hom r (V,e) gens op) /\
              module (poly_ring r gens)
               (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                \c. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
                      (ring_fractionate (poly_ring r gens)
                        (ring_carrier(poly_ring r gens) DIFF
                         cohcarrier_heckedata_mtheta r gens k alg thetabar) c))
                             /\
              module_homomorphism (poly_ring r gens)
               ((V,cohcarrier_heckedata_op_alg_hom r (V,e) gens op),
                (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                 \c. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
                      (ring_fractionate (poly_ring r gens)
                        (ring_carrier(poly_ring r gens) DIFF
                         cohcarrier_heckedata_mtheta r gens k alg thetabar) c)))
               (cohcarrier_heckedata_to_ml r (V,e) gens op k alg thetabar) /\
              is_localized_module (poly_ring r gens)
               (ring_carrier(poly_ring r gens) DIFF
                cohcarrier_heckedata_mtheta r gens k alg thetabar)
               (V,cohcarrier_heckedata_op_alg_hom r (V,e) gens op)
               (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                \c. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
                      (ring_fractionate (poly_ring r gens)
                        (ring_carrier(poly_ring r gens) DIFF
                         cohcarrier_heckedata_mtheta r gens k alg thetabar) c))
               (cohcarrier_heckedata_to_ml r (V,e) gens op k alg thetabar)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_multsys (poly_ring r (gens:G->bool))
       (ring_carrier(poly_ring r gens) DIFF
        cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) thetabar)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
      MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module (poly_ring r (gens:G->bool))
       (V:B group,cohcarrier_heckedata_op_alg_hom r (V,e:A->B->B) gens op)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                     `op:G->B->B`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
      ASM_REWRITE_TAC[cohcarrier_heckedata_module];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`poly_ring (r:A ring) (gens:G->bool)`;
        `ring_localization (poly_ring (r:A ring) (gens:G->bool))
          (ring_carrier(poly_ring (r:A ring) (gens:G->bool)) DIFF
           cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) thetabar)`;
        `ring_fractionate (poly_ring (r:A ring) (gens:G->bool))
          (ring_carrier(poly_ring (r:A ring) (gens:G->bool)) DIFF
           cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) thetabar)`;
        `FST(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
            (gens:G->bool)
            (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K))`;
        `SND(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
            (gens:G->bool)
            (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K))`]
                MODULE_RESTRICT_SCALARS) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[PAIR] THEN MATCH_MP_TAC MODULE_COHCARRIER_HECKEDATA_ML THEN
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                     `op:G->B->B`; `k:K ring`; `alg:A->K`; `thetabar:G->K`]
        COHCARRIER_HECKEDATA_TO_ML) THEN
      ASM_REWRITE_TAC[cohcarrier_heckedata_module];
      REWRITE_TAC[cohcarrier_heckedata_ml; cohcarrier_heckedata_to_ml;
                  cohcarrier_heckedata_module] THEN
      MATCH_MP_TAC HDE_MODULE_FRACTIONATE_IS_LOCALIZED_MODULE THEN
      ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* An endomorphism that is linear over the polynomial ring poly_ring r gens  *)
(* is linear over r acting through the constants                             *)
(* (MODULE_HOMOMORPHISM_POLY_RING_IMP_CONST).                                *)
(* ========================================================================= *)
let MODULE_HOMOMORPHISM_POLY_RING_IMP_CONST = prove
 (`!(r:A ring) (gens:G->bool) (M:C group) rho f.
        module_homomorphism (poly_ring r gens) ((M,rho),(M,rho)) f
        ==> module_homomorphism r
             ((M,\a. rho (poly_const r a)),(M,\a. rho (poly_const r a))) f`,
  REWRITE_TAC[module_homomorphism] THEN MESON_TAC[POLY_CONST]);;

(* ========================================================================= *)
(* Let r be noetherian, local and m-adically complete with maximal ideal m,  *)
(* V a finitely generated r-module with commuting endomorphisms op g, and    *)
(* gens' = h0 INSERT IMAGE s gens with op' (s g) = op g, thetabar' (s g) =   *)
(* thetabar g and thetabar' h0 the value of z0 at thetabar. If (op' h0 -     *)
(* op(z0))^n maps V into m ML (through to_ml), then ML for (gens', op',      *)
(* thetabar') is isomorphic to ML for (gens, op, thetabar) by an r-linear    *)
(* map compatible with every op g.                                           *)
(* ========================================================================= *)
let COHCARRIER_HECKEDATA_EXISTS_LINEAR_EQUIV_ML_OF_TO_ML_OP_SUB_POW =
  let HDE_IOTA_BASIC =
  prove
   (`!(r:A ring) (gens:G->bool) (gens':H->bool) (s:G->H).
          (!g. g IN gens ==> s g IN gens')
          ==> ring_homomorphism (poly_ring r gens,poly_ring r gens')
               (poly_extend (r,poly_ring r gens') (poly_const r)
                            (\g. poly_var r (s g))) /\
              (!a. a IN ring_carrier r
                   ==> poly_extend (r,poly_ring r gens') (poly_const r)
                         (\g. poly_var r (s g)) (poly_const r a) =
                       poly_const r a) /\
              (!g. g IN gens
                   ==> poly_extend (r,poly_ring r gens') (poly_const r)
                         (\g. poly_var r (s g)) (poly_var r g) =
                       poly_var r (s g))`,
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_VAR];
      ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST];
      W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_VAR o lhand o snd) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_VAR]]) in
  let HDE_OPALG_IOTA =
  prove
   (`!(r:A ring) (N:C group) (eN:A->C->C) act (gens:G->bool) (gens':H->bool)
      (s:G->H) (opN:H->C->C).
          module r (N,eN) /\ module (poly_ring r gens) (N,act) /\
          (!a x. a IN ring_carrier r /\ x IN group_carrier N
                 ==> act (poly_const r a) x = eN a x) /\
          (!g. g IN gens ==> s g IN gens') /\
          (!h. h IN gens' ==> module_homomorphism r ((N,eN),(N,eN)) (opN h)) /\
          (!h h' x. h IN gens' /\ h' IN gens' /\ x IN group_carrier N
                    ==> opN h (opN h' x) = opN h' (opN h x)) /\
          (!g x. g IN gens /\ x IN group_carrier N
                 ==> opN (s g) x = act (poly_var r g) x)
          ==> !p x. p IN ring_carrier(poly_ring r gens) /\ x IN group_carrier N
                    ==> cohcarrier_heckedata_op_alg_hom r (N,eN) gens' opN
                         (poly_extend (r,poly_ring r gens') (poly_const r)
                            (\g. poly_var r (s g)) p) x =
                        act p x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`]
      HDE_IOTA_BASIC) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `iota = poly_extend (r:A ring,poly_ring r (gens':H->bool))
                         (poly_const r) (\g:G. poly_var r ((s:G->H) g))` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `N:C group`; `eN:A->C->C`; `gens':H->bool`;
                   `opN:H->C->C`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `hh = cohcarrier_heckedata_op_alg_hom (r:A ring)
                       (N:C group,eN:A->C->C) (gens':H->bool) (opN:H->C->C)`
                           THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `N:C group`; `eN:A->C->C`;
                   `IMAGE (opN:H->C->C) gens'`] MODULE_BICOMMUTANT_FAMILY) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `module (poly_ring r (gens:G->bool)) (N:C group,act:((G->num)->A)->C->C)`
     (fun th -> MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t th))
                  [MODULE_SMUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL]) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier(poly_ring r gens)
          ==> p IN ring_carrier(poly_ring r gens) /\
              !x. x IN group_carrier N ==> hh ((iota:((G->num)->A)->(H->num)->A)
                  p) x =
                                           (act:((G->num)->A)->C->C) p x`
     (fun th -> MESON_TAC[th]) THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier(poly_ring r gens)
          ==> (iota:((G->num)->A)->(H->num)->A) p IN ring_carrier(poly_ring r
              gens')`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (poly_ring r gens,poly_ring r gens')
                     (iota:((G->num)->A)->(H->num)->A)` THEN
      SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MATCH_MP_TAC POLY_RING_INDUCT THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `poly_const r (c:A) IN ring_carrier(poly_ring r
          (gens:G->bool))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`]
          RING_HOMOMORPHISM_POLY_CONST) THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION];
      X_GEN_TAC `g:G` THEN DISCH_TAC THEN ASM_SIMP_TAC[POLY_VAR; RESTRICTION];
      MAP_EVERY X_GEN_TAC [`p:(G->num)->A`; `q:(G->num)->A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD; RESTRICTION;
        MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME `ring_homomorphism (poly_ring
            (r:A ring) (gens:G->bool),
                       poly_ring r (gens':H->bool)) iota`);
        MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME `ring_homomorphism (poly_ring
            (r:A ring) (gens':H->bool),
                       module_bicommutant_family r (N:C group,eN:A->C->C)
                        (IMAGE (opN:H->C->C) gens')) hh`)];
      MAP_EVERY X_GEN_TAC [`p:(G->num)->A`; `q:(G->num)->A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RESTRICTION;
        MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME `ring_homomorphism (poly_ring
            (r:A ring) (gens:G->bool),
                       poly_ring r (gens':H->bool)) iota`);
        MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME `ring_homomorphism (poly_ring
            (r:A ring) (gens':H->bool),
                       module_bicommutant_family r (N:C group,eN:A->C->C)
                        (IMAGE (opN:H->C->C) gens')) hh`)]]) in
  let HDE_THETA_IOTA =
  prove
   (`!(r:A ring) (gens:G->bool) (gens':H->bool) (s:G->H) (k:K ring) alg
      thetabar thetabar'.
          ring_homomorphism (r,k) alg /\
          (!g. g IN gens ==> s g IN gens') /\
          (!h. h IN gens' ==> thetabar' h IN ring_carrier k) /\
          (!g. g IN gens ==> thetabar' (s g) = thetabar g)
          ==> !p. p IN ring_carrier(poly_ring r gens)
                  ==> poly_extend (r,k) alg thetabar'
                       (poly_extend (r,poly_ring r gens') (poly_const r)
                          (\g. poly_var r (s g)) p) =
                      poly_extend (r,k) alg thetabar p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`]
      HDE_IOTA_BASIC) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `iota = poly_extend (r:A ring,poly_ring r (gens':H->bool))
                         (poly_const r) (\g:G. poly_var r ((s:G->H) g))` THEN
    STRIP_TAC THEN X_GEN_TAC `p:(G->num)->A` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `gens:G->bool`; `alg:A->K`;
                   `thetabar:G->K`;
                   `\p. poly_extend (r,k) (alg:A->K) (thetabar':H->K)
                          ((iota:((G->num)->A)->(H->num)->A) p)`;
                   `p:(G->num)->A`] POLY_EXTEND_UNIQUE) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_homomorphism (poly_ring r (gens':H->bool),k:K ring)
                    (poly_extend (r,k) (alg:A->K) thetabar')`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM o_DEF] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring (r:A ring) (gens':H->bool)` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[POLY_EXTEND_CONST];
      ASM_SIMP_TAC[POLY_EXTEND_VAR]]) in
  let HDE_TAYLOR =
  prove
   (`!(r:A ring) (gens:G->bool) (gens':H->bool) (s:G->H) h0 z0.
          gens' = h0 INSERT IMAGE s gens /\
          z0 IN ring_carrier(poly_ring r gens)
          ==> !q. q IN ring_carrier(poly_ring r gens')
                  ==> ?q0 q1. q0 IN ring_carrier(poly_ring r gens) /\
                              q1 IN ring_carrier(poly_ring r gens') /\
                              q = ring_add (poly_ring r gens')
                                   (poly_extend (r,poly_ring r gens')
                                     (poly_const r) (\g. poly_var r (s g)) q0)
                                   (ring_mul (poly_ring r gens')
                                     (ring_sub (poly_ring r gens')
                                       (poly_var r h0)
                                       (poly_extend (r,poly_ring r gens')
                                         (poly_const r) (\g. poly_var r (s g))
                                         z0))
                                     q1)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`]
      HDE_IOTA_BASIC) THEN
    ANTS_TAC THENL [EXPAND_TAC "gens'" THEN
                    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN MESON_TAC[];
                    ALL_TAC] THEN
    ABBREV_TAC `iota = poly_extend (r:A ring,poly_ring r (gens':H->bool))
                         (poly_const r) (\g:G. poly_var r ((s:G->H) g))` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier(poly_ring r gens)
          ==> (iota:((G->num)->A)->(H->num)->A) p IN
              ring_carrier(poly_ring r (gens':H->bool))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (poly_ring r gens,poly_ring r gens')
                     (iota:((G->num)->A)->(H->num)->A)` THEN
      SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_var (r:A ring) (h0:H) IN
                  ring_carrier(poly_ring r (gens':H->bool))` ASSUME_TAC THENL
     [EXPAND_TAC "gens'" THEN REWRITE_TAC[POLY_VAR; IN_INSERT]; ALL_TAC] THEN
    ABBREV_TAC `d = ring_sub (poly_ring r (gens':H->bool)) (poly_var r h0)
                      ((iota:((G->num)->A)->(H->num)->A) z0)` THEN
    SUBGOAL_THEN `(d:(H->num)->A) IN ring_carrier(poly_ring r (gens':H->bool))`
    ASSUME_TAC THENL [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. q IN ring_carrier(poly_ring r (gens':H->bool))
          ==> q IN ring_carrier(poly_ring r gens') /\
              ?q0 q1. q0 IN ring_carrier(poly_ring r (gens:G->bool)) /\
                      q1 IN ring_carrier(poly_ring r gens') /\
                      q = ring_add (poly_ring r gens')
                           ((iota:((G->num)->A)->(H->num)->A) q0)
                           (ring_mul (poly_ring r gens') d q1)`
     (fun th -> MESON_TAC[th]) THEN
    MATCH_MP_TAC POLY_RING_INDUCT THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[POLY_CONST] THEN
      MAP_EVERY EXISTS_TAC [`poly_const r (c:A):(G->num)->A`;
                            `ring_0(poly_ring (r:A ring) (gens':H->bool))`] THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_ADD_RZERO; POLY_CONST];
      X_GEN_TAC `i:H` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[POLY_VAR] THEN
      SUBGOAL_THEN `(i:H) = h0 \/ ?x. i = (s:G->H) x /\ x IN gens`
      MP_TAC THENL
       [UNDISCH_TAC `(i:H) IN gens'` THEN EXPAND_TAC "gens'" THEN
        REWRITE_TAC[IN_INSERT; IN_IMAGE];
        ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [MAP_EVERY EXISTS_TAC [`z0:(G->num)->A`;
                              `ring_1(poly_ring (r:A ring) (gens':H->bool))`]
                                  THEN
        ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN EXPAND_TAC "d" THEN
        MATCH_MP_TAC(RING_RULE
         `!r (x:Z) y. x IN ring_carrier r /\ y IN ring_carrier r
                      ==> y = ring_add r x (ring_sub r y x)`) THEN
        ASM_SIMP_TAC[];
        MAP_EVERY EXISTS_TAC [`poly_var r (x:G):(G->num)->A`;
                              `ring_0(poly_ring (r:A ring) (gens':H->bool))`]
                                  THEN
        SUBGOAL_THEN `(s:G->H) x IN gens'` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_ADD_RZERO; POLY_VAR]];
      MAP_EVERY X_GEN_TAC [`p:(H->num)->A`; `q:(H->num)->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a0:(G->num)->A`
         (X_CHOOSE_THEN `a1:(H->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b0:(G->num)->A`
         (X_CHOOSE_THEN `b1:(H->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))))) THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_add (poly_ring (r:A ring) (gens:G->bool)) a0 b0`;
        `ring_add (poly_ring (r:A ring) (gens':H->bool)) a1 b1`] THEN
      ASM_SIMP_TAC[RING_ADD; MATCH_MP RING_HOMOMORPHISM_ADD
       (ASSUME `ring_homomorphism (poly_ring (r:A ring) (gens:G->bool),
                  poly_ring r (gens':H->bool)) iota`)] THEN
      MATCH_MP_TAC(RING_RULE
       `!r (a0:Z) a1 b0 b1 d.
          a0 IN ring_carrier r /\ a1 IN ring_carrier r /\
          b0 IN ring_carrier r /\ b1 IN ring_carrier r /\ d IN ring_carrier r
          ==> ring_add r (ring_add r a0 (ring_mul r d a1))
                         (ring_add r b0 (ring_mul r d b1)) =
              ring_add r (ring_add r a0 b0) (ring_mul r d (ring_add r a1 b1))`)
                  THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`p:(H->num)->A`; `q:(H->num)->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a0:(G->num)->A`
         (X_CHOOSE_THEN `a1:(H->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b0:(G->num)->A`
         (X_CHOOSE_THEN `b1:(H->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))))) THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul (poly_ring (r:A ring) (gens:G->bool)) a0 b0`;
        `ring_add (poly_ring r (gens':H->bool))
          (ring_add (poly_ring r gens')
            (ring_mul (poly_ring r gens') ((iota:((G->num)->A)->(H->num)->A) a0)
              b1)
            (ring_mul (poly_ring r gens') a1 (iota b0)))
          (ring_mul (poly_ring r gens') d (ring_mul (poly_ring r gens') a1
              b1))`]
      THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (poly_ring (r:A ring) (gens:G->bool),
                  poly_ring r (gens':H->bool)) iota`)] THEN
      CONJ_TAC THENL
       [REPEAT(FIRST [MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_MUL; CONJ_TAC])
           THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `!r (a0:Z) a1 b0 b1 d.
          a0 IN ring_carrier r /\ a1 IN ring_carrier r /\
          b0 IN ring_carrier r /\ b1 IN ring_carrier r /\ d IN ring_carrier r
          ==> ring_mul r (ring_add r a0 (ring_mul r d a1))
                         (ring_add r b0 (ring_mul r d b1)) =
              ring_add r (ring_mul r a0 b0)
               (ring_mul r d
                 (ring_add r (ring_add r (ring_mul r a0 b1) (ring_mul r a1 b0))
                   (ring_mul r d (ring_mul r a1 b1))))`) THEN
      ASM_SIMP_TAC[]]) in
  let HDE_IS_LOCALIZED_MODULE_LIFT_WD =
  prove
   (`!(r:A ring) S (G:B group) s (H:C group) t (N:D group) u f k
      y x a x' a' w w'.
          ring_multsys r S /\ module r (G,s) /\ module r (H,t) /\
          module r (N,u) /\
          module_homomorphism r ((G,s),(H,t)) f /\
          module_homomorphism r ((G,s),(N,u)) k /\
          (!x y. x IN group_carrier G /\ y IN group_carrier G /\ f x = f y
                 ==> ?c. c IN S /\ s c x = s c y) /\
          (!a z1 z2. a IN S /\ z1 IN group_carrier N /\
                     z2 IN group_carrier N /\ u a z1 = u a z2 ==> z1 = z2) /\
          y IN group_carrier H /\ x IN group_carrier G /\
          x' IN group_carrier G /\ a IN S /\ a' IN S /\
          t a y = f x /\ t a' y = f x' /\
          w IN group_carrier N /\ w' IN group_carrier N /\
          u a w = k x /\ u a' w' = k x'
          ==> w = w'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (a':A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT]) THEN
    SUBGOAL_THEN `(f:B->C) ((s:A->B->B) a' (x:B)) = f (s a (x':B))` MP_TAC THENL
     [ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
        [SYM th] THEN ASSUME_TAC th) THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM th] THEN ASSUME_TAC th) THEN
      ASM_SMT_TAC[MODULE_MUL_SMUL; RING_MUL_SYM];
      DISCH_TAC] THEN
    SUBGOAL_THEN `?c:A. c IN S /\ (s:A->B->B) c (s a' x) = s c (s a x')`
    (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THENL
     [FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASSUME_TAC th) THEN
      ASM_SMT_TAC[MODULE_SMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `k:B->D`) THEN
    MAP_EVERY (fun tm -> ASSUME_TAC(MATCH_MP MODULE_SMUL (ASSUME tm)) THEN
                         ASSUME_TAC(MATCH_MP MODULE_MUL_SMUL (ASSUME tm)))
     [`module r (G:B group,s:A->B->B)`; `module r (N:D group,u:A->D->D)`] THEN
    SUBGOAL_THEN `!b z. b IN ring_carrier r /\ z IN group_carrier G
                        ==> (u:A->D->D) b ((k:B->D) z) = k (s b z)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul r (a':A) a = ring_mul r a a'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(u:A->D->D) (ring_mul r c (ring_mul r a' a)) w =
                  u (ring_mul r c (ring_mul r a' a)) w'` ASSUME_TAC THENL
     [GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV)
        [ASSUME `ring_mul r (a':A) a = ring_mul r a a'`] THEN
      SIMP_TAC[MATCH_MP MODULE_MUL_SMUL (ASSUME
          `module r (N:D group,u:A->D->D)`);
               RING_MUL; ASSUME `(a:A) IN ring_carrier r`;
               ASSUME `(a':A) IN ring_carrier r`; ASSUME
                   `(c:A) IN ring_carrier r`;
               ASSUME `(w:D) IN group_carrier N`;
               ASSUME `(w':D) IN group_carrier N`] THEN
      REWRITE_TAC[ASSUME `(u:A->D->D) a w = k (x:B)`;
                  ASSUME `(u:A->D->D) a' w' = k (x':B)`] THEN
      SIMP_TAC[ASSUME `!b z. b IN ring_carrier r /\ z IN group_carrier G
                             ==> (u:A->D->D) b ((k:B->D) z) = k (s b z)`;
               MATCH_MP MODULE_SMUL (ASSUME `module r (G:B group,s:A->B->B)`);
               ASSUME `(a:A) IN ring_carrier r`;
               ASSUME `(a':A) IN ring_carrier r`; ASSUME
                   `(c:A) IN ring_carrier r`;
               ASSUME `(x:B) IN group_carrier G`;
               ASSUME `(x':B) IN group_carrier G`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul r (c:A) (ring_mul r a' a) IN S` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MULTSYS]; ASM_SMT_TAC[]]) in
  let HDE_LOCALIZED_LIFT_ALGEBRA =
  prove
   (`!(r:A ring) (G:B group) s (M:C group) v h a1 a2 m1 m2 x1 x2 c.
          module r (G,s) /\ module r (M,v) /\
          module_homomorphism r ((G,s),(M,v)) h /\
          a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ c IN ring_carrier r /\
          m1 IN group_carrier M /\ m2 IN group_carrier M /\
          x1 IN group_carrier G /\ x2 IN group_carrier G /\
          v a1 m1 = h x1 /\ v a2 m2 = h x2
          ==> v (ring_mul r a1 a2) (group_mul M m1 m2) =
              h (group_mul G (s a2 x1) (s a1 x2)) /\
              v a1 (v c m1) = h (s c x1) /\
              v (ring_1 r) m1 = m1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT]) THEN
    SUBGOAL_THEN `!z. z IN group_carrier M ==> (v:A->C->C) (ring_1 r) z = z`
    ASSUME_TAC THENL [ASM_SMT_TAC[module_def]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    MP_TAC(MATCH_MP MODULE_SMUL_MUL (ASSUME
        `module r (M:C group,v:A->C->C)`)) THEN
    MP_TAC(MATCH_MP MODULE_SMUL (ASSUME `module r (G:B group,s:A->B->B)`)) THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(MATCH_MP MODULE_MUL_SMUL (ASSUME
        `module r (M:C group,v:A->C->C)`)) THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(v:A->C->C) (ring_mul r a1 a2) m1 = v a2 (v a1 m1) /\
                    v (ring_mul r a1 a2) m2 = v a1 (v a2 m2)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        can (find_term ((=) `ring_mul (r:A ring)`)) (concl th) &&
        is_forall (concl th))) THEN
      ASM_SIMP_TAC[RING_MUL];
      ASM_SMT_TAC[RING_MUL_SYM]]) in
  let HDE_IS_LOCALIZED_MODULE_LIFT =
  prove
   (`!(r:A ring) S (G:B group) s (H:C group) t (N:D group) u f k.
          ring_multsys r S /\ module r (G,s) /\ module r (H,t) /\
          module r (N,u) /\
          module_homomorphism r ((G,s),(H,t)) f /\
          module_homomorphism r ((G,s),(N,u)) k /\
          is_localized_module r S (G,s) (H,t) f /\
          (!a z. a IN S /\ z IN group_carrier N
                 ==> ?!w. w IN group_carrier N /\ u a w = z)
          ==> ?g. module_homomorphism r ((H,t),(N,u)) g /\
                  !x. x IN group_carrier G ==> g (f x) = k x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(DESTRUCT_TAC "Ssub units surj eqv" o
      REWRITE_RULE[is_localized_module]) THEN
    SUBGOAL_THEN `!a:A. a IN S ==> a IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    SUBGOAL_THEN
        `(!x:B. x IN group_carrier G ==> (f:B->C) x IN group_carrier H) /\
                  (!x:B. x IN group_carrier G ==> (k:B->D) x IN
                      group_carrier N)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_ALT]; ALL_TAC] THEN
    SUBGOAL_THEN `!a z1 z2. a IN S /\ z1 IN group_carrier N /\
                            z2 IN group_carrier N /\ (u:A->D->D) a z1 = u a z2
                            ==> z1 = z2` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`a:A`; `(u:A->D->D) a z1`] (ASSUME
       `!a z. a IN S /\ z IN group_carrier N
              ==> ?!w. w IN group_carrier N /\ (u:A->D->D) a w = z`)) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
          (ASSUME `module r (N:D group,u:A->D->D)`)];
        REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
        DISCH_THEN(MP_TAC o SPECL [`z1:D`; `z2:D`] o CONJUNCT2) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC `g = \y:C. @w:D. w IN group_carrier N /\
                      ?x a. x IN group_carrier G /\ a IN S /\
                            (t:A->C->C) a y = (f:B->C) x /\ (u:A->D->D) a w =
                                (k:B->D) x` THEN
    SUBGOAL_THEN `!y w x a. y IN group_carrier H /\ w IN group_carrier N /\
                            x IN group_carrier G /\ a IN S /\
                            (t:A->C->C) a y = (f:B->C) x /\
                                (u:A->D->D) a w = k x
                            ==> (g:C->D) y = w` (LABEL_TAC "char") THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `w':D` THEN BETA_TAC THEN
      EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `x':B` (X_CHOOSE_THEN `a':A` STRIP_ASSUME_TAC))) THEN
        MP_TAC(ISPECL [`r:A ring`; `S:A->bool`; `G:B group`; `s:A->B->B`;
                       `H:C group`; `t:A->C->C`; `N:D group`; `u:A->D->D`;
                       `f:B->C`; `k:B->D`; `y:C`; `x':B`; `a':A`; `x:B`; `a:A`;
                       `w':D`; `w:D`] HDE_IS_LOCALIZED_MODULE_LIFT_WD) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY EXISTS_TAC [`x:B`; `a:A`] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN group_carrier H
                      ==> ?x a. x IN group_carrier G /\ a IN S /\
                                (t:A->C->C) a y = (f:B->C) x /\
                                (g:C->D) y IN group_carrier N /\
                                (u:A->D->D) a (g y) = (k:B->D)
                                    x` (LABEL_TAC "rep") THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `?x a. x IN group_carrier G /\ a IN S /\
                          (t:A->C->C) a y = (f:B->C) x` STRIP_ASSUME_TAC THENL
       [USE_THEN "surj" (fun th -> ACCEPT_TAC (MP (SPEC `y:C` th)
          (ASSUME `(y:C) IN group_carrier H`)));
        ALL_TAC] THEN
      SUBGOAL_THEN `?w. w IN group_carrier N /\ (u:A->D->D) a w = k (x:B)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(SPECL [`a:A`; `(k:B->D) x`] (ASSUME
         `!a z. a IN S /\ z IN group_carrier N
                ==> ?!w. w IN group_carrier N /\ (u:A->D->D) a w = z`)) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[]; REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[]];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `a:A`] THEN
      USE_THEN "char" (MP_TAC o SPECL [`y:C`; `w:D`; `x:B`; `a:A`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `g:C->D` THEN REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      USE_THEN "rep" (fun th -> MP_TAC (MP (SPEC `y:C` th)
      (ASSUME `(y:C) IN group_carrier H`))) THEN
      MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`y1:C`; `y2:C`] THEN STRIP_TAC THEN
      USE_THEN "rep" (fun th -> MP_TAC (MP (SPEC `y1:C` th)
      (ASSUME `(y1:C) IN group_carrier H`))) THEN
      USE_THEN "rep" (fun th -> MP_TAC (MP (SPEC `y2:C` th)
      (ASSUME `(y2:C) IN group_carrier H`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `x2:B` (X_CHOOSE_THEN `a2:A`
          STRIP_ASSUME_TAC)) THEN
      DISCH_THEN(X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `a1:A`
          STRIP_ASSUME_TAC)) THEN
      REMOVE_THEN "char" MATCH_MP_TAC THEN REMOVE_THEN "rep" (K ALL_TAC) THEN
      MAP_EVERY EXISTS_TAC [`group_mul G ((s:A->B->B) a2 x1) (s a1 x2)`;
      `ring_mul r (a1:A) a2`] THEN
      SUBGOAL_THEN `(a1:A) IN ring_carrier r /\ (a2:A) IN ring_carrier r`
          STRIP_ASSUME_TAC THENL
      [CONJ_TAC THEN MATCH_MP_TAC(ASSUME
          `!a:A. a IN S ==> a IN ring_carrier r`) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `H:C group`;
      `t:A->C->C`; `f:B->C`; `a1:A`; `a2:A`; `y1:C`; `y2:C`;
      `x1:B`; `x2:B`; `ring_1 r:A`] HDE_LOCALIZED_LIFT_ALGEBRA) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `N:D group`;
      `u:A->D->D`; `k:B->D`; `a1:A`; `a2:A`;
      `(g:C->D) y1`; `(g:C->D) y2`; `x1:B`; `x2:B`; `ring_1 r:A`]
      HDE_LOCALIZED_LIFT_ALGEBRA) THEN
      ASM_REWRITE_TAC[RING_1] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC GROUP_MUL THEN REPEAT CONJ_TAC) THEN
      TRY(MATCH_MP_TAC(MATCH_MP MODULE_SMUL
      (ASSUME `module r (G:B group,s:A->B->B)`)) THEN CONJ_TAC) THEN
      FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
      MESON_TAC[RING_MULTSYS; ASSUME `ring_multsys r (S:A->bool)`;
      ASSUME `(a1:A) IN S`; ASSUME `(a2:A) IN S`]];
      MAP_EVERY X_GEN_TAC [`c:A`; `y:C`] THEN STRIP_TAC THEN
      USE_THEN "rep" (fun th -> MP_TAC (MP (SPEC `y:C` th)
      (ASSUME `(y:C) IN group_carrier H`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A`
          STRIP_ASSUME_TAC)) THEN
      REMOVE_THEN "char" MATCH_MP_TAC THEN REMOVE_THEN "rep" (K ALL_TAC) THEN
      MAP_EVERY EXISTS_TAC [`(s:A->B->B) c x`; `a:A`] THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
      [MATCH_MP_TAC(ASSUME `!a:A. a IN S ==> a IN ring_carrier r`) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `H:C group`;
      `t:A->C->C`; `f:B->C`; `a:A`; `a:A`; `y:C`; `y:C`;
      `x:B`; `x:B`; `c:A`] HDE_LOCALIZED_LIFT_ALGEBRA) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `N:D group`;
      `u:A->D->D`; `k:B->D`; `a:A`; `a:A`;
      `(g:C->D) y`; `(g:C->D) y`; `x:B`; `x:B`; `c:A`]
      HDE_LOCALIZED_LIFT_ALGEBRA) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
      REPEAT CONJ_TAC THEN
      FIRST (map (fun tm -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME tm)) THEN
      ASM_REWRITE_TAC[] THEN NO_TAC)
      [`module r (G:B group,s:A->B->B)`; `module r (H:C group,t:A->C->C)`;
      `module r (N:D group,u:A->D->D)`] @ [ASM_REWRITE_TAC[] THEN NO_TAC]);
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      REMOVE_THEN "char" MATCH_MP_TAC THEN REMOVE_THEN "rep" (K ALL_TAC) THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `ring_1 r:A`] THEN
      SUBGOAL_THEN
          `(f:B->C) x IN group_carrier H /\ (k:B->D) x IN group_carrier N`
      STRIP_ASSUME_TAC THENL
      [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL (ASSUME
          `module r (H:C group,t:A->C->C)`);
      MATCH_MP MODULE_1_SMUL (ASSUME `module r (N:D group,u:A->D->D)`);
      MATCH_MP (CONJUNCT1(CONJUNCT2 RING_MULTSYS))
      (ASSUME `ring_multsys r (S:A->bool)`)]]) in
  let HDE_LOCALIZED_ROUNDTRIP =
  prove
   (`!(r:A ring) S (G:B group) s (H:C group) t (N:D group) u f k g h.
          ring_multsys r S /\ module r (H,t) /\ module r (N,u) /\
          is_localized_module r S (G,s) (H,t) f /\
          module_homomorphism r ((H,t),(N,u)) g /\
          module_homomorphism r ((N,u),(H,t)) h /\
          (!x. x IN group_carrier G ==> g (f x) = k x) /\
          (!x. x IN group_carrier G ==> h (k x) = f x)
          ==> !y. y IN group_carrier H ==> h (g y) = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    FIRST_ASSUM(DESTRUCT_TAC "Ssub units surj eqv" o
      REWRITE_RULE[is_localized_module]) THEN
    USE_THEN "surj" (fun th -> MP_TAC (MP (SPEC `y:C` th)
      (ASSUME `(y:C) IN group_carrier H`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT] (ASSUME
      `module_homomorphism r ((H:C group,t:A->C->C),(N:D
          group,u:A->D->D)) g`)) THEN
    MP_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT] (ASSUME
      `module_homomorphism r ((N:D group,u:A->D->D),(H:C
          group,t:A->C->C)) h`)) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:C->D) y IN group_carrier N /\
                  (h:D->C) (g y) IN group_carrier H /\
                  (t:A->C->C) a y IN group_carrier H`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL
          (ASSUME `module r (H:C group,t:A->C->C)`)) THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:A->C->C) a ((h:D->C) ((g:C->D) y)) = t a y`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(h:D->C) ((g:C->D) ((t:A->C->C) a y))` THEN
      CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS `(h:D->C) ((u:A->D->D) a ((g:C->D) y))` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        SUBST1_TAC(ASSUME `(t:A->C->C) a y = (f:B->C) x`) THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "units" (MP_TAC o SPECL [`a:A`; `(t:A->C->C) a y`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`(h:D->C) ((g:C->D) y)`; `y:C`] o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC]) in
  let HDE_IS_LOCALIZED_MODULE_ISOMORPHISM =
  prove
   (`!(r:A ring) S (G:B group) s (H:C group) t (N:D group) u f k.
          ring_multsys r S /\ module r (G,s) /\ module r (H,t) /\
          module r (N,u) /\
          module_homomorphism r ((G,s),(H,t)) f /\
          module_homomorphism r ((G,s),(N,u)) k /\
          is_localized_module r S (G,s) (H,t) f /\
          is_localized_module r S (G,s) (N,u) k
          ==> ?g. module_isomorphism r ((H,t),(N,u)) g /\
                  !x. x IN group_carrier G ==> g (f x) = k x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `S:A->bool`; `G:B group`; `s:A->B->B`;
                   `N:D group`; `u:A->D->D`; `H:C group`; `t:A->C->C`;
                   `k:B->D`; `f:B->C`] HDE_IS_LOCALIZED_MODULE_LIFT) THEN
    MP_TAC(ISPECL [`r:A ring`; `S:A->bool`; `G:B group`; `s:A->B->B`;
                   `H:C group`; `t:A->C->C`; `N:D group`; `u:A->D->D`;
                   `f:B->C`; `k:B->D`] HDE_IS_LOCALIZED_MODULE_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ACCEPT_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[is_localized_module]
       (ASSUME `is_localized_module r S (G:B group,s:A->B->B)
                  (N:D group,u:A->D->D) k`))));
      DISCH_THEN(X_CHOOSE_THEN `g12:C->D` STRIP_ASSUME_TAC)] THEN
    ANTS_TAC THENL
     [ACCEPT_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[is_localized_module]
       (ASSUME `is_localized_module r S (G:B group,s:A->B->B)
                  (H:C group,t:A->C->C) f`))));
      DISCH_THEN(X_CHOOSE_THEN `g21:D->C` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `g12:C->D` THEN
    ASM_REWRITE_TAC[module_isomorphism; group_isomorphism] THEN
    EXISTS_TAC `g21:D->C` THEN REWRITE_TAC[group_isomorphisms] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ASSUME `module_homomorphism r
        ((H:C group,t:A->C->C),(N:D group,u:A->D->D)) g12`) THEN
      SIMP_TAC[module_homomorphism];
      MP_TAC(ASSUME `module_homomorphism r
        ((N:D group,u:A->D->D),(H:C group,t:A->C->C)) g21`) THEN
      SIMP_TAC[module_homomorphism];
      MP_TAC(ISPECL [`r:A ring`; `S:A->bool`; `G:B group`; `s:A->B->B`;
                     `H:C group`; `t:A->C->C`; `N:D group`; `u:A->D->D`;
                     `f:B->C`; `k:B->D`; `g12:C->D`; `g21:D->C`]
        HDE_LOCALIZED_ROUNDTRIP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      MP_TAC(ISPECL [`r:A ring`; `S:A->bool`; `G:B group`; `s:A->B->B`;
                     `N:D group`; `u:A->D->D`; `H:C group`; `t:A->C->C`;
                     `k:B->D`; `f:B->C`; `g21:D->C`; `g12:C->D`]
        HDE_LOCALIZED_ROUNDTRIP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]) in
  let HDE_MODULE_MLR =
  prove
   (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
      thetabar.
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k)
          ==> module r
               (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                \a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
                      (ring_fractionate (poly_ring r gens)
                        (ring_carrier(poly_ring r gens) DIFF
                         cohcarrier_heckedata_mtheta r gens k alg thetabar)
                        (poly_const r a)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC
     `ring_localization (poly_ring (r:A ring) gens)
       (ring_carrier(poly_ring r gens) DIFF
        cohcarrier_heckedata_mtheta r (gens:G->bool) (k:K ring) (alg:A->K)
          thetabar)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `poly_ring (r:A ring) (gens:G->bool)`;
        `ring_localization (poly_ring (r:A ring) gens)
          (ring_carrier(poly_ring r gens) DIFF
           cohcarrier_heckedata_mtheta r (gens:G->bool) (k:K ring) (alg:A->K)
             thetabar)`;
        `poly_const r:A->(G->num)->A`;
        `ring_fractionate (poly_ring (r:A ring) gens)
          (ring_carrier(poly_ring r gens) DIFF
           cohcarrier_heckedata_mtheta r (gens:G->bool) (k:K ring) (alg:A->K)
             thetabar)`] RING_HOMOMORPHISM_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN
      MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
      MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[PAIR] THEN
      MATCH_MP_TAC MODULE_COHCARRIER_HECKEDATA_ML THEN ASM_REWRITE_TAC[]]) in
  let HDE_LIFT0 =
  prove
   (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
      thetabar opz.
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
          module_homomorphism r ((V,e),(V,e)) opz /\
          (!g x. g IN gens /\ x IN group_carrier V ==> opz (op g x) = op g (opz
              x))
          ==> ?L. module_homomorphism (poly_ring r gens)
                   ((FST(cohcarrier_heckedata_ml r (V,e) gens op k alg
                       thetabar),
                     \c. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                               thetabar)
                           (ring_fractionate (poly_ring r gens)
                             (ring_carrier(poly_ring r gens) DIFF
                              cohcarrier_heckedata_mtheta r gens k alg thetabar)
                             c)),
                    (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg
                        thetabar),
                     \c. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                               thetabar)
                           (ring_fractionate (poly_ring r gens)
                             (ring_carrier(poly_ring r gens) DIFF
                              cohcarrier_heckedata_mtheta r gens k alg thetabar)
                             c))) L /\
                  !x. x IN group_carrier V
                      ==> L (cohcarrier_heckedata_to_ml r (V,e) gens op k alg
                               thetabar x) =
                          cohcarrier_heckedata_to_ml r (V,e) gens op k alg
                            thetabar (opz x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                   `op:G->B->B`; `k:K ring`; `alg:A->K`; `thetabar:G->K`]
      COHCARRIER_HECKEDATA_ML_BASICS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism (poly_ring (r:A ring) (gens:G->bool))
       ((V:B group,cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B
           group,e:A->B->B) (gens:G->bool)
           (op:G->B->B)),(V,cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B
           group,e:A->B->B) (gens:G->bool) (op:G->B->B))) (opz:B->B)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                     `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                     `IMAGE (op:G->B->B) gens`] MODULE_BICOMMUTANT_FAMILY) THEN
      ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `!p x. p IN ring_carrier(poly_ring r gens) /\ x IN group_carrier V
              ==> (opz:B->B) (cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B
                  group,e:A->B->B) (gens:G->bool) (op:G->B->B) p x) =
                  cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B
                  group,e:A->B->B) (gens:G->bool) (op:G->B->B) p (opz x)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN
         `cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B group,e:A->B->B)
             (gens:G->bool) (op:G->B->B) p IN ring_carrier
            (module_bicommutant_family r (V,e) (IMAGE op gens))`
        MP_TAC THENL
         [UNDISCH_TAC
           `ring_homomorphism (poly_ring r gens,
              module_bicommutant_family r (V,e) (IMAGE op gens))
                  (cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B
                  group,e:A->B->B) (gens:G->bool) (op:G->B->B))` THEN
          REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          ASM_SMT_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `opz:B->B` o CONJUNCT2 o CONJUNCT2) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]; ASM_SMT_TAC[]];
        ALL_TAC] THEN
      UNDISCH_TAC `module_homomorphism r ((V:B group,e:A->B->B),(V,e)) opz` THEN
      REWRITE_TAC[module_homomorphism] THEN SIMP_TAC[] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`poly_ring (r:A ring) (gens:G->bool)`; `(ring_carrier(poly_ring (r:A ring)
         (gens:G->bool)) DIFF cohcarrier_heckedata_mtheta r gens (k:K ring)
         (alg:A->K) (thetabar:G->K))`; `V:B group`;
         `cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B group,e:A->B->B)
         (gens:G->bool) (op:G->B->B)`;
      `FST(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
          (gens:G->bool) (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K))`;
          `(\c. SND(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
          (gens:G->bool) (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K))
          (ring_fractionate (poly_ring (r:A ring) (gens:G->bool))
          (ring_carrier(poly_ring (r:A ring) (gens:G->bool)) DIFF
          cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
          (thetabar:G->K)) c))`; `FST(cohcarrier_heckedata_ml (r:A ring) (V:B
          group,e:A->B->B) (gens:G->bool) (op:G->B->B) (k:K ring) (alg:A->K)
          (thetabar:G->K))`; `(\c. SND(cohcarrier_heckedata_ml (r:A ring) (V:B
          group,e:A->B->B) (gens:G->bool) (op:G->B->B) (k:K ring) (alg:A->K)
          (thetabar:G->K)) (ring_fractionate (poly_ring (r:A ring)
          (gens:G->bool)) (ring_carrier(poly_ring (r:A ring) (gens:G->bool))
          DIFF cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
          (thetabar:G->K)) c))`;
      `cohcarrier_heckedata_to_ml (r:A ring) (V:B group,e:A->B->B)
          (gens:G->bool) (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)`;
          `\x. cohcarrier_heckedata_to_ml (r:A ring) (V:B group,e:A->B->B)
          (gens:G->bool) (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)
          ((opz:B->B) x)`] HDE_IS_LOCALIZED_MODULE_LIFT) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(\x. cohcarrier_heckedata_to_ml (r:A ring) (V:B
         group,e:A->B->B) (gens:G->bool) (op:G->B->B) (k:K ring) (alg:A->K)
         (thetabar:G->K) ((opz:B->B) x)) = cohcarrier_heckedata_to_ml (r:A ring)
         (V:B group,e:A->B->B) (gens:G->bool) (op:G->B->B) (k:K ring) (alg:A->K)
         (thetabar:G->K) o opz`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(V:B group,cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B
          group,e:A->B->B) (gens:G->bool) (op:G->B->B))` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `is_localized_module (poly_ring (r:A ring) (gens:G->bool))
          (ring_carrier(poly_ring (r:A ring) (gens:G->bool)) DIFF
          cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
          (thetabar:G->K))
        (V:B group,cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B
            group,e:A->B->B) (gens:G->bool) (op:G->B->B))
            (FST(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
            (gens:G->bool) (op:G->B->B) (k:K ring) (alg:A->K)
            (thetabar:G->K)),(\c. SND(cohcarrier_heckedata_ml (r:A ring) (V:B
            group,e:A->B->B) (gens:G->bool) (op:G->B->B) (k:K ring) (alg:A->K)
            (thetabar:G->K)) (ring_fractionate (poly_ring (r:A ring)
            (gens:G->bool)) (ring_carrier(poly_ring (r:A ring) (gens:G->bool))
            DIFF cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
            (thetabar:G->K)) c))) (cohcarrier_heckedata_to_ml (r:A ring) (V:B
            group,e:A->B->B) (gens:G->bool) (op:G->B->B) (k:K ring) (alg:A->K)
            (thetabar:G->K))` THEN
      REWRITE_TAC[is_localized_module] THEN SMT_TAC[]]) in
  let HDE_MLV_OPS =
  prove
   (`!(r:A ring) (gens:G->bool) (gens':H->bool) (s:G->H) h0 (M:C group)
      rho L.
          module (poly_ring r gens) (M,rho) /\
          module_homomorphism (poly_ring r gens) ((M,rho),(M,rho)) L /\
          gens' = h0 INSERT IMAGE s gens /\ ~(h0 IN IMAGE s gens) /\
          (!g g'. g IN gens /\ g' IN gens /\ s g = s g' ==> g = g')
          ==> ?opM. opM h0 = L /\
                    (!g. g IN gens ==> opM (s g) = rho (poly_var r g)) /\
                    (!h. h IN gens'
                         ==> module_homomorphism r
                              ((M,\a. rho (poly_const r a)),
                               (M,\a. rho (poly_const r a))) (opM h)) /\
                    (!h h' y. h IN gens' /\ h' IN gens' /\ y IN group_carrier M
                              ==> opM h (opM h' y) = opM h' (opM h y))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `\h:H. if h = h0 then (L:C->C)
                      else rho (poly_var (r:A ring) (@g:G. g IN gens /\ s g =
                          h))` THEN
    BETA_TAC THEN CONJ_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!g:G. g IN gens ==> ~((s:G->H) g = h0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `!g:G. g IN gens ==> (@g'. g' IN gens /\ (s:G->H) g' = s g) =
        g`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN SELECT_ELIM_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. c IN ring_carrier(poly_ring (r:A ring) (gens:G->bool))
          ==> module_homomorphism (poly_ring r gens)
               ((M:C group,rho),(M,rho)) (rho c)`
    ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_HOMOMORPHISM_SCALAR]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!h:H. h IN gens'
            ==> h = h0 \/
                ?g:G. g IN gens /\ h = s g`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c y. c IN ring_carrier(poly_ring (r:A ring) (gens:G->bool)) /\
            y IN group_carrier (M:C group)
            ==> (L:C->C) (rho c y) = rho c (L y)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `module_homomorphism (poly_ring (r:A ring) (gens:G->bool))
                     ((M:C group,rho),(M,rho)) (L:C->C)` THEN
      SIMP_TAC[module_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c c' y. c IN ring_carrier(poly_ring (r:A ring) (gens:G->bool)) /\
               c' IN ring_carrier(poly_ring r gens) /\
               y IN group_carrier (M:C group)
               ==> rho c (rho c' y) = rho c' (rho c y)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:G->bool)`; `M:C group`;
                     `rho:((G->num)->A)->C->C`] MODULE_MUL_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[RING_MUL_SYM];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `h:H` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_disj(snd(strip_forall(concl th))) ||
         (try is_disj(rand(snd(strip_forall(concl th)))) with Failure _ ->
             false)
         then DISJ_CASES_TAC(MATCH_MP th (ASSUME `(h:H) IN gens'`)) else NO_TAC)
      THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
           MODULE_HOMOMORPHISM_POLY_RING_IMP_CONST THEN
        EXISTS_TAC `gens:G->bool` THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(X_CHOOSE_THEN `g:G` STRIP_ASSUME_TAC) THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_POLY_RING_IMP_CONST
            THEN
        EXISTS_TAC `gens:G->bool` THEN ASM_SIMP_TAC[POLY_VAR]];
      MAP_EVERY X_GEN_TAC [`h:H`; `h':H`; `y:C`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!u:H. u IN gens'
              ==> (\h:H. if h = h0 then (L:C->C)
                         else rho (poly_var (r:A ring)
                                    (@g:G. g IN gens /\ s g = h))) u = L \/
                  ?c. c IN ring_carrier(poly_ring r gens) /\
                      (\h:H. if h = h0 then L
                             else rho (poly_var r
                                    (@g:G. g IN gens /\ s g = h))) u = rho c`
      MP_TAC THENL
       [X_GEN_TAC `u:H` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(DISJ_CASES_TAC o C MATCH_MP (ASSUME `(u:H) IN gens'`) o
          check (fun th -> try is_disj(rand(snd(strip_forall(concl th))))
                           with Failure _ -> false)) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(X_CHOOSE_THEN `g:G` STRIP_ASSUME_TAC) THEN
        DISJ2_TAC THEN EXISTS_TAC `poly_var (r:A ring) (g:G)` THEN
        ASM_SIMP_TAC[POLY_VAR];
        ALL_TAC] THEN
      BETA_TAC THEN
      DISCH_THEN(fun th -> MP_TAC(SPEC `h:H` th) THEN MP_TAC(SPEC `h':H` th))
          THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]) in
  let HDE_OPALG_INTERTWINE =
  prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (M:C group) (eM:A->C->C)
      (gens':H->bool) (opV:H->B->B) (opM:H->C->C) (tr:B->C).
          module r (V,e) /\ module r (M,eM) /\
          (!h. h IN gens' ==> module_homomorphism r ((V,e),(V,e)) (opV h)) /\
          (!h h' x. h IN gens' /\ h' IN gens' /\ x IN group_carrier V
                    ==> opV h (opV h' x) = opV h' (opV h x)) /\
          (!h. h IN gens' ==> module_homomorphism r ((M,eM),(M,eM)) (opM h)) /\
          (!h h' y. h IN gens' /\ h' IN gens' /\ y IN group_carrier M
                    ==> opM h (opM h' y) = opM h' (opM h y)) /\
          module_homomorphism r ((V,e),(M,eM)) tr /\
          (!h x. h IN gens' /\ x IN group_carrier V
                 ==> tr (opV h x) = opM h (tr x))
          ==> !q x. q IN ring_carrier(poly_ring r gens') /\ x IN group_carrier V
                    ==> tr (cohcarrier_heckedata_op_alg_hom r (V,e) gens' opV q
                        x) =
                        cohcarrier_heckedata_op_alg_hom r (M,eM) gens' opM q
                          (tr x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens':H->bool`;
                   `opV:H->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `hV = cohcarrier_heckedata_op_alg_hom (r:A ring)
                       (V:B group,e:A->B->B) (gens':H->bool) (opV:H->B->B)` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`; `gens':H->bool`;
                   `opM:H->C->C`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `hM = cohcarrier_heckedata_op_alg_hom (r:A ring)
                       (M:C group,eM:A->C->C) (gens':H->bool) (opM:H->C->C)`
                           THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                   `IMAGE (opV:H->B->B) gens'`] MODULE_BICOMMUTANT_FAMILY) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`;
                   `IMAGE (opM:H->C->C) gens'`] MODULE_BICOMMUTANT_FAMILY) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier V ==> (tr:B->C) x IN group_carrier M) /\
      (!x y. x IN group_carrier V /\ y IN group_carrier V
             ==> tr (group_mul V x y) = group_mul M (tr x) (tr y)) /\
      (!a x. a IN ring_carrier r /\ x IN group_carrier V
             ==> tr ((e:A->B->B) a x) = (eM:A->C->C) a (tr x))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `module_homomorphism (r:A ring)
                     ((V:B group,e:A->B->B),(M:C group,eM:A->C->C)) tr` THEN
      SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
               FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p x. p IN ring_carrier(poly_ring (r:A ring) (gens':H->bool)) /\
            x IN group_carrier V ==> (hV:((H->num)->A)->B->B) p x IN
                                     group_carrier V`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC `ring_homomorphism (poly_ring (r:A ring) (gens':H->bool),
                     module_bicommutant_family r (V:B group,e:A->B->B)
                      (IMAGE (opV:H->B->B) gens')) hV` THEN
      ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `p:(H->num)->A` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; module_homomorphism; group_homomorphism;
                      SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. q IN ring_carrier(poly_ring (r:A ring) (gens':H->bool))
          ==> q IN ring_carrier(poly_ring r gens') /\
              !x. x IN group_carrier V
                  ==> (tr:B->C) ((hV:((H->num)->A)->B->B) q x) =
                      (hM:((H->num)->A)->C->C) q (tr x)`
     (fun th -> MESON_TAC[th]) THEN
    MATCH_MP_TAC POLY_RING_INDUCT THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `poly_const r (c:A) IN ring_carrier(poly_ring r (gens':H->bool))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `gens':H->bool`]
          RING_HOMOMORPHISM_POLY_CONST) THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION];
      X_GEN_TAC `h:H` THEN DISCH_TAC THEN ASM_SIMP_TAC[POLY_VAR; RESTRICTION];
      MAP_EVERY X_GEN_TAC [`p:(H->num)->A`; `q:(H->num)->A`] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD; RESTRICTION;
        MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME
         `ring_homomorphism (poly_ring (r:A ring) (gens':H->bool),
            module_bicommutant_family r (V:B group,e:A->B->B)
             (IMAGE (opV:H->B->B) gens')) hV`);
        MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME
         `ring_homomorphism (poly_ring (r:A ring) (gens':H->bool),
            module_bicommutant_family r (M:C group,eM:A->C->C)
             (IMAGE (opM:H->C->C) gens')) hM`)];
      MAP_EVERY X_GEN_TAC [`p:(H->num)->A`; `q:(H->num)->A`] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RESTRICTION;
        MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
         `ring_homomorphism (poly_ring (r:A ring) (gens':H->bool),
            module_bicommutant_family r (V:B group,e:A->B->B)
             (IMAGE (opV:H->B->B) gens')) hV`);
        MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
         `ring_homomorphism (poly_ring (r:A ring) (gens':H->bool),
            module_bicommutant_family r (M:C group,eM:A->C->C)
             (IMAGE (opM:H->C->C) gens')) hM`)]]) in
  let HDE_MLV_ALG =
  prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
      (gens':H->bool) (op':H->B->B) (s:G->H) (h0:H) (M:C group)
      (rho:((G->num)->A)->C->C) (toV:B->C) (opM:H->C->C).
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          (!h. h IN gens' ==> module_homomorphism r ((V,e),(V,e)) (op' h)) /\
          (!h h' x. h IN gens' /\ h' IN gens' /\ x IN group_carrier V
                    ==> op' h (op' h' x) = op' h' (op' h x)) /\
          gens' = h0 INSERT IMAGE s gens /\
          (!g. g IN gens ==> op' (s g) = op g) /\
          module (poly_ring r gens) (M,rho) /\
          module r (M,\a. rho (poly_const r a)) /\
          module_homomorphism (poly_ring r gens)
           ((V,cohcarrier_heckedata_op_alg_hom r (V,e) gens op),(M,rho)) toV /\
          (!x. x IN group_carrier V ==> opM h0 (toV x) = toV (op' h0 x)) /\
          (!g. g IN gens ==> opM (s g) = rho (poly_var r g)) /\
          (!h. h IN gens'
               ==> module_homomorphism r
                    ((M,\a. rho (poly_const r a)),
                     (M,\a. rho (poly_const r a))) (opM h)) /\
          (!h h' y. h IN gens' /\ h' IN gens' /\ y IN group_carrier M
                    ==> opM h (opM h' y) = opM h' (opM h y))
          ==> module (poly_ring r gens')
               (M,cohcarrier_heckedata_op_alg_hom r
                   (M,\a. rho (poly_const r a)) gens' opM) /\
              (!p y. p IN ring_carrier(poly_ring r gens) /\ y IN group_carrier M
                     ==> cohcarrier_heckedata_op_alg_hom r
                          (M,\a. rho (poly_const r a)) gens' opM
                          (poly_extend (r,poly_ring r gens') (poly_const r)
                             (\g. poly_var r (s g)) p) y =
                         rho p y) /\
              (!q x. q IN ring_carrier(poly_ring r gens') /\ x IN group_carrier
                  V
                     ==> cohcarrier_heckedata_op_alg_hom r
                          (M,\a. rho (poly_const r a)) gens' opM q (toV x) =
                         toV (cohcarrier_heckedata_op_alg_hom r (V,e) gens' op'
                                q x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `gens' = (h0:H) INSERT IMAGE (s:G->H) gens`
      then ASSUME_TAC(SYM th) else failwith "no") THEN
    SUBGOAL_THEN `!g. g IN gens ==> (s:G->H) g IN gens'` ASSUME_TAC THENL
     [EXPAND_TAC "gens'" THEN REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                   `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!a. a IN ring_carrier r
          ==> poly_const r (a:A) IN ring_carrier(poly_ring r (gens:G->bool))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`]
        RING_HOMOMORPHISM_POLY_CONST) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism r ((V,e),(M,\a. (rho:((G->num)->A)->C->C)
                                            (poly_const r a))) (toV:B->C) /\
      !g x. g IN gens /\ x IN group_carrier V
            ==> rho (poly_var r g) (toV x) = toV ((op:G->B->B) g x)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `module_homomorphism (poly_ring r (gens:G->bool))
         ((V:B group,cohcarrier_heckedata_op_alg_hom r (V,e:A->B->B) gens op),
          (M:C group,rho:((G->num)->A)->C->C)) (toV:B->C)` THEN
      REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`poly_const r (a:A):(G->num)->A`; `x:B`]);
        FIRST_X_ASSUM(MP_TAC o SPECL [`poly_var (r:A ring) (g:G)`; `x:B`])] THEN
      ASM_SIMP_TAC[RESTRICTION; POLY_VAR];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `M:C group`;
                     `\a. (rho:((G->num)->A)->C->C) (poly_const r a)`;
                     `gens':H->bool`; `opM:H->C->C`]
         MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
      ASM_REWRITE_TAC[cohcarrier_heckedata_module];
      MP_TAC(ISPECL [`r:A ring`; `M:C group`;
                     `\a. (rho:((G->num)->A)->C->C) (poly_const r a)`;
                     `rho:((G->num)->A)->C->C`; `gens:G->bool`;
                     `gens':H->bool`; `s:G->H`; `opM:H->C->C`]
         HDE_OPALG_IOTA) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
      MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `M:C group`;
                     `\a. (rho:((G->num)->A)->C->C) (poly_const r a)`;
                     `gens':H->bool`; `op':H->B->B`; `opM:H->C->C`;
                     `toV:B->C`] HDE_OPALG_INTERTWINE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "gens'" THEN
        REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC th THEN ASM_REWRITE_TAC[])]]) in
  let HDE_ITER_COMMUTE =
  prove
   (`!(s:C->bool) (f:C->C) (h:C->C).
          (!y. y IN s ==> f y IN s) /\ (!y. y IN s ==> h y IN s) /\
          (!y. y IN s ==> f (h y) = h (f y))
          ==> !k y. y IN s
                    ==> ITER k f y IN s /\ ITER k h y IN s /\
                        ITER k f (h y) = h (ITER k f y) /\
                        ITER k (\y. f (h y)) y = ITER k f (ITER k h y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[ITER] THEN ASM_SIMP_TAC[]) in
  let HDE_ONE_PLUS_ONTO =
  prove
   (`!(r:A ring) (M:C group) (eM:A->C->C) (m:A->bool) (u:C->C) n.
          local_ring r /\ maximal_ideal r m /\
          module r (M,eM) /\ finitely_generated_module r (M,eM) /\
          module_homomorphism r ((M,eM),(M,eM)) u /\
          (!y. y IN group_carrier M
               ==> ITER n u y IN
                   module_ideal_product r (M,eM) m (group_carrier M))
          ==> !y. y IN group_carrier M
                  ==> ?z. z IN group_carrier M /\ group_mul M z (u z) = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `{a | a IN ring_carrier r /\ ~ring_unit r a} = (m:A->bool)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier M ==> (u:C->C) x IN group_carrier M) /\
      u (group_id M) = group_id M /\
      (!x. x IN group_carrier M ==> u (group_inv M x) = group_inv M (u x)) /\
      (!x y. x IN group_carrier M /\ y IN group_carrier M
             ==> u (group_mul M x y) = group_mul M (u x) (u y))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) u` THEN
      SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
               FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k z. z IN group_carrier M
            ==> ITER k (u:C->C) z IN group_carrier M /\
                ITER k u (group_inv M z) = group_inv M (ITER k u z)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    ABBREV_TAC `w = \z. group_mul M z ((u:C->C) z)` THEN
    SUBGOAL_THEN `module_homomorphism (r:A ring) ((M,eM:A->C->C),(M,eM))
        (w:C->C)`
    ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      MP_TAC(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`; `M:C group`;
                     `eM:A->C->C`; `\z:C. z`; `u:C->C`]
        MODULE_HOMOMORPHISM_GROUP_MUL) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier M ==> (w:C->C) x IN group_carrier M) /\
      (!x y. x IN group_carrier M /\ y IN group_carrier M
             ==> w (group_mul M x y) = group_mul M (w x) (w y))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) w` THEN
      SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
               FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j y. y IN group_carrier M
            ==> ?a z. a IN IMAGE (w:C->C) (group_carrier M) /\
                      z IN group_carrier M /\
                      y = group_mul M a (ITER j (u:C->C) z)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN X_GEN_TAC `y:C` THEN DISCH_TAC THENL
       [MAP_EVERY EXISTS_TAC [`group_id M:C`; `y:C`] THEN
        ASM_REWRITE_TAC[ITER; IN_IMAGE] THEN CONJ_TAC THENL
         [EXISTS_TAC `group_id M:C` THEN EXPAND_TAC "w" THEN
          ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
          ASM_SIMP_TAC[GROUP_MUL_LID]];
        FIRST_X_ASSUM(MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `z:C` MP_TAC)) THEN
        DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `x0:C`) STRIP_ASSUME_TAC) THEN
        MAP_EVERY EXISTS_TAC
         [`group_mul M ((w:C->C) x0) (w (ITER j (u:C->C) z))`;
          `group_inv M z:C`] THEN
        ASM_SIMP_TAC[GROUP_INV] THEN CONJ_TAC THENL
         [EXISTS_TAC `group_mul M (x0:C) (ITER j (u:C->C) z)` THEN
          ASM_SIMP_TAC[GROUP_MUL];
          ASM_SIMP_TAC[ITER] THEN EXPAND_TAC "w" THEN
          SUBGOAL_THEN `ITER j (u:C->C) z IN group_carrier M` ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `(u:C->C) (ITER j u z) IN group_carrier M /\
                        u x0 IN group_carrier M` STRIP_ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
                       GROUP_MUL; GROUP_INV]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (w:C->C) (group_carrier M) = group_carrier M`
    MP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`;
                     `IMAGE (w:C->C) (group_carrier M)`]
        MODULE_NAKAYAMA_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `(M:C group,eM:A->C->C)` THEN
        ASM_SIMP_TAC[SUBMODULE_CARRIER];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `(M:C group,eM:A->C->C)`; `m:A->bool`;
                     `group_carrier M:C->bool`]
        SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBSET)
          THEN
      REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
      REWRITE_TAC[group_setmul; GSYM SUBSET_ANTISYM_EQ; SUBSET; IN_ELIM_THM]
          THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL];
        X_GEN_TAC `y:C` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `y:C`]) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MAP_EVERY EXISTS_TAC [`a:C`; `ITER n (u:C->C) z`] THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN EXPAND_TAC "w" THEN
      MESON_TAC[]]) in
  let HDE_ONE_PLUS_INJ =
  prove
   (`!(r:A ring) (M:C group) (eM:A->C->C) (m:A->bool) (u:C->C) n.
          noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
          module r (M,eM) /\ finitely_generated_module r (M,eM) /\
          module_homomorphism r ((M,eM),(M,eM)) u /\
          (!y. y IN group_carrier M
               ==> ITER n u y IN
                   module_ideal_product r (M,eM) m (group_carrier M))
          ==> !y. y IN group_carrier M /\ group_mul M y (u y) = group_id M
                  ==> y = group_id M`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier M ==> (u:C->C) x IN group_carrier M) /\
      (!x. x IN group_carrier M ==> u (group_inv M x) = group_inv M (u x))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) u` THEN
      SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
               FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a b y. ITER (a + b) (u:C->C) y = ITER a u (ITER b u y)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; ADD_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. module_homomorphism (r:A ring) ((M,eM:A->C->C),(M,eM))
            (ITER k (u:C->C))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [SUBGOAL_THEN `ITER 0 (u:C->C) = \x. x` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; ITER]; REWRITE_TAC[MODULE_HOMOMORPHISM_ID]];
        SUBGOAL_THEN `ITER (SUC k) (u:C->C) = u o ITER k u` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; ITER; o_THM];
          MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `(M:C group,eM:A->C->C)` THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_pow r (M,eM) m 1 =
      module_ideal_product r (M:C group,eM:A->C->C) m (group_carrier M)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[module_ideal_pow; IDEAL_POW_1; FST]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j y. y IN group_carrier M
            ==> ITER (n * j) (u:C->C) y IN
                module_ideal_pow r (M,eM:A->C->C) m j`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [ASM_SIMP_TAC[MULT_CLAUSES; ITER; MODULE_IDEAL_POW_0; FST];
        ALL_TAC] THEN
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      MP_TAC(ISPECL [`r:A ring`; `(M:C group,eM:A->C->C)`;
                     `(M:C group,eM:A->C->C)`; `m:A->bool`;
                     `ITER n (u:C->C)`; `j:num`]
        MODULE_HOMOMORPHISM_IMAGE_MODULE_IDEAL_POW) THEN
      ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `(M:C group,eM:A->C->C)`; `m:A->bool`;
                     `j:num`; `1`] MODULE_IDEAL_POW_ADD) THEN
      ASM_REWRITE_TAC[GSYM ADD1] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `ITER n (u:C->C) (ITER (n * j) u y) IN
        IMAGE (ITER n u) (module_ideal_pow r (M,eM:A->C->C) m j)`
      MP_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE `(s:C->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO_SUBSET THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:C->C) y = group_inv M y` ASSUME_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!k. ITER (2 * k) (u:C->C) y = y` ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[MULT_CLAUSES; ITER];
        REWRITE_TAC[ARITH_RULE `2 * SUC k = SUC(SUC(2 * k))`; ITER] THEN
        ASM_SIMP_TAC[GROUP_INV_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. y IN module_ideal_pow r (M,eM:A->C->C) m j`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN
      MP_TAC(ISPECL [`r:A ring`; `(M:C group,eM:A->C->C)`; `m:A->bool`;
                     `j:num`; `2 * j`] MODULE_IDEAL_POW_ANTIMONO) THEN
      ASM_REWRITE_TAC[ARITH_RULE `j <= 2 * j`; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n * j:num`) THEN
      REWRITE_TAC[ARITH_RULE `2 * (n * j) = n * (2 * j)`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(M:C group,eM:A->C->C)`; `m:A->bool`]
      KRULL_INTERSECTION) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit r (ring_add r (ring_1 r) (a:A))` MP_TAC THENL
     [MATCH_MP_TAC LOCAL_RING_UNIT_ADD_1 THEN EXISTS_TAC `m:A->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `ring_mul r b (ring_add r (ring_1 r) (a:A)) = ring_1 r`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `y = (eM:A->C->C) (ring_mul r b (ring_add r (ring_1 r) a)) y`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL
        (ASSUME `module (r:A ring) (M:C group,eM:A->C->C)`)];
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module (r:A ring) (M:C group,eM:A->C->C)`);
        MATCH_MP MODULE_SMUL_ID
        (ASSUME `module (r:A ring) (M:C group,eM:A->C->C)`)]]) in
  let HDE_UNIT_PLUS_TAIL =
  prove
   (`!(r:A ring) (M:C group) (eM:A->C->C) (f:C->C) (u:C->C) (w:C->C).
          module r (M,eM) /\
          module_homomorphism r ((M,eM),(M,eM)) f /\
          module_homomorphism r ((M,eM),(M,eM)) u /\
          (!x y. x IN group_carrier M /\ y IN group_carrier M /\ f x = f y
                 ==> x = y) /\
          (!y. y IN group_carrier M ==> ?x. x IN group_carrier M /\ f x = y) /\
          (!x. x IN group_carrier M ==> f (u x) = w x) /\
          (!y. y IN group_carrier M
               ==> ?z. z IN group_carrier M /\ group_mul M z (u z) = y) /\
          (!z. z IN group_carrier M /\ group_mul M z (u z) = group_id M
               ==> z = group_id M)
          ==> !y. y IN group_carrier M
                  ==> ?!z. z IN group_carrier M /\
                           group_mul M (f z) (w z) = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_homomorphism (M,M) (\x:C. group_mul M x ((u:C->C) x))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`; `M:C group`;
                     `eM:A->C->C`; `\x:C. x`; `u:C->C`]
        MODULE_HOMOMORPHISM_GROUP_MUL) THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
      SIMP_TAC[module_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN group_carrier M /\ y IN group_carrier M /\
            group_mul M x ((u:C->C) x) = group_mul M y (u y) ==> x = y`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:C group`; `M:C group`;
                     `\x:C. group_mul M x ((u:C->C) x)`]
        GROUP_MONOMORPHISM_ALT) THEN
      REWRITE_TAC[group_monomorphism] THEN BETA_TAC THEN
      DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC];
        MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier M ==> (u:C->C) x IN group_carrier M) /\
      (!x y. x IN group_carrier M /\ y IN group_carrier M
             ==> (f:C->C) (group_mul M x y) = group_mul M (f x) (f y))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ASSUME `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) (u:C->C)`);
        MP_TAC(ASSUME `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) (f:C->C)`)] THEN
      REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      STRIP_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    CONJ_TAC THENL
     [MP_TAC(MATCH_MP (ASSUME `!y. y IN group_carrier M
                          ==> ?x:C. x IN group_carrier M /\ (f:C->C) x = y`)
                      (ASSUME `(y:C) IN group_carrier M`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:C`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      MP_TAC(MATCH_MP (ASSUME `!y. y IN group_carrier M
                          ==> ?z:C. z IN group_carrier M /\
                                    group_mul M z ((u:C->C) z) = y`)
                      (ASSUME `(x:C) IN group_carrier M`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:C`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      EXISTS_TAC `z:C` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SIMP_TAC[ASSUME `(z:C) IN group_carrier M`;
                ASSUME `!x y. x IN group_carrier M /\ y IN group_carrier M
                         ==> (f:C->C) (group_mul M x y) =
                             group_mul M (f x) (f y)`;
                ASSUME `!x. x IN group_carrier M
                            ==> (u:C->C) x IN group_carrier M`;
                ASSUME `!x. x IN group_carrier M
                            ==> (f:C->C) ((u:C->C) x) = (w:C->C) x`];
      MAP_EVERY X_GEN_TAC [`z1:C`; `z2:C`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME `!x y. x IN group_carrier M /\ y IN group_carrier M /\
            group_mul M x ((u:C->C) x) = group_mul M y (u y) ==> x = y`) THEN
      REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      MATCH_MP_TAC(ASSUME `!x y. x IN group_carrier M /\ y IN group_carrier M /\
                           (f:C->C) x = f y ==> x = y`) THEN
      SIMP_TAC[GROUP_MUL; ASSUME `(z1:C) IN group_carrier M`;
               ASSUME `(z2:C) IN group_carrier M`;
                ASSUME `!x y. x IN group_carrier M /\ y IN group_carrier M
                         ==> (f:C->C) (group_mul M x y) =
                             group_mul M (f x) (f y)`;
                ASSUME `!x. x IN group_carrier M
                            ==> (u:C->C) x IN group_carrier M`;
                ASSUME `!x. x IN group_carrier M
                            ==> (f:C->C) ((u:C->C) x) = (w:C->C) x`] THEN
      ASM_REWRITE_TAC[]]) in
  let HDE_UNIT_PLUS_BIJ =
  prove
   (`!(r:A ring) (M:C group) (eM:A->C->C) (m:A->bool) (f:C->C) (Z:C->C)
      (c:C->C) n.
          noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
          module r (M,eM) /\ finitely_generated_module r (M,eM) /\
          module_homomorphism r ((M,eM),(M,eM)) f /\
          module_homomorphism r ((M,eM),(M,eM)) Z /\
          module_homomorphism r ((M,eM),(M,eM)) c /\
          (!y. y IN group_carrier M ==> ?z. z IN group_carrier M /\ f z = y) /\
          (!x y. x IN group_carrier M /\ y IN group_carrier M /\ f x = f y
                 ==> x = y) /\
          (!y. y IN group_carrier M ==> f (Z y) = Z (f y)) /\
          (!y. y IN group_carrier M ==> f (c y) = c (f y)) /\
          (!y. y IN group_carrier M ==> Z (c y) = c (Z y)) /\
          (!y. y IN group_carrier M
               ==> ITER n Z y IN
                   module_ideal_product r (M,eM) m (group_carrier M))
          ==> !y. y IN group_carrier M
                  ==> ?!z. z IN group_carrier M /\
                           group_mul M (f z) (Z (c z)) = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    MP_TAC(ASSUME `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) (f:C->C)`) THEN
    MP_TAC(ASSUME `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) (Z:C->C)`) THEN
    MP_TAC(ASSUME `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) (c:C->C)`) THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?g. !y. y IN group_carrier M
              ==> (g:C->C) y IN group_carrier M /\ (f:C->C) (g y) = y`
    MP_TAC THENL
     [REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM; GSYM SKOLEM_THM] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `g:C->C`)] THEN
    SUBGOAL_THEN `!y. y IN group_carrier M ==> (g:C->C) y IN group_carrier M`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN group_carrier M ==> (f:C->C) (g y) = y`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`; `M:C group`;
                   `eM:A->C->C`; `f:C->C`; `g:C->C`]
      MODULE_ISOMORPHISM_INVERSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[module_isomorphism; GROUP_ISOMORPHISM] THEN
      CONJ_TAC THENL
       [MP_TAC(ASSUME `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) (f:C->C)`) THEN
        SIMP_TAC[module_homomorphism];
        REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:C` THEN
        EQ_TAC THENL
         [STRIP_TAC THEN ASM_SIMP_TAC[];
          DISCH_TAC THEN EXISTS_TAC `(g:C->C) y` THEN ASM_SIMP_TAC[]]];
      REWRITE_TAC[module_isomorphism] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `(!y. y IN group_carrier M ==> (g:C->C) (Z y) = Z (g y)) /\
      (!y. y IN group_carrier M ==> (g:C->C) (c y) = c (g y))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME `!x y. x IN group_carrier M /\ y IN group_carrier M /\
                           (f:C->C) x = f y ==> x = y`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism (r:A ring) ((M,eM:A->C->C),(M,eM)) (\y. (g:C->C)
         ((Z:C->C) ((c:C->C) y)))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(\y. (g:C->C) ((Z:C->C) ((c:C->C) y))) = g o Z o c`
         SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      REPEAT(MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
             EXISTS_TAC `(M:C group,eM:A->C->C)` THEN ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`group_carrier M:C->bool`; `Z:C->C`; `c:C->C`]
      HDE_ITER_COMMUTE) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`group_carrier M:C->bool`; `g:C->C`;
                   `\y. (Z:C->C) ((c:C->C) y)`] HDE_ITER_COMMUTE) THEN
    BETA_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier (r:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC]) THEN
   MP_TAC(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`; `M:C group`;
       `eM:A->C->C`; `g:C->C`; `m:A->bool`]
   MODULE_HOMOMORPHISM_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!k x. x IN module_ideal_product (r:A ring) (M,eM:A->C->C) m (group_carrier
         M)
            ==> ITER k (g:C->C) x IN
                module_ideal_product r (M:C group,eM:A->C->C) m
                  (group_carrier M)`
    ASSUME_TAC THENL [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier M
          ==> ITER n (\y. (g:C->C) ((Z:C->C) ((c:C->C) y))) y IN
              module_ideal_product r (M:C group,eM:A->C->C) m
                (group_carrier M)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier M
          ==> (f:C->C) ((g:C->C) ((Z:C->C) ((c:C->C) x))) = Z (c x)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME `!y. y IN group_carrier M ==> (f:C->C) (g y) = y`)
          THEN
      MATCH_MP_TAC(ASSUME `!x. x IN group_carrier M
                               ==> (Z:C->C) x IN group_carrier M`) THEN
      MATCH_MP_TAC(ASSUME `!x. x IN group_carrier M
                               ==> (c:C->C) x IN group_carrier M`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier M
          ==> ?z. z IN group_carrier M /\
                  group_mul M z ((g:C->C) ((Z:C->C) ((c:C->C) z))) = y`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`;
         `m:A->bool`; `\y. (g:C->C) ((Z:C->C) ((c:C->C) y))`; `n:num`]
             HDE_ONE_PLUS_ONTO)) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier M /\
          group_mul M y ((g:C->C) ((Z:C->C) ((c:C->C) y))) = group_id M
          ==> y = group_id M`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`;
         `m:A->bool`; `\y. (g:C->C) ((Z:C->C) ((c:C->C) y))`; `n:num`]
             HDE_ONE_PLUS_INJ)) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`;
       `f:C->C`; `\y. (g:C->C) ((Z:C->C) ((c:C->C) y))`; `\y. (Z:C->C) ((c:C->C)
           y)`] HDE_UNIT_PLUS_TAIL)) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC) in
  let HDE_SE_TAYLOR =
  prove
   (`!(r:A ring) (gens:G->bool) (gens':H->bool) (s:G->H) (h0:H)
      (z0:(G->num)->A) (k:K ring) (alg:A->K) (thetabar:G->K)
      (thetabar':H->K).
          ring_homomorphism (r,k) alg /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
          (!h. h IN gens' ==> thetabar' h IN ring_carrier k) /\
          gens' = h0 INSERT IMAGE s gens /\
          (!g. g IN gens ==> thetabar' (s g) = thetabar g) /\
          z0 IN ring_carrier(poly_ring r gens) /\
          thetabar' h0 = poly_extend (r,k) alg thetabar z0
          ==> !q. q IN ring_carrier(poly_ring r gens') DIFF
                       cohcarrier_heckedata_mtheta r gens' k alg thetabar'
                  ==> ?q0 q1.
                        q0 IN ring_carrier(poly_ring r gens) DIFF
                              cohcarrier_heckedata_mtheta r gens k alg
                                thetabar /\
                        q1 IN ring_carrier(poly_ring r gens') /\
                        q = ring_add (poly_ring r gens')
                             (poly_extend (r,poly_ring r gens') (poly_const r)
                                (\g. poly_var r (s g)) q0)
                             (ring_mul (poly_ring r gens')
                               (ring_sub (poly_ring r gens') (poly_var r h0)
                                 (poly_extend (r,poly_ring r gens')
                                    (poly_const r) (\g. poly_var r (s g)) z0))
                               q1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `q:(H->num)->A` THEN
    REWRITE_TAC[IN_DIFF; cohcarrier_heckedata_mtheta; ring_kernel;
                IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!g:G. g IN gens ==> (s:G->H) g IN gens'` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h0:H) IN gens'` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`;
                   `h0:H`; `z0:(G->num)->A`] HDE_TAYLOR) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `q:(H->num)->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:(G->num)->A` (X_CHOOSE_THEN `q1:(H->num)->A`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
    UNDISCH_TAC `(gens':H->bool) = h0 INSERT IMAGE (s:G->H) gens` THEN
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `ring_homomorphism (poly_ring (r:A ring) (gens:G->bool),poly_ring (r:A
         ring) (gens':H->bool))
        (poly_extend (r,poly_ring r gens') (poly_const r)
           (\g. poly_var r ((s:G->H) g)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`]
        HDE_IOTA_BASIC) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism (poly_ring (r:A ring) (gens':H->bool),k:K ring)
        (poly_extend (r,k) (alg:A->K) thetabar') /\
      ring_homomorphism (poly_ring (r:A ring) (gens:G->bool),k:K ring)
        (poly_extend (r,k) (alg:A->K) thetabar)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier(poly_ring r gens)
          ==> poly_extend (r,k) (alg:A->K) thetabar'
                (poly_extend (r,poly_ring (r:A ring) (gens':H->bool))
                    (poly_const r)
                   (\g. poly_var r ((s:G->H) g)) p) =
              poly_extend (r,k) alg (thetabar:G->K) p`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HDE_THETA_IOTA THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (r,k) (alg:A->K) thetabar' (poly_var r (h0:H)) =
      poly_extend (r,k) alg (thetabar:G->K) z0`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(thetabar':H->K) h0` THEN CONJ_TAC THENL
       [MATCH_MP_TAC POLY_EXTEND_VAR THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC(ASSUME `!h. h IN gens'
                                 ==> (thetabar':H->K) h IN ring_carrier k`) THEN
          FIRST_ASSUM ACCEPT_TAC];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (r,poly_ring (r:A ring) (gens':H->bool)) (poly_const r)
        (\g. poly_var r ((s:G->H) g)) (q0:(G->num)->A)
        IN ring_carrier(poly_ring r gens') /\
      poly_extend (r,poly_ring r gens') (poly_const r)
        (\g. poly_var r (s g)) (z0:(G->num)->A)
        IN ring_carrier(poly_ring r gens') /\
      poly_var r (h0:H) IN ring_carrier(poly_ring (r:A ring) (gens':H->bool))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `poly_ring (r:A ring) (gens:G->bool)` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `poly_ring (r:A ring) (gens:G->bool)` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[POLY_VAR]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (r,k) (alg:A->K) thetabar' (q1:(H->num)->A)
        IN ring_carrier k /\
      poly_extend (r,k) alg (thetabar:G->K) q0 IN ring_carrier k /\
      poly_extend (r,k) alg (thetabar:G->K) z0 IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
       [EXISTS_TAC `poly_ring (r:A ring) (gens':H->bool)`;
        EXISTS_TAC `poly_ring (r:A ring) (gens:G->bool)`;
        EXISTS_TAC `poly_ring (r:A ring) (gens:G->bool)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`q0:(G->num)->A`; `q1:(H->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MP_TAC(ASSUME `ring_homomorphism (poly_ring (r:A ring) (gens':H->bool),k:K
        ring)
                     (poly_extend (r,k) (alg:A->K) thetabar')`) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
      MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_SUB th;
      RING_MUL; RING_SUB; RING_ADD; RING_SUB_REFL; RING_MUL_LZERO;
      RING_ADD_RZERO])) in
  let HDE_BIJ_REFLECT =
  prove
   (`!(r:A ring) (M:C group) (eM:A->C->C) (m:A->bool) (f:C->C).
          ring_ideal r m /\ module r (M,eM) /\
          module_homomorphism r ((M,eM),(M,eM)) f /\
          (!y. y IN group_carrier M
               ==> ?!z. z IN group_carrier M /\ f z = y)
          ==> !w. w IN group_carrier M /\
                  f w IN module_ideal_product r (M,eM) m (group_carrier M)
                  ==> w IN module_ideal_product r (M,eM) m (group_carrier M)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x. x IN group_carrier M ==> (f:C->C) x IN group_carrier M`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) (f:C->C)`) THEN
      SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
               FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!y. y IN group_carrier M
           ==> ?z. z IN group_carrier M /\ (f:C->C) z = y) /\
      (!x y. x IN group_carrier M /\ y IN group_carrier M /\ (f:C->C) x = f y
             ==> x = y)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
        MP_TAC(MATCH_MP (ASSUME `!y. y IN group_carrier M
                    ==> ?!z. z IN group_carrier M /\ (f:C->C) z = y`)
                    (ASSUME `(y:C) IN group_carrier M`)) THEN
        REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[];
        MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
        MP_TAC(MATCH_MP (ASSUME `!y. y IN group_carrier M
                    ==> ?!z. z IN group_carrier M /\ (f:C->C) z = y`)
                (MATCH_MP (ASSUME `!x. x IN group_carrier M
                                       ==> (f:C->C) x IN group_carrier M`)
                          (ASSUME `(x:C) IN group_carrier M`))) THEN
        REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?g. !y. y IN group_carrier M
              ==> (g:C->C) y IN group_carrier M /\ (f:C->C) (g y) = y`
    MP_TAC THENL
     [REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM; GSYM SKOLEM_THM] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `g:C->C`)] THEN
    SUBGOAL_THEN `!y. y IN group_carrier M ==> (g:C->C) y IN group_carrier M`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN group_carrier M ==> (f:C->C) (g y) = y`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`; `M:C group`;
                   `eM:A->C->C`; `f:C->C`; `g:C->C`]
      MODULE_ISOMORPHISM_INVERSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[module_isomorphism; GROUP_ISOMORPHISM] THEN
      CONJ_TAC THENL
       [MP_TAC(ASSUME `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) (f:C->C)`) THEN
        SIMP_TAC[module_homomorphism];
        REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:C` THEN
        EQ_TAC THENL
         [STRIP_TAC THEN ASM_SIMP_TAC[];
          DISCH_TAC THEN EXISTS_TAC `(g:C->C) y` THEN ASM_SIMP_TAC[]]];
      REWRITE_TAC[module_isomorphism] THEN STRIP_TAC] THEN
    X_GEN_TAC `w:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:C->C) ((f:C->C) w) = w` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC(ASSUME `!x y. x IN group_carrier M /\ y IN group_carrier M /\
                           (f:C->C) x = f y ==> x = y`) THEN
      SIMP_TAC[ASSUME `!y. y IN group_carrier M
                           ==> (g:C->C) y IN group_carrier M`;
               ASSUME `!y. y IN group_carrier M ==> (f:C->C) (g y) = y`;
               ASSUME `!x. x IN group_carrier M
                           ==> (f:C->C) x IN group_carrier M`;
               ASSUME `(w:C) IN group_carrier M`];
      ALL_TAC] THEN
    (SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier (r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC]) THEN
   MP_TAC(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`; `M:C group`;
       `eM:A->C->C`; `g:C->C`; `m:A->bool`]
   MODULE_HOMOMORPHISM_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC) in
  let HDE_NIL_LOCAL =
  prove
   (`!(r:A ring) (M:C group) (eM:A->C->C) (m:A->bool) (S:D->bool)
      (R:D->C->C) (V:B group) (toV:B->C) (W:B->B) (Zp:C->C) n.
          ring_ideal r m /\ module r (M,eM) /\
          module_homomorphism r ((M,eM),(M,eM)) Zp /\
          (!t. t IN S ==> module_homomorphism r ((M,eM),(M,eM)) (R t)) /\
          (!t y. t IN S /\ y IN group_carrier M
                 ==> ?!z. z IN group_carrier M /\ R t z = y) /\
          (!t y. t IN S /\ y IN group_carrier M ==> Zp (R t y) = R t (Zp y)) /\
          (!y. y IN group_carrier M
               ==> ?x t. x IN group_carrier V /\ t IN S /\ R t y = toV x) /\
          (!x. x IN group_carrier V ==> W x IN group_carrier V) /\
          (!x. x IN group_carrier V ==> Zp (toV x) = toV (W x)) /\
          (!x. x IN group_carrier V
               ==> toV (ITER n W x) IN
                   module_ideal_product r (M,eM) m (group_carrier M))
          ==> !y. y IN group_carrier M
                  ==> ITER n Zp y IN
                      module_ideal_product r (M,eM) m (group_carrier M)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x. x IN group_carrier M ==> (Zp:C->C) x IN group_carrier M`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) (Zp:C->C)`) THEN
      SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
               FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k x. x IN group_carrier V ==> ITER k (W:B->B) x IN group_carrier V`
    ASSUME_TAC THENL [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!k x. x IN group_carrier V
            ==> ITER k (Zp:C->C) ((toV:B->C) x) = toV (ITER k (W:B->B) x)`
    ASSUME_TAC THENL [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    MP_TAC(MATCH_MP (ASSUME `!y. y IN group_carrier M
               ==> ?x t. x IN group_carrier V /\ (t:D) IN S /\
                         (R:D->C->C) t y = (toV:B->C) x`)
                    (ASSUME `(y:C) IN group_carrier M`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `t:D` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `module_homomorphism (r:A ring) ((M:C group,eM:A->C->C),(M,eM))
        ((R:D->C->C) t)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ASSUME `!t. (t:D) IN S
          ==> module_homomorphism (r:A ring) ((M:C group,eM:A->C->C),(M,eM))
                ((R:D->C->C) t)`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier M ==> (R:D->C->C) t y IN group_carrier M`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `module_homomorphism (r:A ring)
                     ((M:C group,eM:A->C->C),(M,eM)) ((R:D->C->C) t)`) THEN
      SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
               FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`group_carrier M:C->bool`; `Zp:C->C`; `(R:D->C->C) t`]
      HDE_ITER_COMMUTE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC(ASSUME `!t y. (t:D) IN S /\ y IN group_carrier M
                           ==> (Zp:C->C) ((R:D->C->C) t y) = R t (Zp y)`) THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(MP_TAC o SPECL [`n:num`; `y:C`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`; `m:A->bool`;
                   `(R:D->C->C) t`] HDE_BIJ_REFLECT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME `!t y. (t:D) IN S /\ y IN group_carrier M
                           ==> ?!z. z IN group_carrier M /\
                                    (R:D->C->C) t z = y`) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN MATCH_MP_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
       can (find_term ((=) `ITER n (Zp:C->C) ((R:D->C->C) t y)`)) (concl th)
       then SUBST1_TAC(SYM th) else failwith "no") THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[ASSUME `!k x. x IN group_carrier V
            ==> ITER k (Zp:C->C) ((toV:B->C) x) = toV (ITER k (W:B->B) x)`;
             ASSUME `(x:B) IN group_carrier V`] THEN
    MATCH_MP_TAC(ASSUME `!x. x IN group_carrier V
               ==> (toV:B->C) (ITER n (W:B->B) x) IN
                   module_ideal_product (r:A ring) (M:C group,eM:A->C->C) m
                     (group_carrier M)`) THEN
    FIRST_ASSUM ACCEPT_TAC) in
  let HDE_ACT_COMMUTE =
  prove
   (`!(l:L ring) (M:C group) (act:L->C->C) a b y.
          module l (M,act) /\ a IN ring_carrier l /\ b IN ring_carrier l /\
          y IN group_carrier M
          ==> act a (act b y) = act b (act a y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `M:C group`; `act:L->C->C`; `a:L`]
      MODULE_HOMOMORPHISM_SCALAR) THEN
    ASM_REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]) in
  let HDE_ACT_LINEAR =
  prove
   (`!(l:L ring) (r:A ring) (M:C group) (act:L->C->C) (eM:A->C->C) (j:A->L) p.
          module l (M,act) /\
          (!a. a IN ring_carrier r ==> j a IN ring_carrier l) /\
          (!a y. a IN ring_carrier r /\ y IN group_carrier M
                 ==> eM a y = act (j a) y) /\
          p IN ring_carrier l
          ==> module_homomorphism r ((M,eM),(M,eM)) (act p)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `M:C group`; `act:L->C->C`; `p:L`]
      MODULE_HOMOMORPHISM_SCALAR) THEN
    ASM_REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `x:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(act:L->C->C) p x IN group_carrier M` ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (M,M) ((act:L->C->C) p)` THEN
      ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC HDE_ACT_COMMUTE THEN EXISTS_TAC `l:L ring` THEN
    ASM_SIMP_TAC[]) in
  let HDE_ZD_TOV =
  prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
      (gens':H->bool) (op':H->B->B) (s:G->H) (h0:H) (M:C group)
      (rho:((G->num)->A)->C->C) (toV:B->C) (opM:H->C->C) (z0:(G->num)->A).
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          (!h. h IN gens' ==> module_homomorphism r ((V,e),(V,e)) (op' h)) /\
          (!h h' x. h IN gens' /\ h' IN gens' /\ x IN group_carrier V
                    ==> op' h (op' h' x) = op' h' (op' h x)) /\
          gens' = h0 INSERT IMAGE s gens /\
          (!g. g IN gens ==> op' (s g) = op g) /\
          module (poly_ring r gens) (M,rho) /\
          module r (M,\a. rho (poly_const r a)) /\
          module_homomorphism (poly_ring r gens)
           ((V,cohcarrier_heckedata_op_alg_hom r (V,e) gens op),(M,rho)) toV /\
          (!x. x IN group_carrier V ==> opM h0 (toV x) = toV (op' h0 x)) /\
          (!g. g IN gens ==> opM (s g) = rho (poly_var r g)) /\
          (!h. h IN gens'
               ==> module_homomorphism r
                    ((M,\a. rho (poly_const r a)),
                     (M,\a. rho (poly_const r a))) (opM h)) /\
          (!h h' y. h IN gens' /\ h' IN gens' /\ y IN group_carrier M
                    ==> opM h (opM h' y) = opM h' (opM h y))
          /\ z0 IN ring_carrier(poly_ring r gens)
          ==> !x. x IN group_carrier V
                  ==> cohcarrier_heckedata_op_alg_hom r
                        (M,\a. rho (poly_const r a)) gens' opM
                        (ring_sub (poly_ring r gens') (poly_var r h0)
                          (poly_extend (r,poly_ring r gens') (poly_const r)
                             (\g. poly_var r (s g)) z0))
                        (toV x) =
                      toV (group_div V (op' h0 x)
                            (cohcarrier_heckedata_op_alg_hom r (V,e) gens op z0
                               x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(!g:G. g IN gens ==> (s:G->H) g IN gens') /\ (h0:H) IN gens'`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
        `op:G->B->B`;
       `gens':H->bool`; `op':H->B->B`; `s:G->H`; `h0:H`; `M:C group`;
       `rho:((G->num)->A)->C->C`; `toV:B->C`; `opM:H->C->C`] HDE_MLV_ALG) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    UNDISCH_TAC `(gens':H->bool) = h0 INSERT IMAGE (s:G->H) gens` THEN
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `ring_homomorphism (poly_ring (r:A ring) (gens:G->bool),
                         poly_ring r (gens':H->bool))
        (poly_extend (r,poly_ring r gens') (poly_const r)
           (\g. poly_var r ((s:G->H) g)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`]
        HDE_IOTA_BASIC) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (r,poly_ring (r:A ring) (gens':H->bool)) (poly_const r)
        (\g. poly_var r ((s:G->H) g)) (z0:(G->num)->A)
        IN ring_carrier(poly_ring r gens') /\
      poly_var (r:A ring) (h0:H) IN ring_carrier(poly_ring r (gens':H->bool))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `poly_ring (r:A ring) (gens:G->bool)` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[POLY_VAR]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens':H->bool`;
                   `op':H->B->B`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[cohcarrier_heckedata_module]) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                   `op:G->B->B`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[cohcarrier_heckedata_module]) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens':H->bool`;
                   `op':H->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                   `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (gens':H->bool)`; `V:B group`;
      `cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B group,e:A->B->B)
         (gens':H->bool) (op':H->B->B)`] MODULE_SUB_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RESTRICTION]) THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
      `cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B group,e:A->B->B)
         (gens:G->bool) (op:G->B->B)`; `gens:G->bool`; `gens':H->bool`;
      `s:G->H`; `op':H->B->B`] HDE_OPALG_IOTA) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let HDE_ACT_TAYLOR =
  prove
   (`!(l:L ring) (M:C group) (act:L->C->C) a d b z.
          module l (M,act) /\ a IN ring_carrier l /\ d IN ring_carrier l /\
          b IN ring_carrier l /\ z IN group_carrier M
          ==> act (ring_add l a (ring_mul l d b)) z =
              group_mul M (act a z) (act d (act b z))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `M:C group`; `act:L->C->C`] MODULE_ADD_SMUL) THEN
    MP_TAC(ISPECL [`l:L ring`; `M:C group`; `act:L->C->C`] MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL]) in
  let HDE_EXISTS_UNIQUE_CONG =
  prove
   (`!(P:C->bool) Q Q'.
          (!z. P z ==> (Q z <=> Q' z))
          ==> ((?!z. P z /\ Q z) <=> (?!z. P z /\ Q' z))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[])
        in
  let HDE_ACT_UNIT_BIJ =
  prove
   (`!(r:A ring) (l:L ring) (M:C group) (eM:A->C->C) (act:L->C->C) (j:A->L)
      (m:A->bool) (f0:L) (d:L) (c0:L) n.
       noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
       module r (M,eM) /\ finitely_generated_module r (M,eM) /\
       module l (M,act) /\
       (!a. a IN ring_carrier r ==> j a IN ring_carrier l) /\
       (!a y. a IN ring_carrier r /\ y IN group_carrier M
              ==> eM a y = act (j a) y) /\
       f0 IN ring_carrier l /\ d IN ring_carrier l /\ c0 IN ring_carrier l /\
       (!y. y IN group_carrier M
            ==> ?!z. z IN group_carrier M /\ act f0 z = y) /\
       (!y. y IN group_carrier M
            ==> ITER n (act d) y IN
                module_ideal_product r (M,eM) m (group_carrier M))
       ==> !y. y IN group_carrier M
               ==> ?!z. z IN group_carrier M /\
                        act (ring_add l f0 (ring_mul l d c0)) z = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!p:L. p IN ring_carrier (l:L ring)
            ==> module_homomorphism (r:A ring) ((M:C group,eM:A->C->C),(M,eM))
                  ((act:L->C->C) p)`
    (LABEL_TAC "lin") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HDE_ACT_LINEAR THEN
      MAP_EVERY EXISTS_TAC [`l:L ring`; `j:A->L`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p a y. p IN ring_carrier (l:L ring) /\ a IN ring_carrier l /\
              y IN group_carrier (M:C group)
              ==> (act:L->C->C) p (act a y) = act a (act p y)`
    (LABEL_TAC "comm") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HDE_ACT_COMMUTE THEN
      MAP_EVERY EXISTS_TAC [`l:L ring`; `M:C group`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!y. y IN group_carrier (M:C group)
           ==> ?z. z IN group_carrier M /\ (act:L->C->C) f0 z = y) /\
      (!x y. x IN group_carrier M /\ y IN group_carrier M /\
             (act:L->C->C) f0 x = act f0 y ==> x = y)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `!y. y IN group_carrier (M:C group)
            ==> ?!z. z IN group_carrier M /\ (act:L->C->C) f0 z = y` THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[];
        REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `(act:L->C->C) f0 x`) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ASM_SMT_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:C group`; `eM:A->C->C`; `m:A->bool`;
                   `(act:L->C->C) f0`; `(act:L->C->C) d`; `(act:L->C->C) c0`;
                   `n:num`] HDE_UNIT_PLUS_BIJ) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(USE_THEN "lin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      REPEAT STRIP_TAC THEN USE_THEN "comm" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "bij") THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier (M:C group)
          ==> ((act:L->C->C) (ring_add (l:L ring) f0 (ring_mul l d c0)) z =
              (y:C) <=>
               group_mul M (act f0 z) (act d (act c0 z)) = y)`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC HDE_ACT_TAYLOR THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP HDE_EXISTS_UNIQUE_CONG th]) THEN
      USE_THEN "bij" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]) in
  let HDE_SE_DATA =
  prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
      (gens':H->bool) (op':H->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)
      (thetabar':H->K) (s:G->H) (h0:H) (z0:(G->num)->A) (n:num) (m:A->bool)
      (M:C group) (rho:((G->num)->A)->C->C) (toV:B->C) (opM:H->C->C).
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        (!h. h IN gens' ==> module_homomorphism r ((V,e),(V,e)) (op' h)) /\
        (!h h' x. h IN gens' /\ h' IN gens' /\ x IN group_carrier V
                  ==> op' h (op' h' x) = op' h' (op' h x)) /\
        ring_homomorphism (r,k) alg /\
        (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
        (!h. h IN gens' ==> thetabar' h IN ring_carrier k) /\
        gens' = h0 INSERT IMAGE s gens /\
        (!g. g IN gens ==> op' (s g) = op g) /\
        (!g. g IN gens ==> thetabar' (s g) = thetabar g) /\
        z0 IN ring_carrier(poly_ring r gens) /\
        thetabar' h0 = poly_extend (r,k) alg thetabar z0 /\
        module (poly_ring r gens) (M,rho) /\
        module r (M,\a. rho (poly_const r a)) /\
        finitely_generated_module r (M,\a. rho (poly_const r a)) /\
        module_homomorphism (poly_ring r gens)
          ((V,cohcarrier_heckedata_op_alg_hom r (V,e) gens op),(M,rho)) toV /\
        (!a y. a IN ring_carrier(poly_ring r gens) DIFF
                    cohcarrier_heckedata_mtheta r gens k alg thetabar /\
               y IN group_carrier M
               ==> ?!z. z IN group_carrier M /\ rho a z = y) /\
        (!y. y IN group_carrier M
             ==> ?x a. x IN group_carrier V /\
                       a IN ring_carrier(poly_ring r gens) DIFF
                            cohcarrier_heckedata_mtheta r gens k alg thetabar /\
                       rho a y = toV x) /\
        (!x. x IN group_carrier V ==> opM h0 (toV x) = toV (op' h0 x)) /\
        (!g. g IN gens ==> opM (s g) = rho (poly_var r g)) /\
        (!h. h IN gens'
             ==> module_homomorphism r ((M,\a. rho (poly_const r a)),
                                        (M,\a. rho (poly_const r a))) (opM h))
                                        /\
        (!h h' y. h IN gens' /\ h' IN gens' /\ y IN group_carrier M
                  ==> opM h (opM h' y) = opM h' (opM h y)) /\
        (!v. v IN group_carrier V
             ==> toV (ITER n (\w. group_div V (op' h0 w)
                                    (cohcarrier_heckedata_op_alg_hom r (V,e)
                                       gens op z0 w)) v) IN
                 module_ideal_product r (M,\a. rho (poly_const r a)) m
                   (group_carrier M))
        ==> (!a. a IN ring_carrier r ==> poly_const r a IN
            ring_carrier(poly_ring (r:A ring) (gens':H->bool))) /\
            (!a y. a IN ring_carrier r /\ y IN group_carrier M
                   ==> rho (poly_const r a) y = cohcarrier_heckedata_op_alg_hom
                       (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C) (poly_const r a) y) /\
            (!t. t IN ring_carrier(poly_ring (r:A ring) (gens:G->bool)) ==>
                poly_extend (r:A ring,poly_ring r (gens':H->bool)) (poly_const
                r)
        (\g:G. poly_var r ((s:G->H) g)) t IN ring_carrier(poly_ring (r:A ring)
            (gens':H->bool))) /\
            ring_sub (poly_ring (r:A ring) (gens':H->bool)) (poly_var r (h0:H))
        (poly_extend (r:A ring,poly_ring r (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) (z0:(G->num)->A)) IN
            ring_carrier(poly_ring (r:A ring) (gens':H->bool)) /\
            (!y. y IN group_carrier M
                 ==> ITER n (cohcarrier_heckedata_op_alg_hom (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C) (ring_sub (poly_ring (r:A ring)
            (gens':H->bool)) (poly_var r (h0:H))
        (poly_extend (r:A ring,poly_ring r (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) (z0:(G->num)->A)))) y IN
                     module_ideal_product r (M,(\a. (rho:((G->num)->A)->C->C)
                         (poly_const (r:A ring) a))) m (group_carrier M))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h0:H) IN gens' /\ (!g:G. g IN gens ==> (s:G->H) g IN gens')`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `gens' = (h0:H) INSERT IMAGE (s:G->H) gens` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; IN_INSERT; IN_IMAGE]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
       `op:G->B->B`; `gens':H->bool`; `op':H->B->B`; `s:G->H`; `h0:H`;
       `M:C group`; `rho:((G->num)->A)->C->C`; `toV:B->C`; `opM:H->C->C`]
           HDE_MLV_ALG) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "iotarho") (LABEL_TAC "tov"))) THEN
    MP_TAC(ISPECL ([`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
       `op:G->B->B`; `gens':H->bool`; `op':H->B->B`; `s:G->H`; `h0:H`;
       `M:C group`; `rho:((G->num)->A)->C->C`; `toV:B->C`; `opM:H->C->C`] @
           [`z0:(G->num)->A`]) HDE_ZD_TOV) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "zd") THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`]
      HDE_IOTA_BASIC) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iotahom")
     (CONJUNCTS_THEN2 (LABEL_TAC "iotac") (LABEL_TAC "iotav"))) THEN
    UNDISCH_TAC `gens' = (h0:H) INSERT IMAGE (s:G->H) gens` THEN
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `!a:A. a IN ring_carrier r ==> poly_const r a IN ring_carrier(poly_ring
         (r:A ring) (gens':H->bool))`
    (LABEL_TAC "pcb") THENL [REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a y. a IN ring_carrier (r:A ring) /\ y IN group_carrier (M:C group)
            ==> (rho:((G->num)->A)->C->C) (poly_const r a) y =
                cohcarrier_heckedata_op_alg_hom (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C) (poly_const r a) y`
    (LABEL_TAC "compat") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "iotarho"
       (MP_TAC o SPECL [`poly_const (r:A ring) a:(G->num)->A`; `y:C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
      USE_THEN "iotac" (fun th -> REWRITE_TAC
        [MATCH_MP th (ASSUME `(a:A) IN ring_carrier (r:A ring)`)]) THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t IN ring_carrier(poly_ring (r:A ring) (gens:G->bool)) ==> poly_extend
         (r:A ring,poly_ring r (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) t IN ring_carrier(poly_ring (r:A ring)
            (gens':H->bool))`
    (LABEL_TAC "iotain") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (gens:G->bool)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub (poly_ring (r:A ring) (gens':H->bool)) (poly_var r
        (h0:H))
        (poly_extend (r:A ring,poly_ring r (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) (z0:(G->num)->A)) IN
            ring_carrier(poly_ring (r:A ring) (gens':H->bool))` (LABEL_TAC
            "din") THENL
     [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[POLY_VAR];
        USE_THEN "iotain" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier(poly_ring (r:A ring) (gens':H->bool))
          ==> module_homomorphism (r:A ring) ((M:C group,(\a.
              (rho:((G->num)->A)->C->C) (poly_const (r:A ring) a))),(M,(\a.
              (rho:((G->num)->A)->C->C) (poly_const (r:A ring) a))))
                (cohcarrier_heckedata_op_alg_hom (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C) p)`
    (LABEL_TAC "alin") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HDE_ACT_LINEAR THEN
      MAP_EVERY EXISTS_TAC
       [`poly_ring (r:A ring) (gens':H->bool)`; `poly_const (r:A
           ring):A->(H->num)->A`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "pcb" ACCEPT_TAC;
        REPEAT STRIP_TAC THEN BETA_TAC THEN USE_THEN "compat" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t IN ring_carrier(poly_ring (r:A ring) (gens:G->bool))
          ==> module_homomorphism (r:A ring) ((M:C group,(\a.
              (rho:((G->num)->A)->C->C) (poly_const (r:A ring) a))),(M,(\a.
              (rho:((G->num)->A)->C->C) (poly_const (r:A ring) a))))
                ((rho:((G->num)->A)->C->C) t)`
    (LABEL_TAC "rlin") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HDE_ACT_LINEAR THEN
      MAP_EVERY EXISTS_TAC
       [`poly_ring (r:A ring) (gens:G->bool)`; `poly_const (r:A
           ring):A->(G->num)->A`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[POLY_CONST];
        REPEAT STRIP_TAC THEN BETA_TAC THEN REFL_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t y. t IN ring_carrier(poly_ring (r:A ring) (gens:G->bool)) /\ y IN
         group_carrier (M:C group)
            ==> cohcarrier_heckedata_op_alg_hom (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C) (ring_sub (poly_ring (r:A ring)
            (gens':H->bool)) (poly_var r (h0:H))
        (poly_extend (r:A ring,poly_ring r (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) (z0:(G->num)->A)))
            ((rho:((G->num)->A)->C->C) t y) =
                rho t (cohcarrier_heckedata_op_alg_hom (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C) (ring_sub (poly_ring (r:A ring)
            (gens':H->bool)) (poly_var r (h0:H))
        (poly_extend (r:A ring,poly_ring r (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) (z0:(G->num)->A))) y)`
    (LABEL_TAC "comm") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `cohcarrier_heckedata_op_alg_hom (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C) (ring_sub (poly_ring (r:A ring)
            (gens':H->bool)) (poly_var r (h0:H))
        (poly_extend (r:A ring,poly_ring r (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) (z0:(G->num)->A))) y IN group_carrier
            (M:C group)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`poly_ring (r:A ring) (gens':H->bool)`; `M:C group`;
           `cohcarrier_heckedata_op_alg_hom (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C)`] MODULE_SMUL) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "iotarho"
       (MP_TAC o SPECL [`t:(G->num)->A`; `cohcarrier_heckedata_op_alg_hom (r:A
           ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C) (ring_sub (poly_ring (r:A ring)
            (gens':H->bool)) (poly_var r (h0:H))
        (poly_extend (r:A ring,poly_ring r (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) (z0:(G->num)->A))) y`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "iotarho" (MP_TAC o SPECL [`t:(G->num)->A`; `y:C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC HDE_ACT_COMMUTE THEN
      MAP_EVERY EXISTS_TAC [`poly_ring (r:A ring) (gens':H->bool)`; `M:C group`]
          THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "iotain" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pcb" ACCEPT_TAC;
      USE_THEN "compat" ACCEPT_TAC;
      USE_THEN "iotain" ACCEPT_TAC;
      USE_THEN "din" ACCEPT_TAC;
      MP_TAC(ISPECL [`r:A ring`; `M:C group`; `(\a. (rho:((G->num)->A)->C->C)
          (poly_const (r:A ring) a))`; `m:A->bool`;
        `ring_carrier(poly_ring (r:A ring) (gens:G->bool)) DIFF
            cohcarrier_heckedata_mtheta (r:A ring) (gens:G->bool) (k:K ring)
        (alg:A->K) (thetabar:G->K)`; `rho:((G->num)->A)->C->C`;
        `V:B group`; `toV:B->C`; `(\w. group_div (V:B group) ((op':H->B->B)
            (h0:H) w)
        (cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B group,e:A->B->B)
        (gens:G->bool) (op:G->B->B) (z0:(G->num)->A) w))`;
            `cohcarrier_heckedata_op_alg_hom (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C) (ring_sub (poly_ring (r:A ring)
            (gens':H->bool)) (poly_var r (h0:H))
        (poly_extend (r:A ring,poly_ring r (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) (z0:(G->num)->A)))`; `n:num`]
        HDE_NIL_LOCAL) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "alin" MATCH_MP_TAC THEN USE_THEN "din" ACCEPT_TAC;
          REWRITE_TAC[IN_DIFF] THEN REPEAT STRIP_TAC THEN
          USE_THEN "rlin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[IN_DIFF] THEN REPEAT STRIP_TAC THEN
          USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          FIRST_ASSUM ACCEPT_TAC;
          X_GEN_TAC `x:B` THEN DISCH_TAC THEN BETA_TAC THEN
          MATCH_MP_TAC GROUP_DIV THEN CONJ_TAC THENL
           [UNDISCH_TAC
             `!h:H. h IN gens'
                    ==> module_homomorphism (r:A ring)
                          ((V:B group,e:A->B->B),(V,e)) ((op':H->B->B) h)` THEN
            DISCH_THEN(MP_TAC o SPEC `h0:H`) THEN
            ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN ASM_SMT_TAC[];
            MATCH_MP_TAC COHCARRIER_HECKEDATA_OP_ALG_HOM_IN THEN
            ASM_REWRITE_TAC[]];
          BETA_TAC THEN USE_THEN "zd" ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC]]) in
  let HDE_SE_BIJ =
  prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
      (gens':H->bool) (op':H->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)
      (thetabar':H->K) (s:G->H) (h0:H) (z0:(G->num)->A) (n:num) (m:A->bool)
      (M:C group) (rho:((G->num)->A)->C->C) (toV:B->C) (opM:H->C->C).
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        (!h. h IN gens' ==> module_homomorphism r ((V,e),(V,e)) (op' h)) /\
        (!h h' x. h IN gens' /\ h' IN gens' /\ x IN group_carrier V
                  ==> op' h (op' h' x) = op' h' (op' h x)) /\
        ring_homomorphism (r,k) alg /\
        (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
        (!h. h IN gens' ==> thetabar' h IN ring_carrier k) /\
        gens' = h0 INSERT IMAGE s gens /\
        (!g. g IN gens ==> op' (s g) = op g) /\
        (!g. g IN gens ==> thetabar' (s g) = thetabar g) /\
        z0 IN ring_carrier(poly_ring r gens) /\
        thetabar' h0 = poly_extend (r,k) alg thetabar z0 /\
        module (poly_ring r gens) (M,rho) /\
        module r (M,\a. rho (poly_const r a)) /\
        finitely_generated_module r (M,\a. rho (poly_const r a)) /\
        module_homomorphism (poly_ring r gens)
          ((V,cohcarrier_heckedata_op_alg_hom r (V,e) gens op),(M,rho)) toV /\
        (!a y. a IN ring_carrier(poly_ring r gens) DIFF
                    cohcarrier_heckedata_mtheta r gens k alg thetabar /\
               y IN group_carrier M
               ==> ?!z. z IN group_carrier M /\ rho a z = y) /\
        (!y. y IN group_carrier M
             ==> ?x a. x IN group_carrier V /\
                       a IN ring_carrier(poly_ring r gens) DIFF
                            cohcarrier_heckedata_mtheta r gens k alg thetabar /\
                       rho a y = toV x) /\
        (!x. x IN group_carrier V ==> opM h0 (toV x) = toV (op' h0 x)) /\
        (!g. g IN gens ==> opM (s g) = rho (poly_var r g)) /\
        (!h. h IN gens'
             ==> module_homomorphism r ((M,\a. rho (poly_const r a)),
                                        (M,\a. rho (poly_const r a))) (opM h))
                                        /\
        (!h h' y. h IN gens' /\ h' IN gens' /\ y IN group_carrier M
                  ==> opM h (opM h' y) = opM h' (opM h y)) /\
        (!v. v IN group_carrier V
             ==> toV (ITER n (\w. group_div V (op' h0 w)
                                    (cohcarrier_heckedata_op_alg_hom r (V,e)
                                       gens op z0 w)) v) IN
                 module_ideal_product r (M,\a. rho (poly_const r a)) m
                   (group_carrier M))
        ==> !q y. q IN ring_carrier(poly_ring r gens') DIFF
                       cohcarrier_heckedata_mtheta r gens' k alg thetabar' /\
                  y IN group_carrier M
                  ==> ?!z. z IN group_carrier M /\
                           cohcarrier_heckedata_op_alg_hom r
                             (M,\a. rho (poly_const r a)) gens' opM q z = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
      `op:G->B->B`; `gens':H->bool`; `op':H->B->B`; `k:K ring`; `alg:A->K`;
      `thetabar:G->K`; `thetabar':H->K`; `s:G->H`; `h0:H`;
      `z0:(G->num)->A`; `n:num`; `m:A->bool`; `M:C group`;
      `rho:((G->num)->A)->C->C`; `toV:B->C`; `opM:H->C->C`] HDE_SE_DATA) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pcb")
     (CONJUNCTS_THEN2 (LABEL_TAC "compat")
     (CONJUNCTS_THEN2 (LABEL_TAC "iotain")
     (CONJUNCTS_THEN2 (LABEL_TAC "din") (LABEL_TAC "nil"))))) THEN
    SUBGOAL_THEN `(h0:H) IN gens' /\ (!g:G. g IN gens ==> (s:G->H) g IN gens')`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `gens' = (h0:H) INSERT IMAGE (s:G->H) gens` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; IN_INSERT; IN_IMAGE]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
       `op:G->B->B`; `gens':H->bool`; `op':H->B->B`; `s:G->H`; `h0:H`;
       `M:C group`; `rho:((G->num)->A)->C->C`; `toV:B->C`; `opM:H->C->C`]
           HDE_MLV_ALG) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "iotarho") (LABEL_TAC "tov"))) THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`;
      `h0:H`; `z0:(G->num)->A`; `k:K ring`; `alg:A->K`; `thetabar:G->K`;
      `thetabar':H->K`] HDE_SE_TAYLOR) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "taylor") THEN
    UNDISCH_TAC `gens' = (h0:H) INSERT IMAGE (s:G->H) gens` THEN
    DISCH_THEN(K ALL_TAC) THEN
    MAP_EVERY X_GEN_TAC [`q:(H->num)->A`; `y:C`] THEN STRIP_TAC THEN
    USE_THEN "taylor" (MP_TAC o SPEC `q:(H->num)->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:(G->num)->A`
     (X_CHOOSE_THEN `q1:(H->num)->A`
     (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (gens':H->bool)`; `M:C
        group`; `(\a. (rho:((G->num)->A)->C->C) (poly_const (r:A ring) a))`;
        `cohcarrier_heckedata_op_alg_hom (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C)`;
      `poly_const (r:A ring):A->(H->num)->A`; `m:A->bool`;
      `poly_extend (r:A ring,poly_ring r (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) q0`; `ring_sub (poly_ring (r:A ring)
            (gens':H->bool)) (poly_var r (h0:H))
        (poly_extend (r:A ring,poly_ring r (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) (z0:(G->num)->A))`; `q1:(H->num)->A`;
            `n:num`] HDE_ACT_UNIT_BIJ) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "pcb" ACCEPT_TAC;
        REPEAT STRIP_TAC THEN BETA_TAC THEN USE_THEN "compat" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "iotain" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "din" ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `y':C` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `!z. z IN group_carrier (M:C group)
              ==> (cohcarrier_heckedata_op_alg_hom (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C) (poly_extend (r:A ring,poly_ring r
            (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) q0) z = (y':C) <=>
                   (rho:((G->num)->A)->C->C) q0 z = y')`
        MP_TAC THENL
         [REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
          USE_THEN "iotarho" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          DISCH_THEN(fun th ->
            REWRITE_TAC[MATCH_MP HDE_EXISTS_UNIQUE_CONG th]) THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_DIFF]];
        USE_THEN "nil" ACCEPT_TAC];
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]) in
  let HDE_IOTA_SE =
  prove
   (`!(r:A ring) (gens:G->bool) (gens':H->bool) (s:G->H) (k:K ring) (alg:A->K)
      (thetabar:G->K) (thetabar':H->K).
       ring_homomorphism (r,k) alg /\
       (!g. g IN gens ==> s g IN gens') /\
       (!h. h IN gens' ==> thetabar' h IN ring_carrier k) /\
       (!g. g IN gens ==> thetabar' (s g) = thetabar g)
       ==> !p. p IN ring_carrier(poly_ring r gens) DIFF
                    cohcarrier_heckedata_mtheta r gens k alg thetabar
               ==> poly_extend (r,poly_ring r gens') (poly_const r)
                     (\g. poly_var r (s g)) p IN
                   ring_carrier(poly_ring r gens') DIFF
                   cohcarrier_heckedata_mtheta r gens' k alg thetabar'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`;
      `k:K ring`; `alg:A->K`; `thetabar:G->K`; `thetabar':H->K`]
      HDE_THETA_IOTA) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`]
      HDE_IOTA_BASIC) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    GEN_TAC THEN
    REWRITE_TAC[cohcarrier_heckedata_mtheta; ring_kernel; IN_DIFF;
                IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (gens:G->bool)` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]]) in
  let HDE_MLV_LOCALIZED =
  prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
      (gens':H->bool) (op':H->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)
      (thetabar':H->K) (s:G->H) (h0:H) (z0:(G->num)->A) (n:num) (m:A->bool)
      (M:C group) (rho:((G->num)->A)->C->C) (toV:B->C) (opM:H->C->C).
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        (!h. h IN gens' ==> module_homomorphism r ((V,e),(V,e)) (op' h)) /\
        (!h h' x. h IN gens' /\ h' IN gens' /\ x IN group_carrier V
                  ==> op' h (op' h' x) = op' h' (op' h x)) /\
        ring_homomorphism (r,k) alg /\
        (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
        (!h. h IN gens' ==> thetabar' h IN ring_carrier k) /\
        gens' = h0 INSERT IMAGE s gens /\
        (!g. g IN gens ==> op' (s g) = op g) /\
        (!g. g IN gens ==> thetabar' (s g) = thetabar g) /\
        z0 IN ring_carrier(poly_ring r gens) /\
        thetabar' h0 = poly_extend (r,k) alg thetabar z0 /\
        module (poly_ring r gens) (M,rho) /\
        module r (M,\a. rho (poly_const r a)) /\
        finitely_generated_module r (M,\a. rho (poly_const r a)) /\
        module_homomorphism (poly_ring r gens)
          ((V,cohcarrier_heckedata_op_alg_hom r (V,e) gens op),(M,rho)) toV /\
        (!a y. a IN ring_carrier(poly_ring r gens) DIFF
                    cohcarrier_heckedata_mtheta r gens k alg thetabar /\
               y IN group_carrier M
               ==> ?!z. z IN group_carrier M /\ rho a z = y) /\
        (!y. y IN group_carrier M
             ==> ?x a. x IN group_carrier V /\
                       a IN ring_carrier(poly_ring r gens) DIFF
                            cohcarrier_heckedata_mtheta r gens k alg thetabar /\
                       rho a y = toV x) /\
        (!x. x IN group_carrier V ==> opM h0 (toV x) = toV (op' h0 x)) /\
        (!g. g IN gens ==> opM (s g) = rho (poly_var r g)) /\
        (!h. h IN gens'
             ==> module_homomorphism r ((M,\a. rho (poly_const r a)),
                                        (M,\a. rho (poly_const r a))) (opM h))
                                        /\
        (!h h' y. h IN gens' /\ h' IN gens' /\ y IN group_carrier M
                  ==> opM h (opM h' y) = opM h' (opM h y)) /\
        (!v. v IN group_carrier V
             ==> toV (ITER n (\w. group_div V (op' h0 w)
                                    (cohcarrier_heckedata_op_alg_hom r (V,e)
                                       gens op z0 w)) v) IN
                 module_ideal_product r (M,\a. rho (poly_const r a)) m
                   (group_carrier M)) /\
        (!x y. x IN group_carrier V /\ y IN group_carrier V /\ toV x = toV y
               ==> ?c. c IN ring_carrier(poly_ring r gens) DIFF
                            cohcarrier_heckedata_mtheta r gens k alg thetabar /\
                       cohcarrier_heckedata_op_alg_hom r (V,e) gens op c x =
                       cohcarrier_heckedata_op_alg_hom r (V,e) gens op c y)
        ==> is_localized_module (poly_ring r gens')
              (ring_carrier(poly_ring r gens') DIFF
               cohcarrier_heckedata_mtheta r gens' k alg thetabar')
              (V,cohcarrier_heckedata_op_alg_hom r (V,e) gens' op')
              (M,cohcarrier_heckedata_op_alg_hom (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C)) toV /\
            module_homomorphism (poly_ring r gens')
              ((V,cohcarrier_heckedata_op_alg_hom r (V,e) gens' op'),
               (M,cohcarrier_heckedata_op_alg_hom (r:A ring)
        (M:C group,\a. (rho:((G->num)->A)->C->C) (poly_const r a))
        (gens':H->bool) (opM:H->C->C))) toV`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
      `op:G->B->B`; `gens':H->bool`; `op':H->B->B`; `k:K ring`; `alg:A->K`;
      `thetabar:G->K`; `thetabar':H->K`; `s:G->H`; `h0:H`;
      `z0:(G->num)->A`; `n:num`; `m:A->bool`; `M:C group`;
      `rho:((G->num)->A)->C->C`; `toV:B->C`; `opM:H->C->C`] HDE_SE_BIJ) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN(LABEL_TAC "bij")] THEN
    SUBGOAL_THEN `(h0:H) IN gens' /\ (!g:G. g IN gens ==> (s:G->H) g IN gens')`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `gens' = (h0:H) INSERT IMAGE (s:G->H) gens` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; IN_INSERT; IN_IMAGE]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
       `op:G->B->B`; `gens':H->bool`; `op':H->B->B`; `s:G->H`; `h0:H`;
       `M:C group`; `rho:((G->num)->A)->C->C`; `toV:B->C`; `opM:H->C->C`]
           HDE_MLV_ALG) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "iotarho") (LABEL_TAC "tov"))) THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`;
      `k:K ring`; `alg:A->K`; `thetabar:G->K`; `thetabar':H->K`]
      HDE_IOTA_SE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN(LABEL_TAC "iotase")] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
      `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "opvar") (LABEL_TAC "opconst"))) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
      `op:G->B->B`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE[cohcarrier_heckedata_module])] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
        `cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B group,e:A->B->B)
        (gens:G->bool) (op:G->B->B)`;
      `gens:G->bool`; `gens':H->bool`; `s:G->H`; `op':H->B->B`]
      HDE_OPALG_IOTA) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN USE_THEN "opconst" (fun th -> REWRITE_TAC
          [MATCH_MP th (ASSUME `(a:A) IN ring_carrier (r:A ring)`)]) THEN
        ASM_REWRITE_TAC[RESTRICTION];
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN
        REWRITE_TAC[MATCH_MP (ASSUME
          `!g:G. g IN gens ==> (op':H->B->B) ((s:G->H) g) = (op:G->B->B) g`)
          (ASSUME `(g:G) IN gens`)] THEN
        USE_THEN "opvar" (fun th -> REWRITE_TAC
          [MATCH_MP th (ASSUME `(g:G) IN gens`)]) THEN
        ASM_REWRITE_TAC[RESTRICTION]];
      DISCH_THEN(LABEL_TAC "opiota")] THEN
    REWRITE_TAC[is_localized_module] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_DIFF] THEN MESON_TAC[];
      USE_THEN "bij" ACCEPT_TAC;
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(y:C) IN group_carrier M`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B`
       (X_CHOOSE_THEN `a:(G->num)->A` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `poly_extend (r:A ring,poly_ring r
          (gens':H->bool)) (poly_const r)
        (\g:G. poly_var r ((s:G->H) g)) a`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "iotase" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "iotarho" (MP_TAC o SPECL [`a:(G->num)->A`; `y:C`]) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[IN_DIFF]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (CONJ (ASSUME `(x:B) IN group_carrier V`)
        (CONJ (ASSUME `(y:B) IN group_carrier V`)
              (ASSUME `(toV:B->C) x = toV y`)))) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:(G->num)->A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `poly_extend (r:A ring,poly_ring r (gens':H->bool)) (poly_const
          r)
        (\g:G. poly_var r ((s:G->H) g)) c` THEN CONJ_TAC THENL
       [USE_THEN "iotase" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        SUBGOAL_THEN `(c:(G->num)->A) IN ring_carrier(poly_ring (r:A ring)
            (gens:G->bool))` ASSUME_TAC THENL
         [ASM_SMT_TAC[IN_DIFF]; ALL_TAC] THEN
        USE_THEN "opiota" (fun th -> REWRITE_TAC
         [MATCH_MP th (CONJ (ASSUME `(c:(G->num)->A) IN ring_carrier(poly_ring
             (r:A ring) (gens:G->bool))`)
                            (ASSUME `(x:B) IN group_carrier V`));
          MATCH_MP th (CONJ (ASSUME `(c:(G->num)->A) IN ring_carrier(poly_ring
              (r:A ring) (gens:G->bool))`)
                            (ASSUME `(y:B) IN group_carrier V`))]) THEN
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN
      UNDISCH_TAC `module_homomorphism (poly_ring (r:A ring) (gens:G->bool))
        ((V:B group,cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B
            group,e:A->B->B)
        (gens:G->bool) (op:G->B->B)),(M:C group,(rho:((G->num)->A)->C->C)))
            (toV:B->C)` THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "tov" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]) in
  prove
   (`!r (V:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B) (gens':H->bool)
     (op':H->B->B) (k:K ring) (alg:A->K) (thetabar:G->K) (thetabar':H->K)
     (s:G->H) (h0:H) (z0:(G->num)->A) (n:num) (m:A->bool).
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        adically_complete r m /\
        module r (V,e) /\ finitely_generated_module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        (!g. g IN gens' ==> module_homomorphism r ((V,e),(V,e)) (op' g)) /\
        (!g g' x. g IN gens' /\ g' IN gens' /\ x IN group_carrier V
                  ==> op' g (op' g' x) = op' g' (op' g x)) /\
        field k /\ ring_homomorphism (r,k) alg /\
        IMAGE alg (ring_carrier r) = ring_carrier k /\
        (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
        (!g. g IN gens' ==> thetabar' g IN ring_carrier k) /\
        gens' = h0 INSERT IMAGE s gens /\ ~(h0 IN IMAGE s gens) /\
        (!g g'. g IN gens /\ g' IN gens /\ s g = s g' ==> g = g') /\
        (!g. g IN gens ==> op' (s g) = op g) /\
        (!g. g IN gens ==> thetabar' (s g) = thetabar g) /\
        z0 IN ring_carrier(poly_ring r gens) /\
        thetabar' h0 = poly_extend (r,k) alg thetabar z0 /\
        (!v. v IN group_carrier V
             ==> cohcarrier_heckedata_to_ml r (V,e) gens op k alg thetabar
                  (ITER n (\w. group_div V (op' h0 w)
                                 (cohcarrier_heckedata_op_alg_hom r (V,e) gens
                                    op z0 w)) v) IN
                 module_ideal_product r
                  (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                   \a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                            thetabar)
                        (ring_fractionate (poly_ring r gens)
                          (ring_carrier(poly_ring r gens) DIFF
                           cohcarrier_heckedata_mtheta r gens k alg thetabar)
                          (poly_const r a))) m
                  (group_carrier(FST(cohcarrier_heckedata_ml r (V,e) gens op k
                                      alg thetabar))))
        ==> ?f. module_isomorphism r
                 ((FST(cohcarrier_heckedata_ml r (V,e) gens' op' k alg
                         thetabar'),
                   \a. SND(cohcarrier_heckedata_ml r (V,e) gens' op' k alg
                            thetabar')
                        (ring_fractionate (poly_ring r gens')
                          (ring_carrier(poly_ring r gens') DIFF
                           cohcarrier_heckedata_mtheta r gens' k alg thetabar')
                          (poly_const r a))),
                  (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                   \a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                            thetabar)
                        (ring_fractionate (poly_ring r gens)
                          (ring_carrier(poly_ring r gens) DIFF
                           cohcarrier_heckedata_mtheta r gens k alg thetabar)
                          (poly_const r a)))) f /\
                (!g x. g IN gens /\
                       x IN group_carrier(FST(cohcarrier_heckedata_ml r (V,e)
                                                gens' op' k alg thetabar'))
                       ==> f (SND(cohcarrier_heckedata_ml r (V,e) gens' op' k
                                    alg thetabar')
                               (ring_fractionate (poly_ring r gens')
                                 (ring_carrier(poly_ring r gens') DIFF
                                  cohcarrier_heckedata_mtheta r gens' k alg
                                    thetabar')
                                 (poly_var r (s g))) x) =
                           SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                                 thetabar)
                            (ring_fractionate (poly_ring r gens)
                              (ring_carrier(poly_ring r gens) DIFF
                               cohcarrier_heckedata_mtheta r gens k alg
                                   thetabar)
                              (poly_var r g)) (f x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h0:H) IN gens' /\ (!g:G. g IN gens ==> (s:G->H) g IN gens')`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `gens' = (h0:H) INSERT IMAGE (s:G->H) gens` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; IN_INSERT; IN_IMAGE]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
        `op:G->B->B`;
      `k:K ring`; `alg:A->K`; `thetabar:G->K`] COHCARRIER_HECKEDATA_ML_BASICS)
          THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "msA")
     (CONJUNCTS_THEN2 (LABEL_TAC "modVA")
     (CONJUNCTS_THEN2 (LABEL_TAC "modMA")
     (CONJUNCTS_THEN2 (LABEL_TAC "homA")
      (MP_TAC o REWRITE_RULE[is_localized_module]))))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "loc2")
     (CONJUNCTS_THEN2 (LABEL_TAC "loc3") (LABEL_TAC "loc4")))) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
        `op:G->B->B`;
      `k:K ring`; `alg:A->K`; `thetabar:G->K`] HDE_MODULE_MLR) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL ([`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
        `op:G->B->B`;
      `k:K ring`; `alg:A->K`; `thetabar:G->K`] @ [`m:A->bool`])
          COHCARRIER_HECKEDATA_ML_FINITE_FREE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL ([`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
        `op:G->B->B`;
      `k:K ring`; `alg:A->K`; `thetabar:G->K`] @ [`(op':H->B->B) h0`])
          HDE_LIFT0) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(ASSUME `!h:H. h IN gens'
           ==> module_homomorphism (r:A ring) ((V:B group,e:A->B->B),(V,e))
                 ((op':H->B->B) h)`) THEN FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN
        REWRITE_TAC[GSYM(MATCH_MP (ASSUME
          `!g:G. g IN gens ==> (op':H->B->B) ((s:G->H) g) = (op:G->B->B) g`)
          (ASSUME `(g:G) IN gens`))] THEN
        MATCH_MP_TAC(ASSUME `!h h' x. h IN gens' /\ h' IN gens' /\
            x IN group_carrier (V:B group)
            ==> (op':H->B->B) h (op' h' x) = op' h' (op' h x)`) THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        MATCH_MP_TAC(ASSUME `!g:G. g IN gens ==> (s:G->H) g IN gens'`) THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `L:(B#((G->num)->A)->bool)->(B#((G->num)->A)->bool)`
     (CONJUNCTS_THEN2 (LABEL_TAC "Lhom") (LABEL_TAC "Lprop"))) THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`;
      `h0:H`; `FST(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
          (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K))`; `(\c.
            SND(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
            (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)) (ring_fractionate
            (poly_ring (r:A ring) (gens:G->bool)) (ring_carrier(poly_ring (r:A
            ring) (gens:G->bool)) DIFF cohcarrier_heckedata_mtheta (r:A ring)
            (gens:G->bool) (k:K ring)
        (alg:A->K) (thetabar:G->K)) c))`;
            `L:(B#((G->num)->A)->bool)->(B#((G->num)->A)->bool)`] HDE_MLV_OPS)
            THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `opM:H->(B#((G->num)->A)->bool)->(B#((G->num)->A)->bool)`
      (STRIP_ASSUME_TAC o BETA_RULE)) THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier (V:B group)
          ==> (opM:H->(B#((G->num)->A)->bool)->(B#((G->num)->A)->bool)) h0
              (cohcarrier_heckedata_to_ml (r:A ring) (V:B group,e:A->B->B)
              (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K) x) =
              cohcarrier_heckedata_to_ml (r:A ring) (V:B group,e:A->B->B)
                  (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K) ((op':H->B->B) h0 x)`
    (LABEL_TAC "opMh0") THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "Lprop" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
        `gens:G->bool`;
      `op:G->B->B`; `gens':H->bool`; `op':H->B->B`; `k:K ring`; `alg:A->K`;
      `thetabar:G->K`; `thetabar':H->K`; `s:G->H`; `h0:H`;
      `z0:(G->num)->A`; `n:num`; `m:A->bool`; `FST(cohcarrier_heckedata_ml (r:A
          ring) (V:B group,e:A->B->B) (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K))`;
      `(\c. SND(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
          (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)) (ring_fractionate
            (poly_ring (r:A ring) (gens:G->bool)) (ring_carrier(poly_ring (r:A
            ring) (gens:G->bool)) DIFF cohcarrier_heckedata_mtheta (r:A ring)
            (gens:G->bool) (k:K ring)
        (alg:A->K) (thetabar:G->K)) c))`; `cohcarrier_heckedata_to_ml (r:A ring)
            (V:B group,e:A->B->B) (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)`;
            `opM:H->(B#((G->num)->A)->bool)->(B#((G->num)->A)->bool)`]
            HDE_MLV_LOCALIZED)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "locV") (LABEL_TAC "homV")) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens':H->bool`;
        `op':H->B->B`;
      `k:K ring`; `alg:A->K`; `thetabar':H->K`] COHCARRIER_HECKEDATA_ML_BASICS)
          THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "msB")
     (CONJUNCTS_THEN2 (LABEL_TAC "modVB")
     (CONJUNCTS_THEN2 (LABEL_TAC "modMB")
     (CONJUNCTS_THEN2 (LABEL_TAC "homB") (LABEL_TAC "locB"))))) THEN
    MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
        `gens:G->bool`;
      `op:G->B->B`; `gens':H->bool`; `op':H->B->B`; `s:G->H`; `h0:H`;
      `FST(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
          (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K))`; `(\c.
            SND(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
            (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)) (ring_fractionate
            (poly_ring (r:A ring) (gens:G->bool)) (ring_carrier(poly_ring (r:A
            ring) (gens:G->bool)) DIFF cohcarrier_heckedata_mtheta (r:A ring)
            (gens:G->bool) (k:K ring)
        (alg:A->K) (thetabar:G->K)) c))`; `cohcarrier_heckedata_to_ml (r:A ring)
            (V:B group,e:A->B->B) (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)`;
            `opM:H->(B#((G->num)->A)->bool)->(B#((G->num)->A)->bool)`]
            HDE_MLV_ALG)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "modMP")
     (CONJUNCTS_THEN2 (LABEL_TAC "iotarho") (K ALL_TAC))) THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (gens':H->bool)`;
        `ring_carrier(poly_ring (r:A ring) (gens':H->bool)) DIFF
        cohcarrier_heckedata_mtheta (r:A ring) (gens':H->bool) (k:K ring)
        (alg:A->K) (thetabar':H->K)`; `V:B group`;
            `cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B group,e:A->B->B)
        (gens':H->bool) (op':H->B->B)`;
      `FST(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
          (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K))`;
            `cohcarrier_heckedata_op_alg_hom (r:A ring)
        (FST(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
            (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)),\a.
            SND(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
            (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)) (ring_fractionate
            (poly_ring (r:A ring) (gens:G->bool)) (ring_carrier(poly_ring (r:A
            ring) (gens:G->bool)) DIFF cohcarrier_heckedata_mtheta (r:A ring)
            (gens:G->bool) (k:K ring)
        (alg:A->K) (thetabar:G->K))
          (poly_const r a))) (gens':H->bool)
              (opM:H->(B#((G->num)->A)->bool)->(B#((G->num)->A)->bool))`;
              `FST(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
              (gens':H->bool)
        (op':H->B->B) (k:K ring) (alg:A->K) (thetabar':H->K))`; `(\c.
            SND(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
            (gens':H->bool)
        (op':H->B->B) (k:K ring) (alg:A->K) (thetabar':H->K)) (ring_fractionate
            (poly_ring (r:A ring) (gens':H->bool)) (ring_carrier(poly_ring (r:A
            ring) (gens':H->bool)) DIFF cohcarrier_heckedata_mtheta (r:A ring)
            (gens':H->bool) (k:K ring)
        (alg:A->K) (thetabar':H->K)) c))`; `cohcarrier_heckedata_to_ml (r:A
            ring) (V:B group,e:A->B->B) (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)`;
            `cohcarrier_heckedata_to_ml (r:A ring) (V:B group,e:A->B->B)
        (gens':H->bool) (op':H->B->B) (k:K ring) (alg:A->K) (thetabar':H->K)`]
      HDE_IS_LOCALIZED_MODULE_ISOMORPHISM) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `gi:(B#((G->num)->A)->bool)->(B#((H->num)->A)->bool)`
     (CONJUNCTS_THEN2 (LABEL_TAC "giso") (K ALL_TAC))) THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (gens':H->bool)`;
        `FST(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
        (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K))`;
            `cohcarrier_heckedata_op_alg_hom (r:A ring)
        (FST(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
            (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)),\a.
            SND(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
            (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)) (ring_fractionate
            (poly_ring (r:A ring) (gens:G->bool)) (ring_carrier(poly_ring (r:A
            ring) (gens:G->bool)) DIFF cohcarrier_heckedata_mtheta (r:A ring)
            (gens:G->bool) (k:K ring)
        (alg:A->K) (thetabar:G->K))
          (poly_const r a))) (gens':H->bool)
              (opM:H->(B#((G->num)->A)->bool)->(B#((G->num)->A)->bool))`;
              `FST(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
              (gens':H->bool)
        (op':H->B->B) (k:K ring) (alg:A->K) (thetabar':H->K))`;
      `(\c. SND(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
          (gens':H->bool)
        (op':H->B->B) (k:K ring) (alg:A->K) (thetabar':H->K)) (ring_fractionate
            (poly_ring (r:A ring) (gens':H->bool)) (ring_carrier(poly_ring (r:A
            ring) (gens':H->bool)) DIFF cohcarrier_heckedata_mtheta (r:A ring)
            (gens':H->bool) (k:K ring)
        (alg:A->K) (thetabar':H->K)) c))`;
            `gi:(B#((G->num)->A)->bool)->(B#((H->num)->A)->bool)`]
            MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `f:(B#((H->num)->A)->bool)->(B#((G->num)->A)->bool)`
     (CONJUNCTS_THEN2 (LABEL_TAC "fiso") (K ALL_TAC))) THEN
    MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
        `gens:G->bool`;
      `op:G->B->B`; `gens':H->bool`; `op':H->B->B`; `k:K ring`; `alg:A->K`;
      `thetabar:G->K`; `thetabar':H->K`; `s:G->H`; `h0:H`;
      `z0:(G->num)->A`; `n:num`; `m:A->bool`; `FST(cohcarrier_heckedata_ml (r:A
          ring) (V:B group,e:A->B->B) (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K))`;
      `(\c. SND(cohcarrier_heckedata_ml (r:A ring) (V:B group,e:A->B->B)
          (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)) (ring_fractionate
            (poly_ring (r:A ring) (gens:G->bool)) (ring_carrier(poly_ring (r:A
            ring) (gens:G->bool)) DIFF cohcarrier_heckedata_mtheta (r:A ring)
            (gens:G->bool) (k:K ring)
        (alg:A->K) (thetabar:G->K)) c))`; `cohcarrier_heckedata_to_ml (r:A ring)
            (V:B group,e:A->B->B) (gens:G->bool)
        (op:G->B->B) (k:K ring) (alg:A->K) (thetabar:G->K)`;
            `opM:H->(B#((G->num)->A)->bool)->(B#((G->num)->A)->bool)`]
            HDE_SE_DATA)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pcb")
       (CONJUNCTS_THEN2 (LABEL_TAC "compat") (K ALL_TAC)))] THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `gens':H->bool`; `s:G->H`]
      HDE_IOTA_BASIC) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "iotav")))] THEN
    USE_THEN "fiso"
     (MP_TAC o REWRITE_RULE[module_isomorphism; MODULE_HOMOMORPHISM_ALT]) THEN
    STRIP_TAC THEN
    EXISTS_TAC `f:(B#((H->num)->A)->bool)->(B#((G->num)->A)->bool)` THEN
    REWRITE_TAC[module_isomorphism; MODULE_HOMOMORPHISM_ALT] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`a:A`; `x:(B#((H->num)->A)->bool)`] THEN STRIP_TAC
          THEN
      SUBGOAL_THEN `poly_const (r:A ring) a IN ring_carrier(poly_ring (r:A ring)
          (gens':H->bool))`
      ASSUME_TAC THENL
       [USE_THEN "pcb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (CONJ
        (ASSUME `poly_const (r:A ring) a IN ring_carrier(poly_ring (r:A ring)
            (gens':H->bool))`)
        (ASSUME `(x:(B#((H->num)->A)->bool)) IN
            group_carrier(FST(cohcarrier_heckedata_ml (r:A ring) (V:B
            group,e:A->B->B) (gens':H->bool)
        (op':H->B->B) (k:K ring) (alg:A->K) (thetabar':H->K)))`))) THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "compat" MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`g:G`; `x:(B#((H->num)->A)->bool)`] THEN STRIP_TAC
          THEN
      SUBGOAL_THEN `poly_var (r:A ring) ((s:G->H) g) IN ring_carrier(poly_ring
          (r:A ring) (gens':H->bool))`
      ASSUME_TAC THENL
       [REWRITE_TAC[POLY_VAR] THEN DISJ2_TAC THEN
        MATCH_MP_TAC(ASSUME `!g:G. g IN gens ==> (s:G->H) g IN gens'`) THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (CONJ
        (ASSUME `poly_var (r:A ring) ((s:G->H) g) IN ring_carrier(poly_ring (r:A
            ring) (gens':H->bool))`)
        (ASSUME `(x:(B#((H->num)->A)->bool)) IN
            group_carrier(FST(cohcarrier_heckedata_ml (r:A ring) (V:B
            group,e:A->B->B) (gens':H->bool)
        (op':H->B->B) (k:K ring) (alg:A->K) (thetabar':H->K)))`))) THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "iotarho" (MP_TAC o SPECL [`poly_var (r:A ring) (g:G)`;
        `(f:(B#((H->num)->A)->bool)->(B#((G->num)->A)->bool)) x`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[POLY_VAR] THEN ASM_REWRITE_TAC[];
          FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      USE_THEN "iotav" (fun th -> REWRITE_TAC
        [MATCH_MP th (ASSUME `(g:G) IN gens`)])]);;
