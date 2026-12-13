(* ========================================================================= *)
(* Hecke data over a complete noetherian local ring: the localized Hecke     *)
(* module of a companion pair V x V is isomorphic to that of V, compatibly   *)
(* with the Hecke operators away from h0.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 37 theorems of this file are kept.  *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Algebra/algebras.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "ANT/integral.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/flatness.ml";;
needs "FLT/heckedatamlfree.ml";;

let QH_LOCALIZATION_KERNEL_RESIDUE = prove
 (`!(R:P ring) (k:K ring) (f:P->K).
        field k /\ ring_homomorphism (R,k) f
        ==> ?th. ring_homomorphism
                  (ring_localization R
                     (ring_carrier R DIFF ring_kernel (R,k) f),k) th /\
                 (!x. x IN ring_carrier R
                      ==> th (ring_fractionate R
                               (ring_carrier R DIFF ring_kernel (R,k) f) x) =
                          f x) /\
                 (!z. z IN ring_carrier (ring_localization R
                             (ring_carrier R DIFF ring_kernel (R,k) f))
                      ==> (ring_unit (ring_localization R
                             (ring_carrier R DIFF ring_kernel (R,k) f)) z <=>
                           ~(th z = ring_0 k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = ring_carrier R DIFF ring_kernel (R,k) (f:P->K)` THEN
  SUBGOAL_THEN `ring_multsys (R:P ring) S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC PRIME_IDEAL_RING_KERNEL THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:P. x IN ring_carrier R ==> (f:P->K) x IN ring_carrier k`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (R,k) (f:P->K)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:P ring`; `S:P->bool`; `k:K ring`; `f:P->K`]
    RING_LOCALIZATION_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_DIFF; ring_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `th:((P#P)->bool)->K` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `th:((P#P)->bool)->K` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier (ring_localization R S)
        ==> (th:((P#P)->bool)->K) z IN ring_carrier k`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (ring_localization R S,k) (th:((P#P)->bool)->K)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`a:P`; `b:P`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:P) IN ring_carrier R` ASSUME_TAC THENL
   [UNDISCH_TAC `(b:P) IN S` THEN EXPAND_TAC "S" THEN SIMP_TAC[IN_DIFF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_SPLIT] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit k ((th:((P#P)->bool)->K)
        (ring_div (ring_localization R S) (ring_fractionate R S a)
                  (ring_fractionate R S b)))`
    MP_TAC THENL
     [UNDISCH_TAC
       `ring_unit (ring_localization R S)
          (ring_div (ring_localization R S) (ring_fractionate R S (a:P))
                    (ring_fractionate R S b))` THEN
      UNDISCH_TAC
       `ring_homomorphism (ring_localization R S,k)
                          (th:((P#P)->bool)->K)` THEN
      REWRITE_TAC[ring_unit; ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ASM_SIMP_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(a:P) IN S` THENL
   [DISCH_TAC THEN MATCH_MP_TAC RING_UNIT_DIV THEN
    ASM_SIMP_TAC[RING_UNIT_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:P->K) a = ring_0 k` ASSUME_TAC THENL
   [UNDISCH_TAC `~((a:P) IN S)` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_DIFF; ring_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`ring_localization (R:P ring) S`; `k:K ring`;
                 `th:((P#P)->bool)->K`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun t ->
    ASM_SIMP_TAC[t; RING_FRACTIONATE_IN_CARRIER; RING_INV]) THEN
  SUBGOAL_THEN
   `(th:((P#P)->bool)->K)
      (ring_inv (ring_localization R S) (ring_fractionate R S b)) IN
    ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_INV THEN
    ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER];
    ASM_SIMP_TAC[RING_MUL_LZERO]]);;

let QH_HECKEDATA_SEMILINEAR = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (l:L ring) sg (Y:C group)
    act f.
     module r (V,e) /\
     (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
     (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
               ==> op g (op g' x) = op g' (op g x)) /\
     ring_homomorphism (poly_ring r gens,l) sg /\ module l (Y,act) /\
     group_homomorphism (V,Y) f /\
     (!a x. a IN ring_carrier r /\ x IN group_carrier V
            ==> f (e a x) = act (sg (poly_const r a)) (f x)) /\
     (!g x. g IN gens /\ x IN group_carrier V
            ==> f (op g x) = act (sg (poly_var r g)) (f x))
     ==> module_homomorphism (poly_ring r gens)
          (cohcarrier_heckedata_module r (V,e) gens op,
           (Y,\p. act (sg p))) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g x. g IN gens /\ x IN group_carrier V
          ==> (op:G->B->B) g x IN group_carrier V`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `!g. g IN gens
          ==> module_homomorphism r ((V:B group,e:A->B->B),(V,e))
                ((op:G->B->B) g)` THEN
    DISCH_THEN(MP_TAC o SPEC `g:G`) THEN
    ASM_REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`l:L ring`; `Y:C group`; `act:L->C->C`] MODULE_ADD_SMUL) THEN
  MP_TAC(ISPECL [`l:L ring`; `Y:C group`; `act:L->C->C`] MODULE_MUL_SMUL) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:G->bool)`; `l:L ring`;
                 `sg:((G->num)->A)->L`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:G->bool)`; `l:L ring`;
                 `sg:((G->num)->A)->L`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:G->bool)`; `l:L ring`;
                 `sg:((G->num)->A)->L`] RING_HOMOMORPHISM_IN_CARRIER) THEN
  UNDISCH_TAC `group_homomorphism (V:B group,Y:C group) f` THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                 `IMAGE (op:G->B->B) gens`] MODULE_BICOMMUTANT_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cohcarrier_heckedata_module; module_homomorphism;
                  group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  SPEC_TAC(`module_bicommutant_family (r:A ring) (V:B group,e:A->B->B)
              (IMAGE (op:G->B->B) gens)`, `bc:(B->B)ring`) THEN
  SPEC_TAC(`cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B group,e:A->B->B)
              (gens:G->bool) op`, `oah:((G->num)->A)->B->B`) THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:G->bool)`; `bc:(B->B)ring`;
                 `oah:((G->num)->A)->B->B`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:G->bool)`; `bc:(B->B)ring`;
                 `oah:((G->num)->A)->B->B`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier (poly_ring (r:A ring) (gens:G->bool))
        ==> p IN ring_carrier (poly_ring r gens) /\
            !x. x IN group_carrier V
                ==> (oah:((G->num)->A)->B->B) p x IN group_carrier V /\
                    (f:B->C) (oah p x) = act ((sg:((G->num)->A)->L) p) (f x)`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC POLY_RING_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    X_GEN_TAC `g:G` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; POLY_VAR];
    MAP_EVERY X_GEN_TAC [`p:(G->num)->A`; `q:(G->num)->A`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD; RESTRICTION; GROUP_MUL];
    MAP_EVERY X_GEN_TAC [`p:(G->num)->A`; `q:(G->num)->A`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL; RESTRICTION]]);;

let QH_HECKEDATA_LOCALIZED_LIFT = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op s (l:L ring) chl
    (Y:C group) act f.
     module r (V,e) /\
     (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
     (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
               ==> op g (op g' x) = op g' (op g x)) /\
     ring_multsys (poly_ring r gens) s /\
     ring_homomorphism (ring_localization (poly_ring r gens) s,l) chl /\
     module l (Y,act) /\ group_homomorphism (V,Y) f /\
     (!a x. a IN ring_carrier r /\ x IN group_carrier V
            ==> f (e a x) =
                act (chl (ring_fractionate (poly_ring r gens) s
                           (poly_const r a))) (f x)) /\
     (!g x. g IN gens /\ x IN group_carrier V
            ==> f (op g x) =
                act (chl (ring_fractionate (poly_ring r gens) s
                           (poly_var r g))) (f x))
     ==> ?F. module_homomorphism (ring_localization (poly_ring r gens) s)
              (module_localization (poly_ring r gens) s
                 (cohcarrier_heckedata_module r (V,e) gens op),
               (Y,\z. act (chl z))) F /\
             !x. x IN group_carrier V
                 ==> F (module_fractionate (poly_ring r gens) s
                         (cohcarrier_heckedata_module r (V,e) gens op) x) =
                     f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST(cohcarrier_heckedata_module r (V:B group,e:A->B->B) (gens:G->bool)
          op) = V`
  ASSUME_TAC THENL [REWRITE_TAC[cohcarrier_heckedata_module]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (gens:G->bool)`; `s:((G->num)->A)->bool`;
    `cohcarrier_heckedata_module r (V:B group,e:A->B->B) (gens:G->bool) op`;
    `(Y:C group,\z. (act:L->C->C)
      ((chl:(((G->num)->A)#((G->num)->A)->bool)->L)
                                     z))`;
    `f:B->C`] MODULE_LOCALIZATION_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_COHCARRIER_HECKEDATA_MODULE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `l:L ring` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`; `op:G->B->B`;
      `l:L ring`;
      `(chl:(((G->num)->A)#((G->num)->A)->bool)->L) o
       ring_fractionate (poly_ring (r:A ring) (gens:G->bool)) s`;
      `Y:C group`; `act:L->C->C`; `f:B->C`] QH_HECKEDATA_SEMILINEAR) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ring_localization (poly_ring (r:A ring) (gens:G->bool)) s`
      THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE]]);;

let QH_ML_LOC = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K) th S.
     module r (V,e) /\
     (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
     (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
               ==> op g (op g' x) = op g' (op g x)) /\
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN gens ==> th g IN ring_carrier k) /\
     ring_carrier(poly_ring r gens) DIFF
     cohcarrier_heckedata_mtheta r gens k alg th = S
     ==> group_homomorphism
          (V,FST(module_localization (poly_ring r gens) S
                  (cohcarrier_heckedata_module r (V,e) gens op)))
          (module_fractionate (poly_ring r gens) S
             (cohcarrier_heckedata_module r (V,e) gens op)) /\
         (!a x. a IN ring_carrier r /\ x IN group_carrier V
                ==> module_fractionate (poly_ring r gens) S
                      (cohcarrier_heckedata_module r (V,e) gens op) (e a x) =
                    SND(module_localization (poly_ring r gens) S
                          (cohcarrier_heckedata_module r (V,e) gens op))
                     (ring_fractionate (poly_ring r gens) S (poly_const r a))
                     (module_fractionate (poly_ring r gens) S
                        (cohcarrier_heckedata_module r (V,e) gens op) x)) /\
         (!g x. g IN gens /\ x IN group_carrier V
                ==> module_fractionate (poly_ring r gens) S
                      (cohcarrier_heckedata_module r (V,e) gens op) (op g x) =
                    SND(module_localization (poly_ring r gens) S
                          (cohcarrier_heckedata_module r (V,e) gens op))
                     (ring_fractionate (poly_ring r gens) S (poly_var r g))
                     (module_fractionate (poly_ring r gens) S
                        (cohcarrier_heckedata_module r (V,e) gens op) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`; `k:K ring`; `alg:A->K`; `th:G->K`]
    COHCARRIER_HECKEDATA_TO_ML) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ASM_REWRITE_TAC[cohcarrier_heckedata_to_ml; cohcarrier_heckedata_ml] THEN
  STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; cohcarrier_heckedata_module] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`poly_const r (a:A):(G->num)->A`; `x:B`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`poly_var r (g:G):(G->num)->A`; `x:B`])]
      THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_VAR; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Helpers of the companion isomorphism below.                               *)
(* ------------------------------------------------------------------------- *)

let QH_LOCAL_FINITE_QUADRATIC_HENSEL = prove
 (`!r m (s:B ring) (h:A->B) t n x y.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        finite_algebra (r,s) h /\ local_ring s /\
        t IN ring_carrier s /\ n IN ring_carrier s /\
        x IN ring_carrier s /\ y IN ring_carrier s /\
        ~ring_unit s (ring_sub s t (ring_add s x y)) /\
        ~ring_unit s (ring_sub s n (ring_mul s x y)) /\
        ring_unit s (ring_sub s x y)
        ==> ?a b. a IN ring_carrier s /\ b IN ring_carrier s /\
                  ring_add s a b = t /\ ring_mul s a b = n /\
                  ~ring_unit s (ring_sub s a x) /\
                  ~ring_unit s (ring_sub s b y)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `mx = {z:B | z IN ring_carrier s /\ ~ring_unit s z}` THEN
  SUBGOAL_THEN `maximal_ideal s (mx:B->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_multsys s (ring_carrier s DIFF (mx:B->bool))` ASSUME_TAC
  THENL [ASM_MESON_TAC[RING_MULTSYS_NONPRIME; MAXIMAL_IMP_PRIME_IDEAL];
         ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`; `mx:B->bool`]
    ADICALLY_COMPLETE_FINITE_ALGEBRA_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `mx:B->bool`] LOCAL_RING_LOCALIZATION) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_isomorphism (s,ring_localization s (ring_carrier s DIFF
    mx))
                  (ring_fractionate s (ring_carrier s DIFF (mx:B->bool)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_FRACTIONATE_GEN] THEN
    EXPAND_TAC "mx" THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `sl = ring_localization s (ring_carrier s DIFF (mx:B->bool))`
    THEN
  ABBREV_TAC `f = ring_fractionate s (ring_carrier s DIFF (mx:B->bool))` THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B#B->bool)->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!z. z IN ring_carrier s ==> (f:B->B#B->bool) z IN ring_carrier sl) /\
    (!w. w IN ring_carrier sl ==> (g:(B#B->bool)->B) w IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (s,sl) (f:B->B#B->bool)` THEN
    UNDISCH_TAC `ring_homomorphism (sl,s) (g:(B#B->bool)->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`s:B ring`; `sl:(B#B->bool) ring`; `f:B->B#B->bool`] th)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o GSYM))
   [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`sl:(B#B->bool) ring`; `s:B ring`; `g:(B#B->bool)->B`]
      th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier s
        ==> (ring_unit sl ((f:B->B#B->bool) z) <=> ring_unit s z)`
  (LABEL_TAC "funit") THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `z = (g:(B#B->bool)->B) (f z)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `sl:(B#B->bool) ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier sl
        ==> (ring_unit s ((g:(B#B->bool)->B) w) <=> ring_unit sl w)`
  (LABEL_TAC "gunit") THENL
   [X_GEN_TAC `w:B#B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:(B#B->bool)->B) w IN ring_carrier s /\
                  (f:B->B#B->bool) (g w) = w` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "funit" (MP_TAC o SPEC `(g:(B#B->bool)->B) w`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sl:(B#B->bool) ring`;
    `{w:B#B->bool | w IN ring_carrier sl /\ ~ring_unit sl w}`;
    `(f:B->B#B->bool) t`; `(f:B->B#B->bool) n`;
    `(f:B->B#B->bool) x`; `(f:B->B#B->bool) y`] RING_QUADRATIC_HENSEL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; RING_ADD; RING_SUB; RING_MUL] THEN
    ASM_SMT_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':B#B->bool`
   (X_CHOOSE_THEN `b':B#B->bool` STRIP_ASSUME_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  MAP_EVERY EXISTS_TAC
   [`(g:(B#B->bool)->B) a'`; `(g:(B#B->bool)->B) b'`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_add s ((g:(B#B->bool)->B) a') (g b') = g (ring_add sl a' b') /\
    ring_mul s (g a') (g b') = g (ring_mul sl a' b') /\
    ring_sub s (g a') x = g (ring_sub sl a' ((f:B->B#B->bool) x)) /\
    ring_sub s (g b') y = g (ring_sub sl b' (f y))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

let QHL_OP_SUBALGEBRA_SCALAR_HOM = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x))
        ==> ring_homomorphism
              (r,cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
              (\a. RESTRICTION (group_carrier V) (e a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                   `IMAGE (op:G->B->B) gens`]
      MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    SET_TAC[]]);;

let QHL_OP_SUBALGEBRA_ELEMENTS = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x))
        ==> (!f. f IN ring_carrier
                       (cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
                 ==> EXTENSIONAL (group_carrier V) f /\
                     module_homomorphism r ((V,e),(V,e)) f) /\
            ring_add(cohcarrier_heckedata_op_subalgebra r (V,e) gens op) =
              (\f g. RESTRICTION (group_carrier V)
                       (\x. group_mul V (f x) (g x))) /\
            ring_mul(cohcarrier_heckedata_op_subalgebra r (V,e) gens op) =
              (\f g. RESTRICTION (group_carrier V) (\x. f(g x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                 `IMAGE (op:G->B->B) gens`] MODULE_BICOMMUTANT_FAMILY) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:B->B` THEN
    REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[cohcarrier_heckedata_op_subalgebra; SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[]]);;

let QHL_OP_SUBALGEBRA_FINITE = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op.
        noetherian_ring r /\ module r (V,e) /\
        finitely_generated_module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x))
        ==> finite_algebra
              (r,cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
              (\a. RESTRICTION (group_carrier V) (e a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                `op:G->B->B`] QHL_OP_SUBALGEBRA_SCALAR_HOM) THEN
  MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                `op:G->B->B`] QHL_OP_SUBALGEBRA_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Ts = cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
                     (gens:G->bool) (op:G->B->B)` THEN
  STRIP_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[finite_algebra] THEN
  SUBGOAL_THEN `!f:B->B x. f IN ring_carrier Ts /\ x IN group_carrier V
                           ==> f x IN group_carrier V` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP
      (ASSUME `(f:B->B) IN ring_carrier Ts`)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(V:B group,e:A->B->B)`]
    NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Ts:(B->B) ring`;
                 `\a. RESTRICTION (group_carrier V) ((e:A->B->B) a)`]
    MODULE_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
    `algebra_module (r,Ts)
       (\a. RESTRICTION (group_carrier V) ((e:A->B->B) a))`]
    NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finitely_generated_module]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`;
    `algebra_module (r,Ts)
       (\a. RESTRICTION (group_carrier V) ((e:A->B->B) a))`;
    `product_module b (\v:B. (V:B group,e:A->B->B))`;
    `\x:B->B. RESTRICTION b (\i. x i)`]
    NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    MATCH_MP_TAC NOETHERIAN_PRODUCT_MODULE THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`;
    `algebra_module (r,Ts)
       (\a. RESTRICTION (group_carrier V) ((e:A->B->B) a))`;
    `\v:B. (V:B group,e:A->B->B)`; `\v:B (x:B->B). x v`; `b:B->bool`]
    MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:B) IN group_carrier V` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[algebra_module; MODULE_HOMOMORPHISM_ALT;
                RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[algebra_module; product_module] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[module_monomorphism; group_monomorphism; th] THEN
    MP_TAC th) THEN
  REWRITE_TAC[module_homomorphism] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`x:B->B`; `y:B->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!v:B. v IN b ==> (x:B->B) v = y v` ASSUME_TAC THENL
   [X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `v:B`) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:B->B) IN ring_carrier Ts`)) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(y:B->B) IN ring_carrier Ts`)) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:B` THEN
  ASM_CASES_TAC `(z:B) IN group_carrier V` THENL
   [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `V:B group`;
                   `e:A->B->B`; `x:B->B`; `y:B->B`; `b:B->bool`]
      MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    SUBGOAL_THEN `(x:B->B) IN EXTENSIONAL (group_carrier V) /\
                  (y:B->B) IN EXTENSIONAL (group_carrier V)` MP_TAC THENL
     [REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_EXTENSIONAL] THEN
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `z:B`)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let QH_LOCAL_EPIMORPHISM_UNIT_REFLECT = prove
 (`!(l:L ring) (s:S ring) (ph:L->S) (z:L).
        local_ring l /\ ring_epimorphism (l,s) ph /\ ~trivial_ring s /\
        z IN ring_carrier l /\ ring_unit s (ph z)
        ==> ring_unit l z`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `ring_unit l (z:L)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  UNDISCH_TAC `ring_unit s ((ph:L->S) z)` THEN REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:S` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?w'. w' IN ring_carrier l /\ (ph:L->S) w' = w`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a = ring_mul l (z:L) (ring_neg l w')` THEN
  SUBGOAL_THEN `(a:L) IN ring_carrier l /\ ~ring_unit l a` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_UNIT_MUL_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `a:L`] LOCAL_RING_UNIT_ADD_NONUNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(ph:L->S) (ring_add l (ring_1 l) a) = ring_0 s` ASSUME_TAC
  THENL
   [EXPAND_TAC "a" THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[RING_1; RING_MUL; RING_NEG;
                   MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_NEG th;
                   MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[RING_MUL_RNEG; RING_ADD_RNEG; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit s (ring_0 s:S)` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[RING_UNIT_0]]);;

let QH_RESTRICT_SCALARS_FAMILY = prove
 (`!(r:A ring) (l:L ring) (M:C group) (act:L->C->C) (sc:A->L).
        ring_homomorphism (r,l) sc /\ module l (M,act)
        ==> module r (M,\a. act (sc a)) /\
            (!g. g IN ring_carrier l
                 ==> module_homomorphism r
                      ((M,\a. act (sc a)),(M,\a. act (sc a))) (act g)) /\
            (!g g' x. g IN ring_carrier l /\ g' IN ring_carrier l /\
                      x IN group_carrier M
                      ==> act g (act g' x) = act g' (act g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (sc:A->L) a IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (r,l) (sc:A->L)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `g:L` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `M:C group`; `act:L->C->C`; `g:L`]
      MODULE_HOMOMORPHISM_SCALAR) THEN
    ASM_REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `M:C group`; `act:L->C->C`]
      MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let QH_BICOMMUTANT_RESTRICT_HOM = prove
 (`!(r:A ring) (l:L ring) (M:C group) (act:L->C->C) (sc:A->L).
        ring_homomorphism (r,l) sc /\ module l (M,act)
        ==> ring_homomorphism
             (l,module_bicommutant_family r (M,\a. act (sc a))
                  (IMAGE act (ring_carrier l)))
             (\z. RESTRICTION (group_carrier M) (act z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `l:L ring`; `M:C group`; `act:L->C->C`;
                 `sc:A->L`] QH_RESTRICT_SCALARS_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (sc:A->L) a IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (r,l) (sc:A->L)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:C group`; `\a:A. (act:L->C->C) ((sc:A->L) a)`;
                 `IMAGE (act:L->C->C) (ring_carrier l)`]
    MODULE_BICOMMUTANT_FAMILY) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
              RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_ALT; RESTRICTION] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT]) THEN
  MODULE_ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL;
                      GROUP_MUL] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let QH_OP_SUBALGEBRA_EPIMORPHISM = prove
 (`!(r:A ring) (l:L ring) (M:C group) (act:L->C->C) (sc:A->L).
        ring_homomorphism (r,l) sc /\ module l (M,act)
        ==> ring_epimorphism
             (l,cohcarrier_heckedata_op_subalgebra r (M,\a. act (sc a))
                  (ring_carrier l) act)
             (\z. RESTRICTION (group_carrier M) (act z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (sc:A->L) a IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (r,l) (sc:A->L)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(INST [`ring_carrier (l:L ring)`,`s:L->bool`] (ISPECL
   [`l:L ring`;
    `module_bicommutant_family r (M,\a:A. (act:L->C->C) ((sc:A->L) a))
       (IMAGE act (ring_carrier l))`;
    `\z. RESTRICTION (group_carrier M) ((act:L->C->C) z)`]
   RING_EPIMORPHISM_BETWEEN_SUBRINGS)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[QH_BICOMMUTANT_RESTRICT_HOM; SUBSET_REFL]; ALL_TAC] THEN
  REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER] THEN
  REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
  SUBGOAL_THEN
   `IMAGE (\g. RESTRICTION (group_carrier M) ((act:L->C->C) g))
          (ring_carrier l) UNION
    IMAGE (\a:A. RESTRICTION (group_carrier M) (act ((sc:A->L) a)))
          (ring_carrier r) =
    IMAGE (\z. RESTRICTION (group_carrier M) (act z)) (ring_carrier l)`
  SUBST1_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[]]);;

let QH_LOCAL_MODULE_QUADRATIC_ROOT = prove
 (`!(r:A ring) (m:A->bool) (l:L ring) (M:C group) (act:L->C->C) (sc:A->L)
    t n x y.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        ring_homomorphism (r,l) sc /\ local_ring l /\ module l (M,act) /\
        finitely_generated_module r (M,\a. act (sc a)) /\
        ~trivial_group M /\
        t IN ring_carrier l /\ n IN ring_carrier l /\
        x IN ring_carrier l /\ y IN ring_carrier l /\
        ~ring_unit l (ring_sub l t (ring_add l x y)) /\
        ~ring_unit l (ring_sub l n (ring_mul l x y)) /\
        ring_unit l (ring_sub l x y)
        ==> ?a b. a IN ring_carrier l /\ b IN ring_carrier l /\
                  ~ring_unit l (ring_sub l a x) /\
                  ~ring_unit l (ring_sub l b y) /\
                  !z. z IN group_carrier M
                      ==> act (ring_add l a b) z = act t z /\
                          act (ring_mul l a b) z = act n z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `l:L ring`; `M:C group`; `act:L->C->C`;
                 `sc:A->L`] QH_OP_SUBALGEBRA_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:C group`;
                 `\a:A. (act:L->C->C) ((sc:A->L) a)`;
                 `ring_carrier (l:L ring)`; `act:L->C->C`]
    QHL_OP_SUBALGEBRA_FINITE) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `l:L ring`; `M:C group`; `act:L->C->C`;
                   `sc:A->L`] QH_RESTRICT_SCALARS_FAMILY) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REWRITE_TAC[]] THEN
  ABBREV_TAC `s = cohcarrier_heckedata_op_subalgebra r
     (M,\a:A. (act:L->C->C) ((sc:A->L) a)) (ring_carrier l) act` THEN
  ABBREV_TAC `ph = \z:L. RESTRICTION (group_carrier M) ((act:L->C->C) z)` THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN `~trivial_ring (s:(C->C) ring)` ASSUME_TAC THENL
   [REWRITE_TAC[TRIVIAL_RING_10] THEN
    MP_TAC(ISPECL [`l:L ring`; `s:(C->C) ring`; `ph:L->C->C`]
      RING_HOMOMORPHISM_1) THEN
    MP_TAC(ISPECL [`l:L ring`; `s:(C->C) ring`; `ph:L->C->C`]
      RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "ph" THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    UNDISCH_TAC `~trivial_group (M:C group)` THEN
    REWRITE_TAC[trivial_group; EXTENSION; IN_SING; NOT_FORALL_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `w:C`) THEN
    EXISTS_TAC `w:C` THEN
    UNDISCH_TAC `~((w:C) IN group_carrier M <=> w = group_id M)` THEN
    ASM_CASES_TAC `(w:C) IN group_carrier M` THENL
     [MP_TAC(ISPECL [`l:L ring`; `M:C group`; `act:L->C->C`]
        MODULE_1_SMUL) THEN
      MP_TAC(ISPECL [`l:L ring`; `M:C group`; `act:L->C->C`]
        MODULE_0_SMUL) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~((w:C) IN group_carrier M)` THEN
      ASM_REWRITE_TAC[GROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `local_ring (s:(C->C) ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `s:(C->C) ring`; `ph:L->C->C`]
      LOCAL_RING_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier l /\ ~ring_unit l u
        ==> ~ring_unit s ((ph:L->C->C) u)`
  (LABEL_TAC "u1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `s:(C->C) ring`; `ph:L->C->C`; `u:L`]
      QH_LOCAL_EPIMORPHISM_UNIT_REFLECT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. ring_unit l u ==> ring_unit s ((ph:L->C->C) u)`
  (LABEL_TAC "u2") THENL
   [UNDISCH_TAC `ring_homomorphism (l,s) (ph:L->C->C)` THEN
    REWRITE_TAC[ring_unit; ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `s:(C->C) ring`; `ph:L->C->C`]
    RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`l:L ring`; `s:(C->C) ring`; `ph:L->C->C`]
    RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`l:L ring`; `s:(C->C) ring`; `ph:L->C->C`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!u. u IN ring_carrier l ==> (ph:L->C->C) u IN ring_carrier s`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~ring_unit s (ring_sub s ((ph:L->C->C) t) (ring_add s (ph x) (ph y)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub s ((ph:L->C->C) t) (ring_add s (ph x) (ph y)) =
                  ph (ring_sub l t (ring_add l x y))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_ADD];
      USE_THEN "u1" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~ring_unit s (ring_sub s ((ph:L->C->C) n) (ring_mul s (ph x) (ph y)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub s ((ph:L->C->C) n) (ring_mul s (ph x) (ph y)) =
                  ph (ring_sub l n (ring_mul l x y))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      USE_THEN "u1" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit s (ring_sub s ((ph:L->C->C) x) (ph y))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub s ((ph:L->C->C) x) (ph y) = ph (ring_sub l x y)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; USE_THEN "u2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `s:(C->C) ring`;
    `\a:A. RESTRICTION (group_carrier M) ((act:L->C->C) ((sc:A->L) a))`;
    `(ph:L->C->C) t`; `(ph:L->C->C) n`; `(ph:L->C->C) x`; `(ph:L->C->C) y`]
    QH_LOCAL_FINITE_QUADRATIC_HENSEL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:C->C` (X_CHOOSE_THEN `b0:C->C`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?a b. a IN ring_carrier l /\ b IN ring_carrier l /\
          (ph:L->C->C) a = a0 /\ ph b = b0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (ph:L->C->C) (ring_carrier l) = ring_carrier s` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `a0:C->C` th) THEN
                         MP_TAC(SPEC `b0:C->C` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `a:L` THEN EXISTS_TAC `b:L` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~ring_unit s (ring_sub s (a0:C->C) ((ph:L->C->C) x))` THEN
    SUBGOAL_THEN `ring_sub s (a0:C->C) ((ph:L->C->C) x) =
                  ph (ring_sub l a x)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[];
      REWRITE_TAC[] THEN USE_THEN "u2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~ring_unit s (ring_sub s (b0:C->C) ((ph:L->C->C) y))` THEN
    SUBGOAL_THEN `ring_sub s (b0:C->C) ((ph:L->C->C) y) =
                  ph (ring_sub l b y)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[];
      REWRITE_TAC[] THEN USE_THEN "u2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `z:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(ph:L->C->C) (ring_add l a b) = ph t /\
                ph (ring_mul l a b) = ph n`
  MP_TAC THENL
   [ASM_SIMP_TAC[];
    EXPAND_TAC "ph" THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION]] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `z:C`)) THEN
  ASM_SIMP_TAC[]);;

let QH_FIELD_COMPANION_VALUE = prove
 (`!(k:K ring) a b w.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        w IN ring_carrier k /\ ~(ring_mul k (ring_mul k a b) w = ring_0 k)
        ==> ring_unit k (ring_mul k w a) /\
            ring_div k (ring_mul k (ring_mul k a b) w) (ring_mul k w a) = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit k (ring_mul k w a:K)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(ring_mul k (ring_mul k a b) w:K = ring_0 k)` THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[ring_div]] THEN
  MP_TAC(ISPECL [`k:K ring`; `ring_mul k w a:K`] RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:K ring`; `ring_mul k w a:K`] RING_INV) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SPEC_TAC(`ring_inv k (ring_mul k w a:K)`,`i:K`) THEN
  UNDISCH_TAC `(a:K) IN ring_carrier k` THEN
  UNDISCH_TAC `(b:K) IN ring_carrier k` THEN
  UNDISCH_TAC `(w:K) IN ring_carrier k` THEN
  SPEC_TAC(`w:K`,`w:K`) THEN SPEC_TAC(`b:K`,`b:K`) THEN
  SPEC_TAC(`a:K`,`a:K`) THEN SPEC_TAC(`k:K ring`,`k:K ring`) THEN
  RING_TAC);;

let QH_LOCALIZATION_MAP_FROM_RESIDUE = prove
 (`!(R:P ring) (k:K ring) (l:L ring) (ev:P->K) (tp:L->K) (f:P->L).
        field k /\ ring_homomorphism (R,k) ev /\ ring_homomorphism (R,l) f /\
        (!z. z IN ring_carrier l
             ==> (ring_unit l z <=> ~(tp z = ring_0 k))) /\
        (!x. x IN ring_carrier R ==> tp (f x) = ev x)
        ==> ?psi. ring_homomorphism
                   (ring_localization R
                      (ring_carrier R DIFF ring_kernel (R,k) ev),l) psi /\
                  !x. x IN ring_carrier R
                      ==> psi (ring_fractionate R
                                (ring_carrier R DIFF ring_kernel (R,k) ev)
                                x) = f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_LOCALIZATION_UNIVERSAL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC PRIME_IDEAL_RING_KERNEL THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    REWRITE_TAC[IN_DIFF; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `x:P` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:P->L) x IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (R,l) (f:P->L)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[];
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]]);;

let QH_COMPANION_PSI = prove
 (`!(r:A ring) (k:K ring) (alg:A->K) (gens:H->bool) h0 thv thp c d al be
    SV SP.
    field k /\ ring_homomorphism (r,k) alg /\
    (!h. h IN gens ==> thv h IN ring_carrier k) /\
    (!h. h IN gens ==> thp h IN ring_carrier k) /\
    h0 IN gens /\ (!g. g IN gens /\ ~(g = h0) ==> thp g = thv g) /\
    c IN ring_carrier r /\ d IN gens /\ ~(d = h0) /\
    al IN ring_carrier k /\ be IN ring_carrier k /\
    thp h0 = al /\ thv h0 = ring_add k al be /\
    ring_mul k (ring_mul k al be) (thv d) = alg c /\ ~(alg c = ring_0 k) /\
    ring_carrier(poly_ring r gens) DIFF
    cohcarrier_heckedata_mtheta r gens k alg thv = SV /\
    ring_carrier(poly_ring r gens) DIFF
    cohcarrier_heckedata_mtheta r gens k alg thp = SP
    ==> ?psi.
         ring_homomorphism (ring_localization (poly_ring r gens) SV,
                            ring_localization (poly_ring r gens) SP) psi /\
         (!a. a IN ring_carrier r
              ==> psi (ring_fractionate (poly_ring r gens) SV
                        (poly_const r a)) =
                  ring_fractionate (poly_ring r gens) SP (poly_const r a)) /\
         (!g. g IN gens /\ ~(g = h0)
              ==> psi (ring_fractionate (poly_ring r gens) SV
                        (poly_var r g)) =
                  ring_fractionate (poly_ring r gens) SP (poly_var r g)) /\
         psi (ring_fractionate (poly_ring r gens) SV (poly_var r h0)) =
         ring_add (ring_localization (poly_ring r gens) SP)
          (ring_fractionate (poly_ring r gens) SP (poly_var r h0))
          (ring_div (ring_localization (poly_ring r gens) SP)
            (ring_fractionate (poly_ring r gens) SP (poly_const r c))
            (ring_mul (ring_localization (poly_ring r gens) SP)
              (ring_fractionate (poly_ring r gens) SP (poly_var r d))
              (ring_fractionate (poly_ring r gens) SP (poly_var r h0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cohcarrier_heckedata_mtheta]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring r gens,k)
      (poly_extend (r:A ring,k:K ring) alg (thv:H->K)) /\
    ring_homomorphism (poly_ring r gens,k)
      (poly_extend (r:A ring,k:K ring) alg (thp:H->K))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `LP = ring_localization (poly_ring (r:A ring) (gens:H->bool)) SP` THEN
  ABBREV_TAC
   `fP = ring_fractionate (poly_ring (r:A ring) (gens:H->bool)) SP` THEN
  SUBGOAL_THEN
   `ring_multsys (poly_ring (r:A ring) (gens:H->bool))
      (ring_carrier (poly_ring r gens) DIFF
       ring_kernel (poly_ring r gens,k)
         (poly_extend (r:A ring,k:K ring) alg (thp:H->K)))`
  MP_TAC THENL
   [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC PRIME_IDEAL_RING_KERNEL THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`;
                 `SP:((H->num)->A)->bool`] RING_HOMOMORPHISM_FRACTIONATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`; `k:K ring`;
                 `poly_extend (r:A ring,k:K ring) alg (thp:H->K)`]
    QH_LOCALIZATION_KERNEL_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tp:(((H->num)->A)#((H->num)->A)->bool)->K`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r
         ==> poly_const (r:A ring) a IN
             ring_carrier (poly_ring r (gens:H->bool))) /\
    (!g. g IN gens
         ==> poly_var (r:A ring) (g:H) IN ring_carrier (poly_ring r gens))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_POLY_CONST];
      SIMP_TAC[POLY_VAR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (poly_ring (r:A ring) (gens:H->bool))
        ==> (fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) x IN
            ring_carrier LP`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(thv:H->K) d IN ring_carrier k /\ (thp:H->K) d = thv d`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((al:K) = ring_0 k) /\ ~((thv:H->K) d = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k (ring_mul k (ring_0 k) be) ((thv:H->K) d) = ring_0 k /\
      ring_mul k (ring_mul k (al:K) be) (ring_0 k) = ring_0 k`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL; RING_0];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k ((alg:A->K) c) (ring_inv k (ring_mul k ((thv:H->K) d) al)) =
    be`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `al:K`; `be:K`; `(thv:H->K) d`]
      QH_FIELD_COMPANION_VALUE) THEN
    ASM_REWRITE_TAC[ring_div] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fP (poly_var (r:A ring) (h0:H)) IN
    ring_carrier (LP:(((H->num)->A)#((H->num)->A)->bool)ring) /\
    fP (poly_var (r:A ring) (d:H)) IN ring_carrier LP /\
    fP (poly_const (r:A ring) c) IN ring_carrier LP /\
    (tp:(((H->num)->A)#((H->num)->A)->bool)->K)
      (fP (poly_var (r:A ring) (h0:H))) = al /\
    tp (fP (poly_var (r:A ring) (d:H))) = (thv:H->K) d /\
    tp (fP (poly_const (r:A ring) c)) = (alg:A->K) c`
  MP_TAC THENL
   [ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_EXTEND_CONST]; ALL_TAC] THEN
  ABBREV_TAC `U = (fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool)
                  (poly_var r h0)` THEN
  ABBREV_TAC `dH = (fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool)
                   (poly_var r d)` THEN
  ABBREV_TAC `cP = (fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool)
                   (poly_const r c)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (LP:(((H->num)->A)#((H->num)->A)->bool)ring) U /\
    ring_unit LP dH`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (LP:(((H->num)->A)#((H->num)->A)->bool)ring) U
      (ring_div LP cP (ring_mul LP dH U)) IN ring_carrier LP /\
    (tp:(((H->num)->A)#((H->num)->A)->bool)->K)
     (ring_add LP U (ring_div LP cP (ring_mul LP dH U))) = (thv:H->K) h0`
  MP_TAC THENL
   [SUBGOAL_THEN
     `ring_unit (LP:(((H->num)->A)#((H->num)->A)->bool)ring)
        (ring_mul LP dH U)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (LP:(((H->num)->A)#((H->num)->A)->bool) ring) dH U IN
       ring_carrier LP`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (LP:(((H->num)->A)#((H->num)->A)->bool) ring) (ring_mul LP dH
       U) IN ring_carrier LP`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (LP:(((H->num)->A)#((H->num)->A)->bool) ring) cP (ring_inv LP
       (ring_mul LP dH U)) IN
      ring_carrier LP`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(tp:(((H->num)->A)#((H->num)->A)->bool)->K) (ring_inv LP (ring_mul LP dH
       U)) =
      ring_inv k (tp (ring_mul LP dH U))`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_INV]; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`LP:(((H->num)->A)#((H->num)->A)->bool) ring`; `k:K ring`;
      `tp:(((H->num)->A)#((H->num)->A)->bool)->K`]
      RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`LP:(((H->num)->A)#((H->num)->A)->bool) ring`; `k:K ring`;
      `tp:(((H->num)->A)#((H->num)->A)->bool)->K`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `V0 = ring_add (LP:(((H->num)->A)#((H->num)->A)->bool)ring) U
           (ring_div LP cP (ring_mul LP dH U))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?xP. !g:H. xP g =
               if g = h0 then V0
               else (fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool)
                      (poly_var (r:A ring) g)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\g:H. if g = h0 then V0
            else (fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool)
                   (poly_var (r:A ring) g)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i IN gens
         ==> (xP:H->((H->num)->A)#((H->num)->A)->bool) i IN
             ring_carrier LP) /\
    ring_homomorphism (r,LP)
      ((fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) o
       poly_const (r:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring (r:A ring) (gens:H->bool)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (r:A ring) (gens:H->bool),LP)
      (poly_extend (r,LP)
        ((fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) o
         poly_const r) xP)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (poly_ring (r:A ring) (gens:H->bool))
        ==> (tp:(((H->num)->A)#((H->num)->A)->bool)->K)
              (poly_extend (r,LP)
                ((fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) o
                 poly_const r) xP x) =
            poly_extend (r,k) alg (thv:H->K) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(H->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `gens:H->bool`; `alg:A->K`;
                   `thv:H->K`;
                   `(tp:(((H->num)->A)#((H->num)->A)->bool)->K) o
                    poly_extend (r,LP)
                     ((fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) o
                      poly_const r)
                       (xP:H->((H->num)->A)#((H->num)->A)->bool)`;
                   `p:(H->num)->A`] POLY_EXTEND_UNIQUE) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `LP:(((H->num)->A)#((H->num)->A)->bool)ring` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[POLY_EXTEND_CONST; o_THM];
      X_GEN_TAC `i:H` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[POLY_EXTEND_VAR] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[POLY_EXTEND_VAR];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`; `k:K ring`;
                 `LP:(((H->num)->A)#((H->num)->A)->bool)ring`;
                 `poly_extend (r:A ring,k:K ring) alg (thv:H->K)`;
                 `tp:(((H->num)->A)#((H->num)->A)->bool)->K`;
                 `poly_extend (r:A ring,LP)
                   ((fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) o
                    poly_const r)
                     (xP:H->((H->num)->A)#((H->num)->A)->bool)`]
    QH_LOCALIZATION_MAP_FROM_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `psi:(((H->num)->A)#((H->num)->A)->bool)->
        (((H->num)->A)#((H->num)->A)->bool)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `psi:(((H->num)->A)#((H->num)->A)->bool)->
        (((H->num)->A)#((H->num)->A)->bool)` THEN
  ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR; o_THM]);;

let QH_COMPANION_CHI = prove
 (`!(r:A ring) (k:K ring) (alg:A->K) (gens:H->bool) h0 thv thp al SV SP tv A.
    field k /\ ring_homomorphism (r,k) alg /\
    (!h. h IN gens ==> thv h IN ring_carrier k) /\
    (!h. h IN gens ==> thp h IN ring_carrier k) /\
    h0 IN gens /\ (!g. g IN gens /\ ~(g = h0) ==> thp g = thv g) /\
    thp h0 = al /\
    ring_carrier(poly_ring r gens) DIFF
    cohcarrier_heckedata_mtheta r gens k alg thv = SV /\
    ring_carrier(poly_ring r gens) DIFF
    cohcarrier_heckedata_mtheta r gens k alg thp = SP /\
    ring_homomorphism (ring_localization (poly_ring r gens) SV,k) tv /\
    (!x. x IN ring_carrier (poly_ring r gens)
         ==> tv (ring_fractionate (poly_ring r gens) SV x) =
             poly_extend (r,k) alg thv x) /\
    (!z. z IN ring_carrier (ring_localization (poly_ring r gens) SV)
         ==> (ring_unit (ring_localization (poly_ring r gens) SV) z <=>
              ~(tv z = ring_0 k))) /\
    A IN ring_carrier (ring_localization (poly_ring r gens) SV) /\ tv A = al
    ==> ?chiL.
         ring_homomorphism (ring_localization (poly_ring r gens) SP,
                            ring_localization (poly_ring r gens) SV) chiL /\
         (!a. a IN ring_carrier r
              ==> chiL (ring_fractionate (poly_ring r gens) SP
                         (poly_const r a)) =
                  ring_fractionate (poly_ring r gens) SV (poly_const r a)) /\
         (!g. g IN gens /\ ~(g = h0)
              ==> chiL (ring_fractionate (poly_ring r gens) SP
                         (poly_var r g)) =
                  ring_fractionate (poly_ring r gens) SV (poly_var r g)) /\
         chiL (ring_fractionate (poly_ring r gens) SP (poly_var r h0)) = A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cohcarrier_heckedata_mtheta]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring r gens,k)
      (poly_extend (r:A ring,k:K ring) alg (thv:H->K)) /\
    ring_homomorphism (poly_ring r gens,k)
      (poly_extend (r:A ring,k:K ring) alg (thp:H->K))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (free_in `SV:((H->num)->A)->bool` o concl))) THEN
  ABBREV_TAC
   `LV = ring_localization (poly_ring (r:A ring) (gens:H->bool)) SV` THEN
  ABBREV_TAC
   `fV = ring_fractionate (poly_ring (r:A ring) (gens:H->bool)) SV` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_multsys (poly_ring (r:A ring) (gens:H->bool))
      (ring_carrier (poly_ring r gens) DIFF
       ring_kernel (poly_ring r gens,k)
         (poly_extend (r:A ring,k:K ring) alg (thv:H->K)))`
  MP_TAC THENL
   [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC PRIME_IDEAL_RING_KERNEL THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`;
                 `SV:((H->num)->A)->bool`] RING_HOMOMORPHISM_FRACTIONATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r
         ==> poly_const (r:A ring) a IN
             ring_carrier (poly_ring r (gens:H->bool))) /\
    (!g. g IN gens
         ==> poly_var (r:A ring) (g:H) IN ring_carrier (poly_ring r gens))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_POLY_CONST];
      SIMP_TAC[POLY_VAR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (poly_ring (r:A ring) (gens:H->bool))
        ==> (fV:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) x IN
            ring_carrier LV`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?xV. !g:H. xV g =
               if g = h0 then A
               else (fV:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool)
                      (poly_var (r:A ring) g)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\g:H. if g = h0 then A
            else (fV:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool)
                   (poly_var (r:A ring) g)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i IN gens
         ==> (xV:H->((H->num)->A)#((H->num)->A)->bool) i IN
             ring_carrier LV) /\
    ring_homomorphism (r,LV)
      ((fV:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) o
       poly_const (r:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring (r:A ring) (gens:H->bool)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (r:A ring) (gens:H->bool),LV)
      (poly_extend (r,LV)
        ((fV:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) o
         poly_const r) xV)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (poly_ring (r:A ring) (gens:H->bool))
        ==> (tv:(((H->num)->A)#((H->num)->A)->bool)->K)
              (poly_extend (r,LV)
                ((fV:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) o
                 poly_const r) xV x) =
            poly_extend (r,k) alg (thp:H->K) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(H->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `gens:H->bool`; `alg:A->K`;
                   `thp:H->K`;
                   `(tv:(((H->num)->A)#((H->num)->A)->bool)->K) o
                    poly_extend (r,LV)
                     ((fV:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) o
                      poly_const r)
                       (xV:H->((H->num)->A)#((H->num)->A)->bool)`;
                   `p:(H->num)->A`] POLY_EXTEND_UNIQUE) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `LV:(((H->num)->A)#((H->num)->A)->bool)ring` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[POLY_EXTEND_CONST; o_THM];
      X_GEN_TAC `i:H` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[POLY_EXTEND_VAR] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[POLY_EXTEND_VAR];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`; `k:K ring`;
                 `LV:(((H->num)->A)#((H->num)->A)->bool)ring`;
                 `poly_extend (r:A ring,k:K ring) alg (thp:H->K)`;
                 `tv:(((H->num)->A)#((H->num)->A)->bool)->K`;
                 `poly_extend (r:A ring,LV)
                   ((fV:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) o
                    poly_const r)
                     (xV:H->((H->num)->A)#((H->num)->A)->bool)`]
    QH_LOCALIZATION_MAP_FROM_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `chiL:(((H->num)->A)#((H->num)->A)->bool)->
        (((H->num)->A)#((H->num)->A)->bool)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `chiL:(((H->num)->A)#((H->num)->A)->bool)->
        (((H->num)->A)#((H->num)->A)->bool)` THEN
  ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR; o_THM]);;

let QH_COMPANION_F0 = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) opv opp h0 c d Dinv
    (l:L ring) (M:C group) act loc sc xv A B f0.
     module r (V,e) /\ module l (M,act) /\ ring_homomorphism (r,l) sc /\
     group_homomorphism (V,M) loc /\
     (!a x. a IN ring_carrier r /\ x IN group_carrier V
            ==> loc (e a x) = act (sc a) (loc x)) /\
     (!g x. g IN gens /\ x IN group_carrier V
            ==> opv g x IN group_carrier V /\
                loc (opv g x) = act (xv g) (loc x)) /\
     (!g. g IN gens ==> xv g IN ring_carrier l) /\
     h0 IN gens /\ c IN ring_carrier r /\ d IN gens /\ ring_unit l (xv d) /\
     (!x. x IN group_carrier V
          ==> Dinv x IN group_carrier V /\ opv d (Dinv x) = x) /\
     (!g x y. g IN gens /\ ~(g = h0) /\
              x IN group_carrier V /\ y IN group_carrier V
              ==> opp g (x,y) = (opv g x,opv g y)) /\
     (!x y. x IN group_carrier V /\ y IN group_carrier V
            ==> opp h0 (x,y) =
                (group_mul V (opv h0 x) (e c y),group_inv V (Dinv x))) /\
     A IN ring_carrier l /\ B IN ring_carrier l /\
     (!m. m IN group_carrier M ==> act (ring_add l A B) m = act (xv h0) m) /\
     (!m. m IN group_carrier M
          ==> act (ring_mul l A B) m =
              act (ring_mul l (sc c) (ring_inv l (xv d))) m) /\
     (!x y. f0 (x,y) = group_mul M (act A (loc x)) (act (sc c) (loc y)))
     ==> group_homomorphism (prod_group V V,M) f0 /\
         (!a x y. a IN ring_carrier r /\
                  x IN group_carrier V /\ y IN group_carrier V
                  ==> f0 (e a x,e a y) = act (sc a) (f0 (x,y))) /\
         (!g x y. g IN gens /\ ~(g = h0) /\
                  x IN group_carrier V /\ y IN group_carrier V
                  ==> f0 (opp g (x,y)) = act (xv g) (f0 (x,y))) /\
         (!x y. x IN group_carrier V /\ y IN group_carrier V
                ==> f0 (opp h0 (x,y)) = act A (f0 (x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p q w. p IN group_carrier M /\ q IN group_carrier M /\
            w IN group_carrier M
            ==> group_mul M (group_mul M (group_mul M p w) q)
                  (group_inv M w) = group_mul M p (q:C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `M:C group`; `act:L->C->C`]
      MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[ABELIAN_GROUP_MUL_AC] THEN
    DISCH_THEN(fun ac -> REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul M (group_mul M p w) q = group_mul M (group_mul M p q) (w:C)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[ac];
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                     GROUP_MUL_RINV; GROUP_MUL_RID]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier V
        ==> (loc:B->C) (group_inv V x) = group_inv M (loc x)`
  ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_HOMOMORPHISM_INV]; ALL_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`l:L ring`; `M:C group`; `act:L->C->C`] th))
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_SMUL_INV; MODULE_ADD_SMUL;
    MODULE_1_SMUL] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:L ring`; `sc:A->L`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  UNDISCH_TAC `group_homomorphism (V:B group,M:C group) loc` THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier M
        ==> act (ring_inv l ((xv:G->L) d)) (act (xv d) m) = (m:C)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM (MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module (l:L ring) (M:C group,act:L->C->C)`)); RING_INV;
          RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier V
        ==> (loc:B->C) ((Dinv:B->B) x) =
            act (ring_inv l ((xv:G->L) d)) (loc x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `act (ring_inv l ((xv:G->L) d))
        ((loc:B->C) ((opv:G->B->B) d ((Dinv:B->B) x))) = loc (Dinv x)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(opv:G->B->B) d ((Dinv:B->B) x) = x`
     (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier M
        ==> act (A:L) (act ((xv:G->L) h0) m) =
            group_mul M (act A (act A m))
             (act (sc(c:A)) (act (ring_inv l (xv d)) (m:C)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(act:L->C->C) ((xv:G->L) h0) m = group_mul M (act A m) (act B m)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(act:L->C->C) (ring_add l A B) m` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
         ASM_REWRITE_TAC[];
        MATCH_MP_TAC (MATCH_MP MODULE_ADD_SMUL
          (ASSUME `module (l:L ring) (M:C group,act:L->C->C)`)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:L->C->C) A (act B m) =
      act (sc(c:A)) (act (ring_inv l ((xv:G->L) d)) m)`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(act:L->C->C) (ring_mul l A B) m` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC (MATCH_MP MODULE_MUL_SMUL
          (ASSUME `module (l:L ring) (M:C group,act:L->C->C)`)) THEN
        ASM_REWRITE_TAC[];
        TRANS_TAC EQ_TRANS
         `(act:L->C->C) (ring_mul l (sc(c:A)) (ring_inv l ((xv:G->L) d))) m`
        THEN CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC (MATCH_MP MODULE_MUL_SMUL
            (ASSUME `module (l:L ring) (M:C group,act:L->C->C)`)) THEN
          ASM_SIMP_TAC[RING_INV]]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; GROUP_MUL; GROUP_INV;
               RING_INV] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!a b c' d'. a IN group_carrier M /\ b IN group_carrier M /\
                  c' IN group_carrier M /\ d' IN group_carrier M
                  ==> group_mul M (group_mul M a b) (group_mul M c' d') =
                      group_mul M (group_mul M a c') (group_mul M b (d':C))`
     (fun th -> MATCH_MP_TAC th) THENL
     [MP_TAC(ISPECL [`l:L ring`; `M:C group`; `act:L->C->C`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_REWRITE_TAC[ABELIAN_GROUP_MUL_AC] THEN
      DISCH_THEN(fun ac -> REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ac; GROUP_MUL]);
      ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[GSYM (MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module (l:L ring) (M:C group,act:L->C->C)`))] THEN
          ASM_SIMP_TAC[RING_MUL_SYM];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[GSYM (MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module (l:L ring) (M:C group,act:L->C->C)`))] THEN
          ASM_SIMP_TAC[RING_MUL_SYM];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(e:A->B->B) c y IN group_carrier V` ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV] THEN
    SUBGOAL_THEN `sc(c:A) IN ring_carrier (l:L ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l ((xv:G->L) d) IN ring_carrier (l:L ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `(loc:B->C) x IN group_carrier M` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:L->C->C) (ring_inv l ((xv:G->L) d)) (loc (x:B)) IN group_carrier M`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

let QH_COMPANION_FMAP = prove
 (`!r (V:B group) (e:A->B->B) (k:K ring) (alg:A->K) (gens:H->bool) h0
    opv thv opp thp c d Dinv SV SP chiL A B.
    module r (V,e) /\
    (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
    (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
              ==> opv h (opv h' x) = opv h' (opv h x)) /\
    (!h. h IN gens ==> thv h IN ring_carrier k) /\
    (!h. h IN gens
         ==> module_homomorphism r
              (prod_module (V,e) (V,e),prod_module (V,e) (V,e)) (opp h)) /\
    (!h h' z. h IN gens /\ h' IN gens /\ z IN group_carrier(prod_group V V)
              ==> opp h (opp h' z) = opp h' (opp h z)) /\
    (!h. h IN gens ==> thp h IN ring_carrier k) /\
    field k /\ ring_homomorphism (r,k) alg /\
    h0 IN gens /\ c IN ring_carrier r /\ d IN gens /\
    (!x. x IN group_carrier V
         ==> Dinv x IN group_carrier V /\ opv d (Dinv x) = x) /\
    (!g x y. g IN gens /\ ~(g = h0) /\
             x IN group_carrier V /\ y IN group_carrier V
             ==> opp g (x,y) = (opv g x,opv g y)) /\
    (!x y. x IN group_carrier V /\ y IN group_carrier V
           ==> opp h0 (x,y) =
               (group_mul V (opv h0 x) (e c y),group_inv V (Dinv x))) /\
    ring_carrier(poly_ring r gens) DIFF
    cohcarrier_heckedata_mtheta r gens k alg thv = SV /\
    ring_carrier(poly_ring r gens) DIFF
    cohcarrier_heckedata_mtheta r gens k alg thp = SP /\
    ring_unit (ring_localization (poly_ring r gens) SV) (ring_fractionate
      (poly_ring r gens) SV (poly_var r d)) /\
    ring_homomorphism (ring_localization (poly_ring r gens)
      SP,ring_localization (poly_ring r gens) SV) chiL /\
    (!a. a IN ring_carrier r
         ==> chiL (ring_fractionate (poly_ring r gens) SP (poly_const r a))
           = ring_fractionate (poly_ring r gens) SV (poly_const r a)) /\
    (!g. g IN gens /\ ~(g = h0)
         ==> chiL (ring_fractionate (poly_ring r gens) SP (poly_var r g)) =
           ring_fractionate (poly_ring r gens) SV (poly_var r g)) /\
    chiL (ring_fractionate (poly_ring r gens) SP (poly_var r h0)) = A /\
    A IN ring_carrier (ring_localization (poly_ring r gens) SV) /\ B IN
      ring_carrier (ring_localization (poly_ring r gens) SV) /\
    (!m. m IN group_carrier (FST(module_localization (poly_ring r gens) SV
      (cohcarrier_heckedata_module r (V,e) gens opv)))
         ==> SND(module_localization (poly_ring r gens) SV
           (cohcarrier_heckedata_module r (V,e) gens opv)) (ring_add
           (ring_localization (poly_ring r gens) SV) A B) m =
             SND(module_localization (poly_ring r gens) SV
               (cohcarrier_heckedata_module r (V,e) gens opv))
               (ring_fractionate (poly_ring r gens) SV (poly_var r h0)) m) /\
    (!m. m IN group_carrier (FST(module_localization (poly_ring r gens) SV
      (cohcarrier_heckedata_module r (V,e) gens opv)))
         ==> SND(module_localization (poly_ring r gens) SV
           (cohcarrier_heckedata_module r (V,e) gens opv)) (ring_mul
           (ring_localization (poly_ring r gens) SV) A B) m =
             SND(module_localization (poly_ring r gens) SV
               (cohcarrier_heckedata_module r (V,e) gens opv))
              (ring_mul (ring_localization (poly_ring r gens) SV)
                (ring_fractionate (poly_ring r gens) SV (poly_const r c))
                (ring_inv (ring_localization (poly_ring r gens) SV)
                  (ring_fractionate (poly_ring r gens) SV (poly_var r d)))) m)
    ==> ?F. module_homomorphism (ring_localization (poly_ring r gens) SP)
             (module_localization (poly_ring r gens) SP
               (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens
               opp),(FST(module_localization (poly_ring r gens) SV
               (cohcarrier_heckedata_module r (V,e) gens opv)),\z.
               SND(module_localization (poly_ring r gens) SV
               (cohcarrier_heckedata_module r (V,e) gens opv)) (chiL z))) F /\
            !x y. x IN group_carrier V /\ y IN group_carrier V
                  ==> F (module_fractionate (poly_ring r gens) SP
                    (cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
                    gens opp) (x,y)) =
                      group_mul (FST(module_localization (poly_ring r gens)
                        SV (cohcarrier_heckedata_module r (V,e) gens opv)))
                        (SND(module_localization (poly_ring r gens) SV
                        (cohcarrier_heckedata_module r (V,e) gens opv)) A
                        (module_fractionate (poly_ring r gens) SV
                        (cohcarrier_heckedata_module r (V,e) gens opv) x))
                       (SND(module_localization (poly_ring r gens) SV
                         (cohcarrier_heckedata_module r (V,e) gens opv))
                         (ring_fractionate (poly_ring r gens) SV (poly_const
                         r c)) (module_fractionate (poly_ring r gens) SV
                         (cohcarrier_heckedata_module r (V,e) gens opv) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_multsys (poly_ring (r:A ring) (gens:H->bool)) SV /\
                ring_multsys (poly_ring r gens) SP` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["SV"; "SP"] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
                 `opv:H->B->B`; `k:K ring`; `alg:A->K`; `thv:H->K`;
                 `SV:((H->num)->A)->bool`] QH_ML_LOC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (ring_localization (poly_ring (r:A ring)
    (gens:H->bool)) (SV:((H->num)->A)->bool)) (module_localization
    (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
    (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
    (opv:H->B->B)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
                   `opv:H->B->B`; `k:K ring`; `alg:A->K`; `thv:H->K`]
      MODULE_COHCARRIER_HECKEDATA_ML) THEN
    ASM_REWRITE_TAC[cohcarrier_heckedata_ml];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (ring_localization (poly_ring (r:A ring)
    (gens:H->bool)) (SV:((H->num)->A)->bool)) (FST(module_localization
    (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
    (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
    (opv:H->B->B))),SND(module_localization (poly_ring (r:A ring)
    (gens:H->bool)) (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r
    (V:B group,e:A->B->B) gens (opv:H->B->B))))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (r:A ring,ring_localization (poly_ring (r:A ring)
     (gens:H->bool)) (SV:((H->num)->A)->bool))
      (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SV:((H->num)->A)->bool) o poly_const r)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (gens:H->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN gens /\ x IN group_carrier V
          ==> (opv:H->B->B) g x IN group_carrier V` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `!h. h IN gens
          ==> module_homomorphism r ((V:B group,e:A->B->B),(V,e))
                ((opv:H->B->B) h)` THEN
    DISCH_THEN(MP_TAC o SPEC `g:H`) THEN
    ASM_REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `f0 = \w:B#B. group_mul (FST(module_localization (poly_ring
    (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
    (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens (opv:H->B->B))))
        (SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
          group,e:A->B->B) gens (opv:H->B->B)))
          (A:((H->num)->A)#((H->num)->A)->bool) (module_fractionate
          (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
          (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
          (opv:H->B->B)) (FST w)))
        (SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
          group,e:A->B->B) gens (opv:H->B->B))) (ring_fractionate (poly_ring
          (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool) (poly_const r
          (c:A))) (module_fractionate (poly_ring (r:A ring) (gens:H->bool))
          (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
          group,e:A->B->B) gens (opv:H->B->B)) (SND w)))` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`; `opv:H->B->B`;
    `opp:H->B#B->B#B`; `h0:H`; `c:A`; `d:H`; `Dinv:B->B`; `ring_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)`;
    `FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
      group,e:A->B->B) gens (opv:H->B->B)))`; `SND(module_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
      (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
      (opv:H->B->B)))`; `module_fractionate (poly_ring (r:A ring)
      (gens:H->bool)) (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module
      r (V:B group,e:A->B->B) gens (opv:H->B->B))`; `ring_fractionate
      (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool) o
      poly_const r`;
    `\g:H. ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SV:((H->num)->A)->bool) (poly_var r g)`;
      `A:((H->num)->A)#((H->num)->A)->bool`;
    `B:((H->num)->A)#((H->num)->A)->bool`;
    `f0:B#B->B#((H->num)->A)->bool`]
    QH_COMPANION_F0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[o_THM; RING_FRACTIONATE_IN_CARRIER; POLY_VAR] THEN
    EXPAND_TAC "f0" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (prod_module (V:B group,e:A->B->B) (V,e)) /\
    FST(prod_module (V,e) (V,e)) = prod_group V V /\
    (!a x y. SND(prod_module (V,e) (V,e)) a (x,y) = (e a x,e a y))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_PROD_MODULE] THEN REWRITE_TAC[prod_module] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(prod_module (V:B group,e:A->B->B) (V,e))`;
    `SND(prod_module (V:B group,e:A->B->B) (V,e))`; `gens:H->bool`;
    `opp:H->B#B->B#B`; `SP:((H->num)->A)->bool`; `ring_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)`;
      `chiL:(((H->num)->A)#((H->num)->A)->bool)
           ->((H->num)->A)#((H->num)->A)->bool`;
    `FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
      group,e:A->B->B) gens (opv:H->B->B)))`; `SND(module_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
      (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
      (opv:H->B->B)))`;
    `f0:B#B->B#((H->num)->A)->bool`]
    QH_HECKEDATA_LOCALIZED_LIFT) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `g:H = h0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(x:B,y:B)`) THEN
    ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "f0" THEN REWRITE_TAC[]]);;

let QH_COMPANION_NU_REL = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) opv opp h0 c d Dinv
    (l:L ring) (N:C group) act locP sc xv.
     module r (V,e) /\ module l (N,act) /\ ring_homomorphism (r,l) sc /\
     group_homomorphism (prod_group V V,N) locP /\
     (!a x y. a IN ring_carrier r /\
              x IN group_carrier V /\ y IN group_carrier V
              ==> act (sc a) (locP (x,y)) = locP (e a x,e a y)) /\
     (!g x y. g IN gens /\ x IN group_carrier V /\ y IN group_carrier V
              ==> act (xv g) (locP (x,y)) = locP (opp g (x,y))) /\
     (!g. g IN gens ==> xv g IN ring_carrier l) /\
     h0 IN gens /\ d IN gens /\ ~(d = h0) /\ c IN ring_carrier r /\
     ring_unit l (xv h0) /\ ring_unit l (xv d) /\
     (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv g)) /\
     module_homomorphism r ((V,e),(V,e)) Dinv /\
     (!x. x IN group_carrier V ==> opv d (Dinv x) = x) /\
     (!g x y. g IN gens /\ ~(g = h0) /\
              x IN group_carrier V /\ y IN group_carrier V
              ==> opp g (x,y) = (opv g x,opv g y)) /\
     (!x y. x IN group_carrier V /\ y IN group_carrier V
            ==> opp h0 (x,y) =
                (group_mul V (opv h0 x) (e c y),group_inv V (Dinv x)))
     ==> (!x. x IN group_carrier V
              ==> locP (opv h0 x,group_id V) =
                  act (ring_add l (xv h0)
                        (ring_div l (sc c) (ring_mul l (xv d) (xv h0))))
                      (locP (x,group_id V))) /\
         (!x. x IN group_carrier V
              ==> locP (group_id V,opv h0 x) =
                  act (ring_add l (xv h0)
                        (ring_div l (sc c) (ring_mul l (xv d) (xv h0))))
                      (locP (group_id V,x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier V /\ y IN group_carrier V
          ==> (opp:G->B#B->B#B) d (x,y) = (opv d x,opv d y)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g x. g IN gens /\ x IN group_carrier V
           ==> (opv:G->B->B) g x IN group_carrier V) /\
    (!g. g IN gens ==> opv g (group_id V) = group_id V) /\
    (!g x. g IN gens /\ x IN group_carrier V
           ==> opv g (group_inv V x) = group_inv V (opv g x)) /\
    (!g a x. g IN gens /\ a IN ring_carrier r /\ x IN group_carrier V
             ==> opv g (e a x) = e a (opv g x)) /\
    (!x. x IN group_carrier V ==> (Dinv:B->B) x IN group_carrier V) /\
    Dinv (group_id V) = group_id V /\
    (!x. x IN group_carrier V
         ==> Dinv (group_inv V x) = group_inv V (Dinv x)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier V
           ==> (e:A->B->B) a x IN group_carrier V) /\
    (!a. a IN ring_carrier r ==> e a (group_id V) = group_id V)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
                  (ASSUME `module r (V:B group,e:A->B->B)`);
                 MATCH_MP MODULE_SMUL_ID
                  (ASSUME `module r (V:B group,e:A->B->B)`)] THEN
    UNDISCH_TAC `module_homomorphism r ((V:B group,e:A->B->B),(V,e)) Dinv`
      THEN
    UNDISCH_TAC
     `!g. g IN gens
          ==> module_homomorphism r ((V:B group,e:A->B->B),(V,e))
               ((opv:G->B->B) g)` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier V /\ y IN group_carrier V
           ==> (locP:B#B->C) (x,y) IN group_carrier N) /\
    (!x y x' y'. x IN group_carrier V /\ y IN group_carrier V /\
                 x' IN group_carrier V /\ y' IN group_carrier V
                 ==> locP (group_mul V x x',group_mul V y y') =
                     group_mul N (locP (x,y)) (locP (x',y')))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (prod_group (V:B group) V,N:C group)
     locP` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                PROD_GROUP; IN_CROSS] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `N:C group`; `act:L->C->C`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`l:L ring`; `N:C group`; `act:L->C->C`] MODULE_ADD_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `l:L ring`; `sc:A->L`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_div l (sc(c:A)) (ring_mul l ((xv:G->L) d) (xv h0)) IN ring_carrier l`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_INV THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n1 n2. n1 IN group_carrier N /\ n2 IN group_carrier N /\
            act (sc(c:A)) n1 = act ((xv:G->L) d) (act (xv h0) n2)
            ==> (act:L->C->C)
                 (ring_div l (sc c) (ring_mul l (xv d) (xv h0))) n1 = n2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ABBREV_TAC `q = ring_mul l ((xv:G->L) d) (xv h0)` THEN
    SUBGOAL_THEN `(q:L) IN ring_carrier l /\ ring_unit l q`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN ASM_SIMP_TAC[RING_MUL; RING_UNIT_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:L->C->C) (xv(d:G)) (act (xv h0) n2) = act q n2` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module (l:L ring) (N:C group,act:L->C->C)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN
     `ring_mul (l:L ring) ((sc:A->L) c) (ring_inv l (q:L)) =
      ring_mul l (ring_inv l q) (sc c)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:L->C->C) (ring_mul l (ring_inv l q) (sc(c:A))) n1 =
      act (ring_inv l q) (act (sc c) n1)` SUBST1_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module (l:L ring) (N:C group,act:L->C->C)`)) THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module (l:L ring) (N:C group,act:L->C->C)`));
      RING_INV; RING_MUL_LINV;
      MATCH_MP MODULE_1_SMUL
        (ASSUME `module (l:L ring) (N:C group,act:L->C->C)`)];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `(act:L->C->C) (ring_div l (sc(c:A)) (ring_mul l ((xv:G->L) d) (xv h0)))
        (locP(x,group_id V)) = locP(group_id V,(Dinv:B->B) x)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_INV_ID;
                   GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:L->C->C) ((xv:G->L) h0) (locP(x,group_id V)) =
      locP((opv:G->B->B) h0 x,group_inv V ((Dinv:B->B) x))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ID] THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `(locP:B#B->C) (group_mul V ((opv:G->B->B) h0 x) (group_id V),
                     group_mul V (group_inv V ((Dinv:B->B) x)) (Dinv x))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_LINV]];
    SUBGOAL_THEN
     `(act:L->C->C) (ring_div l (sc(c:A)) (ring_mul l ((xv:G->L) d) (xv h0)))
        (locP(group_id V,x)) =
      locP(group_inv V ((e:A->B->B) c x),(opv:G->B->B) h0 x)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL_LINV; GROUP_INV_INV;
                   GROUP_MUL_LID; GROUP_INV_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:L->C->C) ((xv:G->L) h0) (locP(group_id V,x)) =
      locP((e:A->B->B) c x,group_id V)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_INV_ID]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ID] THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `(locP:B#B->C) (group_mul V ((e:A->B->B) c x) (group_inv V (e c x)),
                     group_mul V (group_id V) ((opv:G->B->B) h0 x))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL_LID]]]);;

let QH_COMPANION_NU = prove
 (`!r (V:B group) (e:A->B->B) (k:K ring) (alg:A->K) (gens:H->bool) h0
    opv thv opp thp c d Dinv SV SP psi.
    module r (V,e) /\
    (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
    (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
              ==> opv h (opv h' x) = opv h' (opv h x)) /\
    (!h. h IN gens ==> thv h IN ring_carrier k) /\
    (!h. h IN gens
         ==> module_homomorphism r
              (prod_module (V,e) (V,e),prod_module (V,e) (V,e)) (opp h)) /\
    (!h h' z. h IN gens /\ h' IN gens /\ z IN group_carrier(prod_group V V)
              ==> opp h (opp h' z) = opp h' (opp h z)) /\
    (!h. h IN gens ==> thp h IN ring_carrier k) /\
    field k /\ ring_homomorphism (r,k) alg /\
    h0 IN gens /\ c IN ring_carrier r /\ d IN gens /\ ~(d = h0) /\
    module_homomorphism r ((V,e),(V,e)) Dinv /\
    (!x. x IN group_carrier V ==> opv d (Dinv x) = x) /\
    (!g x y. g IN gens /\ ~(g = h0) /\
             x IN group_carrier V /\ y IN group_carrier V
             ==> opp g (x,y) = (opv g x,opv g y)) /\
    (!x y. x IN group_carrier V /\ y IN group_carrier V
           ==> opp h0 (x,y) =
               (group_mul V (opv h0 x) (e c y),group_inv V (Dinv x))) /\
    ring_carrier(poly_ring r gens) DIFF
    cohcarrier_heckedata_mtheta r gens k alg thv = SV /\
    ring_carrier(poly_ring r gens) DIFF
    cohcarrier_heckedata_mtheta r gens k alg thp = SP /\
    ring_unit (ring_localization (poly_ring r gens) SP) (ring_fractionate
      (poly_ring r gens) SP (poly_var r h0)) /\
    ring_unit (ring_localization (poly_ring r gens) SP) (ring_fractionate
      (poly_ring r gens) SP (poly_var r d)) /\
    ring_homomorphism (ring_localization (poly_ring r gens)
      SV,ring_localization (poly_ring r gens) SP) psi /\
    (!a. a IN ring_carrier r
         ==> psi (ring_fractionate (poly_ring r gens) SV (poly_const r a)) =
           ring_fractionate (poly_ring r gens) SP (poly_const r a)) /\
    (!g. g IN gens /\ ~(g = h0)
         ==> psi (ring_fractionate (poly_ring r gens) SV (poly_var r g)) =
           ring_fractionate (poly_ring r gens) SP (poly_var r g)) /\
    psi (ring_fractionate (poly_ring r gens) SV (poly_var r h0)) =
    ring_add (ring_localization (poly_ring r gens) SP) (ring_fractionate
      (poly_ring r gens) SP (poly_var r h0))
     (ring_div (ring_localization (poly_ring r gens) SP) (ring_fractionate
       (poly_ring r gens) SP (poly_const r c))
       (ring_mul (ring_localization (poly_ring r gens) SP) (ring_fractionate
         (poly_ring r gens) SP (poly_var r d)) (ring_fractionate (poly_ring
         r gens) SP (poly_var r h0))))
    ==> ?nu1 nu2.
          module_homomorphism (ring_localization (poly_ring r gens) SV)
           (module_localization (poly_ring r gens) SV
             (cohcarrier_heckedata_module r (V,e) gens
             opv),(FST(module_localization (poly_ring r gens) SP
             (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens
             opp)),\z. SND(module_localization (poly_ring r gens) SP
             (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens
             opp)) (psi z))) nu1 /\
          module_homomorphism (ring_localization (poly_ring r gens) SV)
           (module_localization (poly_ring r gens) SV
             (cohcarrier_heckedata_module r (V,e) gens
             opv),(FST(module_localization (poly_ring r gens) SP
             (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens
             opp)),\z. SND(module_localization (poly_ring r gens) SP
             (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens
             opp)) (psi z))) nu2 /\
          !x. x IN group_carrier V
              ==> nu1 (module_fractionate (poly_ring r gens) SV
                (cohcarrier_heckedata_module r (V,e) gens opv) x) =
                module_fractionate (poly_ring r gens) SP
                (cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
                gens opp) (x,group_id V) /\
                  nu2 (module_fractionate (poly_ring r gens) SV
                    (cohcarrier_heckedata_module r (V,e) gens opv) x) =
                    module_fractionate (poly_ring r gens) SP
                    (cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
                    gens opp) (group_id V,x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_multsys (poly_ring (r:A ring) (gens:H->bool)) SV /\
                ring_multsys (poly_ring r gens) SP` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["SV"; "SP"] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (prod_module (V:B group,e:A->B->B) (V,e)) /\
    FST(prod_module (V,e) (V,e)) = prod_group V V /\
    (!a x y. SND(prod_module (V,e) (V,e)) a (x,y) = (e a x,e a y))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_PROD_MODULE] THEN REWRITE_TAC[prod_module] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g. g IN gens ==> (opv:H->B->B) g (group_id V) = group_id V) /\
    (!a. a IN ring_carrier r ==> (e:A->B->B) a (group_id V) = group_id V)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID
                  (ASSUME `module r (V:B group,e:A->B->B)`)] THEN
    UNDISCH_TAC
     `!h. h IN gens
          ==> module_homomorphism r ((V:B group,e:A->B->B),(V,e))
               ((opv:H->B->B) h)` THEN
    SIMP_TAC[module_homomorphism; group_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(prod_module (V:B group,e:A->B->B) (V,e))`;
                 `SND(prod_module (V:B group,e:A->B->B) (V,e))`;
                 `gens:H->bool`; `opp:H->B#B->B#B`; `k:K ring`; `alg:A->K`;
                 `thp:H->K`; `SP:((H->num)->A)->bool`] QH_ML_LOC) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (ring_localization (poly_ring (r:A ring)
    (gens:H->bool)) (SP:((H->num)->A)->bool)) (module_localization
    (poly_ring (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
    (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B) (V,e))
    gens (opp:H->B#B->B#B))) /\
                module (ring_localization (poly_ring (r:A ring)
                  (gens:H->bool)) (SP:((H->num)->A)->bool))
                  (FST(module_localization (poly_ring (r:A ring)
                  (gens:H->bool)) (SP:((H->num)->A)->bool)
                  (cohcarrier_heckedata_module r (prod_module (V:B
                  group,e:A->B->B) (V,e)) gens
                  (opp:H->B#B->B#B))),SND(module_localization (poly_ring
                  (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
                  (cohcarrier_heckedata_module r (prod_module (V:B
                  group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B))))`
                  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PAIR] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(prod_module (V:B group,e:A->B->B) (V,e))`;
                   `SND(prod_module (V:B group,e:A->B->B) (V,e))`;
                   `gens:H->bool`; `opp:H->B#B->B#B`; `k:K ring`; `alg:A->K`;
                   `thp:H->K`] MODULE_COHCARRIER_HECKEDATA_ML) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[prod_module; cohcarrier_heckedata_ml] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a x y. a IN ring_carrier r /\
             x IN group_carrier V /\ y IN group_carrier V
             ==> SND(module_localization (poly_ring (r:A ring)
               (gens:H->bool)) (SP:((H->num)->A)->bool)
               (cohcarrier_heckedata_module r (prod_module (V:B
               group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
               (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
               (SP:((H->num)->A)->bool) (poly_const r a))
               (module_fractionate (poly_ring (r:A ring) (gens:H->bool))
               (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
               (prod_module (V:B group,e:A->B->B) (V,e)) gens
               (opp:H->B#B->B#B)) (x,y)) =
                 module_fractionate (poly_ring (r:A ring) (gens:H->bool))
                   (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
                   (prod_module (V:B group,e:A->B->B) (V,e)) gens
                   (opp:H->B#B->B#B)) ((e:A->B->B) a x,e a y)) /\
    (!g x y. g IN gens /\ x IN group_carrier V /\ y IN group_carrier V
             ==> SND(module_localization (poly_ring (r:A ring)
               (gens:H->bool)) (SP:((H->num)->A)->bool)
               (cohcarrier_heckedata_module r (prod_module (V:B
               group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
               (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
               (SP:((H->num)->A)->bool) (poly_var r g)) (module_fractionate
               (poly_ring (r:A ring) (gens:H->bool))
               (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
               (prod_module (V:B group,e:A->B->B) (V,e)) gens
               (opp:H->B#B->B#B)) (x,y)) =
                 module_fractionate (poly_ring (r:A ring) (gens:H->bool))
                   (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
                   (prod_module (V:B group,e:A->B->B) (V,e)) gens
                   (opp:H->B#B->B#B)) ((opp:H->B#B->B#B) g (x,y)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `module_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
         (prod_module (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B))
         (SND(prod_module (V:B group,e:A->B->B) (V,e)) a (x,y))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS];
        ASM_REWRITE_TAC[]];
      CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (r:A ring,ring_localization (poly_ring (r:A ring)
     (gens:H->bool)) (SP:((H->num)->A)->bool)) (ring_fractionate (poly_ring
     (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool) o poly_const r)`
     ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (gens:H->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`; `opv:H->B->B`;
    `opp:H->B#B->B#B`; `h0:H`; `c:A`; `d:H`; `Dinv:B->B`; `ring_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)`;
    `FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
      (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
      (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))`;
      `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
      (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
      (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))`;
      `module_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
      (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B))`;
      `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SP:((H->num)->A)->bool) o poly_const r`;
    `\g:H. ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SP:((H->num)->A)->bool) (poly_var r g)`] QH_COMPANION_NU_REL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[o_THM; RING_FRACTIONATE_IN_CARRIER; POLY_VAR]; ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (V:B group,prod_group V V) (\x:B. x,group_id V) /\
    group_homomorphism (V:B group,prod_group V V) (\y:B. group_id V,y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `V:B group`;
                   `e:A->B->B`] MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS)
                     THEN
    ASM_REWRITE_TAC[module_homomorphism; prod_module] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?nu1. module_homomorphism (ring_localization (poly_ring (r:A ring)
     (gens:H->bool)) (SV:((H->num)->A)->bool))
           (module_localization (poly_ring (r:A ring) (gens:H->bool))
             (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
             group,e:A->B->B) gens (opv:H->B->B)),(FST(module_localization
             (poly_ring (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
             (cohcarrier_heckedata_module r (prod_module (V:B
             group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B))),\z.
             SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
             (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
             (prod_module (V:B group,e:A->B->B) (V,e)) gens
             (opp:H->B#B->B#B))) (psi z))) nu1 /\
          !x. x IN group_carrier V ==> nu1 (module_fractionate (poly_ring
            (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
            (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
            (opv:H->B->B)) x) = module_fractionate (poly_ring (r:A ring)
            (gens:H->bool)) (SP:((H->num)->A)->bool)
            (cohcarrier_heckedata_module r (prod_module (V:B
            group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)) (x,group_id V)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`; `opv:H->B->B`;
      `SV:((H->num)->A)->bool`; `ring_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SP:((H->num)->A)->bool)`;
        `psi:(((H->num)->A)#((H->num)->A)->bool)
           ->((H->num)->A)#((H->num)->A)->bool`;
      `FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
        (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))`;
        `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
        (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))`;
        `module_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
        (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)) o (\x:B.
        x,group_id V)`]
      QH_HECKEDATA_LOCALIZED_LIFT) THEN
    ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `prod_group (V:B group) V` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[GROUP_ID];
        ASM_CASES_TAC `g:H = h0` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[];
          ASM_SIMP_TAC[GROUP_ID]]];
      MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[o_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?nu2. module_homomorphism (ring_localization (poly_ring (r:A ring)
     (gens:H->bool)) (SV:((H->num)->A)->bool))
           (module_localization (poly_ring (r:A ring) (gens:H->bool))
             (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
             group,e:A->B->B) gens (opv:H->B->B)),(FST(module_localization
             (poly_ring (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
             (cohcarrier_heckedata_module r (prod_module (V:B
             group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B))),\z.
             SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
             (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
             (prod_module (V:B group,e:A->B->B) (V,e)) gens
             (opp:H->B#B->B#B))) (psi z))) nu2 /\
          !x. x IN group_carrier V ==> nu2 (module_fractionate (poly_ring
            (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
            (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
            (opv:H->B->B)) x) = module_fractionate (poly_ring (r:A ring)
            (gens:H->bool)) (SP:((H->num)->A)->bool)
            (cohcarrier_heckedata_module r (prod_module (V:B
            group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)) (group_id V,x)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`; `opv:H->B->B`;
      `SV:((H->num)->A)->bool`; `ring_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SP:((H->num)->A)->bool)`;
        `psi:(((H->num)->A)#((H->num)->A)->bool)
           ->((H->num)->A)#((H->num)->A)->bool`;
      `FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
        (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))`;
        `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
        (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))`;
        `module_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
        (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)) o (\y:B.
        group_id V,y)`]
      QH_HECKEDATA_LOCALIZED_LIFT) THEN
    ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `prod_group (V:B group) V` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[GROUP_ID];
        ASM_CASES_TAC `g:H = h0` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[];
          ASM_SIMP_TAC[GROUP_ID]]];
      MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[o_THM]];
    ALL_TAC] THEN
  W(fun (_,w) -> EXISTS_TAC (fst(dest_exists w))) THEN
  W(fun (_,w) -> EXISTS_TAC (fst(dest_exists w))) THEN
  ASM_SIMP_TAC[]);;

let QH_COMPANION_U_NU = prove
 (`!r (V:B group) (e:A->B->B) (k:K ring) (alg:A->K) (gens:H->bool) h0
    opv thv opp thp c d Dinv SV SP psi nu1 nu2.
    module r (V,e) /\
    (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
    (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
              ==> opv h (opv h' x) = opv h' (opv h x)) /\
    (!h. h IN gens ==> thv h IN ring_carrier k) /\
    (!h. h IN gens
         ==> module_homomorphism r
              (prod_module (V,e) (V,e),prod_module (V,e) (V,e)) (opp h)) /\
    (!h h' z. h IN gens /\ h' IN gens /\ z IN group_carrier(prod_group V V)
              ==> opp h (opp h' z) = opp h' (opp h z)) /\
    (!h. h IN gens ==> thp h IN ring_carrier k) /\
    field k /\ ring_homomorphism (r,k) alg /\
    h0 IN gens /\ c IN ring_carrier r /\ d IN gens /\ ~(d = h0) /\
    module_homomorphism r ((V,e),(V,e)) Dinv /\
    (!x. x IN group_carrier V ==> opv d (Dinv x) = x) /\
    (!g x y. g IN gens /\ ~(g = h0) /\
             x IN group_carrier V /\ y IN group_carrier V
             ==> opp g (x,y) = (opv g x,opv g y)) /\
    (!x y. x IN group_carrier V /\ y IN group_carrier V
           ==> opp h0 (x,y) =
               (group_mul V (opv h0 x) (e c y),group_inv V (Dinv x))) /\
    ring_carrier(poly_ring r gens) DIFF
    cohcarrier_heckedata_mtheta r gens k alg thv = SV /\
    ring_carrier(poly_ring r gens) DIFF
    cohcarrier_heckedata_mtheta r gens k alg thp = SP /\
    ring_unit (ring_localization (poly_ring r gens) SP) (ring_fractionate
      (poly_ring r gens) SP (poly_var r h0)) /\
    ring_unit (ring_localization (poly_ring r gens) SP) (ring_fractionate
      (poly_ring r gens) SP (poly_var r d)) /\
    ring_homomorphism (ring_localization (poly_ring r gens)
      SV,ring_localization (poly_ring r gens) SP) psi /\
    (!a. a IN ring_carrier r
         ==> psi (ring_fractionate (poly_ring r gens) SV (poly_const r a)) =
           ring_fractionate (poly_ring r gens) SP (poly_const r a)) /\
    (!g. g IN gens /\ ~(g = h0)
         ==> psi (ring_fractionate (poly_ring r gens) SV (poly_var r g)) =
           ring_fractionate (poly_ring r gens) SP (poly_var r g)) /\
    psi (ring_fractionate (poly_ring r gens) SV (poly_var r h0)) =
    ring_add (ring_localization (poly_ring r gens) SP) (ring_fractionate
      (poly_ring r gens) SP (poly_var r h0))
     (ring_div (ring_localization (poly_ring r gens) SP) (ring_fractionate
       (poly_ring r gens) SP (poly_const r c))
       (ring_mul (ring_localization (poly_ring r gens) SP) (ring_fractionate
         (poly_ring r gens) SP (poly_var r d)) (ring_fractionate (poly_ring
         r gens) SP (poly_var r h0)))) /\
    ring_unit (ring_localization (poly_ring r gens) SV) (ring_fractionate
      (poly_ring r gens) SV (poly_var r d)) /\
    module_homomorphism (ring_localization (poly_ring r gens) SV)
     (module_localization (poly_ring r gens) SV (cohcarrier_heckedata_module
       r (V,e) gens opv),(FST(module_localization (poly_ring r gens) SP
       (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens
       opp)),\z. SND(module_localization (poly_ring r gens) SP
       (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens opp))
       (psi z))) nu1 /\
    module_homomorphism (ring_localization (poly_ring r gens) SV)
     (module_localization (poly_ring r gens) SV (cohcarrier_heckedata_module
       r (V,e) gens opv),(FST(module_localization (poly_ring r gens) SP
       (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens
       opp)),\z. SND(module_localization (poly_ring r gens) SP
       (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens opp))
       (psi z))) nu2 /\
    (!x. x IN group_carrier V
         ==> nu1 (module_fractionate (poly_ring r gens) SV
           (cohcarrier_heckedata_module r (V,e) gens opv) x) =
           module_fractionate (poly_ring r gens) SP
           (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens
           opp) (x,group_id V) /\
             nu2 (module_fractionate (poly_ring r gens) SV
               (cohcarrier_heckedata_module r (V,e) gens opv) x) =
               module_fractionate (poly_ring r gens) SP
               (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens
               opp) (group_id V,x))
    ==> (!m. m IN group_carrier(FST(module_localization (poly_ring r gens)
      SV (cohcarrier_heckedata_module r (V,e) gens opv)))
             ==> group_mul (FST(module_localization (poly_ring r gens) SP
               (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens
               opp)))
                  (SND(module_localization (poly_ring r gens) SP
                    (cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
                    gens opp)) (ring_fractionate (poly_ring r gens) SP
                    (poly_var r h0)) (nu1 m))
                  (nu2 (SND(module_localization (poly_ring r gens) SV
                    (cohcarrier_heckedata_module r (V,e) gens opv))
                    (ring_inv (ring_localization (poly_ring r gens) SV)
                    (ring_fractionate (poly_ring r gens) SV (poly_var r d)))
                    m)) =
                 nu1 (SND(module_localization (poly_ring r gens) SV
                   (cohcarrier_heckedata_module r (V,e) gens opv))
                   (ring_fractionate (poly_ring r gens) SV (poly_var r h0))
                   m)) /\
        (!m. m IN group_carrier(FST(module_localization (poly_ring r gens)
          SV (cohcarrier_heckedata_module r (V,e) gens opv)))
             ==> SND(module_localization (poly_ring r gens) SP
               (cohcarrier_heckedata_module r (prod_module (V,e) (V,e)) gens
               opp)) (ring_fractionate (poly_ring r gens) SP (poly_var r
               h0)) (nu2 m) =
                 nu1 (SND(module_localization (poly_ring r gens) SV
                   (cohcarrier_heckedata_module r (V,e) gens opv))
                   (ring_fractionate (poly_ring r gens) SV (poly_const r c))
                   m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_multsys (poly_ring (r:A ring) (gens:H->bool)) SV /\
                ring_multsys (poly_ring r gens) SP` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["SV"; "SP"] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (prod_module (V:B group,e:A->B->B) (V,e)) /\
    FST(prod_module (V,e) (V,e)) = prod_group V V /\
    (!a x y. SND(prod_module (V,e) (V,e)) a (x,y) = (e a x,e a y))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_PROD_MODULE] THEN REWRITE_TAC[prod_module] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g. g IN gens ==> (opv:H->B->B) g (group_id V) = group_id V) /\
    (!a. a IN ring_carrier r ==> (e:A->B->B) a (group_id V) = group_id V)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID
                  (ASSUME `module r (V:B group,e:A->B->B)`)] THEN
    UNDISCH_TAC
     `!h. h IN gens
          ==> module_homomorphism r ((V:B group,e:A->B->B),(V,e))
               ((opv:H->B->B) h)` THEN
    SIMP_TAC[module_homomorphism; group_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(prod_module (V:B group,e:A->B->B) (V,e))`;
                 `SND(prod_module (V:B group,e:A->B->B) (V,e))`;
                 `gens:H->bool`; `opp:H->B#B->B#B`; `k:K ring`; `alg:A->K`;
                 `thp:H->K`; `SP:((H->num)->A)->bool`] QH_ML_LOC) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (ring_localization (poly_ring (r:A ring)
    (gens:H->bool)) (SP:((H->num)->A)->bool)) (module_localization
    (poly_ring (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
    (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B) (V,e))
    gens (opp:H->B#B->B#B))) /\
                module (ring_localization (poly_ring (r:A ring)
                  (gens:H->bool)) (SP:((H->num)->A)->bool))
                  (FST(module_localization (poly_ring (r:A ring)
                  (gens:H->bool)) (SP:((H->num)->A)->bool)
                  (cohcarrier_heckedata_module r (prod_module (V:B
                  group,e:A->B->B) (V,e)) gens
                  (opp:H->B#B->B#B))),SND(module_localization (poly_ring
                  (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
                  (cohcarrier_heckedata_module r (prod_module (V:B
                  group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B))))`
                  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PAIR] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(prod_module (V:B group,e:A->B->B) (V,e))`;
                   `SND(prod_module (V:B group,e:A->B->B) (V,e))`;
                   `gens:H->bool`; `opp:H->B#B->B#B`; `k:K ring`; `alg:A->K`;
                   `thp:H->K`] MODULE_COHCARRIER_HECKEDATA_ML) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[prod_module; cohcarrier_heckedata_ml] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a x y. a IN ring_carrier r /\
             x IN group_carrier V /\ y IN group_carrier V
             ==> SND(module_localization (poly_ring (r:A ring)
               (gens:H->bool)) (SP:((H->num)->A)->bool)
               (cohcarrier_heckedata_module r (prod_module (V:B
               group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
               (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
               (SP:((H->num)->A)->bool) (poly_const r a))
               (module_fractionate (poly_ring (r:A ring) (gens:H->bool))
               (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
               (prod_module (V:B group,e:A->B->B) (V,e)) gens
               (opp:H->B#B->B#B)) (x,y)) =
                 module_fractionate (poly_ring (r:A ring) (gens:H->bool))
                   (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
                   (prod_module (V:B group,e:A->B->B) (V,e)) gens
                   (opp:H->B#B->B#B)) ((e:A->B->B) a x,e a y)) /\
    (!g x y. g IN gens /\ x IN group_carrier V /\ y IN group_carrier V
             ==> SND(module_localization (poly_ring (r:A ring)
               (gens:H->bool)) (SP:((H->num)->A)->bool)
               (cohcarrier_heckedata_module r (prod_module (V:B
               group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
               (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
               (SP:((H->num)->A)->bool) (poly_var r g)) (module_fractionate
               (poly_ring (r:A ring) (gens:H->bool))
               (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
               (prod_module (V:B group,e:A->B->B) (V,e)) gens
               (opp:H->B#B->B#B)) (x,y)) =
                 module_fractionate (poly_ring (r:A ring) (gens:H->bool))
                   (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
                   (prod_module (V:B group,e:A->B->B) (V,e)) gens
                   (opp:H->B#B->B#B)) ((opp:H->B#B->B#B) g (x,y)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `module_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
         (prod_module (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B))
         (SND(prod_module (V:B group,e:A->B->B) (V,e)) a (x,y))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS];
        ASM_REWRITE_TAC[]];
      CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
                 `opv:H->B->B`; `k:K ring`; `alg:A->K`; `thv:H->K`;
                 `SV:((H->num)->A)->bool`] QH_ML_LOC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (poly_ring (r:A ring) (gens:H->bool))
    (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens (opv:H->B->B))
    /\
                FST(cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
                  (opv:H->B->B)) = V` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_COHCARRIER_HECKEDATA_MODULE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[cohcarrier_heckedata_module]];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (ring_localization (poly_ring (r:A ring)
    (gens:H->bool)) (SV:((H->num)->A)->bool)) (module_localization
    (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
    (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
    (opv:H->B->B))) /\
                module (ring_localization (poly_ring (r:A ring)
                  (gens:H->bool)) (SV:((H->num)->A)->bool))
                  (FST(module_localization (poly_ring (r:A ring)
                  (gens:H->bool)) (SV:((H->num)->A)->bool)
                  (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
                  (opv:H->B->B))),SND(module_localization (poly_ring (r:A
                  ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
                  (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
                  (opv:H->B->B))))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PAIR] THEN MATCH_MP_TAC MODULE_MODULE_LOCALIZATION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (ring_localization (poly_ring (r:A ring)
    (gens:H->bool)) (SV:((H->num)->A)->bool)) (FST(module_localization
    (poly_ring (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
    (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B) (V,e))
    gens (opp:H->B#B->B#B))),\z. SND(module_localization (poly_ring (r:A
    ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
    (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B) (V,e))
    gens (opp:H->B#B->B#B))) (psi z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `ring_localization
     (poly_ring (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g x. g IN gens /\ x IN group_carrier V
           ==> (opv:H->B->B) g x IN group_carrier V) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier V
           ==> (e:A->B->B) a x IN group_carrier V) /\
    (!x. x IN group_carrier V ==> (Dinv:B->B) x IN group_carrier V) /\
    (Dinv:B->B) (group_id V) = group_id V`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC
       `!h. h IN gens
            ==> module_homomorphism r ((V:B group,e:A->B->B),(V,e))
                 ((opv:H->B->B) h)` THEN
      DISCH_THEN(MP_TAC o SPEC `g:H`) THEN
      ASM_REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                      FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC MODULE_SMUL THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `module_homomorphism r ((V:B group,e:A->B->B),(V,e)) Dinv`
        THEN
      REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN SIMP_TAC[];
      UNDISCH_TAC `module_homomorphism r ((V:B group,e:A->B->B),(V,e)) Dinv`
        THEN
      SIMP_TAC[module_homomorphism; group_homomorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier V
        ==> module_fractionate (poly_ring (r:A ring) (gens:H->bool))
          (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
          group,e:A->B->B) gens (opv:H->B->B)) x IN
          group_carrier(FST(module_localization (poly_ring (r:A ring)
          (gens:H->bool)) (SV:((H->num)->A)->bool)
          (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
          (opv:H->B->B))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (V:B group,FST(module_localization
     (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
     (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
     (opv:H->B->B)))) (module_fractionate (poly_ring (r:A ring)
     (gens:H->bool)) (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r
     (V:B group,e:A->B->B) gens (opv:H->B->B)))` THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier V
        ==> SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
          group,e:A->B->B) gens (opv:H->B->B))) (ring_inv (ring_localization
          (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool))
          (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
          (SV:((H->num)->A)->bool) (poly_var r d))) (module_fractionate
          (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
          (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
          (opv:H->B->B)) x) =
            module_fractionate (poly_ring (r:A ring) (gens:H->bool))
              (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
              group,e:A->B->B) gens (opv:H->B->B)) ((Dinv:B->B) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
       (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
       group,e:A->B->B) gens (opv:H->B->B))) (ring_inv (ring_localization
       (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool))
       (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
       (SV:((H->num)->A)->bool) (poly_var r d)))
       (module_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
         group,e:A->B->B) gens (opv:H->B->B)) ((opv:H->B->B) d ((Dinv:B->B)
         x)))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_fractionate (poly_ring (r:A ring) (gens:H->bool))
       (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
       group,e:A->B->B) gens (opv:H->B->B)) ((opv:H->B->B) d ((Dinv:B->B)
       x)) =
      SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
        group,e:A->B->B) gens (opv:H->B->B))) (ring_fractionate (poly_ring
        (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool) (poly_var r d))
        (module_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
        group,e:A->B->B) gens (opv:H->B->B)) (Dinv x))`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`ring_inv (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:((H->num)->A)->bool)) (ring_fractionate (poly_ring
      (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool) (poly_var r d))`;
                  `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
                    (SV:((H->num)->A)->bool) (poly_var r d)`;
                    `module_fractionate (poly_ring (r:A ring)
                    (gens:H->bool)) (SV:((H->num)->A)->bool)
                    (cohcarrier_heckedata_module r (V:B group,e:A->B->B)
                    gens (opv:H->B->B)) ((Dinv:B->B) x)`]
     (MATCH_MP MODULE_MUL_SMUL
       (ASSUME `module (ring_localization (poly_ring (r:A ring)
         (gens:H->bool)) (SV:((H->num)->A)->bool)) (FST(module_localization
         (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
         (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
         (opv:H->B->B))),SND(module_localization (poly_ring (r:A ring)
         (gens:H->bool)) (SV:((H->num)->A)->bool)
         (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
         (opv:H->B->B))))`))) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; RING_FRACTIONATE_IN_CARRIER;
                 POLY_VAR] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL
       (ASSUME `module (ring_localization (poly_ring (r:A ring)
         (gens:H->bool)) (SV:((H->num)->A)->bool)) (FST(module_localization
         (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
         (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
         (opv:H->B->B))),SND(module_localization (poly_ring (r:A ring)
         (gens:H->bool)) (SV:((H->num)->A)->bool)
         (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
         (opv:H->B->B))))`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x1 y1 x2 y2.
      x1 IN group_carrier V /\ y1 IN group_carrier V /\
      x2 IN group_carrier V /\ y2 IN group_carrier V
      ==> group_mul (FST(module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SP:((H->num)->A)->bool)
        (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B)
        (V,e)) gens (opp:H->B#B->B#B)))) (module_fractionate (poly_ring (r:A
        ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
        (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B)
        (V,e)) gens (opp:H->B#B->B#B)) (x1,y1)) (module_fractionate
        (poly_ring (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
        (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B)
        (V,e)) gens (opp:H->B#B->B#B)) (x2,y2)) =
          module_fractionate (poly_ring (r:A ring) (gens:H->bool))
            (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
            (prod_module (V:B group,e:A->B->B) (V,e)) gens
            (opp:H->B#B->B#B)) (group_mul V x1 x2,group_mul V y1 y2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `group_homomorphism (prod_group (V:B group) V,FST(module_localization
       (poly_ring (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
       (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B)
       (V,e)) gens (opp:H->B#B->B#B)))) (module_fractionate (poly_ring (r:A
       ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
       (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B)
       (V,e)) gens (opp:H->B#B->B#B)))` THEN
    REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(MP_TAC o SPECL [`(x1:B,y1:B)`; `(x2:B,y2:B)`] o
               last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (ring_localization (poly_ring (r:A ring)
     (gens:H->bool)) (SV:((H->num)->A)->bool)) (module_localization
     (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
     (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
     (opv:H->B->B)),(FST(module_localization (poly_ring (r:A ring)
     (gens:H->bool)) (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
     (prod_module (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B))),\z.
     SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
     (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
     (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
     ((psi:(((H->num)->A)#((H->num)->A)->bool)->((H->num)->A)#(
     (H->num)->A)->bool) z)))
       (\m. group_mul (FST(module_localization (poly_ring (r:A ring)
         (gens:H->bool)) (SP:((H->num)->A)->bool)
         (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B)
         (V,e)) gens (opp:H->B#B->B#B)))) (SND(module_localization
         (poly_ring (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
         (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B)
         (V,e)) gens (opp:H->B#B->B#B))) (ring_fractionate (poly_ring (r:A
         ring) (gens:H->bool)) (SP:((H->num)->A)->bool) (poly_var r h0))
         ((nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) m))
          ((nu2:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))
            (SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
            (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
            group,e:A->B->B) gens (opv:H->B->B))) (ring_inv
            (ring_localization (poly_ring (r:A ring) (gens:H->bool))
            (SV:((H->num)->A)->bool)) (ring_fractionate (poly_ring (r:A
            ring) (gens:H->bool)) (SV:((H->num)->A)->bool) (poly_var r d)))
            m)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ring_localization (poly_ring (r:A ring) (gens:H->bool))
       (SV:((H->num)->A)->bool)`; `module_localization (poly_ring (r:A ring)
       (gens:H->bool)) (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module
       r (V:B group,e:A->B->B) gens (opv:H->B->B))`;
       `(FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
       (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
       (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B))),\z.
       SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
       (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
       (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
       ((psi:(((H->num)->A)#((H->num)->A)->bool)->((H->num)->A)#(
       (H->num)->A)->bool) z))`;
      `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
        (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
        (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SP:((H->num)->A)->bool) (poly_var r h0)) o
        (nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`;
      `(nu2:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) o
        SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
        group,e:A->B->B) gens (opv:H->B->B))) (ring_inv (ring_localization
        (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool))
        (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SV:((H->num)->A)->bool) (poly_var r d)))`]
     MODULE_HOMOMORPHISM_GROUP_MUL_GEN) THEN
    REWRITE_TAC[o_THM; FST] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(FST(module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SP:((H->num)->A)->bool)
        (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B)
        (V,e)) gens (opp:H->B#B->B#B))),\z. SND(module_localization
        (poly_ring (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
        (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B)
        (V,e)) gens (opp:H->B#B->B#B)))
        ((psi:(((H->num)->A)#((H->num)->A)->bool)->((H->num)->A)#(
        (H->num)->A)->bool) z))` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
      EXISTS_TAC `ring_localization (poly_ring (r:A ring) (gens:H->bool))
        (SP:((H->num)->A)->bool)` THEN ASM_REWRITE_TAC[ETA_AX; PAIR] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN
      ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; POLY_VAR];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
        `module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
        group,e:A->B->B) gens (opv:H->B->B))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN
      ASM_SIMP_TAC[RING_INV; RING_FRACTIONATE_IN_CARRIER; POLY_VAR;
        POLY_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (ring_localization (poly_ring (r:A ring)
     (gens:H->bool)) (SV:((H->num)->A)->bool)) (module_localization
     (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
     (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
     (opv:H->B->B)),(FST(module_localization (poly_ring (r:A ring)
     (gens:H->bool)) (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
     (prod_module (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B))),\z.
     SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
     (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
     (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
     ((psi:(((H->num)->A)#((H->num)->A)->bool)->((H->num)->A)#(
     (H->num)->A)->bool) z)))
       ((nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) o
         SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
         group,e:A->B->B) gens (opv:H->B->B))) (ring_fractionate (poly_ring
         (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool) (poly_var r
         h0)))`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
     `module_localization (poly_ring (r:A ring) (gens:H->bool))
     (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
     group,e:A->B->B) gens (opv:H->B->B))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN
      ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; POLY_VAR; POLY_CONST];
    REWRITE_TAC[o_DEF] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (ring_localization (poly_ring (r:A ring)
     (gens:H->bool)) (SV:((H->num)->A)->bool)) (module_localization
     (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
     (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
     (opv:H->B->B)),(FST(module_localization (poly_ring (r:A ring)
     (gens:H->bool)) (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
     (prod_module (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B))),\z.
     SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
     (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
     (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
     ((psi:(((H->num)->A)#((H->num)->A)->bool)->((H->num)->A)#(
     (H->num)->A)->bool) z)))
       (SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
         (prod_module (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
         (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SP:((H->num)->A)->bool) (poly_var r h0)) o
         (nu2:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)))`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(FST(module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SP:((H->num)->A)->bool)
        (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B)
        (V,e)) gens (opp:H->B#B->B#B))),\z. SND(module_localization
        (poly_ring (r:A ring) (gens:H->bool)) (SP:((H->num)->A)->bool)
        (cohcarrier_heckedata_module r (prod_module (V:B group,e:A->B->B)
        (V,e)) gens (opp:H->B#B->B#B)))
        ((psi:(((H->num)->A)#((H->num)->A)->bool)->((H->num)->A)#(
        (H->num)->A)->bool) z))` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
      EXISTS_TAC `ring_localization (poly_ring (r:A ring) (gens:H->bool))
        (SP:((H->num)->A)->bool)` THEN ASM_REWRITE_TAC[ETA_AX; PAIR] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN
      ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; POLY_VAR];
    REWRITE_TAC[o_DEF] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (ring_localization (poly_ring (r:A ring)
     (gens:H->bool)) (SV:((H->num)->A)->bool)) (module_localization
     (poly_ring (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool)
     (cohcarrier_heckedata_module r (V:B group,e:A->B->B) gens
     (opv:H->B->B)),(FST(module_localization (poly_ring (r:A ring)
     (gens:H->bool)) (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r
     (prod_module (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B))),\z.
     SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
     (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module r (prod_module
     (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
     ((psi:(((H->num)->A)#((H->num)->A)->bool)->((H->num)->A)#(
     (H->num)->A)->bool) z)))
       ((nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) o
         SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
         group,e:A->B->B) gens (opv:H->B->B))) (ring_fractionate (poly_ring
         (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool) (poly_const r
         c)))`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
     `module_localization (poly_ring (r:A ring) (gens:H->bool))
     (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
     group,e:A->B->B) gens (opv:H->B->B))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN
      ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; POLY_VAR; POLY_CONST];
    REWRITE_TAC[o_DEF] THEN DISCH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_LOCALIZATION_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(FST(module_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module
      r (prod_module (V:B group,e:A->B->B) (V,e)) gens
      (opp:H->B#B->B#B))),\z. SND(module_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module
      r (prod_module (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
      ((psi:(((H->num)->A)#((H->num)->A)->bool)->((H->num)->A)#(
      (H->num)->A)->bool) z))` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
       (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
       group,e:A->B->B) gens (opv:H->B->B))) (ring_fractionate (poly_ring
       (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool) (poly_var r h0))
       (module_fractionate (poly_ring (r:A ring) (gens:H->bool))
       (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
       group,e:A->B->B) gens (opv:H->B->B)) x) =
      module_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
        group,e:A->B->B) gens (opv:H->B->B)) ((opv:H->B->B) h0 x)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL_RID; GROUP_MUL_LINV];
    MATCH_MP_TAC MODULE_LOCALIZATION_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(FST(module_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module
      r (prod_module (V:B group,e:A->B->B) (V,e)) gens
      (opp:H->B#B->B#B))),\z. SND(module_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:((H->num)->A)->bool) (cohcarrier_heckedata_module
      r (prod_module (V:B group,e:A->B->B) (V,e)) gens (opp:H->B#B->B#B)))
      ((psi:(((H->num)->A)#((H->num)->A)->bool)->((H->num)->A)#(
      (H->num)->A)->bool) z))` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
       (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
       group,e:A->B->B) gens (opv:H->B->B))) (ring_fractionate (poly_ring
       (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool) (poly_const r c))
       (module_fractionate (poly_ring (r:A ring) (gens:H->bool))
       (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
       group,e:A->B->B) gens (opv:H->B->B)) x) =
      module_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module r (V:B
        group,e:A->B->B) gens (opv:H->B->B)) ((e:A->B->B) c x)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_INV_ID; GROUP_MUL_LID]]);;

let QH_ABELIAN_DIV_EQ = prove
 (`!G a b c d:Y.
     abelian_group G /\
     a IN group_carrier G /\ b IN group_carrier G /\
     c IN group_carrier G /\ d IN group_carrier G /\
     group_mul G a d = group_mul G c b
     ==> group_div G a b = group_div G c d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x z:Y. x IN group_carrier G /\ z IN group_carrier G
            ==> group_mul G x (group_mul G (group_inv G x) z) = z`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G d) (group_inv G b):Y =
    group_mul G (group_inv G b) (group_inv G d)`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
    ASM_SIMP_TAC[GROUP_INV];
    DISCH_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_mul G a d)
      (group_mul G (group_inv G d) (group_inv G b)):Y` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC) THEN
    UNDISCH_TAC `group_mul G a d:Y = group_mul G c b` THEN
    DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL];
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL]]);;

let QH_COMPANION_NU_SWAP = prove
 (`!(l1:P ring) (l2:Q ring) (M:X group) (sm:P->X->X) (N:Y group)
    (sn:Q->Y->Y) psi nu1 nu2 U t del cc A B.
     module l1 (M,sm) /\ module l2 (N,sn) /\ ring_homomorphism (l1,l2) psi /\
     module_homomorphism l1 ((M,sm),(N,\z. sn (psi z))) nu1 /\
     module_homomorphism l1 ((M,sm),(N,\z. sn (psi z))) nu2 /\
     U IN ring_carrier l2 /\ t IN ring_carrier l1 /\ cc IN ring_carrier l1 /\
     A IN ring_carrier l1 /\ B IN ring_carrier l1 /\ ring_unit l1 del /\
     ring_unit l2 (ring_sub l2 U (psi B)) /\
     (!m. m IN group_carrier M
          ==> group_mul N (sn U (nu1 m)) (nu2 (sm (ring_inv l1 del) m)) =
              nu1 (sm t m)) /\
     (!m. m IN group_carrier M ==> sn U (nu2 m) = nu1 (sm cc m)) /\
     (!m. m IN group_carrier M ==> sm (ring_add l1 A B) m = sm t m) /\
     (!m. m IN group_carrier M
          ==> sm (ring_mul l1 A B) m = sm (ring_mul l1 cc (ring_inv l1 del))
            m)
     ==> !m. m IN group_carrier M
             ==> nu2 m = nu1 (sm (ring_mul l1 del B) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(del:P) IN ring_carrier l1 /\ ring_inv l1 (del:P) IN ring_carrier l1 /\
    ring_mul l1 (del:P) B IN ring_carrier l1 /\
    (psi:P->Q) B IN ring_carrier l2 /\
    ring_sub l2 U ((psi:P->Q) B) IN ring_carrier l2 /\
    ring_inv l2 (ring_sub l2 U ((psi:P->Q) B)) IN ring_carrier l2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(del:P) IN ring_carrier l1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL; RING_SUB] THEN
    UNDISCH_TAC `ring_homomorphism (l1:P ring,l2:Q ring) psi` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l1 (del:P) (ring_mul l1 cc (ring_inv l1 del)) = cc /\
    ring_mul l1 (A:P) (ring_mul l1 del B) = ring_mul l1 del (ring_mul l1 A
      B) /\
    ring_mul l1 (ring_inv l1 (del:P)) (ring_mul l1 del B) = B`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_mul l1 cc (ring_mul l1 (del:P) (ring_inv l1
       del))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_AC; RING_INV; RING_MUL];
        ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_RID]];
      ASM_SIMP_TAC[RING_MUL_AC; RING_MUL];
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z x. z IN ring_carrier l1 /\ x IN group_carrier M
           ==> (nu1:X->Y) (sm z x) = sn ((psi:P->Q) z) (nu1 x) /\
               (nu2:X->Y) (sm z x) = sn (psi z) (nu2 x)) /\
    (!x. x IN group_carrier M
         ==> (nu1:X->Y) x IN group_carrier N /\
             (nu2:X->Y) x IN group_carrier N) /\
    (!x y. x IN group_carrier M /\ y IN group_carrier M
           ==> (nu1:X->Y) (group_mul M x y) = group_mul N (nu1 x) (nu1 y))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(MATCH_MP MODULE_HOMOMORPHISM_SMUL (ASSUME
     `module_homomorphism l1 ((M:X group,sm:P->X->X),
        (N:Y group,\z. (sn:Q->Y->Y) ((psi:P->Q) z))) nu1`))) THEN
    MP_TAC(BETA_RULE(MATCH_MP MODULE_HOMOMORPHISM_SMUL (ASSUME
     `module_homomorphism l1 ((M:X group,sm:P->X->X),
        (N:Y group,\z. (sn:Q->Y->Y) ((psi:P->Q) z))) nu2`))) THEN
    UNDISCH_TAC
     `module_homomorphism l1 ((M:X group,sm:P->X->X),
        (N:Y group,\z. (sn:Q->Y->Y) ((psi:P->Q) z))) nu1` THEN
    UNDISCH_TAC
     `module_homomorphism l1 ((M:X group,sm:P->X->X),
        (N:Y group,\z. (sn:Q->Y->Y) ((psi:P->Q) z))) nu2` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul N ((sn:Q->Y->Y) U ((nu1:X->Y) ((sm:P->X->X) (ring_mul l1
     (del:P) B) (m:X))))
      (sn ((psi:P->Q) B) ((nu2:X->Y) m)) =
    nu1 ((sm:P->X->X) t ((sm:P->X->X) (ring_mul l1 (del:P) B) (m:X)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `sn ((psi:P->Q) B) ((nu2:X->Y) m) =
      nu2 ((sm:P->X->X) (ring_inv l1 (del:P)) ((sm:P->X->X) (ring_mul l1
        (del:P) B) (m:X)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL (ASSUME `module l1 (M:X
       group,sm:P->X->X)`)); RING_INV; RING_MUL];
      FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME `module l1 (M:X
        group,sm:P->X->X)`)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sm:P->X->X) A ((sm:P->X->X) (ring_mul l1 (del:P) B) (m:X)) = sm cc m`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(sm:P->X->X) (ring_mul l1 del (ring_mul l1 A B)) m`
     THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL (ASSUME `module l1 (M:X
       group,sm:P->X->X)`)); RING_MUL];
      ALL_TAC] THEN
    MP_TAC(SPECL [`del:P`; `ring_mul l1 (A:P) B`; `m:X`]
      (MATCH_MP MODULE_MUL_SMUL (ASSUME `module l1 (M:X
        group,sm:P->X->X)`))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`del:P`; `ring_mul l1 (cc:P) (ring_inv l1 del)`; `m:X`]
      (MATCH_MP MODULE_MUL_SMUL (ASSUME `module l1 (M:X
        group,sm:P->X->X)`))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(nu1:X->Y) ((sm:P->X->X) t ((sm:P->X->X) (ring_mul l1 (del:P) B) (m:X))) =
    group_mul N (sn U ((nu2:X->Y) m)) (sn ((psi:P->Q) B) (nu1 ((sm:P->X->X)
      (ring_mul l1 (del:P) B) (m:X))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(sm:P->X->X) t ((sm:P->X->X) (ring_mul l1 (del:P) B) (m:X)) =
       group_mul M (sm cc m) (sm B ((sm:P->X->X) (ring_mul l1 (del:P) B)
       (m:X)))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(sm:P->X->X) (ring_add l1 A B) ((sm:P->X->X)
       (ring_mul l1 (del:P) B) (m:X))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME `module l1 (M:X
          group,sm:P->X->X)`)];
        MP_TAC(SPECL [`A:P`; `B:P`; `(sm:P->X->X) (ring_mul l1 (del:P) B)
          (m:X)`]
          (MATCH_MP MODULE_ADD_SMUL (ASSUME `module l1 (M:X
            group,sm:P->X->X)`))) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME `module l1 (M:X
           group,sm:P->X->X)`)]; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME `module l1 (M:X
      group,sm:P->X->X)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(nu1:X->Y) ((sm:P->X->X) (ring_mul l1 (del:P) B) (m:X)) IN group_carrier
     N /\ (nu2:X->Y) m IN group_carrier N`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME `module l1 (M:X
     group,sm:P->X->X)`)]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul N ((sn:Q->Y->Y) U ((nu1:X->Y) ((sm:P->X->X) (ring_mul l1
     (del:P) B) (m:X)))) (sn ((psi:P->Q) B) ((nu2:X->Y) m)) =
    group_mul N (sn U (nu2 m)) (sn (psi B) (nu1 ((sm:P->X->X) (ring_mul l1
      (del:P) B) (m:X))))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(nu1:X->Y) ((sm:P->X->X) t ((sm:P->X->X) (ring_mul
     l1 (del:P) B) (m:X)))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) then ALL_TAC else NO_TAC)) THEN
  SUBGOAL_THEN
   `(sn:Q->Y->Y) (ring_sub l2 U ((psi:P->Q) B)) ((nu1:X->Y) ((sm:P->X->X)
     (ring_mul l1 (del:P) B) (m:X))) =
    sn (ring_sub l2 U (psi B)) ((nu2:X->Y) m)`
  MP_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL (ASSUME `module l2 (N:Y
     group,sn:Q->Y->Y)`)] THEN
    MATCH_MP_TAC QH_ABELIAN_DIV_EQ THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_IMP_ABELIAN_GROUP (ASSUME `module l2 (N:Y
      group,sn:Q->Y->Y)`);
                 MATCH_MP MODULE_SMUL (ASSUME `module l2 (N:Y
                   group,sn:Q->Y->Y)`)];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `(sn:Q->Y->Y) (ring_inv l2 (ring_sub l2 U ((psi:P->Q) B)))`) THEN
  ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL (ASSUME `module l2 (N:Y
    group,sn:Q->Y->Y)`)); RING_MUL_LINV;
               MATCH_MP MODULE_1_SMUL (ASSUME `module l2 (N:Y
                 group,sn:Q->Y->Y)`)]);;

let QH_COMPANION_U_NU1 = prove
 (`!(l1:P ring) (l2:Q ring) (M:X group) (sm:P->X->X) (N:Y group)
    (sn:Q->Y->Y) psi nu1 nu2 U t del cc A B.
     module l1 (M,sm) /\ module l2 (N,sn) /\ ring_homomorphism (l1,l2) psi /\
     module_homomorphism l1 ((M,sm),(N,\z. sn (psi z))) nu1 /\
     module_homomorphism l1 ((M,sm),(N,\z. sn (psi z))) nu2 /\
     U IN ring_carrier l2 /\ t IN ring_carrier l1 /\ cc IN ring_carrier l1 /\
     A IN ring_carrier l1 /\ B IN ring_carrier l1 /\ ring_unit l1 del /\
     ring_unit l2 (ring_sub l2 U (psi B)) /\
     (!m. m IN group_carrier M
          ==> group_mul N (sn U (nu1 m)) (nu2 (sm (ring_inv l1 del) m)) =
              nu1 (sm t m)) /\
     (!m. m IN group_carrier M ==> sn U (nu2 m) = nu1 (sm cc m)) /\
     (!m. m IN group_carrier M ==> sm (ring_add l1 A B) m = sm t m) /\
     (!m. m IN group_carrier M
          ==> sm (ring_mul l1 A B) m = sm (ring_mul l1 cc (ring_inv l1 del))
            m)
     ==> !m. m IN group_carrier M ==> sn U (nu1 m) = nu1 (sm A m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l1:P ring`; `l2:Q ring`; `M:X group`; `sm:P->X->X`;
    `N:Y group`; `sn:Q->Y->Y`; `psi:P->Q`; `nu1:X->Y`; `nu2:X->Y`; `U:Q`;
    `t:P`; `del:P`; `cc:P`; `A:P`; `B:P`] QH_COMPANION_NU_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `m:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(del:P) IN ring_carrier l1 /\ ring_inv l1 (del:P) IN ring_carrier l1 /\
    ring_mul l1 (ring_mul l1 del B) (ring_inv l1 del) = B`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(del:P) IN ring_carrier l1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV] THEN
    TRANS_TAC EQ_TRANS `ring_mul l1 B (ring_mul l1 (del:P) (ring_inv l1
      del))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_AC; RING_INV; RING_MUL];
      ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier M
         ==> (nu1:X->Y) x IN group_carrier N) /\
    (!x y. x IN group_carrier M /\ y IN group_carrier M
           ==> (nu1:X->Y) (group_mul M x y) = group_mul N (nu1 x) (nu1 y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism l1 ((M:X group,sm:P->X->X),
        (N:Y group,\z. (sn:Q->Y->Y) ((psi:P->Q) z))) nu1` THEN
    SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
             FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(nu2:X->Y) ((sm:P->X->X) (ring_inv l1 (del:P)) m) = nu1 (sm B m)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `ring_mul l1 (del:P) B`)) (concl th)
      then MP_TAC(SPEC `(sm:P->X->X) (ring_inv l1 (del:P)) m` th) else
        NO_TAC) THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME `module l1 (M:X
      group,sm:P->X->X)`);
                 GSYM(MATCH_MP MODULE_MUL_SMUL (ASSUME `module l1 (M:X
                   group,sm:P->X->X)`)); RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:Y group`; `(sn:Q->Y->Y) U ((nu1:X->Y) m)`;
                 `(nu1:X->Y) ((sm:P->X->X) A m)`; `(nu1:X->Y) ((sm:P->X->X)
                   B m)`]
    GROUP_MUL_RCANCEL) THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME `module l1 (M:X
    group,sm:P->X->X)`);
               MATCH_MP MODULE_SMUL (ASSUME `module l2 (N:Y
                 group,sn:Q->Y->Y)`)] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `ring_inv l1 (del:P)`)) (concl th) &&
      can (find_term ((=) `t:P`)) (concl th)
      then MP_TAC(SPEC `m:X` th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(sm:P->X->X) t m = group_mul M (sm A m) (sm B m)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(sm:P->X->X) (ring_add l1 A B) m` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`A:P`; `B:P`; `m:X`]
        (MATCH_MP MODULE_ADD_SMUL (ASSUME `module l1 (M:X
          group,sm:P->X->X)`))) THEN
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME `module l1 (M:X
      group,sm:P->X->X)`)]]);;

let QH_COMPANION_RESIDUE = prove
 (`!(r:A ring) (k:K ring) (alg:A->K) (gens:H->bool) h0 thv thp c d al be
    SV SP psi tv tp.
    field k /\ ring_homomorphism (r,k) alg /\
    (!h. h IN gens ==> thv h IN ring_carrier k) /\
    (!h. h IN gens ==> thp h IN ring_carrier k) /\
    h0 IN gens /\ (!g. g IN gens /\ ~(g = h0) ==> thp g = thv g) /\
    c IN ring_carrier r /\ d IN gens /\ ~(d = h0) /\
    al IN ring_carrier k /\ be IN ring_carrier k /\
    thp h0 = al /\ thv h0 = ring_add k al be /\
    ring_mul k (ring_mul k al be) (thv d) = alg c /\ ~(alg c = ring_0 k) /\
    ring_carrier(poly_ring r gens) DIFF
    cohcarrier_heckedata_mtheta r gens k alg thv = SV /\
    ring_carrier(poly_ring r gens) DIFF
    cohcarrier_heckedata_mtheta r gens k alg thp = SP /\
    ring_homomorphism (ring_localization (poly_ring r gens) SV,
                       ring_localization (poly_ring r gens) SP) psi /\
    (!a. a IN ring_carrier r
         ==> psi (ring_fractionate (poly_ring r gens) SV (poly_const r a)) =
             ring_fractionate (poly_ring r gens) SP (poly_const r a)) /\
    (!g. g IN gens /\ ~(g = h0)
         ==> psi (ring_fractionate (poly_ring r gens) SV (poly_var r g)) =
             ring_fractionate (poly_ring r gens) SP (poly_var r g)) /\
    psi (ring_fractionate (poly_ring r gens) SV (poly_var r h0)) =
    ring_add (ring_localization (poly_ring r gens) SP)
     (ring_fractionate (poly_ring r gens) SP (poly_var r h0))
     (ring_div (ring_localization (poly_ring r gens) SP)
       (ring_fractionate (poly_ring r gens) SP (poly_const r c))
       (ring_mul (ring_localization (poly_ring r gens) SP)
         (ring_fractionate (poly_ring r gens) SP (poly_var r d))
         (ring_fractionate (poly_ring r gens) SP (poly_var r h0)))) /\
    ring_homomorphism (ring_localization (poly_ring r gens) SV,k) tv /\
    (!x. x IN ring_carrier(poly_ring r gens)
         ==> tv (ring_fractionate (poly_ring r gens) SV x) =
             poly_extend (r,k) alg thv x) /\
    ring_homomorphism (ring_localization (poly_ring r gens) SP,k) tp /\
    (!x. x IN ring_carrier(poly_ring r gens)
         ==> tp (ring_fractionate (poly_ring r gens) SP x) =
             poly_extend (r,k) alg thp x) /\
    (!z. z IN ring_carrier (ring_localization (poly_ring r gens) SP)
         ==> (ring_unit (ring_localization (poly_ring r gens) SP) z <=>
              ~(tp z = ring_0 k)))
    ==> !z. z IN ring_carrier (ring_localization (poly_ring r gens) SV)
            ==> tp (psi z) = tv z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cohcarrier_heckedata_mtheta]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring r gens,k)
      (poly_extend (r:A ring,k:K ring) alg (thv:H->K)) /\
    ring_homomorphism (poly_ring r gens,k)
      (poly_extend (r:A ring,k:K ring) alg (thp:H->K))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_multsys (poly_ring (r:A ring) (gens:H->bool))
      (SV:((H->num)->A)->bool) /\
    ring_multsys (poly_ring (r:A ring) (gens:H->bool))
      (SP:((H->num)->A)->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["SV"; "SP"] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC PRIME_IDEAL_RING_KERNEL THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`;
                 `SV:((H->num)->A)->bool`] RING_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`;
                 `SP:((H->num)->A)->bool`] RING_HOMOMORPHISM_FRACTIONATE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `LP = ring_localization (poly_ring (r:A ring) (gens:H->bool)) SP` THEN
  ABBREV_TAC
   `fP = ring_fractionate (poly_ring (r:A ring) (gens:H->bool)) SP` THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r
         ==> poly_const (r:A ring) a IN
             ring_carrier (poly_ring r (gens:H->bool))) /\
    (!g. g IN gens
         ==> poly_var (r:A ring) (g:H) IN ring_carrier (poly_ring r gens))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_POLY_CONST];
      SIMP_TAC[POLY_VAR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (poly_ring (r:A ring) (gens:H->bool))
        ==> (fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool) x IN
            ring_carrier LP`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(thv:H->K) d IN ring_carrier k /\ (thp:H->K) d = thv d`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((al:K) = ring_0 k) /\ ~((thv:H->K) d = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k (ring_mul k (ring_0 k) be) ((thv:H->K) d) = ring_0 k /\
      ring_mul k (ring_mul k (al:K) be) (ring_0 k) = ring_0 k`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL; RING_0];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k ((alg:A->K) c) (ring_inv k (ring_mul k ((thv:H->K) d) al)) =
    be`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `al:K`; `be:K`; `(thv:H->K) d`]
      QH_FIELD_COMPANION_VALUE) THEN
    ASM_REWRITE_TAC[ring_div] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fP (poly_var (r:A ring) (h0:H)) IN
    ring_carrier (LP:(((H->num)->A)#((H->num)->A)->bool)ring) /\
    fP (poly_var (r:A ring) (d:H)) IN ring_carrier LP /\
    fP (poly_const (r:A ring) c) IN ring_carrier LP /\
    (tp:(((H->num)->A)#((H->num)->A)->bool)->K)
      (fP (poly_var (r:A ring) (h0:H))) = al /\
    tp (fP (poly_var (r:A ring) (d:H))) = (thv:H->K) d /\
    tp (fP (poly_const (r:A ring) c)) = (alg:A->K) c`
  MP_TAC THENL
   [ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_EXTEND_CONST]; ALL_TAC] THEN
  ABBREV_TAC `U = (fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool)
                  (poly_var r h0)` THEN
  ABBREV_TAC `dH = (fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool)
                   (poly_var r d)` THEN
  ABBREV_TAC `cP = (fP:((H->num)->A)->((H->num)->A)#((H->num)->A)->bool)
                   (poly_const r c)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (LP:(((H->num)->A)#((H->num)->A)->bool)ring) U /\
    ring_unit LP dH`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (LP:(((H->num)->A)#((H->num)->A)->bool)ring) U
      (ring_div LP cP (ring_mul LP dH U)) IN ring_carrier LP /\
    (tp:(((H->num)->A)#((H->num)->A)->bool)->K)
     (ring_add LP U (ring_div LP cP (ring_mul LP dH U))) = (thv:H->K) h0`
  MP_TAC THENL
   [SUBGOAL_THEN
     `ring_unit (LP:(((H->num)->A)#((H->num)->A)->bool)ring)
        (ring_mul LP dH U)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (LP:(((H->num)->A)#((H->num)->A)->bool) ring) dH U IN
       ring_carrier LP`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (LP:(((H->num)->A)#((H->num)->A)->bool) ring) (ring_mul LP dH
       U) IN ring_carrier LP`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (LP:(((H->num)->A)#((H->num)->A)->bool) ring) cP (ring_inv LP
       (ring_mul LP dH U)) IN
      ring_carrier LP`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(tp:(((H->num)->A)#((H->num)->A)->bool)->K) (ring_inv LP (ring_mul LP dH
       U)) =
      ring_inv k (tp (ring_mul LP dH U))`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_INV]; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`LP:(((H->num)->A)#((H->num)->A)->bool) ring`; `k:K ring`;
      `tp:(((H->num)->A)#((H->num)->A)->bool)->K`]
      RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`LP:(((H->num)->A)#((H->num)->A)->bool) ring`; `k:K ring`;
      `tp:(((H->num)->A)#((H->num)->A)->bool)->K`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`;
                 `SV:((H->num)->A)->bool`; `k:K ring`;
                 `(tp:(((H->num)->A)#((H->num)->A)->bool)->K) o
                  (psi:(((H->num)->A)#((H->num)->A)->bool)->
                       (((H->num)->A)#((H->num)->A)->bool))`;
                 `tv:(((H->num)->A)#((H->num)->A)->bool)->K`]
    RING_LOCALIZATION_HOMOMORPHISM_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `LP:(((H->num)->A)#((H->num)->A)->bool)ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p:(H->num)->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `gens:H->bool`; `alg:A->K`;
                 `thv:H->K`;
                 `(tp:(((H->num)->A)#((H->num)->A)->bool)->K) o
                  (psi:(((H->num)->A)#((H->num)->A)->bool)->
                       (((H->num)->A)#((H->num)->A)->bool)) o
                  ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
                    (SV:((H->num)->A)->bool)`;
                 `p:(H->num)->A`] POLY_EXTEND_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `LP:(((H->num)->A)#((H->num)->A)->bool)ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ring_localization (poly_ring (r:A ring) (gens:H->bool))
                  (SV:((H->num)->A)->bool)` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[POLY_EXTEND_CONST];
    X_GEN_TAC `i:H` THEN DISCH_TAC THEN ASM_CASES_TAC `i:H = h0` THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR];
    ASM_REWRITE_TAC[]]);;

let QH_UNIT_INTERTWINE = prove
 (`!(l1:P ring) (l2:Q ring) (M:X group) (sm:P->X->X) (N:Y group)
    (sn:Q->Y->Y) (nu:X->Y) w1 w2.
     module l1 (M,sm) /\ module l2 (N,sn) /\
     ring_unit l1 w1 /\ ring_unit l2 w2 /\
     (!m. m IN group_carrier M ==> nu m IN group_carrier N) /\
     (!m. m IN group_carrier M ==> sn w2 (nu m) = nu (sm w1 m))
     ==> !n. n IN group_carrier M
             ==> sn (ring_inv l2 w2) (nu n) = nu (sm (ring_inv l1 w1) n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(w1:P) IN ring_carrier l1 /\ ring_inv l1 (w1:P) IN ring_carrier l1 /\
    (w2:Q) IN ring_carrier l2 /\ ring_inv l2 (w2:Q) IN ring_carrier l2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(sm:P->X->X) w1 (sm (ring_inv l1 w1) n) = n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l1:P ring`; `M:X group`; `sm:P->X->X`] MODULE_MUL_SMUL)
     THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`w1:P`; `ring_inv l1 (w1:P)`; `n:X`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_RINV] THEN ASM_SMT_TAC[MODULE_1_SMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier N ==> (sn:Q->Y->Y) (ring_inv l2 w2) (sn w2 y) = y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:Y` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l2:Q ring`; `N:Y group`; `sn:Q->Y->Y`] MODULE_MUL_SMUL)
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_inv l2 (w2:Q)`; `w2:Q`; `y:Y`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_LINV] THEN ASM_SMT_TAC[MODULE_1_SMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sm:P->X->X) (ring_inv l1 w1) n IN group_carrier M`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> t = `w2:Q`)) (concl th) &&
       not (can (find_term (fun t -> t = `y:Y`)) (concl th))
    then MP_TAC(SPEC `(sm:P->X->X) (ring_inv l1 w1) n` th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let QH_INTERTWINE_LOCALIZED = prove
 (`!(r:A ring) (s:V->bool) (S:((V->num)->A)->bool) (l1:P ring) (l2:Q ring)
    (M:X group) (sm:P->X->X) (N:Y group) (sn:Q->Y->Y) (nu:X->Y)
    (g1:(((V->num)->A)#((V->num)->A)->bool)->P)
      (g2:(((V->num)->A)#((V->num)->A)->bool)->Q).
     ring_multsys (poly_ring r s) S /\
     module l1 (M,sm) /\ module l2 (N,sn) /\
     ring_homomorphism (ring_localization (poly_ring r s) S,l1) g1 /\
     ring_homomorphism (ring_localization (poly_ring r s) S,l2) g2 /\
     (!m. m IN group_carrier M ==> nu m IN group_carrier N) /\
     (!m m'. m IN group_carrier M /\ m' IN group_carrier M
             ==> nu (group_mul M m m') = group_mul N (nu m) (nu m')) /\
     (!a m. a IN ring_carrier r /\ m IN group_carrier M
            ==> sn (g2 (ring_fractionate (poly_ring r s) S (poly_const r a)))
                   (nu m) =
                nu (sm (g1 (ring_fractionate (poly_ring r s) S
                             (poly_const r a))) m)) /\
     (!i m. i IN s /\ m IN group_carrier M
            ==> sn (g2 (ring_fractionate (poly_ring r s) S (poly_var r i)))
                   (nu m) =
                nu (sm (g1 (ring_fractionate (poly_ring r s) S
                             (poly_var r i))) m))
     ==> !z m. z IN ring_carrier (ring_localization (poly_ring r s) S) /\
               m IN group_carrier M
               ==> sn (g2 z) (nu m) = nu (sm (g1 z) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (s:V->bool)`;
    `S:((V->num)->A)->bool`] RING_HOMOMORPHISM_FRACTIONATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (r:A ring) (s:V->bool),l1)
     ((g1:(((V->num)->A)#((V->num)->A)->bool)->P) o ring_fractionate
     (poly_ring (r:A ring) (s:V->bool)) (S:((V->num)->A)->bool)) /\
    ring_homomorphism (poly_ring (r:A ring) (s:V->bool),l2)
      ((g2:(((V->num)->A)#((V->num)->A)->bool)->Q) o ring_fractionate
      (poly_ring (r:A ring) (s:V->bool)) (S:((V->num)->A)->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ring_localization (poly_ring (r:A ring) (s:V->bool))
      (S:((V->num)->A)->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier(poly_ring (r:A ring) (s:V->bool)) ==>
     ring_fractionate (poly_ring (r:A ring) (s:V->bool))
     (S:((V->num)->A)->bool) x IN ring_carrier(ring_localization (poly_ring
     (r:A ring) (s:V->bool)) (S:((V->num)->A)->bool))) /\
    (!z. z IN ring_carrier(ring_localization (poly_ring (r:A ring)
      (s:V->bool)) (S:((V->num)->A)->bool)) ==>
      (g1:(((V->num)->A)#((V->num)->A)->bool)->P) z IN ring_carrier l1) /\
    (!z. z IN ring_carrier(ring_localization (poly_ring (r:A ring)
      (s:V->bool)) (S:((V->num)->A)->bool)) ==>
      (g2:(((V->num)->A)#((V->num)->A)->bool)->Q) z IN ring_carrier l2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x m. x IN ring_carrier(poly_ring (r:A ring) (s:V->bool)) /\ m IN
     group_carrier M
          ==> (sm:P->X->X) ((g1:(((V->num)->A)#((V->num)->A)->bool)->P)
            (ring_fractionate (poly_ring (r:A ring) (s:V->bool))
            (S:((V->num)->A)->bool) x)) m IN group_carrier M`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    (let m1 = ASSUME `module (l1:P ring) (M:X group,sm:P->X->X)` in
     ASM_SIMP_TAC[MATCH_MP MODULE_SMUL m1]);
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD t) THEN
                      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL t))
   [ASSUME `ring_homomorphism (poly_ring (r:A ring) (s:V->bool),l1)
     ((g1:(((V->num)->A)#((V->num)->A)->bool)->P) o ring_fractionate
     (poly_ring (r:A ring) (s:V->bool)) (S:((V->num)->A)->bool))`;
    ASSUME `ring_homomorphism (poly_ring (r:A ring) (s:V->bool),l2)
      ((g2:(((V->num)->A)#((V->num)->A)->bool)->Q) o ring_fractionate
      (poly_ring (r:A ring) (s:V->bool)) (S:((V->num)->A)->bool))`] THEN
  REWRITE_TAC[o_THM] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (r:A ring) (s:V->bool))
        ==> !m. m IN group_carrier M
                ==> (sn:Q->Y->Y)
                  ((g2:(((V->num)->A)#((V->num)->A)->bool)->Q)
                  (ring_fractionate (poly_ring (r:A ring) (s:V->bool))
                  (S:((V->num)->A)->bool) p)) ((nu:X->Y) m) =
                    nu ((sm:P->X->X)
                      ((g1:(((V->num)->A)#((V->num)->A)->bool)->P)
                      (ring_fractionate (poly_ring (r:A ring) (s:V->bool))
                      (S:((V->num)->A)->bool) p)) m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`x:(V->num)->A`; `y:(V->num)->A`] THEN
      STRIP_TAC THEN X_GEN_TAC `m:X` THEN DISCH_TAC THEN
      (let m1 = ASSUME `module (l1:P ring) (M:X group,sm:P->X->X)`
       and m2 = ASSUME `module (l2:Q ring) (N:Y group,sn:Q->Y->Y)` in
       ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL m1; MATCH_MP MODULE_ADD_SMUL m2;
                    MATCH_MP MODULE_SMUL m1]);
      MAP_EVERY X_GEN_TAC [`x:(V->num)->A`; `y:(V->num)->A`] THEN
      STRIP_TAC THEN X_GEN_TAC `m:X` THEN DISCH_TAC THEN
      (let m1 = ASSUME `module (l1:P ring) (M:X group,sm:P->X->X)`
       and m2 = ASSUME `module (l2:Q ring) (N:Y group,sn:Q->Y->Y)` in
       ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL m1; MATCH_MP MODULE_MUL_SMUL m2;
                    MATCH_MP MODULE_SMUL m1])];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`a:(V->num)->A`; `b:(V->num)->A`] THEN
  STRIP_TAC THEN X_GEN_TAC `m:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(b:(V->num)->A) IN ring_carrier(poly_ring (r:A ring)
    (s:V->bool))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_multsys; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_SPLIT; ring_div] THEN
  SUBGOAL_THEN `ring_unit (ring_localization (poly_ring (r:A ring)
    (s:V->bool)) (S:((V->num)->A)->bool)) (ring_fractionate (poly_ring (r:A
    ring) (s:V->bool)) (S:((V->num)->A)->bool) b)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_FRACTIONATE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv (ring_localization (poly_ring (r:A ring)
    (s:V->bool)) (S:((V->num)->A)->bool)) (ring_fractionate (poly_ring (r:A
    ring) (s:V->bool)) (S:((V->num)->A)->bool) b) IN ring_carrier
    (ring_localization (poly_ring (r:A ring) (s:V->bool))
    (S:((V->num)->A)->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit l1 ((g1:(((V->num)->A)#((V->num)->A)->bool)->P)
     (ring_fractionate (poly_ring (r:A ring) (s:V->bool))
     (S:((V->num)->A)->bool) b)) /\ ring_unit l2
     ((g2:(((V->num)->A)#((V->num)->A)->bool)->Q) (ring_fractionate
     (poly_ring (r:A ring) (s:V->bool)) (S:((V->num)->A)->bool) b))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g1:(((V->num)->A)#((V->num)->A)->bool)->P) (ring_inv (ring_localization
     (poly_ring (r:A ring) (s:V->bool)) (S:((V->num)->A)->bool))
     (ring_fractionate (poly_ring (r:A ring) (s:V->bool))
     (S:((V->num)->A)->bool) b)) = ring_inv l1
     ((g1:(((V->num)->A)#((V->num)->A)->bool)->P) (ring_fractionate
     (poly_ring (r:A ring) (s:V->bool)) (S:((V->num)->A)->bool) b)) /\
    (g2:(((V->num)->A)#((V->num)->A)->bool)->Q) (ring_inv (ring_localization
      (poly_ring (r:A ring) (s:V->bool)) (S:((V->num)->A)->bool))
      (ring_fractionate (poly_ring (r:A ring) (s:V->bool))
      (S:((V->num)->A)->bool) b)) = ring_inv l2
      ((g2:(((V->num)->A)#((V->num)->A)->bool)->Q) (ring_fractionate
      (poly_ring (r:A ring) (s:V->bool)) (S:((V->num)->A)->bool) b)) /\
    ring_inv l1 ((g1:(((V->num)->A)#((V->num)->A)->bool)->P)
      (ring_fractionate (poly_ring (r:A ring) (s:V->bool))
      (S:((V->num)->A)->bool) b)) IN ring_carrier l1 /\
    ring_inv l2 ((g2:(((V->num)->A)#((V->num)->A)->bool)->Q)
      (ring_fractionate (poly_ring (r:A ring) (s:V->bool))
      (S:((V->num)->A)->bool) b)) IN ring_carrier l2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_INV; RING_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l1:P ring`; `l2:Q ring`; `M:X group`; `sm:P->X->X`;
                 `N:Y group`; `sn:Q->Y->Y`; `nu:X->Y`;
                 `(g1:(((V->num)->A)#((V->num)->A)->bool)->P)
                   (ring_fractionate (poly_ring (r:A ring) (s:V->bool))
                   (S:((V->num)->A)->bool) b)`;
                   `(g2:(((V->num)->A)#((V->num)->A)->bool)->Q)
                   (ring_fractionate (poly_ring (r:A ring) (s:V->bool))
                   (S:((V->num)->A)->bool) b)`] QH_UNIT_INTERTWINE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL t))
   [ASSUME `ring_homomorphism (ring_localization (poly_ring (r:A ring)
     (s:V->bool)) (S:((V->num)->A)->bool),l1)
     (g1:(((V->num)->A)#((V->num)->A)->bool)->P)`;
    ASSUME `ring_homomorphism (ring_localization (poly_ring (r:A ring)
      (s:V->bool)) (S:((V->num)->A)->bool),l2)
      (g2:(((V->num)->A)#((V->num)->A)->bool)->Q)`] THEN
  REPEAT DISCH_TAC THEN
  (let m1 = ASSUME `module (l1:P ring) (M:X group,sm:P->X->X)`
   and m2 = ASSUME `module (l2:Q ring) (N:Y group,sn:Q->Y->Y)` in
   ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL m1; MATCH_MP MODULE_MUL_SMUL m2;
                MATCH_MP MODULE_SMUL m1; MATCH_MP MODULE_SMUL m2]));;

let QH_LOCALIZATION_ONTO = prove
 (`!(R:P ring) (S:P->bool) (M0:B group#(P->B->B)) (l1:L ring) (M:X group)
    (sm:L->X->X) (g:(P#P->bool)->L) (nu:X->(B#P->bool)).
     ring_multsys R S /\ module R M0 /\ module l1 (M,sm) /\
     ring_homomorphism (ring_localization R S,l1) g /\
     (!z m. z IN ring_carrier (ring_localization R S) /\ m IN group_carrier M
            ==> SND(module_localization R S M0) z (nu m) = nu (sm (g z) m)) /\
     (!x. x IN group_carrier(FST M0)
          ==> ?m. m IN group_carrier M /\ module_fractionate R S M0 x = nu m)
     ==> !w. w IN group_carrier(FST(module_localization R S M0))
             ==> ?m. m IN group_carrier M /\ w = nu m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `a:P`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_SPLIT] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:X` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_localequiv (R:P ring) S (ring_1 R,a) IN
    ring_carrier (ring_localization R S)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_LOCALEQUIV_IN_CARRIER THEN ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  EXISTS_TAC
   `(sm:L->X->X) ((g:(P#P->bool)->L) (ring_localequiv R S (ring_1 R,a))) m`
     THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_SMUL; RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SIMP_TAC[]]);;

let QH_LOCALIZATION_SEMILINEAR_EQ = prove
 (`!(R:P ring) (S:P->bool) (M0:B group#(P->B->B)) (l2:Q ring) (N:Y group)
    (sn:Q->Y->Y) (psi:(P#P->bool)->Q) (chiL:Q->(P#P->bool))
    (nu:(B#P->bool)->Y) (F:Y->(B#P->bool)) A.
     ring_multsys R S /\ module R M0 /\ module l2 (N,sn) /\
     ring_homomorphism (ring_localization R S,l2) psi /\
     ring_homomorphism (l2,ring_localization R S) chiL /\
     (!m. m IN group_carrier(FST(module_localization R S M0))
          ==> nu m IN group_carrier N) /\
     (!z m. z IN ring_carrier(ring_localization R S) /\
            m IN group_carrier(FST(module_localization R S M0))
            ==> nu (SND(module_localization R S M0) z m) =
                sn (psi z) (nu m)) /\
     (!n. n IN group_carrier N
          ==> F n IN group_carrier(FST(module_localization R S M0))) /\
     (!w n. w IN ring_carrier l2 /\ n IN group_carrier N
            ==> F (sn w n) = SND(module_localization R S M0) (chiL w) (F n))
              /\
     (!z m. z IN ring_carrier(ring_localization R S) /\
            m IN group_carrier(FST(module_localization R S M0))
            ==> SND(module_localization R S M0) (chiL (psi z)) m =
                SND(module_localization R S M0) z m) /\
     A IN ring_carrier(ring_localization R S) /\
     (!x. x IN group_carrier(FST M0)
          ==> F (nu (module_fractionate R S M0 x)) =
              SND(module_localization R S M0) A (module_fractionate R S M0 x))
     ==> !w. w IN group_carrier(FST(module_localization R S M0))
             ==> F (nu w) = SND(module_localization R S M0) A w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module (ring_localization R S)
     (FST(module_localization (R:P ring) S (M0:B group#(P->B->B))),
      SND(module_localization R S M0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[PAIR] THEN MATCH_MP_TAC MODULE_MODULE_LOCALIZATION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `a:P`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_SPLIT] THEN
  SUBGOAL_THEN
   `ring_localequiv (R:P ring) S (ring_1 R,a) IN
    ring_carrier (ring_localization R S)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_LOCALEQUIV_IN_CARRIER THEN ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_fractionate R S (M0:B group#(P->B->B)) x IN
    group_carrier(FST(module_localization R S M0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_FRACTIONATE_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:(P#P->bool)->Q) (ring_localequiv R S (ring_1 R,a)) IN
    ring_carrier l2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(module_localization R S M0) A
     (module_fractionate R S (M0:B group#(P->B->B)) x) IN
    group_carrier(FST(module_localization R S M0))`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  (let mm = MATCH_MP MODULE_MUL_SMUL (ASSUME
     `module (ring_localization R S)
       (FST(module_localization (R:P ring) S (M0:B group#(P->B->B))),
        SND(module_localization R S M0))`) in
   ASM_SIMP_TAC[GSYM mm; RING_MUL_SYM]));;

let QH_BIJECTIVE_FROM_SECTION = prove
 (`!(l1:L ring) (M:X group) (sm:L->X->X) (N:Y group) (F:Y->X) (nu:X->Y) A.
     module l1 (M,sm) /\ ring_unit l1 A /\
     (!m. m IN group_carrier M ==> nu m IN group_carrier N) /\
     (!n. n IN group_carrier N ==> F n IN group_carrier M) /\
     (!n. n IN group_carrier N ==> ?m. m IN group_carrier M /\ n = nu m) /\
     (!m. m IN group_carrier M ==> F (nu m) = sm A m)
     ==> IMAGE F (group_carrier N) = group_carrier M /\
         (!x y. x IN group_carrier N /\ y IN group_carrier N /\ F x = F y
                ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(A:L) IN ring_carrier l1 /\ ring_inv l1 (A:L) IN
    ring_carrier l1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier M
        ==> (sm:L->X->X) A (sm (ring_inv l1 A) m) = m /\
            sm (ring_inv l1 A) (sm A m) = m`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    (let m1 = ASSUME `module (l1:L ring) (M:X group,sm:L->X->X)` in
     ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL m1); RING_MUL_RINV;
                  RING_MUL_LINV; MATCH_MP MODULE_1_SMUL m1]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `m:X` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `(nu:X->Y) ((sm:L->X->X) (ring_inv l1 (A:L))
        m)` THEN
      (let m1 = ASSUME `module (l1:L ring) (M:X group,sm:L->X->X)` in
       ASM_SIMP_TAC[MATCH_MP MODULE_SMUL m1])];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n1:Y`; `n2:Y`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?m1 m2. m1 IN group_carrier M /\ m2 IN group_carrier M /\
            n1 = (nu:X->Y) m1 /\ n2 = nu m2`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(sm:L->X->X) (ring_inv l1 A) (sm A m1) = sm (ring_inv l1 A) (sm A m2)`
  MP_TAC THENL
   [AP_TERM_TAC THEN ASM_MESON_TAC[]; ASM_SIMP_TAC[]]);;

let QH_COMPANION_ACT_SUM = prove
 (`!(l:L ring) (M:X group) (sm:L->X->X) A B t cc del.
     module l (M,sm) /\ A IN ring_carrier l /\ B IN ring_carrier l /\
     t IN ring_carrier l /\ cc IN ring_carrier l /\
     ring_unit l A /\ ring_unit l del /\
     (!m. m IN group_carrier M ==> sm (ring_add l A B) m = sm t m) /\
     (!m. m IN group_carrier M
          ==> sm (ring_mul l A B) m = sm (ring_mul l cc (ring_inv l del)) m)
     ==> !m. m IN group_carrier M
             ==> sm (ring_add l A (ring_div l cc (ring_mul l del A))) m =
                 sm t m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o
    check (can (find_term ((=) `ring_mul l (A:L) B`)) o concl)) THEN
  X_GEN_TAC `m:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(del:L) IN ring_carrier l /\ ring_inv l (del:L) IN ring_carrier l /\
    ring_inv l (A:L) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(sm:L->X->X) (ring_inv l A) m IN group_carrier M`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(sm:L->X->X) (ring_div l cc (ring_mul l del A)) m = sm B m`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(sm:L->X->X) (ring_mul l cc (ring_inv l del)) (sm (ring_inv l A) m)`
       THEN
    CONJ_TAC THENL
     [REPEAT(FIRST_X_ASSUM(fun th ->
        if is_forall(concl th) then ALL_TAC else NO_TAC)) THEN
      (let m1 = ASSUME `module (l:L ring) (M:X group,sm:L->X->X)` in
       ASM_SIMP_TAC[ring_div; RING_INV_MUL; RING_MUL; RING_INV;
                    MATCH_MP MODULE_MUL_SMUL m1; MATCH_MP MODULE_SMUL m1]);
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_mul l (A:L) B = ring_mul l B A` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(sm:L->X->X) (ring_mul l B (ring_mul l A (ring_inv l A))) m` THEN
    CONJ_TAC THENL
     [REPEAT(FIRST_X_ASSUM(fun th ->
        if is_forall(concl th) then ALL_TAC else NO_TAC)) THEN
      (let m1 = ASSUME `module (l:L ring) (M:X group,sm:L->X->X)` in
       ASM_SIMP_TAC[RING_MUL; MATCH_MP MODULE_MUL_SMUL m1;
                    MATCH_MP MODULE_SMUL m1]);
      ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_RID]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(sm:L->X->X) (ring_add l A B) m` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN `ring_div l cc (ring_mul l del (A:L)) IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_div; RING_INV; RING_MUL; RING_UNIT_MUL]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) then ALL_TAC else NO_TAC)) THEN
  (let m1 = ASSUME `module (l:L ring) (M:X group,sm:L->X->X)` in
   ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL m1]));;

let QH_LOCAL_MODULE_QUADRATIC_ROOT_ANY = prove
 (`!(r:A ring) (m:A->bool) (l:L ring) (M:C group) (act:L->C->C) (sc:A->L)
    t n x y.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        ring_homomorphism (r,l) sc /\ local_ring l /\ module l (M,act) /\
        finitely_generated_module r (M,\a. act (sc a)) /\
        t IN ring_carrier l /\ n IN ring_carrier l /\
        x IN ring_carrier l /\ y IN ring_carrier l /\
        ~ring_unit l (ring_sub l t (ring_add l x y)) /\
        ~ring_unit l (ring_sub l n (ring_mul l x y)) /\
        ring_unit l (ring_sub l x y)
        ==> ?a b. a IN ring_carrier l /\ b IN ring_carrier l /\
                  ~ring_unit l (ring_sub l a x) /\
                  ~ring_unit l (ring_sub l b y) /\
                  !z. z IN group_carrier M
                      ==> act (ring_add l a b) z = act t z /\
                          act (ring_mul l a b) z = act n z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `trivial_group (M:C group)` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `l:L ring`; `M:C group`;
                   `act:L->C->C`; `sc:A->L`; `t:L`; `n:L`; `x:L`; `y:L`]
      QH_LOCAL_MODULE_QUADRATIC_ROOT) THEN
    ASM_REWRITE_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TRIVIAL_GROUP]) THEN
  EXISTS_TAC `x:L` THEN EXISTS_TAC `y:L` THEN
  ASM_SIMP_TAC[RING_SUB_REFL; RING_UNIT_0; LOCAL_IMP_NONTRIVIAL_RING] THEN
  X_GEN_TAC `z:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `z = group_id (M:C group)` SUBST1_TAC THENL
   [ASM_SMT_TAC[GROUP_ID; IN_SING]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL;
    MATCH_MP MODULE_SMUL_ID
     (ASSUME `module (l:L ring) (M:C group,act:L->C->C)`)]);;

let QH_COMPANION_CHI_PSI_H0 = prove
 (`!(l1:P ring) (l2:Q ring) (psi:P->Q) (chiL:Q->P) (M:X group) (sm:P->X->X)
    U cP dH B t.
     module l1 (M,sm) /\ ring_homomorphism (l1,l2) psi /\
     ring_homomorphism (l2,l1) chiL /\
     cP IN ring_carrier l2 /\ ring_unit l2 U /\ ring_unit l2 dH /\
     B IN ring_carrier l1 /\ t IN ring_carrier l1 /\
     psi t = ring_add l2 U (ring_div l2 cP (ring_mul l2 dH U)) /\
     (!m. m IN group_carrier M
          ==> sm (ring_add l1 (chiL U) B) m = sm t m) /\
     (!m. m IN group_carrier M
          ==> sm (ring_mul l1 (chiL U) B) m =
              sm (ring_mul l1 (chiL cP) (ring_inv l1 (chiL dH))) m)
     ==> !m. m IN group_carrier M ==> sm (chiL (psi t)) m = sm t m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(U:Q) IN ring_carrier l2 /\ (dH:Q) IN ring_carrier l2`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l2 (ring_mul l2 (dH:Q) U)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l2 (dH:Q) U IN ring_carrier l2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l2 (ring_mul l2 (dH:Q) U) IN ring_carrier l2`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l2 (cP:Q) (ring_inv l2 (ring_mul l2 dH U)) IN ring_carrier l2`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_div l2 (cP:Q) (ring_mul l2 dH U) IN ring_carrier l2`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ring_div]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(chiL:Q->P) (psi (t:P)) =
    ring_add l1 (chiL U)
     (ring_div l1 (chiL cP) (ring_mul l1 (chiL dH) (chiL U)))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l2:Q ring`; `l1:P ring`; `chiL:Q->P`]
      RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`l2:Q ring`; `l1:P ring`; `chiL:Q->P`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`l2:Q ring`; `l1:P ring`; `chiL:Q->P`]
      RING_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[ring_div; RING_INV; RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC QH_COMPANION_ACT_SUM THEN EXISTS_TAC `B:P` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_HOMOMORPHIC_IMAGE]);;

let QH_COMPANION_LIN_TAC =
  SUBGOAL_THEN `!z w. z IN ring_carrier(ring_localization (poly_ring (r:A
    ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))) /\ w IN
    group_carrier(FST(module_localization (poly_ring (r:A ring)
    (gens:H->bool)) (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module
    (r:A ring) (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B))))
     ==> (nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))
       (SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
       (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
       (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B))) z w) =
       SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
       (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
       (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
       (opp:H->B#B->B#B)))
       ((psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
       (H->num)->A)->bool)) z)
       ((nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) w)`
       ASSUME_TAC THENL
   [MP_TAC(ASSUME `module_homomorphism (ring_localization (poly_ring (r:A
     ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)))
      (module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (V:B group,e:A->B->B) (gens:H->bool)
        (opv:H->B->B)),(FST(module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SP:(((H->num)->A)->bool))
        (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
        group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B))),\z.
        SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
        (opp:H->B#B->B#B)))
        ((psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool)) z)))
        (nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`) THEN
    SUBST1_TAC(SYM(ISPEC `module_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B))` PAIR)) THEN
    REWRITE_TAC[module_homomorphism; FST; SND] THEN BETA_TAC THEN MESON_TAC[];
    ALL_TAC];;

let QH_COMPANION_DROP_TAC =
  let chiL =
    `(chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
    (H->num)->A)->bool))` and psi =
    `(psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
    (H->num)->A)->bool))` in
  let bad t = can (find_term (fun u -> match u with
      Comb(f,Comb(p,x)) -> f = chiL && p = psi && is_comb x | _ -> false)) t
        in
  REPEAT(FIRST_X_ASSUM(fun th -> if bad (concl th) then ALL_TAC else
    NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* For V finitely generated over a complete noetherian local ring r with     *)
(* residue field k, commuting operators opv on V, and opp on V x V that is   *)
(* diagonal off h0 and the companion (x,y) |-> (opv h0 x + c y, -D^-1 x) at  *)
(* h0 (D = opv d invertible), with eigenvalues thp h0 = al, thv h0 = al+be,  *)
(* al be thv(d) = alg c, alg c <> 0, al <> be: the module ML of (V x V,opp)  *)
(* at thp is isomorphic to ML of (V,opv) at thv, compatibly off h0.          *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_ML_EQUIV_PROD_OF_COMPANION =
  prove
   (`!r (V:B group) (e:A->B->B) (k:K ring) (alg:A->K) m (gens:H->bool) h0
     opv thv opp thp c d Dinv al be.
      noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
      adically_complete r m /\
      module r (V,e) /\ finitely_generated_module r (V,e) /\
      field k /\ ring_homomorphism (r,k) alg /\
      IMAGE alg (ring_carrier r) = ring_carrier k /\
      (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
      (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
                ==> opv h (opv h' x) = opv h' (opv h x)) /\
      (!h. h IN gens ==> thv h IN ring_carrier k) /\
      (!h. h IN gens
           ==> module_homomorphism r
                (prod_module (V,e) (V,e),prod_module (V,e) (V,e)) (opp h)) /\
      (!h h' z. h IN gens /\ h' IN gens /\ z IN group_carrier(prod_group V V)
                ==> opp h (opp h' z) = opp h' (opp h z)) /\
      (!h. h IN gens ==> thp h IN ring_carrier k) /\
      h0 IN gens /\
      (!g. g IN gens /\ ~(g = h0) ==> thp g = thv g) /\
      c IN ring_carrier r /\ d IN gens /\ ~(d = h0) /\
      module_homomorphism r ((V,e),(V,e)) Dinv /\
      (!x. x IN group_carrier V ==> opv d (Dinv x) = x /\ Dinv (opv d x) = x) /\
      (!g x y. g IN gens /\ ~(g = h0) /\
               x IN group_carrier V /\ y IN group_carrier V
               ==> opp g (x,y) = (opv g x,opv g y)) /\
      (!x y. x IN group_carrier V /\ y IN group_carrier V
             ==> opp h0 (x,y) =
                 (group_mul V (opv h0 x) (e c y),group_inv V (Dinv x))) /\
      al IN ring_carrier k /\ be IN ring_carrier k /\
      thp h0 = al /\ thv h0 = ring_add k al be /\
      ring_mul k (ring_mul k al be) (thv d) = alg c /\
      ~(alg c = ring_0 k) /\ ~(al = be)
      ==> ?f. module_isomorphism r
               ((FST(cohcarrier_heckedata_ml r (prod_module (V,e) (V,e))
                      gens opp k alg thp),
                 \a. SND(cohcarrier_heckedata_ml r (prod_module (V,e) (V,e))
                          gens opp k alg thp)
                       (ring_fractionate (poly_ring r gens)
                         (ring_carrier(poly_ring r gens) DIFF
                          cohcarrier_heckedata_mtheta r gens k alg thp)
                         (poly_const r a))),
                (FST(cohcarrier_heckedata_ml r (V,e) gens opv k alg thv),
                 \a. SND(cohcarrier_heckedata_ml r (V,e) gens opv k alg thv)
                       (ring_fractionate (poly_ring r gens)
                         (ring_carrier(poly_ring r gens) DIFF
                          cohcarrier_heckedata_mtheta r gens k alg thv)
                         (poly_const r a)))) f /\
              !g x. g IN gens /\ ~(g = h0) /\
                    x IN group_carrier(FST(cohcarrier_heckedata_ml r
                           (prod_module (V,e) (V,e)) gens opp k alg thp))
                    ==> f (SND(cohcarrier_heckedata_ml r
                                (prod_module (V,e) (V,e)) gens opp k alg thp)
                            (ring_fractionate (poly_ring r gens)
                              (ring_carrier(poly_ring r gens) DIFF
                               cohcarrier_heckedata_mtheta r gens k alg thp)
                              (poly_var r g)) x) =
                        SND(cohcarrier_heckedata_ml r (V,e) gens opv k alg thv)
                         (ring_fractionate (poly_ring r gens)
                           (ring_carrier(poly_ring r gens) DIFF
                            cohcarrier_heckedata_mtheta r gens k alg thv)
                           (poly_var r g)) (f x)`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
                   `opv:H->B->B`; `k:K ring`; `alg:A->K`; `thv:H->K`;
                     `m:A->bool`]
      COHCARRIER_HECKEDATA_ML_FINITE_FREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[cohcarrier_heckedata_ml] THEN DISCH_TAC THEN
    REWRITE_TAC[cohcarrier_heckedata_ml] THEN
    ABBREV_TAC `SV = ring_carrier(poly_ring (r:A ring) (gens:H->bool)) DIFF
      cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) (thv:H->K)` THEN
    ABBREV_TAC `SP = ring_carrier(poly_ring (r:A ring) (gens:H->bool)) DIFF
      cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) (thp:H->K)`) THEN
    (SUBGOAL_THEN `ring_multsys (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) /\ ring_multsys (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["SV"; "SP"] THEN CONJ_TAC THEN
      MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
      MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (poly_ring (r:A ring) (gens:H->bool),k:K
      ring) (poly_extend (r:A ring,k:K ring) (alg:A->K) (thv:H->K)) /\
                  ring_homomorphism (poly_ring (r:A ring) (gens:H->bool),k:K
                    ring) (poly_extend (r:A ring,k:K ring) (alg:A->K)
                    (thp:H->K))` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier (poly_ring (r:A ring) (gens:H->bool)) DIFF
      ring_kernel (poly_ring (r:A ring) (gens:H->bool),k:K ring) (poly_extend
      (r:A ring,k:K ring) (alg:A->K) (thv:H->K)) = (SV:(((H->num)->A)->bool)) /\
                  ring_carrier (poly_ring (r:A ring) (gens:H->bool)) DIFF
                    ring_kernel (poly_ring (r:A ring) (gens:H->bool),k:K ring)
                    (poly_extend (r:A ring,k:K ring) (alg:A->K) (thp:H->K)) =
                    (SP:(((H->num)->A)->bool))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["SV"; "SP"] THEN
      REWRITE_TAC[cohcarrier_heckedata_mtheta]; ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`; `k:K ring`;
      `poly_extend (r:A ring,k:K ring) (alg:A->K) (thv:H->K)`]
      QH_LOCALIZATION_KERNEL_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `tv:(((H->num)->A)#((H->num)->A)->bool)->K`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`; `k:K ring`;
      `poly_extend (r:A ring,k:K ring) (alg:A->K) (thp:H->K)`]
      QH_LOCALIZATION_KERNEL_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `tp:(((H->num)->A)#((H->num)->A)->bool)->K`
      STRIP_ASSUME_TAC)) THEN
    (MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `alg:A->K`; `gens:H->bool`; `h0:H`;
      `thv:H->K`; `thp:H->K`; `c:A`; `d:H`; `al:K`; `be:K`;
        `(SV:(((H->num)->A)->bool))`; `(SP:(((H->num)->A)->bool))`]
      QH_COMPANION_PSI) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
      (H->num)->A)->bool)` STRIP_ASSUME_TAC)) THEN
    (SUBGOAL_THEN `!a. a IN ring_carrier r ==>
       poly_const (r:A ring) a IN ring_carrier (poly_ring (r:A ring)
         (gens:H->bool))` ASSUME_TAC THENL
     [MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_POLY_CONST];
      ALL_TAC] THEN
    SUBGOAL_THEN `!g. g IN gens ==>
       poly_var (r:A ring) (g:H) IN ring_carrier (poly_ring (r:A ring)
         (gens:H->bool))` ASSUME_TAC THENL
     [SIMP_TAC[POLY_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier (poly_ring (r:A ring) (gens:H->bool))
      ==> ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) x IN ring_carrier (ring_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (gens:H->bool)` THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier (poly_ring (r:A ring) (gens:H->bool))
      ==> ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SP:(((H->num)->A)->bool)) x IN ring_carrier (ring_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (gens:H->bool)` THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a. a IN ring_carrier r ==>
       (tv:(((H->num)->A)#((H->num)->A)->bool)->K) (ring_fractionate
         (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
         (poly_const r a)) = (alg:A->K) a` ASSUME_TAC THENL
     [ASM_SIMP_TAC[POLY_EXTEND_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN `!g. g IN gens ==>
      (tv:(((H->num)->A)#((H->num)->A)->bool)->K) (ring_fractionate (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r g)) =
      (thv:H->K) g`
    ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_EXTEND_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `!a. a IN ring_carrier r ==>
       (tp:(((H->num)->A)#((H->num)->A)->bool)->K) (ring_fractionate
         (poly_ring (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))
         (poly_const r a)) = (alg:A->K) a` ASSUME_TAC THENL
     [ASM_SIMP_TAC[POLY_EXTEND_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN `!g. g IN gens ==>
      (tp:(((H->num)->A)#((H->num)->A)->bool)->K) (ring_fractionate (poly_ring
      (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool)) (poly_var r g)) =
      (thp:H->K) g`
    ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_EXTEND_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `(thv:H->K) d IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(thp:H->K) d = thv d` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((al:K) = ring_0 k) /\ ~((thv:H->K) d = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((alg:A->K) c = ring_0 k)` THEN
      UNDISCH_TAC `ring_mul k (ring_mul k al be) ((thv:H->K) d) = (alg:A->K)
        c` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_CASES_TAC `(al:K) = ring_0 k` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL; RING_0] THEN
      ASM_CASES_TAC `(thv:H->K) d = ring_0 k` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r
      (d:H)))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool))) (ring_fractionate (poly_ring
      (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool)) (poly_var r
      (d:H)))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool))) (ring_fractionate (poly_ring
      (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool)) (poly_var r
      (h0:H)))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `?a1 b1. a1 IN ring_carrier r /\ b1 IN ring_carrier r /\
                   (alg:A->K) a1 = al /\ alg b1 = be` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (alg:A->K) (ring_carrier r) = ring_carrier k` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(fun th -> MP_TAC(SPEC `al:K` th) THEN MP_TAC(SPEC `be:K` th))
        THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `module (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool))) (module_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B)))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
                     `opv:H->B->B`; `k:K ring`; `alg:A->K`; `thv:H->K`]
        MODULE_COHCARRIER_HECKEDATA_ML) THEN
      ASM_REWRITE_TAC[cohcarrier_heckedata_ml]; ALL_TAC]) THEN
    (SUBGOAL_THEN `module (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool))) (FST(module_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B))),SND(module_localization (poly_ring (r:A
      ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B))))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[PAIR]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_homomorphism (r:A ring,ring_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))) (ring_fractionate
      (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)) o
      poly_const r)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `poly_ring (r:A
       ring) (gens:H->bool)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_FRACTIONATE];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (poly_var r (h0:H)) IN ring_carrier
      (ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (poly_const r (c:A)) IN ring_carrier
      (ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (poly_var r (d:H)) IN ring_carrier
      (ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (poly_const r (a1:A)) IN ring_carrier
      (ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (poly_const r (b1:A)) IN ring_carrier
      (ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_inv (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r
      (d:H))) IN ring_carrier (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_mul (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_const r
      (c:A)))
       (ring_inv (ring_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A ring)
         (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r (d:H)))) IN
         ring_carrier (ring_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC]) THEN
    (SUBGOAL_THEN `(tv:(((H->num)->A)#((H->num)->A)->bool)->K) (ring_inv
      (ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r (d:H)))) =
                  ring_inv k ((thv:H->K) d)` ASSUME_TAC THENL
     [MP_TAC(SPEC `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
       (SV:(((H->num)->A)->bool)) (poly_var r (d:H))` (MATCH_MP
       RING_HOMOMORPHISM_INV
        (ASSUME `ring_homomorphism (ring_localization (poly_ring (r:A ring)
          (gens:H->bool)) (SV:(((H->num)->A)->bool)),k:K ring)
          (tv:(((H->num)->A)#((H->num)->A)->bool)->K)`))) THEN
      ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_mul k ((alg:A->K) c) (ring_inv k ((thv:H->K) d)) =
                  ring_mul k al be` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_mul k (ring_mul k al be) ((thv:H->K) d) = (alg:A->K)
       c` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL; RING_INV; RING_MUL_RINV;
                   FIELD_UNIT; RING_MUL_RID];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `~ring_unit (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool))) (ring_sub (ring_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)))
      (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (poly_var r (h0:H)))
        (ring_add (ring_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A ring)
          (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_const r (a1:A)))
          (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)) (poly_const r (b1:A)))))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_SUB_REFL;
        MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME `ring_homomorphism
          (ring_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)),k:K ring)
          (tv:(((H->num)->A)#((H->num)->A)->bool)->K)`);
        MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME `ring_homomorphism
          (ring_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)),k:K ring)
          (tv:(((H->num)->A)#((H->num)->A)->bool)->K)`)];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `~ring_unit (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool))) (ring_sub (ring_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)))
        (ring_mul (ring_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A ring)
          (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_const r (c:A)))
          (ring_inv (ring_localization (poly_ring (r:A ring) (gens:H->bool))
            (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A
            ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r
            (d:H)))))
        (ring_mul (ring_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A ring)
          (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_const r (a1:A)))
          (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)) (poly_const r (b1:A)))))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_SUB_REFL;
        MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME `ring_homomorphism
          (ring_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)),k:K ring)
          (tv:(((H->num)->A)#((H->num)->A)->bool)->K)`);
        MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME `ring_homomorphism
          (ring_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)),k:K ring)
          (tv:(((H->num)->A)#((H->num)->A)->bool)->K)`)];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_unit (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool))) (ring_sub (ring_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)))
      (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (poly_const r (a1:A)))
        (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)) (poly_const r (b1:A))))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0;
        MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME `ring_homomorphism
          (ring_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)),k:K ring)
          (tv:(((H->num)->A)#((H->num)->A)->bool)->K)`)];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ring_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))`;
      `FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring) (V:B
      group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))`;
      `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring) (V:B
      group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))`;
       `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) o poly_const (r:A ring)`;
         `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (poly_var r (h0:H))`;
       `ring_mul (ring_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A ring)
         (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_const r (c:A)))
          (ring_inv (ring_localization (poly_ring (r:A ring) (gens:H->bool))
            (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A
            ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r
            (d:H))))`;
       `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (poly_const r (a1:A))`; `ring_fractionate
         (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
         (poly_const r (b1:A))`]
      QH_LOCAL_MODULE_QUADRATIC_ROOT_ANY) THEN
    REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[]) THEN
    (SUBGOAL_THEN `local_ring (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool)))` ASSUME_TAC THENL
     [EXPAND_TAC "SV" THEN MATCH_MP_TAC LOCAL_RING_LOCALIZATION THEN
      FIRST [MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME;
             MATCH_MP_TAC PRIME_IDEAL_RING_KERNEL] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:(((H->num)->A)#((H->num)->A)->bool)`
      (X_CHOOSE_THEN `B:(((H->num)->A)#((H->num)->A)->bool)`
      STRIP_ASSUME_TAC))) THEN
    (SUBGOAL_THEN `!w. w IN group_carrier(FST(module_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B)))) ==>
       SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B))) (ring_add
         (ring_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool))) (A:(((H->num)->A)#((H->num)->A)->bool))
         (B:(((H->num)->A)#((H->num)->A)->bool))) w =
       SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))
         (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (poly_var r (h0:H))) w` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!w. w IN group_carrier(FST(module_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B)))) ==>
       SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B))) (ring_mul
         (ring_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool))) (A:(((H->num)->A)#((H->num)->A)->bool))
         (B:(((H->num)->A)#((H->num)->A)->bool))) w =
       SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B))) (ring_mul
         (ring_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A ring)
         (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_const r (c:A)))
          (ring_inv (ring_localization (poly_ring (r:A ring) (gens:H->bool))
            (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A
            ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r
            (d:H))))) w` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(tv:(((H->num)->A)#((H->num)->A)->bool)->K)
      (A:(((H->num)->A)#((H->num)->A)->bool)) IN ring_carrier k` ASSUME_TAC
      THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
       `ring_localization (poly_ring (r:A ring) (gens:H->bool))
       (SV:(((H->num)->A)->bool))` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(tv:(((H->num)->A)#((H->num)->A)->bool)->K)
      (B:(((H->num)->A)#((H->num)->A)->bool)) IN ring_carrier k` ASSUME_TAC
      THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
       `ring_localization (poly_ring (r:A ring) (gens:H->bool))
       (SV:(((H->num)->A)->bool))` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(tv:(((H->num)->A)#((H->num)->A)->bool)->K)
      (A:(((H->num)->A)#((H->num)->A)->bool)) = al /\
      (tv:(((H->num)->A)#((H->num)->A)->bool)->K)
      (B:(((H->num)->A)#((H->num)->A)->bool)) = be` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~ring_unit (ring_localization (poly_ring (r:A ring)
       (gens:H->bool)) (SV:(((H->num)->A)->bool))) (ring_sub
       (ring_localization (poly_ring (r:A ring) (gens:H->bool))
       (SV:(((H->num)->A)->bool))) (A:(((H->num)->A)#((H->num)->A)->bool))
       (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
       (SV:(((H->num)->A)->bool)) (poly_const r (a1:A))))` THEN
      UNDISCH_TAC `~ring_unit (ring_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SV:(((H->num)->A)->bool))) (ring_sub
        (ring_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool))) (B:(((H->num)->A)#((H->num)->A)->bool))
        (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (poly_const r (b1:A))))` THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0;
        MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME `ring_homomorphism
          (ring_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)),k:K ring)
          (tv:(((H->num)->A)#((H->num)->A)->bool)->K)`)];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `alg:A->K`; `gens:H->bool`; `h0:H`;
      `thv:H->K`; `thp:H->K`; `al:K`; `(SV:(((H->num)->A)->bool))`;
        `(SP:(((H->num)->A)->bool))`;
        `(tv:(((H->num)->A)#((H->num)->A)->bool)->K)`;
        `(A:(((H->num)->A)#((H->num)->A)->bool))`]
      QH_COMPANION_CHI) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
      (H->num)->A)->bool)` STRIP_ASSUME_TAC)) THEN
    (SUBGOAL_THEN
     `module r (prod_module (V:B group,e:A->B->B) (V,e)) /\
      FST(prod_module (V,e) (V,e)) = prod_group V V /\
      (!a x y. SND(prod_module (V,e) (V,e)) a (x,y) = (e a x,e a y))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_PROD_MODULE] THEN REWRITE_TAC[prod_module] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `module (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool))) (module_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
      group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B)))` ASSUME_TAC
      THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(prod_module (V:B group,e:A->B->B) (V,e))`;
                     `SND(prod_module (V:B group,e:A->B->B) (V,e))`;
                     `gens:H->bool`; `opp:H->B#B->B#B`; `k:K ring`; `alg:A->K`;
                     `thp:H->K`] MODULE_COHCARRIER_HECKEDATA_ML) THEN
      REWRITE_TAC[cohcarrier_heckedata_ml] THEN REWRITE_TAC[PAIR] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `module (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool))) (FST(module_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
      group,e:A->B->B) (V,e)) (gens:H->bool)
      (opp:H->B#B->B#B))),SND(module_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module
      (r:A ring) (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
      (opp:H->B#B->B#B))))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN group_carrier V ==> (Dinv:B->B) x IN group_carrier V`
    ASSUME_TAC THENL
     [UNDISCH_TAC `module_homomorphism r ((V:B group,e:A->B->B),(V,e))
       (Dinv:B->B)` THEN
      REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN group_carrier V ==> (opv:H->B->B) d ((Dinv:B->B) x)
      = x`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN group_carrier V ==>
       (Dinv:B->B) x IN group_carrier V /\ (opv:H->B->B) d (Dinv x) = x`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `k:K ring`;
      `alg:A->K`;
      `gens:H->bool`; `h0:H`; `opv:H->B->B`; `thv:H->K`; `opp:H->B#B->B#B`;
      `thp:H->K`; `c:A`; `d:H`; `Dinv:B->B`; `(SV:(((H->num)->A)->bool))`;
        `(SP:(((H->num)->A)->bool))`;
        `(psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool))`]
      QH_COMPANION_NU) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)`
      (X_CHOOSE_THEN
        `nu2:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)`
        STRIP_ASSUME_TAC))) THEN
    (MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `k:K ring`;
      `alg:A->K`;
      `gens:H->bool`; `h0:H`; `opv:H->B->B`; `thv:H->K`; `opp:H->B#B->B#B`;
      `thp:H->K`; `c:A`; `d:H`; `Dinv:B->B`; `(SV:(((H->num)->A)->bool))`;
        `(SP:(((H->num)->A)->bool))`;
        `(psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool))`;
        `(nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`;
      `(nu2:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`]
        QH_COMPANION_U_NU) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `k:K ring`;
      `alg:A->K`;
      `gens:H->bool`; `h0:H`; `opv:H->B->B`; `thv:H->K`; `opp:H->B#B->B#B`;
      `thp:H->K`; `c:A`; `d:H`; `Dinv:B->B`; `(SV:(((H->num)->A)->bool))`;
        `(SP:(((H->num)->A)->bool))`;
        `(chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool))`; `(A:(((H->num)->A)#((H->num)->A)->bool))`;
      `(B:(((H->num)->A)#((H->num)->A)->bool))`] QH_COMPANION_FMAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `Fm:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool)`
      STRIP_ASSUME_TAC)) THEN
    (SUBGOAL_THEN `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SP:(((H->num)->A)->bool)) (poly_var r (h0:H)) IN ring_carrier
      (ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SP:(((H->num)->A)->bool)))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
      `(psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
      (H->num)->A)->bool)) (B:(((H->num)->A)#((H->num)->A)->bool)) IN
      ring_carrier (ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SP:(((H->num)->A)->bool)))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
       `ring_localization (poly_ring (r:A ring) (gens:H->bool))
       (SV:(((H->num)->A)->bool))` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `alg:A->K`; `gens:H->bool`; `h0:H`;
      `thv:H->K`; `thp:H->K`; `c:A`; `d:H`; `al:K`; `be:K`;
        `(SV:(((H->num)->A)->bool))`; `(SP:(((H->num)->A)->bool))`;
      `(psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool))`; `(tv:(((H->num)->A)#((H->num)->A)->bool)->K)`;
        `(tp:(((H->num)->A)#((H->num)->A)->bool)->K)`] QH_COMPANION_RESIDUE)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool))) (ring_sub (ring_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool)))
      (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SP:(((H->num)->A)->bool)) (poly_var r (h0:H)))
       ((psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
         (H->num)->A)->bool)) (B:(((H->num)->A)#((H->num)->A)->bool))))`
         ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0;
        MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME `ring_homomorphism
          (ring_localization (poly_ring (r:A ring) (gens:H->bool))
          (SP:(((H->num)->A)->bool)),k:K ring)
          (tp:(((H->num)->A)#((H->num)->A)->bool)->K)`)];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool))`; `ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool))`; `FST(module_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B)))`; `SND(module_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B)))`; `FST(module_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
      group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B)))`;
      `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
        (opp:H->B#B->B#B)))`;
        `(psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool))`;
        `(nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`;
        `(nu2:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`;
        `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SP:(((H->num)->A)->bool)) (poly_var r (h0:H))`;
      `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (poly_var r (h0:H))`; `ring_fractionate
        (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
        (poly_var r (d:H))`;
      `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (poly_const r (c:A))`;
        `(A:(((H->num)->A)#((H->num)->A)->bool))`;
        `(B:(((H->num)->A)#((H->num)->A)->bool))`] QH_COMPANION_U_NU1) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool))`; `ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool))`; `FST(module_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B)))`; `SND(module_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B)))`; `FST(module_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
      group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B)))`;
      `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
        (opp:H->B#B->B#B)))`;
        `(psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool))`;
        `(nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`;
        `(nu2:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`;
        `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SP:(((H->num)->A)->bool)) (poly_var r (h0:H))`;
      `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (poly_var r (h0:H))`; `ring_fractionate
        (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
        (poly_var r (d:H))`;
      `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (poly_const r (c:A))`;
        `(A:(((H->num)->A)#((H->num)->A)->bool))`;
        `(B:(((H->num)->A)#((H->num)->A)->bool))`] QH_COMPANION_NU_SWAP) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    (SUBGOAL_THEN `!w. w IN group_carrier(FST(module_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B)))) ==>
       (nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) w IN
         group_carrier(FST(module_localization (poly_ring (r:A ring)
         (gens:H->bool)) (SP:(((H->num)->A)->bool))
         (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
         group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B))))`
         ASSUME_TAC THENL
     [MP_TAC(ASSUME `module_homomorphism (ring_localization (poly_ring (r:A
       ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)))
        (module_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
          (V:B group,e:A->B->B) (gens:H->bool)
          (opv:H->B->B)),(FST(module_localization (poly_ring (r:A ring)
          (gens:H->bool)) (SP:(((H->num)->A)->bool))
          (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
          group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B))),\z.
          SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
          (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
          (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
          (opp:H->B#B->B#B)))
          ((psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
          (H->num)->A)->bool)) z)))
          (nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`) THEN
      SUBST1_TAC(SYM(ISPEC `module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SV:(((H->num)->A)->bool))
        (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
        (gens:H->bool) (opv:H->B->B))` PAIR)) THEN
      REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE; FST; SND] THEN SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!w w'. w IN group_carrier(FST(module_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B)))) /\
       w' IN group_carrier(FST(module_localization (poly_ring (r:A ring)
         (gens:H->bool)) (SV:(((H->num)->A)->bool))
         (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
         (gens:H->bool) (opv:H->B->B)))) ==>
       (nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) (group_mul
         (FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))) w w') =
       group_mul (FST(module_localization (poly_ring (r:A ring)
         (gens:H->bool)) (SP:(((H->num)->A)->bool))
         (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
         group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B))))
         ((nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) w)
         ((nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) w')`
         ASSUME_TAC THENL
     [MP_TAC(ASSUME `module_homomorphism (ring_localization (poly_ring (r:A
       ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)))
        (module_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
          (V:B group,e:A->B->B) (gens:H->bool)
          (opv:H->B->B)),(FST(module_localization (poly_ring (r:A ring)
          (gens:H->bool)) (SP:(((H->num)->A)->bool))
          (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
          group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B))),\z.
          SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
          (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
          (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
          (opp:H->B#B->B#B)))
          ((psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
          (H->num)->A)->bool)) z)))
          (nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`) THEN
      SUBST1_TAC(SYM(ISPEC `module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SV:(((H->num)->A)->bool))
        (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
        (gens:H->bool) (opv:H->B->B))` PAIR)) THEN
      REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE; FST; SND] THEN SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a w. a IN ring_carrier r /\ w IN
      group_carrier(FST(module_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module
      (r:A ring) (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))) ==>
       SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
         (opp:H->B#B->B#B))) (ring_fractionate (poly_ring (r:A ring)
         (gens:H->bool)) (SP:(((H->num)->A)->bool)) (poly_const r (a:A)))
         ((nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) w) =
       (nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))
         (SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))
         ((chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
         (H->num)->A)->bool)) (ring_fractionate (poly_ring (r:A ring)
         (gens:H->bool)) (SP:(((H->num)->A)->bool)) (poly_const r a))) w)`
         ASSUME_TAC THENL
     [QH_COMPANION_LIN_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
       ALL_TAC] THEN
    SUBGOAL_THEN `!i w. i IN gens /\ w IN
      group_carrier(FST(module_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module
      (r:A ring) (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))) ==>
       SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
         (opp:H->B#B->B#B))) (ring_fractionate (poly_ring (r:A ring)
         (gens:H->bool)) (SP:(((H->num)->A)->bool)) (poly_var r (i:H)))
         ((nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) w) =
       (nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))
         (SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))
         ((chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
         (H->num)->A)->bool)) (ring_fractionate (poly_ring (r:A ring)
         (gens:H->bool)) (SP:(((H->num)->A)->bool)) (poly_var r i))) w)`
         ASSUME_TAC THENL
     [QH_COMPANION_LIN_TAC THEN REPEAT STRIP_TAC THEN
       ASM_CASES_TAC `i:H = h0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:H->bool`; `(SP:(((H->num)->A)->bool))`;
      `ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool))`; `ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool))`;
      `FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))`;
        `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))`;
        `FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
        (opp:H->B#B->B#B)))`; `SND(module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SP:(((H->num)->A)->bool))
        (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
        group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B)))`;
        `(nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`;
        `(chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool))`;
      `I:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool)`] QH_INTERTWINE_LOCALIZED) THEN
    REWRITE_TAC[PAIR; I_THM; RING_HOMOMORPHISM_ID] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC) THEN
    (POP_ASSUM MP_TAC THEN REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID] THEN
    DISCH_TAC) THEN
    (SUBGOAL_THEN `FST(cohcarrier_heckedata_module (r:A ring) (prod_module
      (V:B group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B)) =
      prod_group (V:B group) V` ASSUME_TAC THENL
     [REWRITE_TAC[prod_module; cohcarrier_heckedata_module]; ALL_TAC] THEN
    SUBGOAL_THEN `module (poly_ring (r:A ring) (gens:H->bool))
      (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
      group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B))` ASSUME_TAC
      THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(prod_module (V:B group,e:A->B->B) (V,e))`;
                     `SND(prod_module (V:B group,e:A->B->B) (V,e))`;
                     `gens:H->bool`; `opp:H->B#B->B#B`]
        MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
      REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN group_carrier V ==>
       module_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)) x IN
         group_carrier(FST(module_localization (poly_ring (r:A ring)
         (gens:H->bool)) (SV:(((H->num)->A)->bool))
         (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
         (gens:H->bool) (opv:H->B->B))))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
                     `opv:H->B->B`; `k:K ring`; `alg:A->K`; `thv:H->K`;
                     `(SV:(((H->num)->A)->bool))`] QH_ML_LOC) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x y. x IN group_carrier(prod_group V V) /\
       y IN group_carrier(prod_group V V) ==>
       module_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
         (opp:H->B#B->B#B)) (group_mul (prod_group V V) x y) =
       group_mul (FST(module_localization (poly_ring (r:A ring)
         (gens:H->bool)) (SP:(((H->num)->A)->bool))
         (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
         group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B))))
         (module_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
         (opp:H->B#B->B#B)) x) (module_fractionate (poly_ring (r:A ring)
         (gens:H->bool)) (SP:(((H->num)->A)->bool))
         (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
         group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B)) y)`
         ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(prod_module (V:B group,e:A->B->B) (V,e))`;
                     `SND(prod_module (V:B group,e:A->B->B) (V,e))`;
                     `gens:H->bool`; `opp:H->B#B->B#B`; `k:K ring`; `alg:A->K`;
                     `thp:H->K`; `(SP:(((H->num)->A)->bool))`] QH_ML_LOC) THEN
      REWRITE_TAC[PAIR] THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r
      (d:H))) (B:(((H->num)->A)#((H->num)->A)->bool)) IN
       ring_carrier (ring_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `!x2. x2 IN group_carrier V ==>
       (nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))
         (SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B))) (ring_mul
         (ring_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A ring)
         (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r (d:H)))
         (B:(((H->num)->A)#((H->num)->A)->bool)))
         (module_fractionate (poly_ring (r:A ring) (gens:H->bool))
           (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
           (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)) x2)) =
           module_fractionate (poly_ring (r:A ring) (gens:H->bool))
           (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
           (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
           (opp:H->B#B->B#B)) (group_id V,x2)` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `module_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)) x2` (ASSUME `!m. m
        IN group_carrier(FST(module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SV:(((H->num)->A)->bool))
        (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
        (gens:H->bool) (opv:H->B->B)))) ==>
        (nu2:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) m =
          (nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))
          (SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
          (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))
          (ring_mul (ring_localization (poly_ring (r:A ring) (gens:H->bool))
            (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A
            ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r
            (d:H))) (B:(((H->num)->A)#((H->num)->A)->bool))) m)`)) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN group_carrier(FST(cohcarrier_heckedata_module (r:A
      ring) (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
      (opp:H->B#B->B#B))) ==>
       ?w. w IN group_carrier(FST(module_localization (poly_ring (r:A ring)
         (gens:H->bool)) (SV:(((H->num)->A)->bool))
         (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
         (gens:H->bool) (opv:H->B->B)))) /\ module_fractionate (poly_ring (r:A
         ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))
         (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
         group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B)) x =
         (nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)) w`
         ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN STRIP_TAC THEN
      EXISTS_TAC `group_mul (FST(module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SV:(((H->num)->A)->bool))
        (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
        (gens:H->bool) (opv:H->B->B)))) (module_fractionate (poly_ring (r:A
        ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
        (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
        (gens:H->bool) (opv:H->B->B)) x1)
        (SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
          (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B))) (ring_mul
          (ring_localization (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool))) (ring_fractionate (poly_ring (r:A ring)
          (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r (d:H)))
          (B:(((H->num)->A)#((H->num)->A)->bool))) (module_fractionate
          (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
          (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
          (gens:H->bool) (opv:H->B->B)) x2))` THEN
      SUBGOAL_THEN `SND(module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SV:(((H->num)->A)->bool))
        (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
        (gens:H->bool) (opv:H->B->B))) (ring_mul (ring_localization (poly_ring
        (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)))
        (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (poly_var r (d:H)))
        (B:(((H->num)->A)#((H->num)->A)->bool)))
        (module_fractionate (poly_ring (r:A ring) (gens:H->bool))
          (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
          (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)) x2) IN
          group_carrier(FST(module_localization (poly_ring (r:A ring)
          (gens:H->bool)) (SV:(((H->num)->A)->bool))
          (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
          (gens:H->bool) (opv:H->B->B))))` ASSUME_TAC THENL
       [MATCH_MP_TAC(MATCH_MP MODULE_SMUL
          (ASSUME `module (ring_localization (poly_ring (r:A ring)
            (gens:H->bool)) (SV:(((H->num)->A)->bool)))
            (FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
            (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
            (V:B group,e:A->B->B) (gens:H->bool)
            (opv:H->B->B))),SND(module_localization (poly_ring (r:A ring)
            (gens:H->bool)) (SV:(((H->num)->A)->bool))
            (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
            (gens:H->bool) (opv:H->B->B))))`)) THEN
        ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN `(x1:B,x2:B) = group_mul (prod_group V V) (x1,group_id V)
         (group_id V,x2)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[PROD_GROUP; GROUP_MUL_LID; GROUP_MUL_RID]; ALL_TAC] THEN
      ASM_SIMP_TAC[PROD_GROUP; IN_CROSS; GROUP_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`;
      `(SP:(((H->num)->A)->bool))`; `cohcarrier_heckedata_module (r:A ring)
      (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
      (opp:H->B#B->B#B)`; `ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool))`; `FST(module_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B)))`;
      `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))`;
        `(chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool))`;
        `(nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`]
        QH_LOCALIZATION_ONTO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    (SUBGOAL_THEN
      `(chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
      (H->num)->A)->bool)) (ring_fractionate (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool)) (poly_const r (c:A))) =
      ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (poly_const r c)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
      `(chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
      (H->num)->A)->bool)) (ring_fractionate (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool)) (poly_var r (d:H))) =
      ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (poly_var r d)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SP:(((H->num)->A)->bool)) (poly_const r (c:A)) IN ring_carrier
      (ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SP:(((H->num)->A)->bool)))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool)),ring_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool)))
      ((chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
      (H->num)->A)->bool)) o
      (psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
      (H->num)->A)->bool)))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
       `ring_localization (poly_ring (r:A ring) (gens:H->bool))
       (SP:(((H->num)->A)->bool))` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!a w. a IN ring_carrier r /\ w IN
      group_carrier(FST(module_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module
      (r:A ring) (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))) ==>
       SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))
         (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (poly_const r (a:A))) w =
       SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))
         ((chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
         (H->num)->A)->bool))
         ((psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
         (H->num)->A)->bool)) (ring_fractionate (poly_ring (r:A ring)
         (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_const r a)))) w`
         ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!i w. i IN gens /\ w IN
      group_carrier(FST(module_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module
      (r:A ring) (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))) ==>
       SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))
         (ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (poly_var r (i:H))) w =
       SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))
         ((chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
         (H->num)->A)->bool))
         ((psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
         (H->num)->A)->bool)) (ring_fractionate (poly_ring (r:A ring)
         (gens:H->bool)) (SV:(((H->num)->A)->bool)) (poly_var r i)))) w`
         ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_CASES_TAC `i:H = h0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        MP_TAC(ISPECL [`ring_localization (poly_ring (r:A ring)
          (gens:H->bool)) (SV:(((H->num)->A)->bool))`; `ring_localization
          (poly_ring (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))`;
          `(psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
          (H->num)->A)->bool))`;
          `(chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
          (H->num)->A)->bool))`; `FST(module_localization (poly_ring (r:A
          ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
          (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
          (gens:H->bool) (opv:H->B->B)))`;
          `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
            (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
            (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))`;
            `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
            (SP:(((H->num)->A)->bool)) (poly_var r (h0:H))`; `ring_fractionate
            (poly_ring (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))
            (poly_const r (c:A))`;
          `ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
            (SP:(((H->num)->A)->bool)) (poly_var r (d:H))`;
            `(B:(((H->num)->A)#((H->num)->A)->bool))`; `ring_fractionate
            (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
            (poly_var r (h0:H))`]
          QH_COMPANION_CHI_PSI_H0) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC
          `w:(B#((H->num)->A)->bool)`) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:H->bool`; `(SV:(((H->num)->A)->bool))`;
      `ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool))`; `ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool))`;
      `FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))`;
        `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))`;
        `FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))`;
        `SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
        (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))`;
        `I:(B#((H->num)->A)->bool)->(B#((H->num)->A)->bool)`;
      `(chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool)) o
        (psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool))`;
        `I:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool)`] QH_INTERTWINE_LOCALIZED) THEN
    REWRITE_TAC[PAIR; I_THM; o_THM] THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o ONCE_REWRITE_RULE[EQ_SYM_EQ])) THEN
    (SUBGOAL_THEN `group_homomorphism (FST(module_localization (poly_ring (r:A
      ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
      group,e:A->B->B) (V,e)) (gens:H->bool)
      (opp:H->B#B->B#B))),FST(module_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module
      (r:A ring) (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B))))
      (Fm:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool)) /\
      (!w n. w IN ring_carrier(ring_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SP:(((H->num)->A)->bool))) /\ n IN
        group_carrier(FST(module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SP:(((H->num)->A)->bool))
        (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
        group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B)))) ==>
         (Fm:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool))
           (SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
           (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
           (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
           (opp:H->B#B->B#B))) w n) = SND(module_localization (poly_ring (r:A
           ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
           (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
           (gens:H->bool) (opv:H->B->B)))
           ((chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
           (H->num)->A)->bool)) w)
           ((Fm:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool)) n))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `module_homomorphism (ring_localization (poly_ring (r:A
       ring) (gens:H->bool)) (SP:(((H->num)->A)->bool)))
        (module_localization (poly_ring (r:A ring) (gens:H->bool))
          (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
          (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
          (opp:H->B#B->B#B)),(FST(module_localization (poly_ring (r:A ring)
          (gens:H->bool)) (SV:(((H->num)->A)->bool))
          (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
          (gens:H->bool) (opv:H->B->B))),\z. SND(module_localization
          (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
          (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
          (gens:H->bool) (opv:H->B->B)))
          ((chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
          (H->num)->A)->bool)) z)))
          (Fm:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool))`) THEN
      SUBST1_TAC(SYM(ISPEC `module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SP:(((H->num)->A)->bool))
        (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
        group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B))` PAIR)) THEN
      REWRITE_TAC[module_homomorphism; FST; SND] THEN BETA_TAC THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. n IN group_carrier(FST(module_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
      group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B)))) ==>
       (Fm:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool)) n IN
         group_carrier(FST(module_localization (poly_ring (r:A ring)
         (gens:H->bool)) (SV:(((H->num)->A)->bool))
         (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
         (gens:H->bool) (opv:H->B->B))))` ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (FST(module_localization (poly_ring (r:A
       ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))
       (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
       group,e:A->B->B) (V,e)) (gens:H->bool)
       (opp:H->B#B->B#B))),FST(module_localization (poly_ring (r:A ring)
       (gens:H->bool)) (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module
       (r:A ring) (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B))))
       (Fm:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool))` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `FST(cohcarrier_heckedata_module (r:A ring) (V:B
      group,e:A->B->B) (gens:H->bool) (opv:H->B->B)) = (V:B group)` ASSUME_TAC
      THENL
     [REWRITE_TAC[cohcarrier_heckedata_module]; ALL_TAC]) THEN
    (SUBGOAL_THEN `module (poly_ring (r:A ring) (gens:H->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
                     `opv:H->B->B`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
      ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `module_fractionate (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring) (V:B
      group,e:A->B->B) (gens:H->bool) (opv:H->B->B)) (group_id V) =
      group_id(FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring) (V:B
      group,e:A->B->B) (gens:H->bool) (opv:H->B->B))))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
                     `opv:H->B->B`; `k:K ring`; `alg:A->K`; `thv:H->K`;
                     `(SV:(((H->num)->A)->bool))`] QH_ML_LOC) THEN
      ASM_REWRITE_TAC[group_homomorphism] THEN MESON_TAC[]; ALL_TAC]) THEN
    (QH_COMPANION_DROP_TAC) THEN
    (SUBGOAL_THEN `!x. x IN group_carrier V ==>
       (Fm:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool))
         ((nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))
         (module_fractionate (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)) x)) =
         SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SV:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)))
         (A:(((H->num)->A)#((H->num)->A)->bool)) (module_fractionate
         (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
         (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
         (gens:H->bool) (opv:H->B->B)) x)` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_ID; MATCH_MP MODULE_SMUL_ID
        (ASSUME `module (ring_localization (poly_ring (r:A ring)
          (gens:H->bool)) (SV:(((H->num)->A)->bool))) (FST(module_localization
          (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
          (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
          (gens:H->bool) (opv:H->B->B))),SND(module_localization (poly_ring
          (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
          (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
          (gens:H->bool) (opv:H->B->B))))`)] THEN
      MATCH_MP_TAC GROUP_MUL_RID THEN
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL
        (ASSUME `module (ring_localization (poly_ring (r:A ring)
          (gens:H->bool)) (SV:(((H->num)->A)->bool))) (FST(module_localization
          (poly_ring (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
          (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
          (gens:H->bool) (opv:H->B->B))),SND(module_localization (poly_ring
          (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
          (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
          (gens:H->bool) (opv:H->B->B))))`)) THEN
      ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (QH_COMPANION_LIN_TAC) THEN
    (MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`;
      `(SV:(((H->num)->A)->bool))`; `cohcarrier_heckedata_module (r:A ring)
      (V:B group,e:A->B->B) (gens:H->bool) (opv:H->B->B)`; `ring_localization
      (poly_ring (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))`;
      `FST(module_localization (poly_ring (r:A ring) (gens:H->bool))
      (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
      (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
      (opp:H->B#B->B#B)))`; `SND(module_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module
      (r:A ring) (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
      (opp:H->B#B->B#B)))`;
      `(psi:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool))`;
        `(chiL:(((H->num)->A)#((H->num)->A)->bool)->(((H->num)->A)#(
        (H->num)->A)->bool))`;
        `(nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`;
        `(Fm:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool))`;
        `(A:(((H->num)->A)#((H->num)->A)->bool))`]
        QH_LOCALIZATION_SEMILINEAR_EQ) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    (SUBGOAL_THEN `ring_unit (ring_localization (poly_ring (r:A ring)
      (gens:H->bool)) (SV:(((H->num)->A)->bool)))
      (A:(((H->num)->A)#((H->num)->A)->bool))` ASSUME_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_localization (poly_ring (r:A ring) (gens:H->bool))
      (SV:(((H->num)->A)->bool))`; `FST(module_localization (poly_ring (r:A
      ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B)))`; `SND(module_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SV:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (V:B group,e:A->B->B)
      (gens:H->bool) (opv:H->B->B)))`; `FST(module_localization (poly_ring
      (r:A ring) (gens:H->bool)) (SP:(((H->num)->A)->bool))
      (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
      group,e:A->B->B) (V,e)) (gens:H->bool) (opp:H->B#B->B#B)))`;
      `(Fm:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool))`;
      `(nu1:(B#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool))`;
        `(A:(((H->num)->A)#((H->num)->A)->bool))`] QH_BIJECTIVE_FROM_SECTION)
        THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (SUBGOAL_THEN `cohcarrier_heckedata_ml (r:A ring)
       (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
       (opp:H->B#B->B#B) (k:K ring) (alg:A->K) (thp:H->K) =
         module_localization (poly_ring (r:A ring) (gens:H->bool))
         (SP:(((H->num)->A)->bool)) (cohcarrier_heckedata_module (r:A ring)
         (prod_module (V:B group,e:A->B->B) (V,e)) (gens:H->bool)
         (opp:H->B#B->B#B))`
    SUBST1_TAC THENL
     [EXPAND_TAC "SP" THEN
      REWRITE_TAC[prod_module; cohcarrier_heckedata_ml;
        cohcarrier_heckedata_mtheta];
      ALL_TAC] THEN
    EXISTS_TAC `(Fm:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool))` THEN
    REWRITE_TAC[module_isomorphism; module_homomorphism; GROUP_ISOMORPHISM] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]));;


(* ------------------------------------------------------------------------- *)
(* Degeneracy maps: for V and W with commuting operators opv, opw and maps   *)
(* iota : V -> W, j : W -> V, w : W -> W with the Atkin-Lehner identities    *)
(* (w iota = iota T D - U iota D, j iota = q + 1, j w iota = T D,            *)
(* iota j = 1 + U w, w w = D on W; T, U at h0 and D at d invertible), and    *)
(* q = 1 in k, thv d = 1, thw h0 = al, thv h0 = al + be, al be = 1, al <> be: *)
(* the module ML of (W,opw) at thw is isomorphic to ML of (V,opv) at thv,    *)
(* compatibly with the operators off h0.                                     *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_ML_EQUIV_OF_DEGENERACY_AL =
  let QH_COMPANION_OPU = prove
   (`!r (V:B group) (e:A->B->B) (gens:H->bool) opv h0 d (Dvi:B->B) c opu.
      module r (V,e) /\
      (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
      (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
                ==> opv h (opv h' x) = opv h' (opv h x)) /\
      h0 IN gens /\ d IN gens /\ c IN ring_carrier r /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      (!x. x IN group_carrier V ==> opv d (Dvi x) = x /\ Dvi (opv d x) = x) /\
      opu = (\h z. if h = h0
                   then (group_mul V (opv h0 (FST z)) (e c (SND z)),
                         group_inv V (Dvi (FST z)))
                   else (opv h (FST z),opv h (SND z)))
      ==> (!h. h IN gens
               ==> module_homomorphism r
                    (prod_module (V,e) (V,e),prod_module (V,e) (V,e)) (opu h))
                      /\
          (!h h' z. h IN gens /\ h' IN gens /\ z IN group_carrier(prod_group V
            V)
                    ==> opu h (opu h' z) = opu h' (opu h z))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN
     `!h. h IN gens
          ==> (!x. x IN group_carrier V ==> (opv:H->B->B) h x IN group_carrier
            V) /\
              (!x. x IN group_carrier V
                   ==> opv h (group_inv V x) = group_inv V (opv h x)) /\
              (!x y. x IN group_carrier V /\ y IN group_carrier V
                     ==> opv h (group_mul V x y) = group_mul V (opv h x) (opv
                       h y)) /\
              (!a x. a IN ring_carrier (r:A ring) /\ x IN group_carrier V
                     ==> opv h ((e:A->B->B) a x) = e a (opv h x))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `(opv:H->B->B) h`]
        MODULE_ENDOMORPHISM_GROUP_FACTS) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `Dvi:B->B`]
      MODULE_ENDOMORPHISM_GROUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    SUBGOAL_THEN `!y. y IN group_carrier V ==> (e:A->B->B) c y IN
      group_carrier V`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `(e:A->B->B) c`]
        MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
          ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(g:H) x. g IN gens /\ x IN group_carrier V
                        ==> (Dvi:B->B) (opv g x) = opv g (Dvi x)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `(Dvi:B->B) (opv (g:H) (opv d (Dvi x)))` THEN
      CONJ_TAC THENL [AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `opv (g:H) (opv d ((Dvi:B->B) x)) = opv d (opv g (Dvi x))`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:B->B. module_homomorphism (r:A ring) ((V,(e:A->B->B)),(V,e)) f
               ==> module_homomorphism r (prod_module (V,e) (V,e),(V,e))
                     (\z. f (FST z)) /\
                   module_homomorphism r (prod_module (V,e) (V,e),(V,e))
                     (\z. f (SND z))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM o_DEF] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(V:B group,(e:A->B->B))` THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism (r:A ring) ((V,(e:A->B->B)),(V,e)) (\x. group_inv V
       ((Dvi:B->B) x))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `RESTRICTION (group_carrier V) (\x. group_inv V ((Dvi:B->B)
        x))` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `Dvi:B->B`;
         `Dvi:B->B`]
          MODULE_ENDOMORPHISM_OPERATIONS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        SIMP_TAC[RESTRICTION]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `h:H` THEN DISCH_TAC THEN ASM_CASES_TAC `h:H = h0` THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_PAIRED] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_PROD_MODULE_SUM THEN
        ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; ETA_AX];
        FIRST_X_ASSUM(MP_TAC o SPEC `\x. group_inv V ((Dvi:B->B) x)`) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `(opv:H->B->B) h`) THEN ASM_SIMP_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `(opv:H->B->B) h`) THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`h:H`; `h':H`; `x:B`; `y:B`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `h:H = h0` THEN ASM_CASES_TAC `h':H = h0` THEN
      ASM_SIMP_TAC[PAIR_EQ]]) in
  let QH_DEG_AL_PROD_ISO = prove
   (`!r (V:B group) (e:A->B->B) (k:K ring) (alg:A->K) m (gens:H->bool) h0
      opv thv thw d (Dvi:B->B) q al be opu.
      noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
      adically_complete r m /\
      module r (V,e) /\ finitely_generated_module r (V,e) /\
      field k /\ ring_homomorphism (r,k) alg /\
      IMAGE alg (ring_carrier r) = ring_carrier k /\
      (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
      (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
                ==> opv h (opv h' x) = opv h' (opv h x)) /\
      (!h. h IN gens ==> thv h IN ring_carrier k) /\
      (!h. h IN gens ==> thw h IN ring_carrier k) /\
      h0 IN gens /\ (!g. g IN gens /\ ~(g = h0) ==> thw g = thv g) /\
      d IN gens /\ ~(d = h0) /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      (!x. x IN group_carrier V ==> opv d (Dvi x) = x /\ Dvi (opv d x) = x) /\
      ring_of_num k q = ring_1 k /\ thv d = ring_1 k /\
      al IN ring_carrier k /\ be IN ring_carrier k /\
      thw h0 = al /\ thv h0 = ring_add k al be /\
      ring_mul k al be = ring_1 k /\ ~(al = be) /\
      opu = (\h z. if h = h0
                   then (group_mul V (opv h0 (FST z))
                           (e (ring_of_num r q) (SND z)),
                         group_inv V (Dvi (FST z)))
                   else (opv h (FST z),opv h (SND z)))
     ==> ?f. module_isomorphism r
               ((FST(cohcarrier_heckedata_ml r (prod_module (V,e) (V,e))
                      gens opu k alg thw),
                 \a. SND(cohcarrier_heckedata_ml r (prod_module (V,e) (V,e))
                          gens opu k alg thw)
                       (ring_fractionate (poly_ring r gens)
                         (ring_carrier(poly_ring r gens) DIFF
                          cohcarrier_heckedata_mtheta r gens k alg thw)
                         (poly_const r a))),
                (FST(cohcarrier_heckedata_ml r (V,e) gens opv k alg thv),
                 \a. SND(cohcarrier_heckedata_ml r (V,e) gens opv k alg thv)
                       (ring_fractionate (poly_ring r gens)
                         (ring_carrier(poly_ring r gens) DIFF
                          cohcarrier_heckedata_mtheta r gens k alg thv)
                         (poly_const r a)))) f /\
              !g x. g IN gens /\ ~(g = h0) /\
                    x IN group_carrier(FST(cohcarrier_heckedata_ml r
                           (prod_module (V,e) (V,e)) gens opu k alg thw))
                    ==> f (SND(cohcarrier_heckedata_ml r
                                (prod_module (V,e) (V,e)) gens opu k alg thw)
                            (ring_fractionate (poly_ring r gens)
                              (ring_carrier(poly_ring r gens) DIFF
                               cohcarrier_heckedata_mtheta r gens k alg thw)
                              (poly_var r g)) x) =
                        SND(cohcarrier_heckedata_ml r (V,e) gens opv k alg thv)
                         (ring_fractionate (poly_ring r gens)
                           (ring_carrier(poly_ring r gens) DIFF
                            cohcarrier_heckedata_mtheta r gens k alg thv)
                           (poly_var r g)) (f x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(alg:A->K) (ring_of_num r q) = ring_1 k` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       th]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
                   `opv:H->B->B`; `h0:H`; `d:H`; `Dvi:B->B`;
                   `ring_of_num (r:A ring) q`; `opu:H->B#B->B#B`]
      QH_COMPANION_OPU) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `k:K ring`;
                   `alg:A->K`; `m:A->bool`; `gens:H->bool`; `h0:H`;
                   `opv:H->B->B`; `thv:H->K`; `opu:H->B#B->B#B`; `thw:H->K`;
                   `ring_of_num (r:A ring) q`; `d:H`; `Dvi:B->B`; `al:K`;
                     `be:K`]
      COHCARRIER_HECKEDATA_ML_EQUIV_PROD_OF_COMPANION) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_MUL_LID; RING_1;
      RING_HOMOMORPHISM_RING_OF_NUM;
                 FIELD_NONTRIVIAL]) in
  let QH_DEG_AL_UIOTA = prove
   (`!r (V:B group) (e:A->B->B) (W:C group) (ew:A->C->C) (iota:B->C) (w:C->C)
      (Tv:B->B) (U:C->C) (Dv:B->B) (Dvi:B->B).
      module r (V,e) /\ module r (W,ew) /\
      module_homomorphism r ((V,e),(W,ew)) iota /\
      module_homomorphism r ((W,ew),(W,ew)) w /\
      module_homomorphism r ((V,e),(V,e)) Tv /\
      module_homomorphism r ((W,ew),(W,ew)) U /\
      module_homomorphism r ((V,e),(V,e)) Dv /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      (!x. x IN group_carrier V ==> Dv (Dvi x) = x /\ Dvi (Dv x) = x) /\
      (!x. x IN group_carrier V
           ==> w (iota x) =
               group_mul W (iota (Tv (Dv x))) (group_inv W (U (iota (Dv x)))))
      ==> !x. x IN group_carrier V
              ==> U (iota x) =
                  group_mul W (iota (Tv x)) (group_inv W (w (iota (Dvi x))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier V
           ==> (Dvi:B->B) x IN group_carrier V /\ (Tv:B->B) x IN group_carrier
             V /\
               (iota:B->C) x IN group_carrier W) /\
      (!y. y IN group_carrier W ==> (U:C->C) y IN group_carrier W)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                  SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `W:C group`; `ew:A->C->C`]
      MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!a b:C. a IN group_carrier W /\ b IN group_carrier W
              ==> group_mul W a (group_inv W (group_mul W a (group_inv W b)))
                = b`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV] THEN
      TRANS_TAC EQ_TRANS `group_mul W (b:C) (group_mul W a (group_inv W a))`
        THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
        ASM_SMT_TAC[GROUP_INV];
        ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL_RID]];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(w:C->C) (iota ((Dvi:B->B) x)) =
      group_mul W (iota ((Tv:B->B) x)) (group_inv W ((U:C->C) (iota x)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]) in
  let QH_DEG_AL_UWIOTA = prove
   (`!r (V:B group) (e:A->B->B) (W:C group) (ew:A->C->C)
       (iota:B->C) (j:C->B) (w:C->C) (U:C->C) (c:A).
      module r (V,e) /\ module r (W,ew) /\
      module_homomorphism r ((V,e),(W,ew)) iota /\
      module_homomorphism r ((W,ew),(V,e)) j /\
      module_homomorphism r ((W,ew),(W,ew)) w /\
      module_homomorphism r ((W,ew),(W,ew)) U /\
      c IN ring_carrier r /\
      (!x. x IN group_carrier V
           ==> j (iota x) = e (ring_add r c (ring_1 r)) x) /\
      (!y. y IN group_carrier W ==> iota (j y) = group_mul W y (U (w y)))
      ==> (!x. x IN group_carrier V ==> U (w (iota x)) = ew c (iota x)) /\
          (!y. y IN group_carrier W ==> j (U (w y)) = e c (j y))`,
    REPEAT GEN_TAC THEN INTRO_TAC "vm wm ih jh wh uh cc h2 h4" THEN
    MP_TAC(ISPECL [`r:A ring`; `W:C group`; `ew:A->C->C`]
      MODULE_IMP_ABELIAN_GROUP) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`]
      MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    REMOVE_THEN "h2" (fun h2 -> REMOVE_THEN "h4" (fun h4 ->
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(iota:B->C) x IN group_carrier W /\
        ew (c:A) (iota x) IN group_carrier W /\
        (U:C->C) (w (iota x)) IN group_carrier W /\
        (e:A->B->B) c x IN group_carrier V`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
      MP_TAC(SPEC `(iota:B->C) x` h4) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `x:B` h2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL
                    (ASSUME `module (r:A ring) (V:B group,e:A->B->B)`);
                   MATCH_MP MODULE_1_SMUL
                    (ASSUME `module (r:A ring) (V:B group,e:A->B->B)`);
                      RING_1] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`W:C group`; `(iota:B->C) x`; `(U:C->C) ((w:C->C)
        ((iota:B->C) x))`;
                     `(ew:A->C->C) c ((iota:B->C) x)`] GROUP_MUL_LCANCEL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `abelian_group (W:C group)` THEN REWRITE_TAC[abelian_group]
        THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(j:C->B) y IN group_carrier V /\
        e (c:A) (j y) IN group_carrier V /\
        (U:C->C) (w y) IN group_carrier W /\
        j (U (w y)) IN group_carrier V`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
      MP_TAC(AP_TERM `j:C->B` (UNDISCH(SPEC `y:C` h4))) THEN
      MP_TAC(SPEC `(j:C->B) y` h2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL
                    (ASSUME `module (r:A ring) (V:B group,e:A->B->B)`);
                   MATCH_MP MODULE_1_SMUL
                    (ASSUME `module (r:A ring) (V:B group,e:A->B->B)`);
                      RING_1] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`V:B group`; `(j:C->B) y`; `(j:C->B) ((U:C->C) ((w:C->C)
        y))`;
                     `(e:A->B->B) c ((j:C->B) y)`] GROUP_MUL_LCANCEL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `abelian_group (V:B group)` THEN REWRITE_TAC[abelian_group]
        THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]))) in
  let QH_ABG_SOLVE = prove
   (`!(G:A group) a b c.
      abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
      c IN group_carrier G /\ a = group_mul G b c
      ==> c = group_mul G a (group_inv G b)`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    SUBGOAL_THEN `group_mul G (b:A) c = group_mul G c b` SUBST1_TAC THENL
     [UNDISCH_TAC `abelian_group (G:A group)` THEN REWRITE_TAC[abelian_group]
       THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID]]) in
  let QH_DEG_AL_JWU = prove
   (`!r (V:B group) (e:A->B->B) (W:C group) (ew:A->C->C)
       (iota:B->C) (j:C->B) (w:C->C) (U:C->C) (Tv:B->B) (Dv:B->B) (Dvi:B->B)
       (Dw:C->C) (Dwi:C->C) (c:A).
      module r (V,e) /\ module r (W,ew) /\
      module_homomorphism r ((V,e),(W,ew)) iota /\
      module_homomorphism r ((W,ew),(V,e)) j /\
      module_homomorphism r ((W,ew),(W,ew)) w /\
      module_homomorphism r ((W,ew),(W,ew)) U /\
      module_homomorphism r ((V,e),(V,e)) Tv /\
      module_homomorphism r ((V,e),(V,e)) Dv /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      module_homomorphism r ((W,ew),(W,ew)) Dw /\
      module_homomorphism r ((W,ew),(W,ew)) Dwi /\
      c IN ring_carrier r /\
      (!x. x IN group_carrier V ==> Dv (Dvi x) = x /\ Dvi (Dv x) = x) /\
      (!y. y IN group_carrier W ==> Dw (Dwi y) = y /\ Dwi (Dw y) = y) /\
      (!y. y IN group_carrier W ==> j (Dw y) = Dv (j y)) /\
      (!y. y IN group_carrier W ==> w (Dw y) = Dw (w y)) /\
      (!x. x IN group_carrier V ==> j (w (iota x)) = Tv (Dv x)) /\
      (!y. y IN group_carrier W ==> iota (j y) = group_mul W y (U (w y))) /\
      (!y. y IN group_carrier W ==> w (w y) = Dw y) /\
      (!y. y IN group_carrier W ==> j (U (w y)) = e c (j y))
      ==> (!y. y IN group_carrier W ==> j (w (Dw y)) = Dv (j (w y))) /\
          (!z. z IN group_carrier W
               ==> U (w (w z)) =
                   group_mul W (iota (j (w z))) (group_inv W (w z))) /\
          (!y. y IN group_carrier W ==> j (U y) = e c (Dvi (j (w y)))) /\
          (!y. y IN group_carrier W
               ==> j (w (U y)) =
                   group_mul V (Tv (j (w y))) (group_inv V (j y)))`,
    REPEAT GEN_TAC THEN
    INTRO_TAC
      "vm wm ih jh wh uh th dh dih dwh dwih cc dinv dwinv jd wd h3 h4 h5 juw"
      THEN
    MP_TAC(ISPECL [`r:A ring`; `W:C group`; `ew:A->C->C`]
      MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "dinv" (fun dinv -> REMOVE_THEN "dwinv" (fun dwinv ->
    REMOVE_THEN "jd" (fun jd -> REMOVE_THEN "wd" (fun wd ->
    REMOVE_THEN "h3" (fun h3 -> REMOVE_THEN "h4" (fun h4 ->
    REMOVE_THEN "h5" (fun h5 -> REMOVE_THEN "juw" (fun juw ->
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier W
          ==> (U:C->C) ((w:C->C) (w z)) =
              group_mul W ((iota:B->C) ((j:C->B) (w z))) (group_inv W (w z))`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:C` THEN DISCH_TAC THEN MATCH_MP_TAC QH_ABG_SOLVE THEN
      ASM_SIMP_TAC[h4; GROUP_MUL];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[wd; jd];
      FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN
       `!z. z IN group_carrier W
            ==> (j:C->B) ((U:C->C) ((Dw:C->C) z)) =
                (e:A->B->B) c ((Dvi:B->B) (j ((w:C->C) (Dw z))))`
      ASSUME_TAC THENL
       [X_GEN_TAC `z:C` THEN DISCH_TAC THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
          [SYM(UNDISCH(SPEC `z:C` h5))] THEN
        ASM_SIMP_TAC[juw; wd; jd; dinv];
        ALL_TAC] THEN
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(Dwi:C->C) y`) THEN ASM_SIMP_TAC[dwinv];
      SUBGOAL_THEN
       `!z. z IN group_carrier W
            ==> (j:C->B) ((w:C->C) ((U:C->C) ((Dw:C->C) z))) =
                group_mul V ((Tv:B->B) (j (w (Dw z)))) (group_inv V (j (Dw z)))`
      ASSUME_TAC THENL
       [X_GEN_TAC `z:C` THEN DISCH_TAC THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
          [SYM(UNDISCH(SPEC `z:C` h5))] THEN
        SUBGOAL_THEN
         `(U:C->C) ((w:C->C) (w z)) =
          group_mul W ((iota:B->C) ((j:C->B) (w z))) (group_inv W (w z))`
        SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(iota:B->C) ((j:C->B) ((w:C->C) z)) IN group_carrier W /\
          group_inv W (w z) IN group_carrier W /\
          w (w z) IN group_carrier W /\
          (Dw:C->C) z IN group_carrier W /\
          j (w z) IN group_carrier V /\ j z IN group_carrier V`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(w:C->C) ((iota:B->C) ((j:C->B) (w z))) IN group_carrier W /\
          group_inv W (w (w z)) IN group_carrier W /\
          group_inv W ((Dw:C->C) z) IN group_carrier W`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
        ASM_SIMP_TAC[h3; h5; wd; jd; GROUP_INV; GROUP_MUL];
        ALL_TAC] THEN
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(Dwi:C->C) y`) THEN ASM_SIMP_TAC[dwinv]]
    ))))))))) in
  let QH_DEG_AL_NEWREL = prove
   (`!r (V:B group) (e:A->B->B) (W:C group) (ew:A->C->C)
       (iota:B->C) (j:C->B) (w:C->C) (U:C->C) (Dw:C->C).
      module r (V,e) /\ module r (W,ew) /\
      module_homomorphism r ((V,e),(W,ew)) iota /\
      module_homomorphism r ((W,ew),(V,e)) j /\
      module_homomorphism r ((W,ew),(W,ew)) w /\
      module_homomorphism r ((W,ew),(W,ew)) U /\
      module_homomorphism r ((W,ew),(W,ew)) Dw /\
      (!y. y IN group_carrier W ==> iota (j y) = group_mul W y (U (w y))) /\
      (!y. y IN group_carrier W ==> w (w y) = Dw y) /\
      (!y. y IN group_carrier W ==> U (Dw y) = Dw (U y))
      ==> !y. y IN group_carrier W /\ j y = group_id V /\ j (w y) = group_id V
              ==> Dw (U (U y)) = y`,
    REPEAT GEN_TAC THEN INTRO_TAC "vm wm ih jh wh uh dwh h4 h5 ud" THEN
    REMOVE_THEN "h4" (fun h4 -> REMOVE_THEN "h5" (fun h5 ->
    REMOVE_THEN "ud" (fun ud ->
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(w:C->C) y IN group_carrier W /\ (U:C->C) (w y) IN group_carrier W /\
      (Dw:C->C) y IN group_carrier W /\ U (Dw y) IN group_carrier W /\
      U y IN group_carrier W`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(Dw:C->C) ((U:C->C) (U y)) = U (U (Dw y))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[ud]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(U:C->C) ((w:C->C) y) = group_inv W y /\
      U ((Dw:C->C) y) = group_inv W (w y)`
    STRIP_ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[GROUP_LINV_EQ] THEN
      CONJ_TAC THENL
       [MP_TAC(SPEC `y:C` h4) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
        MP_TAC(SPEC `(w:C->C) y` h4) THEN ASM_SIMP_TAC[h5] THEN MESON_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_INV; GROUP_INV])))) in
  let QH_ABG_SWAP = prove
   (`!(G:A group) a b d.
      abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
      d IN group_carrier G
      ==> group_mul G (group_mul G a b) d = group_mul G (group_mul G a d) b`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN AP_TERM_TAC
      THEN
    UNDISCH_TAC `abelian_group (G:A group)` THEN REWRITE_TAC[abelian_group] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let QH_DEG_AL_IOTAO = prove
   (`!r (V:B group) (e:A->B->B) (W:C group) (ew:A->C->C) (gens:H->bool) h0
       opv opw (iota:B->C) (w:C->C) (Dvi:B->B) c opu.
      module r (V,e) /\ module r (W,ew) /\
      (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
      (!h. h IN gens ==> module_homomorphism r ((W,ew),(W,ew)) (opw h)) /\
      module_homomorphism r ((V,e),(W,ew)) iota /\
      module_homomorphism r ((W,ew),(W,ew)) w /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      c IN ring_carrier r /\ h0 IN gens /\
      (!g x. g IN gens /\ ~(g = h0) /\ x IN group_carrier V
             ==> iota (opv g x) = opw g (iota x)) /\
      (!g y. g IN gens /\ ~(g = h0) /\ y IN group_carrier W
             ==> w (opw g y) = opw g (w y)) /\
      (!x. x IN group_carrier V
           ==> opw h0 (iota x) =
               group_mul W (iota (opv h0 x)) (group_inv W (w (iota (Dvi x)))))
                 /\
      (!x. x IN group_carrier V ==> opw h0 (w (iota x)) = ew c (iota x)) /\
      opu = (\h z. if h = h0
                   then (group_mul V (opv h0 (FST z)) (e c (SND z)),
                         group_inv V (Dvi (FST z)))
                   else (opv h (FST z),opv h (SND z)))
      ==> module_homomorphism r (prod_module (V,e) (V,e),(W,ew))
            (\z. group_mul W (iota (FST z)) (w (iota (SND z)))) /\
          (!g z. g IN gens /\ z IN group_carrier(prod_group V V)
                 ==> group_mul W (iota (FST (opu g z))) (w (iota (SND (opu g
                   z)))) =
                     opw g (group_mul W (iota (FST z)) (w (iota (SND z)))))`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "vm wm ovh owh ih wh dih cc h0g hio hw ua uw opu" THEN
    REMOVE_THEN "opu" SUBST1_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `V:B group`;
                     `e:A->B->B`; `W:C group`; `ew:A->C->C`; `iota:B->C`;
                     `(w:C->C) o (iota:B->C)`]
        MODULE_HOMOMORPHISM_PROD_MODULE_SUM) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(W:C group,ew:A->C->C)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `W:C group`; `ew:A->C->C`]
      MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(!a x. a IN ring_carrier r /\ x IN group_carrier V
             ==> (e:A->B->B) a x IN group_carrier V) /\
      (!a y. a IN ring_carrier r /\ y IN group_carrier W
             ==> (ew:A->C->C) a y IN group_carrier W)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MODULE_SMUL THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`g:H`; `x:B`; `y:B`] THEN STRIP_TAC THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
    ASM_CASES_TAC `g:H = h0` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `(opv:H->B->B) h0 x IN group_carrier V /\
        (e:A->B->B) c y IN group_carrier V /\
        (Dvi:B->B) x IN group_carrier V /\
        (iota:B->C) x IN group_carrier W /\ iota y IN group_carrier W`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_inv V ((Dvi:B->B) x) IN group_carrier V /\
        (iota:B->C) ((opv:H->B->B) h0 x) IN group_carrier W /\
        (ew:A->C->C) c (iota y) IN group_carrier W /\
        iota (Dvi x) IN group_carrier W /\
        (w:C->C) (iota y) IN group_carrier W`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(w:C->C) ((iota:B->C) ((Dvi:B->B) x)) IN group_carrier W /\
        group_inv W (w (iota (Dvi x))) IN group_carrier W`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC QH_ABG_SWAP THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `(opv:H->B->B) g x IN group_carrier V /\ opv g y IN group_carrier V /\
        (iota:B->C) x IN group_carrier W /\ iota y IN group_carrier W`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(w:C->C) ((iota:B->C) y) IN group_carrier W`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[]]) in
  let QH_DEG_AL_JO = prove
   (`!r (V:B group) (e:A->B->B) (W:C group) (ew:A->C->C) (gens:H->bool) h0
       opv opw (j:C->B) (w:C->C) (Dvi:B->B) c opu'.
      module r (V,e) /\ module r (W,ew) /\
      (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
      (!h. h IN gens ==> module_homomorphism r ((W,ew),(W,ew)) (opw h)) /\
      module_homomorphism r ((W,ew),(V,e)) j /\
      module_homomorphism r ((W,ew),(W,ew)) w /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      c IN ring_carrier r /\ h0 IN gens /\
      (!g y. g IN gens /\ ~(g = h0) /\ y IN group_carrier W
             ==> j (opw g y) = opv g (j y)) /\
      (!g y. g IN gens /\ ~(g = h0) /\ y IN group_carrier W
             ==> w (opw g y) = opw g (w y)) /\
      (!y. y IN group_carrier W ==> j (opw h0 y) = e c (Dvi (j (w y)))) /\
      (!y. y IN group_carrier W
           ==> j (w (opw h0 y)) =
               group_mul V (opv h0 (j (w y))) (group_inv V (j y))) /\
      opu' = (\h z. if h = h0
                    then (e c (Dvi (SND z)),
                          group_mul V (opv h0 (SND z)) (group_inv V (FST z)))
                    else (opv h (FST z),opv h (SND z)))
      ==> module_homomorphism r ((W,ew),prod_module (V,e) (V,e))
            (\y. (j y,j (w y))) /\
          (!g y. g IN gens /\ y IN group_carrier W
                 ==> (j (opw g y),j (w (opw g y))) = opu' g (j y,j (w y)))`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "vm wm ovh owh jh wh dih cc h0g hj hw ju jwu opu" THEN
    REMOVE_THEN "opu" SUBST1_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[MODULE_HOMOMORPHISM_PAIRED] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(W:C group,ew:A->C->C)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    MAP_EVERY X_GEN_TAC [`g:H`; `y:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:C->C) y IN group_carrier W` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
    ASM_CASES_TAC `g:H = h0` THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]) in
  let QH_MODULE_HOM_INV = prove
   (`!r (V:B group) (e:A->B->B).
      module r (V,e) ==> module_homomorphism r ((V,e),(V,e)) (\x. group_inv V
        x)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_ID; GROUP_INV_MUL;
                 MATCH_MP MODULE_SMUL_INV
                  (ASSUME `module (r:A ring) (V:B group,e:A->B->B)`)] THEN
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `abelian_group (V:B group)` THEN REWRITE_TAC[abelian_group] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]) in
  let QH_COMPANION_OPU2 = prove
   (`!r (V:B group) (e:A->B->B) (gens:H->bool) opv h0 d (Dvi:B->B) c opu.
      module r (V,e) /\
      (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
      (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
                ==> opv h (opv h' x) = opv h' (opv h x)) /\
      h0 IN gens /\ d IN gens /\ c IN ring_carrier r /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      (!x. x IN group_carrier V ==> opv d (Dvi x) = x /\ Dvi (opv d x) = x) /\
      opu = (\h z. if h = h0
                   then (e c (Dvi (SND z)),
                         group_mul V (opv h0 (SND z)) (group_inv V (FST z)))
                   else (opv h (FST z),opv h (SND z)))
      ==> (!h. h IN gens
               ==> module_homomorphism r
                    (prod_module (V,e) (V,e),prod_module (V,e) (V,e)) (opu h))
                      /\
          (!h h' z. h IN gens /\ h' IN gens /\ z IN group_carrier(prod_group V
            V)
                    ==> opu h (opu h' z) = opu h' (opu h z))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN
     `!h. h IN gens
          ==> (!x. x IN group_carrier V ==> (opv:H->B->B) h x IN group_carrier
            V) /\
              (!x. x IN group_carrier V
                   ==> opv h (group_inv V x) = group_inv V (opv h x)) /\
              (!x y. x IN group_carrier V /\ y IN group_carrier V
                     ==> opv h (group_mul V x y) = group_mul V (opv h x) (opv
                       h y)) /\
              (!a x. a IN ring_carrier (r:A ring) /\ x IN group_carrier V
                     ==> opv h ((e:A->B->B) a x) = e a (opv h x))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `(opv:H->B->B) h`]
        MODULE_ENDOMORPHISM_GROUP_FACTS) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `Dvi:B->B`]
      MODULE_ENDOMORPHISM_GROUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    SUBGOAL_THEN `!y. y IN group_carrier V ==> (e:A->B->B) c y IN
      group_carrier V`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `(e:A->B->B) c`]
        MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
          ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(g:H) x. g IN gens /\ x IN group_carrier V
                        ==> (Dvi:B->B) (opv g x) = opv g (Dvi x)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `(Dvi:B->B) (opv (g:H) (opv d (Dvi x)))` THEN
      CONJ_TAC THENL [AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `opv (g:H) (opv d ((Dvi:B->B) x)) = opv d (opv g (Dvi x))`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:B->B. module_homomorphism (r:A ring) ((V,(e:A->B->B)),(V,e)) f
               ==> module_homomorphism r (prod_module (V,e) (V,e),(V,e))
                     (\z. f (FST z)) /\
                   module_homomorphism r (prod_module (V,e) (V,e),(V,e))
                     (\z. f (SND z))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM o_DEF] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(V:B group,(e:A->B->B))` THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism (r:A ring) ((V,(e:A->B->B)),(V,e)) (\x. group_inv V
       ((Dvi:B->B) x))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `RESTRICTION (group_carrier V) (\x. group_inv V ((Dvi:B->B)
        x))` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `Dvi:B->B`;
         `Dvi:B->B`]
          MODULE_ENDOMORPHISM_OPERATIONS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        SIMP_TAC[RESTRICTION]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `h:H` THEN DISCH_TAC THEN ASM_CASES_TAC `h:H = h0` THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_PAIRED] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `\x:B. (e:A->B->B) c ((Dvi:B->B) x)`) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC
           MODULE_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `(V:B group,(e:A->B->B))` THEN
          ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
          SIMP_TAC[]];
        MP_TAC(ISPECL [`r:A ring`; `prod_module (V:B group,(e:A->B->B)) (V,e)`;
                       `(V:B group,(e:A->B->B))`;
                       `\z:B#B. (opv:H->B->B) h0 (SND z)`;
                       `\z:B#B. group_inv (V:B group) (FST z)`]
          MODULE_HOMOMORPHISM_GROUP_MUL_GEN) THEN
        BETA_TAC THEN REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC `(opv:H->B->B) h0`) THEN ASM_SIMP_TAC[];
          FIRST_X_ASSUM(MP_TAC o SPEC `\x:B. group_inv (V:B group) x`) THEN
          ASM_SIMP_TAC[QH_MODULE_HOM_INV]];
        FIRST_X_ASSUM(MP_TAC o SPEC `(opv:H->B->B) h`) THEN ASM_SIMP_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `(opv:H->B->B) h`) THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`h:H`; `h':H`; `x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(opv:H->B->B) h0 y IN group_carrier V /\ group_inv V (x:B) IN
         group_carrier V`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      ASM_CASES_TAC `h:H = h0` THEN ASM_CASES_TAC `h':H = h0` THEN
      ASM_SIMP_TAC[PAIR_EQ]]) in
  let QH_ABEL_LEMMA = prove
   (`!(G:A group) a b c d u v.
      abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
      c IN group_carrier G /\ d IN group_carrier G /\
      u = group_mul G a (group_inv G b) /\ v = group_mul G c (group_inv G d) /\
      group_mul G a d = group_mul G c b
      ==> u = v`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GSYM group_div] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ_DIV]) in
  let qh_abel_parse g =
    let isc f n k args =
      is_const f && fst(dest_const f) = n && length args = k && hd args = g in
    let rec parse sgn tm (ps,ns) =
      let f,args = strip_comb tm in
      if isc f "group_mul" 3 args
      then parse sgn (el 1 args) (parse sgn (el 2 args) (ps,ns))
      else if isc f "group_inv" 2 args then parse (not sgn) (el 1 args) (ps,ns)
      else if isc f "group_id" 1 args then (ps,ns)
      else if sgn then (tm::ps,ns) else (ps,tm::ns) in
    fun tm -> parse true tm ([],[]) in
  let qh_abel_prod g l =
    if l = [] then list_mk_icomb "group_id" [g]
    else end_itlist (fun a b -> list_mk_icomb "group_mul" [g;a;b]) l in
  let QH_ABEL_TAC (g:term) : tactic =
    fun (asl,w as gl) ->
      let u,v = dest_eq w in
      let pu,nu = qh_abel_parse g u and pv,nv = qh_abel_parse g v in
      let a = qh_abel_prod g pu and b = qh_abel_prod g nu
      and c = qh_abel_prod g pv and d = qh_abel_prod g nv in
      let ab = list_mk_icomb "abelian_group" [g] in
      let abth = snd(find (fun (_,th) -> concl th = ab) asl) in
      let acths = CONJUNCTS(GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC] abth) in
      (MATCH_MP_TAC (ISPECL [g;a;b;c;d] QH_ABEL_LEMMA) THEN
       ASM_REWRITE_TAC[] THEN
       DEEP_ASM_SIMP_TAC(acths @ [GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV_ID;
         GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL; GROUP_INV; GROUP_ID])) gl in
  let QH_DEG_AL_ADJO = prove
   (`!r (V:B group) (e:A->B->B) (gens:H->bool) opv h0 d (Dvi:B->B) c opu opu'
     adjO.
      module r (V,e) /\
      (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
      (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
                ==> opv h (opv h' x) = opv h' (opv h x)) /\
      h0 IN gens /\ d IN gens /\ c IN ring_carrier r /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      (!x. x IN group_carrier V ==> opv d (Dvi x) = x /\ Dvi (opv d x) = x) /\
      opu = (\h z. if h = h0
                   then (group_mul V (opv h0 (FST z)) (e c (SND z)),
                         group_inv V (Dvi (FST z)))
                   else (opv h (FST z),opv h (SND z))) /\
      opu' = (\h z. if h = h0
                    then (e c (Dvi (SND z)),
                          group_mul V (opv h0 (SND z)) (group_inv V (FST z)))
                    else (opv h (FST z),opv h (SND z))) /\
      adjO = (\z. (group_mul V (e (ring_add r c (ring_1 r)) (opv d (FST z)))
                               (group_inv V (opv h0 (opv d (SND z)))),
                   group_mul V (group_inv V (opv h0 (opv d (FST z))))
                               (e (ring_add r c (ring_1 r)) (SND z))))
      ==> module_homomorphism r
            (prod_module (V,e) (V,e),prod_module (V,e) (V,e)) adjO /\
          (!h z. h IN gens /\ z IN group_carrier(prod_group V V)
                 ==> adjO (opu' h z) = opu h (adjO z))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`]
      MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
    SUBGOAL_THEN `ring_add r c (ring_1 r) IN ring_carrier (r:A ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!h. h IN gens
          ==> (!x. x IN group_carrier V ==> (opv:H->B->B) h x IN group_carrier
            V) /\
              (!x. x IN group_carrier V
                   ==> opv h (group_inv V x) = group_inv V (opv h x)) /\
              (!x y. x IN group_carrier V /\ y IN group_carrier V
                     ==> opv h (group_mul V x y) = group_mul V (opv h x) (opv
                       h y)) /\
              (!a x. a IN ring_carrier (r:A ring) /\ x IN group_carrier V
                     ==> opv h ((e:A->B->B) a x) = e a (opv h x))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `(opv:H->B->B) h`]
        MODULE_ENDOMORPHISM_GROUP_FACTS) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `Dvi:B->B`]
      MODULE_ENDOMORPHISM_GROUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    SUBGOAL_THEN `!y. y IN group_carrier V ==> (e:A->B->B) c y IN
      group_carrier V`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `(e:A->B->B) c`]
        MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
          ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(g:H) x. g IN gens /\ x IN group_carrier V
                        ==> (Dvi:B->B) (opv g x) = opv g (Dvi x)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `(Dvi:B->B) (opv (g:H) (opv d (Dvi x)))` THEN
      CONJ_TAC THENL [AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `opv (g:H) (opv d ((Dvi:B->B) x)) = opv d (opv g (Dvi x))`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:B->B. module_homomorphism (r:A ring) ((V,(e:A->B->B)),(V,e)) f
               ==> module_homomorphism r (prod_module (V,e) (V,e),(V,e))
                     (\z. f (FST z)) /\
                   module_homomorphism r (prod_module (V,e) (V,e),(V,e))
                     (\z. f (SND z))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM o_DEF] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(V:B group,(e:A->B->B))` THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism r ((V,e),(V,e)) (\x:B. (e:A->B->B) (ring_add r c
       (ring_1 r)) ((opv:H->B->B) d x))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(V:B group,(e:A->B->B))`; `(V:B
       group,(e:A->B->B))`; `(V:B group,(e:A->B->B))`; `(opv:H->B->B) d`;
       `(e:A->B->B) (ring_add r c (ring_1 r))`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism (r:A ring) ((V,(e:A->B->B)),(V,e))
        (\x:B. (opv:H->B->B) h0 (opv d x))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(V:B group,(e:A->B->B))`; `(V:B
       group,(e:A->B->B))`; `(V:B group,(e:A->B->B))`; `(opv:H->B->B) d`;
       `(opv:H->B->B) h0`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism (r:A ring) ((V,(e:A->B->B)),(V,e))
        (\x:B. group_inv V ((opv:H->B->B) h0 (opv d x)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(V:B group,(e:A->B->B))`; `(V:B
       group,(e:A->B->B))`; `(V:B group,(e:A->B->B))`; `\x:B. (opv:H->B->B) h0
       (opv d x)`;
                     `\x:B. group_inv (V:B group) x`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN ASM_SIMP_TAC[QH_MODULE_HOM_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism r (prod_module (V,e) (V,e),(V:B group,(e:A->B->B)))
        (\z. (e:A->B->B) (ring_add r c (ring_1 r)) ((opv:H->B->B) d (FST z))) /\
      module_homomorphism r (prod_module (V,e) (V,e),(V,e))
        (\z. group_inv V ((opv:H->B->B) h0 (opv d (SND z)))) /\
      module_homomorphism r (prod_module (V,e) (V,e),(V,e))
        (\z. group_inv V ((opv:H->B->B) h0 (opv d (FST z)))) /\
      module_homomorphism r (prod_module (V,e) (V,e),(V,e))
        (\z. (e:A->B->B) (ring_add r c (ring_1 r)) (SND z))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `\x:B. (e:A->B->B) (ring_add r c (ring_1 r))
         ((opv:H->B->B) d x)`) THEN
        ASM_SIMP_TAC[];
        FIRST_ASSUM(MP_TAC o
          SPEC `\x:B. group_inv (V:B group) ((opv:H->B->B) h0 (opv d x))`) THEN
        ASM_SIMP_TAC[];
        FIRST_ASSUM(MP_TAC o
          SPEC `\x:B. group_inv (V:B group) ((opv:H->B->B) h0 (opv d x))`) THEN
        ASM_SIMP_TAC[];
        FIRST_ASSUM(MP_TAC o SPEC `(e:A->B->B) (ring_add r c (ring_1 r))`) THEN
        ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(g:H) x. g IN gens /\ x IN group_carrier V
                ==> (opv:H->B->B) d (opv g ((Dvi:B->B) x)) = opv g x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(opv:H->B->B) d (opv (g:H) ((Dvi:B->B) x)) = opv g (opv d (Dvi x))`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[]; AP_TERM_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MODULE_HOMOMORPHISM_PAIRED] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `prod_module (V:B group,(e:A->B->B))
         (V,e)`; `(V:B group,(e:A->B->B))`;
                       `\z:B#B. (e:A->B->B) (ring_add r c (ring_1 r))
                         ((opv:H->B->B) d (FST z))`;
                       `\z:B#B. group_inv (V:B group) ((opv:H->B->B) h0 (opv d
                         (SND z)))`]
          MODULE_HOMOMORPHISM_GROUP_MUL_GEN) THEN ASM_SIMP_TAC[FST];
        MP_TAC(ISPECL [`r:A ring`; `prod_module (V:B group,(e:A->B->B))
          (V,e)`; `(V:B group,(e:A->B->B))`;
                       `\z:B#B. group_inv (V:B group) ((opv:H->B->B) h0 (opv d
                         (FST z)))`;
                       `\z:B#B. (e:A->B->B) (ring_add r c (ring_1 r)) (SND z)`]
          MODULE_HOMOMORPHISM_GROUP_MUL_GEN) THEN ASM_SIMP_TAC[FST]];
      REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`h:H`; `x:B`; `y:B`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `h:H = h0` THEN
      MODULE_DEEP_ASM_SIMP_TAC[PAIR_EQ; FST; SND; GROUP_MUL; GROUP_INV;
                               GROUP_ID; RING_ADD; RING_1] THEN
      TRY(REPEAT CONJ_TAC THEN QH_ABEL_TAC `V:B group`)]) in
  let QH_DEG_AL_JOIOTAO = prove
   (`!r (V:B group) (e:A->B->B) (W:C group) (ew:A->C->C) (iota:B->C) (j:C->B)
      (w:C->C) (Tv:B->B) (Dv:B->B) (Dw:C->C) c iotaO jO.
      module r (V,e) /\ module r (W,ew) /\ c IN ring_carrier r /\
      module_homomorphism r ((V,e),(W,ew)) iota /\
      module_homomorphism r ((W,ew),(V,e)) j /\
      module_homomorphism r ((W,ew),(W,ew)) w /\
      module_homomorphism r ((V,e),(V,e)) Dv /\
      module_homomorphism r ((W,ew),(W,ew)) Dw /\
      (!x. x IN group_carrier V ==> iota (Dv x) = Dw (iota x)) /\
      (!y. y IN group_carrier W ==> j (Dw y) = Dv (j y)) /\
      (!x. x IN group_carrier V ==> j (iota x) = e (ring_add r c (ring_1 r))
        x) /\
      (!x. x IN group_carrier V ==> j (w (iota x)) = Tv (Dv x)) /\
      (!y. y IN group_carrier W ==> w (w y) = Dw y) /\
      iotaO = (\z. group_mul W (iota (FST z)) (w (iota (SND z)))) /\
      jO = (\y. (j y,j (w y)))
      ==> !x y. x IN group_carrier V /\ y IN group_carrier V
                ==> jO (iotaO (x,y)) =
                    (group_mul V (e (ring_add r c (ring_1 r)) x) (Tv (Dv y)),
                     group_mul V (Tv (Dv x))
                       (e (ring_add r c (ring_1 r)) (Dv y)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    REPEAT STRIP_TAC THEN
    MODULE_DEEP_ASM_SIMP_TAC[PAIR_EQ; FST; SND; GROUP_MUL; GROUP_INV; GROUP_ID;
                             RING_ADD; RING_1]) in
  let QH_DEG_AL_ADJDET = prove
   (`!r (V:B group) (e:A->B->B) (Tv:B->B) (Dv:B->B) c adjO Mo detV.
      module r (V,e) /\ c IN ring_carrier r /\
      module_homomorphism r ((V,e),(V,e)) Tv /\
      module_homomorphism r ((V,e),(V,e)) Dv /\
      (!x. x IN group_carrier V ==> Tv (Dv x) = Dv (Tv x)) /\
      adjO = (\z. (group_mul V (e (ring_add r c (ring_1 r)) (Dv (FST z)))
                               (group_inv V (Tv (Dv (SND z)))),
                   group_mul V (group_inv V (Tv (Dv (FST z))))
                               (e (ring_add r c (ring_1 r)) (SND z)))) /\
      Mo = (\z. (group_mul V (e (ring_add r c (ring_1 r)) (FST z))
                             (Tv (Dv (SND z))),
                 group_mul V (Tv (Dv (FST z)))
                             (e (ring_add r c (ring_1 r)) (Dv (SND z))))) /\
      detV = (\x. group_mul V
                    (e (ring_mul r (ring_add r c (ring_1 r))
                                   (ring_add r c (ring_1 r))) (Dv x))
                    (group_inv V (Tv (Dv (Tv (Dv x))))))
      ==> !x y. x IN group_carrier V /\ y IN group_carrier V
                ==> adjO (Mo (x,y)) = (detV x,detV y) /\
                    Mo (adjO (x,y)) = (detV x,detV y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`]
      MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `Tv:B->B`]
      MODULE_ENDOMORPHISM_GROUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `Dv:B->B`]
      MODULE_ENDOMORPHISM_GROUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MODULE_DEEP_ASM_SIMP_TAC[PAIR_EQ; FST; SND; GROUP_MUL; GROUP_INV; GROUP_ID;
                             RING_ADD; RING_MUL; RING_1] THEN
    REPEAT CONJ_TAC THEN QH_ABEL_TAC `V:B group`) in
  let QH_ML_MAP = prove
   (`!r (V:B group) (e:A->B->B) (W:C group) (ew:A->C->C) (gens:G->bool) op1 op2
      (k:K ring) (alg:A->K) th S (f:B->C).
      module r (V,e) /\ module r (W,ew) /\
      (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op1 g)) /\
      (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                ==> op1 g (op1 g' x) = op1 g' (op1 g x)) /\
      (!g. g IN gens ==> module_homomorphism r ((W,ew),(W,ew)) (op2 g)) /\
      (!g g' y. g IN gens /\ g' IN gens /\ y IN group_carrier W
                ==> op2 g (op2 g' y) = op2 g' (op2 g y)) /\
      field k /\ ring_homomorphism (r,k) alg /\
      (!g. g IN gens ==> th g IN ring_carrier k) /\
      ring_carrier(poly_ring r gens) DIFF
      cohcarrier_heckedata_mtheta r gens k alg th = S /\
      module_homomorphism r ((V,e),(W,ew)) f /\
      (!g x. g IN gens /\ x IN group_carrier V ==> f (op1 g x) = op2 g (f x))
      ==> ?F. module_homomorphism (ring_localization (poly_ring r gens) S)
               (module_localization (poly_ring r gens) S
                  (cohcarrier_heckedata_module r (V,e) gens op1),
                module_localization (poly_ring r gens) S
                  (cohcarrier_heckedata_module r (W,ew) gens op2)) F /\
              !x. x IN group_carrier V
                  ==> F (module_fractionate (poly_ring r gens) S
                          (cohcarrier_heckedata_module r (V,e) gens op1) x) =
                      module_fractionate (poly_ring r gens) S
                        (cohcarrier_heckedata_module r (W,ew) gens op2) (f x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `W:C group`; `ew:A->C->C`; `gens:G->bool`;
                   `op2:G->C->C`; `k:K ring`; `alg:A->K`; `th:G->K`;
                   `S:((G->num)->A)->bool`] QH_ML_LOC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_multsys (poly_ring r (gens:G->bool))
      (S:((G->num)->A)->bool)`
    ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
      MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module (ring_localization (poly_ring r (gens:G->bool))
       (S:((G->num)->A)->bool))
        (module_localization (poly_ring r gens) S
           (cohcarrier_heckedata_module r (W:C group,ew:A->C->C) gens op2))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `W:C group`; `ew:A->C->C`; `gens:G->bool`;
                     `op2:G->C->C`; `k:K ring`; `alg:A->K`; `th:G->K`]
        MODULE_COHCARRIER_HECKEDATA_ML) THEN
      ASM_REWRITE_TAC[cohcarrier_heckedata_ml];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[module_homomorphism] o
      check (fun th -> rand(concl th) = `f:B->C`)) THEN
    SUBGOAL_THEN `!x. x IN group_carrier V ==> (f:B->C) x IN group_carrier W`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (V:B group,W:C group) (f:B->C)` THEN
      SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism (V:B group,
        FST(module_localization (poly_ring r (gens:G->bool))
          (S:((G->num)->A)->bool)
           (cohcarrier_heckedata_module r (W:C group,ew:A->C->C) gens op2)))
        (\x. module_fractionate (poly_ring r gens) S
               (cohcarrier_heckedata_module r (W,ew) gens op2) ((f:B->C) x))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `W:C group` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                   `op1:G->B->B`; `S:((G->num)->A)->bool`;
                   `ring_localization (poly_ring r (gens:G->bool))
                     (S:((G->num)->A)->bool)`;
                   (let lt = `ring_localization (poly_ring r (gens:G->bool))
                                (S:((G->num)->A)->bool)` in
                    let z = mk_var("z",hd(snd(dest_type(type_of lt)))) in
                    mk_abs(z,z));
                   `FST(module_localization (poly_ring r (gens:G->bool))
                      (S:((G->num)->A)->bool)
                      (cohcarrier_heckedata_module r (W:C group,ew:A->C->C)
                        gens op2))`;
                   `SND(module_localization (poly_ring r (gens:G->bool))
                      (S:((G->num)->A)->bool)
                      (cohcarrier_heckedata_module r (W:C group,ew:A->C->C)
                        gens op2))`;
                   `\x. module_fractionate (poly_ring r (gens:G->bool))
                          (S:((G->num)->A)->bool)
                          (cohcarrier_heckedata_module r (W:C
                            group,ew:A->C->C) gens op2)
                          ((f:B->C) x)`]
      QH_HECKEDATA_LOCALIZED_LIFT) THEN
    ASM_REWRITE_TAC[PAIR; RING_HOMOMORPHISM_ID] THEN BETA_TAC THEN
    ASM_SIMP_TAC[ETA_AX; PAIR]) in
  let QH_ISO_FROM_ADJ = prove
   (`!(l:L ring) (M:X group) (sm:L->X->X) (N:Y group) (Q:Z group) (sq:L->Z->Z)
      (F:X->Y) (G:Y->Z) (H:Z->X) A.
      module l (M,sm) /\ module l (Q,sq) /\ ring_unit l A /\
      (!m. m IN group_carrier M ==> F m IN group_carrier N) /\
      (!n. n IN group_carrier N ==> G n IN group_carrier Q) /\
      (!q. q IN group_carrier Q ==> H q IN group_carrier M) /\
      (!n1 n2. n1 IN group_carrier N /\ n2 IN group_carrier N /\ G n1 = G n2
               ==> n1 = n2) /\
      (!m. m IN group_carrier M ==> H (G (F m)) = sm A m) /\
      (!q. q IN group_carrier Q ==> G (F (H q)) = sq A q)
      ==> (!m1 m2. m1 IN group_carrier M /\ m2 IN group_carrier M /\ F m1 = F m2
                   ==> m1 = m2) /\
          (!n. n IN group_carrier N ==> ?m. m IN group_carrier M /\ F m = n)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    SUBGOAL_THEN `ring_inv l A IN ring_carrier (l:L ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `!m. m IN group_carrier M ==> (sm:L->X->X) (ring_inv l A) (sm
      A m) = m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module (l:L ring) (M:X group,sm:L->X->X)`)) THEN
      MP_TAC(MATCH_MP MODULE_1_SMUL
        (ASSUME `module (l:L ring) (M:X group,sm:L->X->X)`)) THEN
      ASM_SMT_TAC[RING_MUL_LINV];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z. z IN group_carrier Q ==> (sq:L->Z->Z) A (sq (ring_inv l
      A) z) = z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module (l:L ring) (Q:Z group,sq:L->Z->Z)`)) THEN
      MP_TAC(MATCH_MP MODULE_1_SMUL
        (ASSUME `module (l:L ring) (Q:Z group,sq:L->Z->Z)`)) THEN
      ASM_SMT_TAC[RING_MUL_RINV];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(sm:L->X->X) A m1 = sm A m2` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
      X_GEN_TAC `n:Y` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(sq:L->Z->Z) (ring_inv l A) ((G:Y->Z) n) IN group_carrier Q`
      ASSUME_TAC THENL
       [MP_TAC(MATCH_MP MODULE_SMUL
          (ASSUME `module (l:L ring) (Q:Z group,sq:L->Z->Z)`)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `(H:Z->X) ((sq:L->Z->Z) (ring_inv l A) ((G:Y->Z) n))` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(ASSUME `!n1 n2. n1 IN group_carrier N /\ n2 IN
        group_carrier N /\
                       (G:Y->Z) n1 = G n2 ==> n1 = n2`) THEN
      ASM_SIMP_TAC[]]) in
  let QH_LOCALIZED_INJECTIVE = prove
   (`!(R:A ring) (S:A->bool) (M:B group#(A->B->B)) (N:C group#(A->C->C))
      (f0:B->C) (FL:(B#A->bool)->(C#A->bool)) (u:A).
      ring_multsys R S /\ module R M /\ module R N /\
      module_homomorphism R (M,N) f0 /\
      module_homomorphism (ring_localization R S)
        (module_localization R S M,module_localization R S N) FL /\
      (!x. x IN group_carrier(FST M)
           ==> FL(module_fractionate R S M x) = module_fractionate R S N (f0
             x)) /\
      u IN ring_carrier R /\
      ring_unit (ring_localization R S)
        (ring_sub (ring_localization R S) (ring_fractionate R S u)
                  (ring_1 (ring_localization R S))) /\
      (!x. x IN group_carrier(FST M) /\ f0 x = group_id(FST N)
           ==> SND M u x = x)
      ==> !z1 z2. z1 IN group_carrier(FST(module_localization R S M)) /\
                  z2 IN group_carrier(FST(module_localization R S M)) /\
                  FL z1 = FL z2
                  ==> z1 = z2`,
    let MHG = prove
     (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
          module_homomorphism r (M,N) f
          ==> group_homomorphism (FST M,FST N) f /\
              !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                    ==> f(SND M a x) = SND N a (f x)`,
      REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism; FST; SND] THEN
      SIMP_TAC[])
    and MODP = prove
     (`!r (M:B group#(A->B->B)). module r M ==> module r (FST M,SND M)`,
      REWRITE_TAC[PAIR]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `module (ring_localization R S)
        (module_localization R S (M:B group#(A->B->B))) /\
      module (ring_localization R S)
        (module_localization R S (N:C group#(A->C->C)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MHG)) THEN
    MP_TAC(MATCH_MP MODULE_SMUL (MATCH_MP MODP
      (ASSUME `module (R:A ring) (M:B group#(A->B->B))`))) THEN
    MP_TAC(MATCH_MP MODULE_MUL_SMUL (MATCH_MP MODP
      (ASSUME `module (R:A ring) (M:B group#(A->B->B))`))) THEN
    MP_TAC(MATCH_MP MODULE_SUB_SMUL (MATCH_MP MODP
      (ASSUME `module (ring_localization R S)
                 (module_localization R S (M:B group#(A->B->B)))`))) THEN
    MP_TAC(MATCH_MP MODULE_1_SMUL (MATCH_MP MODP
      (ASSUME `module (ring_localization R S)
                 (module_localization R S (M:B group#(A->B->B)))`))) THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `!x:B. x IN group_carrier(FST(M:B group#(A->B->B)))
            ==> (f0:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (FST(M:B group#(A->B->B)),
                                       FST(N:C group#(A->C->C))) (f0:B->C)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_monomorphism (FST(module_localization R S (M:B group#(A->B->B))),
                          FST(module_localization R S (N:C group#(A->C->C))))
                         (FL:(B#A->bool)->(C#A->bool))`
    MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[group_monomorphism] THEN MESON_TAC[]] THEN
    ASM_REWRITE_TAC[GROUP_MONOMORPHISM_ALT; IMP_CONJ] THEN
    X_GEN_TAC `w:B#A->bool` THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `a:A`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `(FL:(B#A->bool)->(C#A->bool)) (module_localequiv R S M (x,a)) =
      module_localequiv R S (N:C group#(A->C->C)) ((f0:B->C) x,a)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MODULE_LOCALEQUIV_SPLIT] THEN
      ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_1;
                   MODULE_FRACTIONATE_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQ_0] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `t:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `SND (M:B group#(A->B->B)) (u:A) (SND M t (x:B)) = SND M t x`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN
        CONJ_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) ORELSE
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_fractionate (R:A ring) S M (SND M (t:A) (x:B)) =
      group_id(FST(module_localization R S (M:B group#(A->B->B))))`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`ring_localization R (S:A->bool)`;
        `module_localization R S (M:B group#(A->B->B))`;
        `ring_sub (ring_localization R S) (ring_fractionate R S (u:A))
                  (ring_1 (ring_localization R S))`;
        `module_fractionate (R:A ring) S (M:B group#(A->B->B))
           (SND M (t:A) (x:B))`]
       MODULE_SMUL_UNIT_EQ_ID) THEN
      ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `ring_fractionate R S (u:A) IN ring_carrier(ring_localization R S)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN
       `SND (M:B group#(A->B->B)) t (x:B) IN group_carrier(FST M)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `module_fractionate R S M (SND (M:B group#(A->B->B)) t (x:B)) IN
        group_carrier(FST(module_localization R S M))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER]; ALL_TAC]
        THEN
      ASM_SIMP_TAC[RING_1] THEN
      MP_TAC(ISPECL [`R:A ring`; `S:A->bool`; `M:B group#(A->B->B)`]
        MODULE_HOMOMORPHISM_FRACTIONATE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP MHG) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN(fun th ->
        ASM_SIMP_TAC[GSYM th; GROUP_DIV_REFL; MODULE_FRACTIONATE_IN_CARRIER]);
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULE_FRACTIONATE_EQ_0] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `t':A` THEN STRIP_TAC THEN
    EXISTS_TAC `ring_mul R (t':A) t` THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[ring_multsys]) in
  let QH_COMPANION_B_ACT = prove
   (`!(l:L ring) (M:Z group) (sm:L->Z->Z) xd yh qc (TT:Z->Z) (Di:Z->Z).
      module l (M,sm) /\ xd IN ring_carrier l /\ yh IN ring_carrier l /\
      qc IN ring_carrier l /\
      (!w. w IN group_carrier M ==> TT w IN group_carrier M) /\
      (!w. w IN group_carrier M ==> Di w IN group_carrier M) /\
      (!w. w IN group_carrier M ==> sm xd (TT w) = TT (sm xd w)) /\
      (!w. w IN group_carrier M ==> sm xd (Di w) = w) /\
      (!w. w IN group_carrier M
           ==> sm yh (sm yh w) = group_div M (TT (sm yh w)) (sm qc (Di w)))
      ==> !w. w IN group_carrier M
              ==> sm (ring_add l (ring_mul l xd (ring_mul l yh yh)) qc) w =
                  TT (sm xd (sm yh w))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:Z` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
       [MODULE_SMUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL; MODULE_SMUL_DIV]) THEN
    SUBGOAL_THEN `sm (xd:L) (sm qc ((Di:Z->Z) w)) = (sm:L->Z->Z) qc w`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(sm:L->Z->Z) qc (sm xd ((Di:Z->Z) w))` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      MP_TAC(SPECL [`xd:L`; `qc:L`; `(Di:Z->Z) w`]
        (MATCH_MP MODULE_SMUL_SMUL_SYM
          (ASSUME `module (l:L ring) (M:Z group,sm:L->Z->Z)`))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    REWRITE_TAC[group_div] THEN
    DEEP_ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                      GROUP_MUL_RID]) in
  let QH_A1_ACT = prove
   (`!(l:L ring) (M:Z group) (sm:L->Z->Z) xd yh a2 bb (TT:Z->Z).
      module l (M,sm) /\ xd IN ring_carrier l /\ yh IN ring_carrier l /\
      a2 IN ring_carrier l /\ bb IN ring_carrier l /\
      (!w. w IN group_carrier M ==> TT w IN group_carrier M) /\
      (!w. w IN group_carrier M ==> sm xd (TT w) = TT (sm xd w)) /\
      (!w. w IN group_carrier M ==> sm yh (TT w) = TT (sm yh w)) /\
      (!w. w IN group_carrier M ==> sm bb w = TT (sm xd (sm yh w)))
      ==> !w. w IN group_carrier M
              ==> sm (ring_sub l
                       (ring_mul l a2
                          (ring_mul l xd (ring_mul l (ring_mul l xd yh)
                                                     (ring_mul l xd yh))))
                       (ring_mul l (ring_mul l xd xd) (ring_mul l bb bb))) w =
                  sm (ring_mul l (ring_mul l xd yh) (ring_mul l xd yh))
                     (group_div M (sm a2 (sm xd w))
                                  (TT (sm xd (TT (sm xd w)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:Z` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
       [MODULE_SMUL; MODULE_SUB_SMUL; MODULE_MUL_SMUL; MODULE_SMUL_DIV]) THEN
    DEEP_ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
    MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM
      (ASSUME `module (l:L ring) (M:Z group,sm:L->Z->Z)`)) THEN
    DISCH_THEN(fun th -> DEEP_ASM_SIMP_TAC[th])) in
  let QH_A1_ACT_HECKE = prove
   (`!r (G:Z group) (e:A->Z->Z) (gens:H->bool) op h0 d c (TT:Z->Z) (Di:Z->Z).
      module r (G,e) /\
      (!h. h IN gens ==> module_homomorphism r ((G,e),(G,e)) (op h)) /\
      (!h h' z. h IN gens /\ h' IN gens /\ z IN group_carrier G
                ==> op h (op h' z) = op h' (op h z)) /\
      h0 IN gens /\ d IN gens /\ c IN ring_carrier r /\
      (!z. z IN group_carrier G ==> TT z IN group_carrier G) /\
      (!z. z IN group_carrier G ==> Di z IN group_carrier G) /\
      (!z. z IN group_carrier G ==> op d (TT z) = TT (op d z)) /\
      (!z. z IN group_carrier G ==> op h0 (TT z) = TT (op h0 z)) /\
      (!z. z IN group_carrier G ==> op d (Di z) = z) /\
      (!z. z IN group_carrier G
           ==> op h0 (op h0 z) = group_div G (TT (op h0 z)) (e c (Di z)))
      ==> !z. z IN group_carrier G
              ==> SND(cohcarrier_heckedata_module r (G,e) gens op)
                   (ring_sub (poly_ring r gens)
                     (ring_mul (poly_ring r gens)
                       (poly_const r (ring_mul r (ring_add r c (ring_1 r))
                                                 (ring_add r c (ring_1 r))))
                       (ring_mul (poly_ring r gens) (poly_var r d)
                         (ring_mul (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0))
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0)))))
                     (ring_mul (poly_ring r gens)
                       (ring_mul (poly_ring r gens) (poly_var r d)
                                                    (poly_var r d))
                       (ring_mul (poly_ring r gens)
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))))) z =
                  SND(cohcarrier_heckedata_module r (G,e) gens op)
                   (ring_mul (poly_ring r gens)
                     (ring_mul (poly_ring r gens) (poly_var r d)
                                                  (poly_var r h0))
                     (ring_mul (poly_ring r gens) (poly_var r d)
                                                  (poly_var r h0)))
                   (group_div G
                     (e (ring_mul r (ring_add r c (ring_1 r))
                                    (ring_add r c (ring_1 r))) (op d z))
                     (TT (op d (TT (op d z)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:Z group`; `e:A->Z->Z`; `gens:H->bool`;
                   `op:H->Z->Z`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:Z group`; `e:A->Z->Z`; `gens:H->bool`;
                   `op:H->Z->Z`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
    ASM_REWRITE_TAC[cohcarrier_heckedata_module] THEN DISCH_TAC THEN
    REWRITE_TAC[cohcarrier_heckedata_module] THEN
    SUBGOAL_THEN `!h z. h IN gens /\ z IN group_carrier G
                        ==> (op:H->Z->Z) h z IN group_carrier G`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `h:H` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "module_homomorphism")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `s = cohcarrier_heckedata_op_alg_hom r (G:Z group,e:A->Z->Z)
                      (gens:H->bool) op` THEN
    SUBGOAL_THEN
     `(!z. z IN group_carrier G ==> (s:((H->num)->A)->Z->Z) (poly_var r d) z =
       op d z) /\
      (!z. z IN group_carrier G ==> s (poly_var r h0) z = (op:H->Z->Z) h0 z) /\
      (!a z. a IN ring_carrier r /\ z IN group_carrier G
             ==> s (poly_const r a) z = (e:A->Z->Z) a z)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`; `G:Z group`;
      `s:((H->num)->A)->Z->Z`; `poly_var (r:A ring) (d:H)`; `poly_var (r:A
        ring) (h0:H)`;
      `poly_const r (c:A):(H->num)->A`; `TT:Z->Z`; `Di:Z->Z`]
      QH_COMPANION_B_ACT) THEN
    ASM_SIMP_TAC[POLY_VAR; POLY_CONST] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`; `G:Z group`;
      `s:((H->num)->A)->Z->Z`; `poly_var (r:A ring) (d:H)`; `poly_var (r:A
        ring) (h0:H)`;
      `poly_const r (ring_mul r (ring_add r c (ring_1 r))
                                (ring_add r (c:A) (ring_1 r))):(H->num)->A`;
      `ring_add (poly_ring (r:A ring) (gens:H->bool))
         (ring_mul (poly_ring r gens) (poly_var r (d:H))
           (ring_mul (poly_ring r gens) (poly_var r (h0:H)) (poly_var r h0)))
         (poly_const r (c:A))`;
      `TT:Z->Z`] QH_A1_ACT) THEN
    ASM_SIMP_TAC[POLY_VAR; POLY_CONST; RING_ADD; RING_MUL; RING_1] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1]) in
  let QH_COMPANION_RELS = prove
   (`!r (V:B group) (e:A->B->B) (Tv:B->B) (Dv:B->B) (Dvi:B->B) c comp comp'.
      module r (V,e) /\ c IN ring_carrier r /\
      module_homomorphism r ((V,e),(V,e)) Tv /\
      module_homomorphism r ((V,e),(V,e)) Dv /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      (!x. x IN group_carrier V ==> Tv (Dv x) = Dv (Tv x)) /\
      (!x. x IN group_carrier V ==> Dv (Dvi x) = x /\ Dvi (Dv x) = x) /\
      comp = (\z. (group_mul V (Tv (FST z)) (e c (SND z)),
                   group_inv V (Dvi (FST z)))) /\
      comp' = (\z. (e c (Dvi (SND z)),
                    group_mul V (Tv (SND z)) (group_inv V (FST z))))
      ==> !x y. x IN group_carrier V /\ y IN group_carrier V
                ==> comp (comp (x,y)) =
                    group_div (prod_group V V)
                     (Tv (FST (comp (x,y))),Tv (SND (comp (x,y))))
                     (e c (Dvi x),e c (Dvi y)) /\
                    comp (Tv x,Tv y) =
                    (Tv (FST (comp (x,y))),Tv (SND (comp (x,y)))) /\
                    comp' (comp' (x,y)) =
                    group_div (prod_group V V)
                     (Tv (FST (comp' (x,y))),Tv (SND (comp' (x,y))))
                     (e c (Dvi x),e c (Dvi y)) /\
                    comp' (Tv x,Tv y) =
                    (Tv (FST (comp' (x,y))),Tv (SND (comp' (x,y))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`]
      MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; t]
        MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) [`Tv:B->B`; `Dv:B->B`; `Dvi:B->B`] THEN
    SUBGOAL_THEN `!x. x IN group_carrier V ==> (Dvi:B->B) (Tv x) = Tv (Dvi x)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      (SUBGOAL_THEN `(Tv:B->B) x = Tv (Dv ((Dvi:B->B) x))` SUBST1_TAC THENL
        [AP_TERM_TAC THEN ASM_SIMP_TAC[]; ALL_TAC]) THEN
      (SUBGOAL_THEN `(Tv:B->B) (Dv ((Dvi:B->B) x)) = Dv (Tv (Dvi x))`
       SUBST1_TAC THENL
        [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_SIMP_TAC[] THEN NO_TAC);
         ASM_SIMP_TAC[]]);
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[group_div; PROD_GROUP; FST; SND] THEN
    MODULE_DEEP_ASM_SIMP_TAC[PAIR_EQ; FST; SND; GROUP_MUL; GROUP_INV; GROUP_ID;
                             RING_ADD; RING_MUL; RING_1] THEN
    REPEAT CONJ_TAC THEN QH_ABEL_TAC `V:B group`) in
  let QH_A1_ACT_PROD = prove
   (`!r (V:B group) (e:A->B->B) (gens:H->bool) (opv:H->B->B)
      (opu:H->B#B->B#B) h0 d c (Dvi:B->B) (detV:B->B).
      module r (V,e) /\
      (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
      (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
                ==> opv h (opv h' x) = opv h' (opv h x)) /\
      h0 IN gens /\ d IN gens /\ ~(d = h0) /\ c IN ring_carrier r /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      (!x. x IN group_carrier V ==> opv d (Dvi x) = x /\ Dvi (opv d x) = x) /\
      (!h. h IN gens
           ==> module_homomorphism r
                (prod_module (V,e) (V,e),prod_module (V,e) (V,e)) (opu h)) /\
      (!h h' z. h IN gens /\ h' IN gens /\ z IN group_carrier (prod_group V V)
                ==> opu h (opu h' z) = opu h' (opu h z)) /\
      (!h z. ~(h = h0) ==> opu h z = (opv h (FST z),opv h (SND z))) /\
      (!x y. x IN group_carrier V /\ y IN group_carrier V
             ==> opu h0 (opu h0 (x,y)) =
                 group_div (prod_group V V)
                  (opv h0 (FST (opu h0 (x,y))),opv h0 (SND (opu h0 (x,y))))
                  (e c (Dvi x),e c (Dvi y)) /\
                 opu h0 (opv h0 x,opv h0 y) =
                 (opv h0 (FST (opu h0 (x,y))),opv h0 (SND (opu h0 (x,y))))) /\
      detV = (\x. group_mul V
                   (e (ring_mul r (ring_add r c (ring_1 r))
                                  (ring_add r c (ring_1 r))) (opv d x))
                   (group_inv V (opv h0 (opv d (opv h0 (opv d x))))))
      ==> !x y. x IN group_carrier V /\ y IN group_carrier V
                ==> SND(cohcarrier_heckedata_module r (prod_module (V,e)
                  (V,e)) gens opu)
                   (ring_sub (poly_ring r gens)
                     (ring_mul (poly_ring r gens)
                       (poly_const r (ring_mul r (ring_add r c (ring_1 r))
                                                 (ring_add r c (ring_1 r))))
                       (ring_mul (poly_ring r gens) (poly_var r d)
                         (ring_mul (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0))
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0)))))
                     (ring_mul (poly_ring r gens)
                       (ring_mul (poly_ring r gens) (poly_var r d)
                                                    (poly_var r d))
                       (ring_mul (poly_ring r gens)
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))))) (x,y) =
                  SND(cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
                    gens opu)
                   (ring_mul (poly_ring r gens)
                     (ring_mul (poly_ring r gens) (poly_var r d)
                                                  (poly_var r h0))
                     (ring_mul (poly_ring r gens) (poly_var r d)
                                                  (poly_var r h0))) (detV
                                        x,detV y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!h x. h IN gens /\ x IN group_carrier V
                        ==> (opv:H->B->B) h x IN group_carrier V`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `module_homomorphism r ((V:B group,e:A->B->B),(V,e))
                     ((opv:H->B->B) h)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN group_carrier V ==> (Dvi:B->B) x IN group_carrier V`
    ASSUME_TAC THENL
     [UNDISCH_TAC `module_homomorphism r ((V:B group,e:A->B->B),(V,e))
                    (Dvi:B->B)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `prod_group (V:B group) V`;
      `SND(prod_module (V:B group,e:A->B->B) (V,e))`; `gens:H->bool`;
      `opu:H->B#B->B#B`; `h0:H`; `d:H`; `c:A`;
      `\z:B#B. ((opv:H->B->B) h0 (FST z),opv h0 (SND z))`;
      `\z:B#B. ((Dvi:B->B) (FST z),Dvi (SND z))`] QH_A1_ACT_HECKE) THEN
    SUBGOAL_THEN `(prod_group V V,SND(prod_module (V,e) (V,e))) =
                  prod_module (V:B group,e:A->B->B) (V,e)`
    (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[prod_module]; ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_PROD_MODULE] THEN
      REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; prod_module] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      ASM_SIMP_TAC[PAIR_EQ];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(x:B,y:B)`) THEN
    ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[prod_module; group_div; PROD_GROUP] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN ASM_SIMP_TAC[]) in
  let QH_A1_ACT_OPUS = prove
   (`!r (V:B group) (e:A->B->B) (gens:H->bool) (opv:H->B->B) h0 d (Dvi:B->B) c
      (opu:H->B#B->B#B) (opu':H->B#B->B#B) (detV:B->B).
      module r (V,e) /\
      (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
      (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
                ==> opv h (opv h' x) = opv h' (opv h x)) /\
      h0 IN gens /\ d IN gens /\ ~(d = h0) /\ c IN ring_carrier r /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      (!x. x IN group_carrier V ==> opv d (Dvi x) = x /\ Dvi (opv d x) = x) /\
      opu = (\h z. if h = h0
                   then (group_mul V (opv h0 (FST z)) (e c (SND z)),
                         group_inv V (Dvi (FST z)))
                   else (opv h (FST z),opv h (SND z))) /\
      opu' = (\h z. if h = h0
                    then (e c (Dvi (SND z)),
                          group_mul V (opv h0 (SND z)) (group_inv V (FST z)))
                    else (opv h (FST z),opv h (SND z))) /\
      detV = (\x. group_mul V
                   (e (ring_mul r (ring_add r c (ring_1 r))
                                  (ring_add r c (ring_1 r))) (opv d x))
                   (group_inv V (opv h0 (opv d (opv h0 (opv d x))))))
      ==> (!x y. x IN group_carrier V /\ y IN group_carrier V
             ==> SND(cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
               gens opu)
                   (ring_sub (poly_ring r gens)
                     (ring_mul (poly_ring r gens)
                       (poly_const r (ring_mul r (ring_add r c (ring_1 r))
                                                 (ring_add r c (ring_1 r))))
                       (ring_mul (poly_ring r gens) (poly_var r d)
                         (ring_mul (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0))
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0)))))
                     (ring_mul (poly_ring r gens)
                       (ring_mul (poly_ring r gens) (poly_var r d)
                                                    (poly_var r d))
                       (ring_mul (poly_ring r gens)
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))))) (x,y) =
                  SND(cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
                    gens opu)
                   (ring_mul (poly_ring r gens)
                     (ring_mul (poly_ring r gens) (poly_var r d)
                                                  (poly_var r h0))
                     (ring_mul (poly_ring r gens) (poly_var r d)
                                                  (poly_var r h0))) (detV
                                        x,detV y)) /\
      (!x y. x IN group_carrier V /\ y IN group_carrier V
             ==> SND(cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
               gens opu')
                   (ring_sub (poly_ring r gens)
                     (ring_mul (poly_ring r gens)
                       (poly_const r (ring_mul r (ring_add r c (ring_1 r))
                                                 (ring_add r c (ring_1 r))))
                       (ring_mul (poly_ring r gens) (poly_var r d)
                         (ring_mul (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0))
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0)))))
                     (ring_mul (poly_ring r gens)
                       (ring_mul (poly_ring r gens) (poly_var r d)
                                                    (poly_var r d))
                       (ring_mul (poly_ring r gens)
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))))) (x,y) =
                  SND(cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
                    gens opu')
                   (ring_mul (poly_ring r gens)
                     (ring_mul (poly_ring r gens) (poly_var r d)
                                                  (poly_var r h0))
                     (ring_mul (poly_ring r gens) (poly_var r d)
                                                  (poly_var r h0))) (detV
                                        x,detV y))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `opv:H->B->B`;
                   `h0:H`; `d:H`; `Dvi:B->B`; `c:A`; `opu:H->B#B->B#B`]
                     QH_COMPANION_OPU) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `opv:H->B->B`;
                   `h0:H`; `d:H`; `Dvi:B->B`; `c:A`; `opu':H->B#B->B#B`]
                     QH_COMPANION_OPU2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `(opv:H->B->B) h0`;
      `(opv:H->B->B) d`; `Dvi:B->B`; `c:A`; `(opu:H->B#B->B#B) h0`;
      `(opu':H->B#B->B#B) h0`] QH_COMPANION_RELS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `(!h z. ~(h = h0) ==> (opu:H->B#B->B#B) h z = (opv h (FST z),opv h (SND
       z))) /\
      (!h z. ~(h = h0) ==> (opu':H->B#B->B#B) h z = (opv h (FST z),opv h (SND
        z)))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      mem (fst(dest_var(lhs(concl th)))) ["opu"; "opu'"]))) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
        `opv:H->B->B`; `opu:H->B#B->B#B`; `h0:H`; `d:H`; `c:A`; `Dvi:B->B`;
        `detV:B->B`] QH_A1_ACT_PROD);
      MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
        `opv:H->B->B`; `opu':H->B#B->B#B`; `h0:H`; `d:H`; `c:A`; `Dvi:B->B`;
        `detV:B->B`] QH_A1_ACT_PROD)] THEN
    ANTS_TAC THEN SIMP_TAC[] THEN ASM_SIMP_TAC[]) in
  let QH_LOC_ADJ_COMPOSE = prove
   (`!(R:P ring) S (M0:B group#(P->B->B)) (N0:C group#(P->C->C))
      (Q0:D group#(P->D->D)) FL GL AL (f0:B->C) (g0:C->D) (a0:D->B) A1 U2.
      ring_multsys R S /\ module R M0 /\ module R N0 /\ module R Q0 /\
      module_homomorphism (ring_localization (R:P ring) S)
        (module_localization R S (M0:B group#(P->B->B)),module_localization R
        S (N0:C group#(P->C->C))) FL /\
      module_homomorphism (ring_localization (R:P ring) S)
        (module_localization R S (N0:C group#(P->C->C)),module_localization R
        S (Q0:D group#(P->D->D))) GL /\
      module_homomorphism (ring_localization (R:P ring) S)
        (module_localization R S (Q0:D group#(P->D->D)),module_localization R
        S (M0:B group#(P->B->B))) AL /\
      (!x. x IN group_carrier(FST M0) ==> FL(module_fractionate R S (M0:B
        group#(P->B->B)) x) = module_fractionate R S (N0:C group#(P->C->C))
        (f0 x)) /\
      (!y. y IN group_carrier(FST N0) ==> GL(module_fractionate R S (N0:C
        group#(P->C->C)) y) = module_fractionate R S (Q0:D group#(P->D->D))
        (g0 y)) /\
      (!z. z IN group_carrier(FST Q0) ==> AL(module_fractionate R S (Q0:D
        group#(P->D->D)) z) = module_fractionate R S (M0:B group#(P->B->B))
        (a0 z)) /\
      (!x. x IN group_carrier(FST M0) ==> f0 x IN group_carrier(FST N0)) /\
      (!y. y IN group_carrier(FST N0) ==> g0 y IN group_carrier(FST Q0)) /\
      (!z. z IN group_carrier(FST Q0) ==> a0 z IN group_carrier(FST M0)) /\
      A1 IN ring_carrier R /\ U2 IN ring_carrier R /\
      (!x. x IN group_carrier(FST M0)
           ==> SND M0 U2 (a0 (g0 (f0 x))) = SND M0 A1 x) /\
      (!z. z IN group_carrier(FST Q0)
           ==> SND Q0 U2 (g0 (f0 (a0 z))) = SND Q0 A1 z)
      ==> (!m. m IN group_carrier(FST(module_localization R S (M0:B
        group#(P->B->B))))
               ==> SND(module_localization R S (M0:B group#(P->B->B)))
                 (ring_fractionate (R:P ring) S U2) (AL (GL (FL m))) =
                 SND(module_localization R S (M0:B group#(P->B->B)))
                 (ring_fractionate (R:P ring) S A1) m) /\
          (!q. q IN group_carrier(FST(module_localization R S (Q0:D
            group#(P->D->D))))
               ==> GL (FL (SND(module_localization R S (M0:B group#(P->B->B)))
                 (ring_fractionate (R:P ring) S U2) (AL q))) =
                   SND(module_localization R S (Q0:D group#(P->D->D)))
                     (ring_fractionate (R:P ring) S A1) q)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!m. m IN group_carrier(FST(module_localization R S (M0:B
       group#(P->B->B)))) ==> FL m IN group_carrier(FST(module_localization R
       S (N0:C group#(P->C->C))))) /\
      (!n. n IN group_carrier(FST(module_localization R S (N0:C
        group#(P->C->C)))) ==> GL n IN group_carrier(FST(module_localization R
        S (Q0:D group#(P->D->D))))) /\
      (!q. q IN group_carrier(FST(module_localization R S (Q0:D
        group#(P->D->D)))) ==> AL q IN group_carrier(FST(module_localization R
        S (M0:B group#(P->B->B))))) /\
      (!a m. a IN ring_carrier (ring_localization (R:P ring) S) /\ m IN
        group_carrier(FST(module_localization R S (M0:B group#(P->B->B))))
             ==> FL(SND(module_localization R S (M0:B group#(P->B->B))) a m) =
               SND(module_localization R S (N0:C group#(P->C->C))) a (FL m)) /\
      (!a n. a IN ring_carrier (ring_localization (R:P ring) S) /\ n IN
        group_carrier(FST(module_localization R S (N0:C group#(P->C->C))))
             ==> GL(SND(module_localization R S (N0:C group#(P->C->C))) a n) =
               SND(module_localization R S (Q0:D group#(P->D->D))) a (GL n))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM(fun th ->
        ACCEPT_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th) ORELSE
        ACCEPT_TAC(CONJUNCT2(GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] th)));
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_fractionate (R:P ring) S A1 IN ring_carrier
      (ring_localization (R:P ring) S) /\ ring_fractionate (R:P ring) S U2 IN
      ring_carrier (ring_localization (R:P ring) S)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier(FST(M0:B group#(P->B->B)))
           ==> (a0:D->B) ((g0:C->D) ((f0:B->C) x)) IN group_carrier(FST M0)) /\
      (!z. z IN group_carrier(FST(Q0:D group#(P->D->D)))
           ==> f0 (a0 z) IN group_carrier(FST(N0:C group#(P->C->C))) /\
               g0 (f0 (a0 z)) IN group_carrier(FST Q0))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `module (ring_localization (R:P ring) S) (module_localization
      R S (M0:B group#(P->B->B))) /\ module (ring_localization (R:P ring) S)
      (module_localization R S (Q0:D group#(P->D->D)))` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION]; ALL_TAC] THEN
    CONJ_TAC THENL
     [
  MP_TAC(ISPECL [`R:P ring`; `S:P->bool`; `M0:B group#(P->B->B)`;
    `module_localization R S (M0:B group#(P->B->B))`;
        `SND(module_localization R S (M0:B group#(P->B->B))) (ring_fractionate
          (R:P ring) S U2) o (AL:(D#P->bool)->(B#P->bool)) o
          (GL:(C#P->bool)->(D#P->bool)) o (FL:(B#P->bool)->(C#P->bool))`;
          `SND(module_localization R S (M0:B group#(P->B->B)))
          (ring_fractionate (R:P ring) S A1)`]
        MODULE_LOCALIZATION_HOMOMORPHISM_EQ) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        (MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
          `module_localization R S (M0:B group#(P->B->B))` THEN CONJ_TAC THENL
          [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
            `module_localization R S (Q0:D group#(P->D->D))` THEN CONJ_TAC THENL
            [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
              `module_localization R S (N0:C group#(P->C->C))` THEN CONJ_TAC
              THEN ASM_REWRITE_TAC[] THEN NO_TAC;
             ASM_REWRITE_TAC[]] THEN NO_TAC;
           ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN]]);
        ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN];
        ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER] THEN
        MP_TAC(ISPECL [`R:P ring`; `S:P->bool`; `M0:B group#(P->B->B)`]
          MODULE_HOMOMORPHISM_FRACTIONATE) THEN
        ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM(BETA_RULE(CONJUNCT2 th));
                                          MODULE_FRACTIONATE_IN_CARRIER])];
      MP_TAC(ISPECL [`R:P ring`; `S:P->bool`; `Q0:D group#(P->D->D)`;
        `module_localization R S (Q0:D group#(P->D->D))`;
        `(GL:(C#P->bool)->(D#P->bool)) o (FL:(B#P->bool)->(C#P->bool)) o
          SND(module_localization R S (M0:B group#(P->B->B)))
          (ring_fractionate (R:P ring) S U2) o (AL:(D#P->bool)->(B#P->bool))`;
          `SND(module_localization R S (Q0:D group#(P->D->D)))
          (ring_fractionate (R:P ring) S A1)`]
        MODULE_LOCALIZATION_HOMOMORPHISM_EQ) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        (MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
          `module_localization R S (N0:C group#(P->C->C))` THEN CONJ_TAC THENL
          [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
            `module_localization R S (M0:B group#(P->B->B))` THEN CONJ_TAC THENL
            [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
              `module_localization R S (M0:B group#(P->B->B))` THEN CONJ_TAC
              THENL
              [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN]];
             ASM_REWRITE_TAC[]];
           ASM_REWRITE_TAC[]]);
        ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN];
        ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER] THEN
        MP_TAC(ISPECL [`R:P ring`; `S:P->bool`; `Q0:D group#(P->D->D)`]
          MODULE_HOMOMORPHISM_FRACTIONATE) THEN
        ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM(BETA_RULE(CONJUNCT2 th));
                                          MODULE_FRACTIONATE_IN_CARRIER])]]) in
  let QH_A1_UNITS = prove
   (`!(r:A ring) (gens:H->bool) (k:K ring) (alg:A->K) (th:H->K) h0 d c al be.
      field k /\ ring_homomorphism (r,k) alg /\
      (!g. g IN gens ==> th g IN ring_carrier k) /\
      h0 IN gens /\ d IN gens /\ c IN ring_carrier r /\ alg c = ring_1 k /\
      th d = ring_1 k /\ th h0 = al /\ be IN ring_carrier k /\
      ring_mul k al be = ring_1 k /\ ~(al = be)
      ==> ring_unit (ring_localization (poly_ring r gens) (ring_carrier
        (poly_ring r gens) DIFF cohcarrier_heckedata_mtheta r gens k alg th))
           (ring_fractionate (poly_ring r gens) (ring_carrier (poly_ring r
             gens) DIFF cohcarrier_heckedata_mtheta r gens k alg th)
             (ring_sub (poly_ring r gens)
                     (ring_mul (poly_ring r gens)
                       (poly_const r (ring_mul r (ring_add r c (ring_1 r))
                                                 (ring_add r c (ring_1 r))))
                       (ring_mul (poly_ring r gens) (poly_var r d)
                         (ring_mul (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0))
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0)))))
                     (ring_mul (poly_ring r gens)
                       (ring_mul (poly_ring r gens) (poly_var r d)
                                                    (poly_var r d))
                       (ring_mul (poly_ring r gens)
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c)))))) /\
          ring_unit (ring_localization (poly_ring r gens) (ring_carrier
            (poly_ring r gens) DIFF cohcarrier_heckedata_mtheta r gens k alg
            th))
           (ring_sub (ring_localization (poly_ring r gens) (ring_carrier
             (poly_ring r gens) DIFF cohcarrier_heckedata_mtheta r gens k alg
             th)) (ring_fractionate (poly_ring r gens) (ring_carrier
             (poly_ring r gens) DIFF cohcarrier_heckedata_mtheta r gens k alg
             th) (ring_mul (poly_ring r gens) (poly_var r d) (ring_mul
             (poly_ring r gens) (poly_var r h0) (poly_var r h0))))
                        (ring_1 (ring_localization (poly_ring r gens)
                          (ring_carrier (poly_ring r gens) DIFF
                          cohcarrier_heckedata_mtheta r gens k alg th))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[cohcarrier_heckedata_mtheta] THEN
    ABBREV_TAC `pe = poly_extend (r:A ring,k:K ring) alg (th:H->K)` THEN
    SUBGOAL_THEN `ring_homomorphism (poly_ring (r:A ring) (gens:H->bool),k:K
      ring) pe` ASSUME_TAC THENL
     [EXPAND_TAC "pe" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_multsys (poly_ring (r:A ring) (gens:H->bool))
       (ring_carrier (poly_ring r gens) DIFF
        ring_kernel (poly_ring r gens,k:K ring) pe)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
      MATCH_MP_TAC PRIME_IDEAL_RING_KERNEL THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `pe (poly_var (r:A ring) (d:H)) = ring_1 (k:K ring) /\
      pe (poly_var (r:A ring) (h0:H)) = (al:K) /\
      (!a. a IN ring_carrier r ==> pe (poly_const r a:(H->num)->A) = alg a)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "pe" THEN ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_EXTEND_CONST] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`; `k:K ring`;
      `pe:((H->num)->A)->K`]
      QH_LOCALIZATION_KERNEL_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `tp:(((H->num)->A)#((H->num)->A)->bool)->K`
      STRIP_ASSUME_TAC) THEN
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th -> TRY(MAP_EVERY
      (fun rl g -> ASSUME_TAC(MATCH_MP rl th) g)
      [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_ADD;
       RING_HOMOMORPHISM_1])) ths) THEN
    DEEP_ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; RING_SUB; RING_MUL;
                      RING_ADD; RING_1; POLY_VAR; POLY_CONST] THEN
    W(fun (asl,w) -> MATCH_MP_TAC(INTEGRAL_DOMAIN_RULE (mk_imp
      (`integral_domain (k:K ring) /\ (al:K) IN ring_carrier k /\
        (be:K) IN ring_carrier k /\ ring_mul k al be = ring_1 k /\ ~(al = be)`,
       w)))) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN ASM_SMT_TAC[]) in
  let QH_JO_KERNEL_U = prove
   (`!r (V:B group) (e:A->B->B) (W:C group) (ew:A->C->C) (gens:H->bool) opw
      h0 d (iota:B->C) (j:C->B) (w:C->C).
      module r (V,e) /\ module r (W,ew) /\
      (!h. h IN gens ==> module_homomorphism r ((W,ew),(W,ew)) (opw h)) /\
      (!h h' y. h IN gens /\ h' IN gens /\ y IN group_carrier W
                ==> opw h (opw h' y) = opw h' (opw h y)) /\
      h0 IN gens /\ d IN gens /\
      module_homomorphism r ((V,e),(W,ew)) iota /\
      module_homomorphism r ((W,ew),(V,e)) j /\
      module_homomorphism r ((W,ew),(W,ew)) w /\
      (!y. y IN group_carrier W ==> iota (j y) = group_mul W y (opw h0 (w y)))
        /\
      (!y. y IN group_carrier W ==> w (w y) = opw d y)
      ==> !y. y IN group_carrier W /\
              (j y,j (w y)) = group_id (prod_group V V)
              ==> SND(cohcarrier_heckedata_module r (W,ew) gens opw)
                   (ring_mul (poly_ring r gens) (poly_var r d)
                     (ring_mul (poly_ring r gens) (poly_var r h0)
                                                  (poly_var r h0))) y = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!h z. h IN gens /\ z IN group_carrier W
                        ==> (opw:H->C->C) h z IN group_carrier W`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `module_homomorphism r ((W:C group,ew:A->C->C),(W,ew))
                     ((opw:H->C->C) h)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `W:C group`; `ew:A->C->C`; `gens:H->bool`;
                   `opw:H->C->C`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `W:C group`; `ew:A->C->C`; `gens:H->bool`;
                   `opw:H->C->C`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
    ASM_REWRITE_TAC[cohcarrier_heckedata_module] THEN DISCH_TAC THEN
    REWRITE_TAC[cohcarrier_heckedata_module; PROD_GROUP; PAIR_EQ] THEN
    ABBREV_TAC `s = cohcarrier_heckedata_op_alg_hom r (W:C group,ew:A->C->C)
                      (gens:H->bool) opw` THEN
    SUBGOAL_THEN
     `(!z. z IN group_carrier W
           ==> (s:((H->num)->A)->C->C) (poly_var r d) z = opw d z) /\
      (!z. z IN group_carrier W ==> s (poly_var r h0) z = (opw:H->C->C) h0 z)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    MP_TAC(MATCH_MP MODULE_MUL_SMUL (ASSUME
      `module (poly_ring r gens) (W:C group,s:((H->num)->A)->C->C)`)) THEN
    DISCH_TAC THEN X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_VAR; RING_MUL] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `W:C group`;
      `ew:A->C->C`; `iota:B->C`; `j:C->B`; `w:C->C`; `(opw:H->C->C) h0`;
      `(opw:H->C->C) d`] QH_DEG_AL_NEWREL) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let QH_LOC_ISO_CRITERION = prove
   (`!(R:P ring) S (M0:B group#(P->B->B)) (N0:C group#(P->C->C))
      (Q0:D group#(P->D->D)) FL GL AL (f0:B->C) (g0:C->D) (a0:D->B) A1 U2 u.
      ring_multsys R S /\ module R M0 /\ module R N0 /\ module R Q0 /\
      module_homomorphism (ring_localization (R:P ring) S)
        (module_localization R S (M0:B group#(P->B->B)),module_localization R
        S (N0:C group#(P->C->C))) FL /\
      module_homomorphism (ring_localization (R:P ring) S)
        (module_localization R S (N0:C group#(P->C->C)),module_localization R
        S (Q0:D group#(P->D->D))) GL /\
      module_homomorphism (ring_localization (R:P ring) S)
        (module_localization R S (Q0:D group#(P->D->D)),module_localization R
        S (M0:B group#(P->B->B))) AL /\
      (!x. x IN group_carrier(FST M0) ==> FL(module_fractionate R S (M0:B
        group#(P->B->B)) x) = module_fractionate R S (N0:C group#(P->C->C))
        (f0 x)) /\
      (!y. y IN group_carrier(FST N0) ==> GL(module_fractionate R S (N0:C
        group#(P->C->C)) y) = module_fractionate R S (Q0:D group#(P->D->D))
        (g0 y)) /\
      (!z. z IN group_carrier(FST Q0) ==> AL(module_fractionate R S (Q0:D
        group#(P->D->D)) z) = module_fractionate R S (M0:B group#(P->B->B))
        (a0 z)) /\
      (!x. x IN group_carrier(FST M0) ==> f0 x IN group_carrier(FST N0)) /\
      (!y. y IN group_carrier(FST N0) ==> g0 y IN group_carrier(FST Q0)) /\
      (!z. z IN group_carrier(FST Q0) ==> a0 z IN group_carrier(FST M0)) /\
      A1 IN ring_carrier R /\ U2 IN ring_carrier R /\
      (!x. x IN group_carrier(FST M0)
           ==> SND M0 U2 (a0 (g0 (f0 x))) = SND M0 A1 x) /\
      (!z. z IN group_carrier(FST Q0)
           ==> SND Q0 U2 (g0 (f0 (a0 z))) = SND Q0 A1 z) /\
      ring_unit (ring_localization (R:P ring) S) (ring_fractionate R S A1) /\
      module_homomorphism R (N0,Q0) g0 /\ u IN ring_carrier R /\
      ring_unit (ring_localization (R:P ring) S) (ring_sub (ring_localization
        (R:P ring) S) (ring_fractionate R S u) (ring_1 (ring_localization (R:P
        ring) S))) /\
      (!y. y IN group_carrier(FST N0) /\ g0 y = group_id(FST Q0)
           ==> SND N0 u y = y)
      ==> (!m1 m2. m1 IN group_carrier(FST(module_localization R S M0)) /\
                   m2 IN group_carrier(FST(module_localization R S M0)) /\
                   FL m1 = FL m2 ==> m1 = m2) /\
          (!n. n IN group_carrier(FST(module_localization R S N0))
               ==> ?m. m IN group_carrier(FST(module_localization R S M0)) /\
                       FL m = n)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:P ring`; `S:P->bool`; `M0:B group#(P->B->B)`; `N0:C
      group#(P->C->C)`; `Q0:D group#(P->D->D)`; `FL:(B#P->bool)->(C#P->bool)`;
      `GL:(C#P->bool)->(D#P->bool)`; `AL:(D#P->bool)->(B#P->bool)`;
      `f0:B->C`; `g0:C->D`; `a0:D->B`; `A1:P`; `U2:P`] QH_LOC_ADJ_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:P ring`; `S:P->bool`; `N0:C group#(P->C->C)`; `Q0:D
      group#(P->D->D)`; `g0:C->D`; `GL:(C#P->bool)->(D#P->bool)`; `u:P`]
      QH_LOCALIZED_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!q. q IN group_carrier(FST(module_localization R S (Q0:D
       group#(P->D->D))))
          ==> SND(module_localization R S (M0:B group#(P->B->B)))
            (ring_fractionate R S U2)
               ((AL:(D#P->bool)->(B#P->bool)) q) IN
                 group_carrier(FST(module_localization R S (M0:B
                 group#(P->B->B))))`
    ASSUME_TAC THENL
     [X_GEN_TAC `q:D#P->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_localization (R:P ring) S`;
        `module_localization R S (M0:B group#(P->B->B))`; `ring_fractionate
          (R:P ring) S U2`]
        MODULE_HOMOMORPHISM_SCALAR_GEN) THEN
      ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; RING_FRACTIONATE_IN_CARRIER] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP
        MODULE_HOMOMORPHISM_IN_CARRIER th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_localization (R:P ring) S`;
      `FST(module_localization R S (M0:B group#(P->B->B)))`;
        `SND(module_localization R S (M0:B group#(P->B->B)))`;
      `FST(module_localization R S (N0:C group#(P->C->C)))`;
      `FST(module_localization R S (Q0:D group#(P->D->D)))`;
        `SND(module_localization R S (Q0:D group#(P->D->D)))`;
      `FL:(B#P->bool)->(C#P->bool)`; `GL:(C#P->bool)->(D#P->bool)`;
      `\q. SND(module_localization R S (M0:B group#(P->B->B)))
        (ring_fractionate R S U2) ((AL:(D#P->bool)->(B#P->bool)) q)`;
      `ring_fractionate (R:P ring) S A1`] QH_ISO_FROM_ADJ) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION] THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE FIRST_ASSUM(fun th ->
      ACCEPT_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th)))) in
  let QH_ADJ_BASE_IDS = prove
   (`!r (V:B group) (e:A->B->B) (gens:H->bool) (opv:H->B->B) h0 d (Dvi:B->B) c
      (opu:H->B#B->B#B) (opu':H->B#B->B#B) (detV:B->B) (adjO:B#B->B#B)
      (Mo:B#B->B#B) (iotaO:B#B->C) (jO:C->B#B).
      module r (V,e) /\
      (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
      (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
                ==> opv h (opv h' x) = opv h' (opv h x)) /\
      h0 IN gens /\ d IN gens /\ ~(d = h0) /\ c IN ring_carrier r /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      (!x. x IN group_carrier V ==> opv d (Dvi x) = x /\ Dvi (opv d x) = x) /\
      opu = (\h z. if h = h0
                   then (group_mul V (opv h0 (FST z)) (e c (SND z)),
                         group_inv V (Dvi (FST z)))
                   else (opv h (FST z),opv h (SND z))) /\
      opu' = (\h z. if h = h0
                    then (e c (Dvi (SND z)),
                          group_mul V (opv h0 (SND z)) (group_inv V (FST z)))
                    else (opv h (FST z),opv h (SND z))) /\
      detV = (\x. group_mul V
                   (e (ring_mul r (ring_add r c (ring_1 r))
                                  (ring_add r c (ring_1 r))) (opv d x))
                   (group_inv V (opv h0 (opv d (opv h0 (opv d x)))))) /\
      adjO = (\z. group_mul V (e (ring_add r c (ring_1 r)) (opv d (FST z)))
                             (group_inv V (opv h0 (opv d (SND z)))),
                  group_mul V (group_inv V (opv h0 (opv d (FST z))))
                             (e (ring_add r c (ring_1 r)) (SND z))) /\
      Mo = (\z. group_mul V (e (ring_add r c (ring_1 r)) (FST z)) (opv h0 (opv
        d (SND z))),
                group_mul V (opv h0 (opv d (FST z))) (e (ring_add r c (ring_1
                  r)) (opv d (SND z)))) /\
      (!z. FST z IN group_carrier V /\ SND z IN group_carrier V
           ==> jO (iotaO z) = Mo z)
      ==> (!x y. x IN group_carrier V /\ y IN group_carrier V
                 ==> SND(cohcarrier_heckedata_module r (prod_module (V,e)
                   (V,e)) gens opu)
                   (ring_mul (poly_ring r gens)
                     (ring_mul (poly_ring r gens) (poly_var r d)
                                                  (poly_var r h0))
                     (ring_mul (poly_ring r gens) (poly_var r d)
                                                  (poly_var r h0)))
                   (adjO (jO (iotaO (x,y)))) =
                   SND(cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
                     gens opu)
                   (ring_sub (poly_ring r gens)
                     (ring_mul (poly_ring r gens)
                       (poly_const r (ring_mul r (ring_add r c (ring_1 r))
                                                 (ring_add r c (ring_1 r))))
                       (ring_mul (poly_ring r gens) (poly_var r d)
                         (ring_mul (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0))
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0)))))
                     (ring_mul (poly_ring r gens)
                       (ring_mul (poly_ring r gens) (poly_var r d)
                                                    (poly_var r d))
                       (ring_mul (poly_ring r gens)
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))))) (x,y)) /\
          (!x y. x IN group_carrier V /\ y IN group_carrier V
                 ==> SND(cohcarrier_heckedata_module r (prod_module (V,e)
                   (V,e)) gens opu')
                   (ring_mul (poly_ring r gens)
                     (ring_mul (poly_ring r gens) (poly_var r d)
                                                  (poly_var r h0))
                     (ring_mul (poly_ring r gens) (poly_var r d)
                                                  (poly_var r h0)))
                   (jO (iotaO (adjO (x,y)))) =
                   SND(cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
                     gens opu')
                   (ring_sub (poly_ring r gens)
                     (ring_mul (poly_ring r gens)
                       (poly_const r (ring_mul r (ring_add r c (ring_1 r))
                                                 (ring_add r c (ring_1 r))))
                       (ring_mul (poly_ring r gens) (poly_var r d)
                         (ring_mul (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0))
                           (ring_mul (poly_ring r gens) (poly_var r d)
                                                        (poly_var r h0)))))
                     (ring_mul (poly_ring r gens)
                       (ring_mul (poly_ring r gens) (poly_var r d)
                                                    (poly_var r d))
                       (ring_mul (poly_ring r gens)
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))
                         (ring_add (poly_ring r gens)
                           (ring_mul (poly_ring r gens) (poly_var r d)
                             (ring_mul (poly_ring r gens) (poly_var r h0)
                                                          (poly_var r h0)))
                           (poly_const r c))))) (x,y))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `opv:H->B->B`; `h0:H`; `d:H`; `Dvi:B->B`; `c:A`; `opu:H->B#B->B#B`;
      `opu':H->B#B->B#B`; `detV:B->B`] QH_A1_ACT_OPUS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `(opv:H->B->B) h0`;
      `(opv:H->B->B) d`; `c:A`; `adjO:B#B->B#B`; `Mo:B#B->B#B`; `detV:B->B`]
      QH_DEG_AL_ADJDET) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `!h x. h IN gens /\ x IN group_carrier V
                        ==> (opv:H->B->B) h x IN group_carrier V`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `module_homomorphism r ((V:B group,e:A->B->B),(V,e))
                     ((opv:H->B->B) h)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
    SUBGOAL_THEN `!x y. x IN group_carrier V /\ y IN group_carrier V
                  ==> FST((adjO:B#B->B#B) (x,y)) IN group_carrier V /\
                      SND(adjO (x,y)) IN group_carrier V`
    ASSUME_TAC THENL
     [DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; RING_ADD; RING_1]; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      mem (fst(dest_var(lhs(concl th))))
        ["opu"; "opu'"; "detV"; "adjO"; "Mo"]))) THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPEC `(adjO:B#B->B#B) (x,y)` PAIR) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]) in
  let QH_COHCARRIER_HOM = prove
   (`!r (V:B group) (e:A->B->B) (V':C group) (e':A->C->C) (gens:G->bool)
      op op' f.
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          module r (V',e') /\
          (!g. g IN gens ==> module_homomorphism r ((V',e'),(V',e')) (op' g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V'
                    ==> op' g (op' g' x) = op' g' (op' g x)) /\
          module_homomorphism r ((V,e),(V',e')) f /\
          (!g x. g IN gens /\ x IN group_carrier V ==> f(op g x) = op' g (f x))
          ==> module_homomorphism (poly_ring r gens)
               (cohcarrier_heckedata_module r (V,e) gens op,
                cohcarrier_heckedata_module r (V',e') gens op') f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism (V:B group,V':C group) (f:B->C) /\
      (!x. x IN group_carrier V ==> f x IN group_carrier V') /\
      (!a x. a IN ring_carrier r /\ x IN group_carrier V
             ==> f ((e:A->B->B) a x) = (e':A->C->C) a (f x))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `module_homomorphism (r:A ring) ((V:B group,e:A->B->B),(V':C
         group,e':A->C->C))
          (f:B->C)` THEN
      SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
        FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V':C group`; `e':A->C->C`; `gens:G->bool`;
      `op':G->C->C`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V':C group`; `e':A->C->C`; `gens:G->bool`;
      `op':G->C->C`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
    ASM_REWRITE_TAC[cohcarrier_heckedata_module] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
      `op:G->B->B`; `poly_ring (r:A ring) (gens:G->bool)`;
      `\p:(G->num)->A. p`; `V':C group`;
      `cohcarrier_heckedata_op_alg_hom (r:A ring) (V':C group,e':A->C->C)
         (gens:G->bool) (op':G->C->C)`; `f:B->C`] QH_HECKEDATA_SEMILINEAR) THEN
    REWRITE_TAC[ETA_AX] THEN
    REWRITE_TAC[cohcarrier_heckedata_module] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; RESTRICTION]) in
  let QH_LOC_ISO_TRANSFER = prove
   (`!(r:A ring) (R:E ring) S (M0:B group#(E->B->B)) (N0:C group#(E->C->C))
      (G3:D group) (e3:A->D->D) sc xs (act3:H->D->D) (P:H->bool) FL f3.
      ring_multsys R S /\ module R M0 /\ module R N0 /\
      (!a. a IN ring_carrier r
           ==> sc a IN ring_carrier (ring_localization R S)) /\
      (!g. P g ==> xs g IN ring_carrier (ring_localization R S)) /\
      module_homomorphism (ring_localization R S)
        (module_localization R S M0,module_localization R S N0) FL /\
      (!m1 m2. m1 IN group_carrier (FST (module_localization R S M0)) /\
               m2 IN group_carrier (FST (module_localization R S M0)) /\
               FL m1 = FL m2 ==> m1 = m2) /\
      (!n. n IN group_carrier (FST (module_localization R S N0))
           ==> ?m. m IN group_carrier (FST (module_localization R S M0)) /\
                   FL m = n) /\
      module_isomorphism r
        ((FST (module_localization R S M0),
          \a. SND (module_localization R S M0) (sc a)),(G3,e3)) f3 /\
      (!g x. P g /\ x IN group_carrier (FST (module_localization R S M0))
             ==> f3 (SND (module_localization R S M0) (xs g) x) =
                 act3 g (f3 x))
      ==> ?f. module_isomorphism r
                ((FST (module_localization R S N0),
                  \a. SND (module_localization R S N0) (sc a)),(G3,e3)) f /\
              (!g y. P g /\
                     y IN group_carrier (FST (module_localization R S N0))
                     ==> f (SND (module_localization R S N0) (xs g) y) =
                         act3 g (f y))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `module (ring_localization (R:E ring) S)
        (module_localization R S (M0:B group#(E->B->B))) /\
      module (ring_localization R S)
        (module_localization R S (N0:C group#(E->C->C)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism
        (FST(module_localization (R:E ring) S (M0:B group#(E->B->B))),
         FST(module_localization R S (N0:C group#(E->C->C))))
        (FL:(B#E->bool)->(C#E->bool))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `module_homomorphism (ring_localization (R:E ring) S)
        (module_localization R S (M0:B group#(E->B->B)),
         module_localization R S (N0:C group#(E->C->C)))
        (FL:(B#E->bool)->(C#E->bool))` THEN
      SIMP_TAC[MODULE_HOMOMORPHISM_GEN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. m IN group_carrier (FST(module_localization (R:E ring) S (M0:B
       group#(E->B->B))))
          ==> (FL:(B#E->bool)->(C#E->bool)) m IN
              group_carrier (FST(module_localization R S (N0:C
                group#(E->C->C))))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism
        (FST(module_localization (R:E ring) S (M0:B group#(E->B->B))),
         FST(module_localization R S (N0:C group#(E->C->C))))
        (FL:(B#E->bool)->(C#E->bool))` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_isomorphism (ring_localization (R:E ring) S)
        (module_localization R S (M0:B group#(E->B->B)),
         module_localization R S (N0:C group#(E->C->C)))
        (FL:(B#E->bool)->(C#E->bool))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
      MP_TAC(ASSUME
       `!n. n IN group_carrier (FST(module_localization R S (N0:C
         group#(E->C->C))))
            ==> ?m. m IN group_carrier (FST(module_localization (R:E ring) S
              (M0:B group#(E->B->B)))) /\
                    (FL:(B#E->bool)->(C#E->bool)) m = n`) THEN
      MP_TAC(ASSUME
       `!m. m IN group_carrier (FST(module_localization (R:E ring) S (M0:B
         group#(E->B->B))))
            ==> (FL:(B#E->bool)->(C#E->bool)) m IN
                group_carrier (FST(module_localization R S (N0:C
                  group#(E->C->C))))`) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_localization (R:E ring) S`;
      `module_localization (R:E ring) S (M0:B group#(E->B->B))`;
      `module_localization (R:E ring) S (N0:C group#(E->C->C))`;
      `FL:(B#E->bool)->(C#E->bool)`] MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `gL:(C#E->bool)->(B#E->bool)` STRIP_ASSUME_TAC)
      THEN
    EXISTS_TAC `(f3:(B#E->bool)->D) o (gL:(C#E->bool)->(B#E->bool))` THEN
    SUBGOAL_THEN
     `module_homomorphism (ring_localization (R:E ring) S)
        (module_localization R S (N0:C group#(E->C->C)),
         module_localization R S (M0:B group#(E->B->B)))
        (gL:(C#E->bool)->(B#E->bool)) /\
      group_isomorphism
        (FST(module_localization (R:E ring) S (N0:C group#(E->C->C))),
         FST(module_localization R S (M0:B group#(E->B->B))))
        (gL:(C#E->bool)->(B#E->bool))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `module_isomorphism (ring_localization (R:E ring) S)
        (module_localization R S (N0:C group#(E->C->C)),
         module_localization R S (M0:B group#(E->B->B)))
        (gL:(C#E->bool)->(B#E->bool))` THEN
      SIMP_TAC[MODULE_ISOMORPHISM_GEN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier
            (FST(module_localization (R:E ring) S (N0:C group#(E->C->C))))
          ==> (gL:(C#E->bool)->(B#E->bool)) y IN group_carrier
            (FST(module_localization R S (M0:B group#(E->B->B))))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_isomorphism
        (FST(module_localization (R:E ring) S (N0:C group#(E->C->C))),
         FST(module_localization R S (M0:B group#(E->B->B))))
        (gL:(C#E->bool)->(B#E->bool))` THEN
      REWRITE_TAC[GROUP_ISOMORPHISM; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `(FST(module_localization (R:E ring) S (M0:B group#(E->B->B))),
         \a:A. SND(module_localization R S M0) (sc a))` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      ASM_REWRITE_TAC[module_isomorphism] THEN
      UNDISCH_TAC
       `module_homomorphism (ring_localization (R:E ring) S)
        (module_localization R S (N0:C group#(E->C->C)),
         module_localization R S (M0:B group#(E->B->B)))
        (gL:(C#E->bool)->(B#E->bool))` THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; module_homomorphism] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN
       `(gL:(C#E->bool)->(B#E->bool))
          (SND(module_localization (R:E ring) S (N0:C group#(E->C->C)))
               (xs (g:H)) (y:C#E->bool)) =
        SND(module_localization R S (M0:B group#(E->B->B))) (xs g) (gL y)`
      SUBST1_TAC THENL
       [UNDISCH_TAC
         `module_homomorphism (ring_localization (R:E ring) S)
          (module_localization R S (N0:C group#(E->C->C)),
           module_localization R S (M0:B group#(E->B->B)))
          (gL:(C#E->bool)->(B#E->bool))` THEN
        REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]]) in
  let QH_DEG_AL_IOTAO_LOC_BIJ = prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (W:C group) (ew:A->C->C) (k:K ring)
      (alg:A->K) (gens:H->bool) h0 d (opv:H->B->B) (opw:H->C->C) (thw:H->K)
      (iota:B->C) (j:C->B) (w:C->C) (Dvi:B->B) (Dwi:C->C) (c:A) (al:K) be opu.
      module r (V,e) /\ module r (W,ew) /\
      field k /\ ring_homomorphism (r,k) alg /\
      (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
      (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
                ==> opv h (opv h' x) = opv h' (opv h x)) /\
      (!h. h IN gens ==> module_homomorphism r ((W,ew),(W,ew)) (opw h)) /\
      (!h h' y. h IN gens /\ h' IN gens /\ y IN group_carrier W
                ==> opw h (opw h' y) = opw h' (opw h y)) /\
      (!h. h IN gens ==> thw h IN ring_carrier k) /\
      h0 IN gens /\ d IN gens /\ ~(d = h0) /\
      module_homomorphism r ((V,e),(W,ew)) iota /\
      module_homomorphism r ((W,ew),(V,e)) j /\
      module_homomorphism r ((W,ew),(W,ew)) w /\
      (!g x. g IN gens /\ ~(g = h0) /\ x IN group_carrier V
             ==> iota (opv g x) = opw g (iota x)) /\
      (!g y. g IN gens /\ ~(g = h0) /\ y IN group_carrier W
             ==> j (opw g y) = opv g (j y)) /\
      (!g y. g IN gens /\ ~(g = h0) /\ y IN group_carrier W
             ==> w (opw g y) = opw g (w y)) /\
      module_homomorphism r ((V,e),(V,e)) Dvi /\
      (!x. x IN group_carrier V ==> opv d (Dvi x) = x /\ Dvi (opv d x) = x) /\
      module_homomorphism r ((W,ew),(W,ew)) Dwi /\
      (!y. y IN group_carrier W ==> opw d (Dwi y) = y /\ Dwi (opw d y) = y) /\
      (!x. x IN group_carrier V
           ==> w (iota x) =
               group_mul W (iota (opv h0 (opv d x)))
                           (group_inv W (opw h0 (iota (opv d x))))) /\
      (!x. x IN group_carrier V ==> j (iota x) = e (ring_add r c (ring_1 r))
        x) /\
      (!x. x IN group_carrier V ==> j (w (iota x)) = opv h0 (opv d x)) /\
      (!y. y IN group_carrier W ==> iota (j y) = group_mul W y (opw h0 (w y)))
        /\
      (!y. y IN group_carrier W ==> w (w y) = opw d y) /\
      c IN ring_carrier r /\ alg c = ring_1 k /\ thw d = ring_1 k /\
      thw h0 = al /\ be IN ring_carrier k /\ ring_mul k al be = ring_1 k /\
      ~(al = be) /\
      opu = (\h z. if h = h0
                   then group_mul V (opv h0 (FST z)) (e c (SND z)),
                        group_inv V (Dvi (FST z))
                   else opv h (FST z),opv h (SND z))
      ==> ?FL. module_homomorphism
                 (ring_localization (poly_ring r gens)
                   (ring_carrier (poly_ring r gens) DIFF
                    cohcarrier_heckedata_mtheta r gens k alg thw))
                 (module_localization (poly_ring r gens)
                   (ring_carrier (poly_ring r gens) DIFF
                    cohcarrier_heckedata_mtheta r gens k alg thw)
                   (cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
                      gens opu),
                  module_localization (poly_ring r gens)
                   (ring_carrier (poly_ring r gens) DIFF
                    cohcarrier_heckedata_mtheta r gens k alg thw)
                   (cohcarrier_heckedata_module r (W,ew) gens opw)) FL /\
               (!m1 m2.
                  m1 IN group_carrier (FST (module_localization (poly_ring r
                    gens)
                    (ring_carrier (poly_ring r gens) DIFF
                     cohcarrier_heckedata_mtheta r gens k alg thw)
                    (cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
                       gens opu))) /\
                  m2 IN group_carrier (FST (module_localization (poly_ring r
                    gens)
                    (ring_carrier (poly_ring r gens) DIFF
                     cohcarrier_heckedata_mtheta r gens k alg thw)
                    (cohcarrier_heckedata_module r (prod_module (V,e) (V,e))
                       gens opu))) /\
                  FL m1 = FL m2 ==> m1 = m2) /\
               (!n. n IN group_carrier (FST (module_localization (poly_ring r
                 gens)
                      (ring_carrier (poly_ring r gens) DIFF
                       cohcarrier_heckedata_mtheta r gens k alg thw)
                      (cohcarrier_heckedata_module r (W,ew) gens opw)))
                    ==> ?m. m IN group_carrier (FST (module_localization
                              (poly_ring r gens)
                              (ring_carrier (poly_ring r gens) DIFF
                               cohcarrier_heckedata_mtheta r gens k alg thw)
                              (cohcarrier_heckedata_module r
                                 (prod_module (V,e) (V,e)) gens opu))) /\
                            FL m = n)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
      is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "opu")) THEN
    ABBREV_TAC `opu' = (\(h:H) (z:B#B). if h = (h0:H) then (e:A->B->B) (c:A)
      ((Dvi:B->B) (SND z)),
        group_mul (V:B group) ((opv:H->B->B) h0 (SND z)) (group_inv V (FST z))
        else opv h (FST z),opv h (SND z))` THEN
    ABBREV_TAC `iotaO = (\z:B#B. group_mul (W:C group) ((iota:B->C) (FST z))
      ((w:C->C) (iota (SND z))))` THEN
    ABBREV_TAC `jO = (\y:C. (j:C->B) y,j ((w:C->C) y))` THEN
    ABBREV_TAC `adjO = (\z:B#B. group_mul (V:B group) ((e:A->B->B) (ring_add
      (r:A ring) (c:A) (ring_1 r))
          ((opv:H->B->B) (d:H) (FST z))) (group_inv V (opv (h0:H) (opv d (SND
            z)))),
        group_mul V (group_inv V (opv h0 (opv d (FST z))))
          (e (ring_add r c (ring_1 r)) (SND z)))` THEN
    ABBREV_TAC `S = ring_carrier (poly_ring (r:A ring) (gens:H->bool)) DIFF
      cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) (thw:H->K)` THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `opv:H->B->B`; `h0:H`; `d:H`;
      `Dvi:B->B`; `c:A`; `opu:H->B#B->B#B`] QH_COMPANION_OPU) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `opv:H->B->B`; `h0:H`; `d:H`;
      `Dvi:B->B`; `c:A`; `opu':H->B#B->B#B`] QH_COMPANION_OPU2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `W:C group`;
      `ew:A->C->C`; `iota:B->C`; `w:C->C`; `(opv:H->B->B) h0`;
      `(opw:H->C->C) h0`; `(opv:H->B->B) d`; `Dvi:B->B`] QH_DEG_AL_UIOTA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `W:C group`;
      `ew:A->C->C`; `iota:B->C`; `j:C->B`; `w:C->C`;
      `(opw:H->C->C) h0`; `c:A`] QH_DEG_AL_UWIOTA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `W:C group`;
      `ew:A->C->C`; `iota:B->C`; `j:C->B`; `w:C->C`;
      `(opw:H->C->C) h0`; `(opv:H->B->B) h0`; `(opv:H->B->B) d`; `Dvi:B->B`;
      `(opw:H->C->C) d`; `Dwi:C->C`; `c:A`] QH_DEG_AL_JWU) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `W:C group`;
      `ew:A->C->C`; `gens:H->bool`; `h0:H`; `opv:H->B->B`;
      `opw:H->C->C`; `iota:B->C`; `w:C->C`; `Dvi:B->B`; `c:A`;
      `opu:H->B#B->B#B`] QH_DEG_AL_IOTAO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `W:C group`;
      `ew:A->C->C`; `gens:H->bool`; `h0:H`; `opv:H->B->B`;
      `opw:H->C->C`; `j:C->B`; `w:C->C`; `Dvi:B->B`; `c:A`;
      `opu':H->B#B->B#B`] QH_DEG_AL_JO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `opv:H->B->B`; `h0:H`; `d:H`;
      `Dvi:B->B`; `c:A`; `opu:H->B#B->B#B`; `opu':H->B#B->B#B`;
      `adjO:B#B->B#B`] QH_DEG_AL_ADJO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism (r:A ring) (prod_module (V:B group,e:A->B->B)
       (V,e),(W:C group,ew:A->C->C))
        (iotaO:B#B->C) /\
      (!g z. g IN gens /\ z IN group_carrier (prod_group V V)
             ==> iotaO ((opu:H->B#B->B#B) g z) = (opw:H->C->C) g (iotaO z)) /\
      module_homomorphism r ((W,ew),prod_module (V:B group,e:A->B->B) (V,e))
        (jO:C->B#B) /\
      (!g y. g IN gens /\ y IN group_carrier W
             ==> jO (opw g y) = (opu':H->B#B->B#B) g (jO y))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "iotaO" THEN EXPAND_TAC "jO" THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(prod_group (V:B group) V,SND(prod_module (V:B
      group,e:A->B->B) (V,e))) = prod_module (V:B group,e:A->B->B) (V,e)`
    ASSUME_TAC THENL [REWRITE_TAC[prod_module]; ALL_TAC] THEN
    SUBGOAL_THEN `FST(prod_module (V:B group,e:A->B->B) (V,e)) = prod_group V
      V` ASSUME_TAC THENL
     [REWRITE_TAC[prod_module]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!op. FST(cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
       group,e:A->B->B) (V,e)) (gens:H->bool) (op:H->B#B->B#B)) =
            prod_group V V) /\
      FST(cohcarrier_heckedata_module (r:A ring) (W:C group,ew:A->C->C) gens
        (opw:H->C->C)) = W`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[prod_module; cohcarrier_heckedata_module]; ALL_TAC] THEN
    SUBGOAL_THEN `module (r:A ring) (prod_module (V:B group,e:A->B->B) (V,e))`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_PROD_MODULE]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_multsys (poly_ring (r:A ring) (gens:H->bool))
      (S:((H->num)->A)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
      MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `prod_group (V:B group) V`; `SND(prod_module
      (V:B group,e:A->B->B) (V,e))`; `W:C group`; `ew:A->C->C`;
      `gens:H->bool`; `opu:H->B#B->B#B`; `opw:H->C->C`; `k:K ring`;
      `alg:A->K`; `thw:H->K`; `(S:((H->num)->A)->bool)`; `iotaO:B#B->C`]
        QH_ML_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `FL:((B#B)#((H->num)->A)->bool)->(C#((H->num)->A)->bool)`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `W:C group`; `ew:A->C->C`; `prod_group (V:B
      group) V`; `SND(prod_module (V:B group,e:A->B->B) (V,e))`;
      `gens:H->bool`; `opw:H->C->C`; `opu':H->B#B->B#B`; `k:K ring`;
      `alg:A->K`; `thw:H->K`; `(S:((H->num)->A)->bool)`; `jO:C->B#B`]
        QH_ML_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `GL:(C#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `prod_group (V:B group) V`; `SND(prod_module
      (V:B group,e:A->B->B) (V,e))`;
      `prod_group (V:B group) V`; `SND(prod_module (V:B group,e:A->B->B)
        (V,e))`;
      `gens:H->bool`; `opu':H->B#B->B#B`; `opu:H->B#B->B#B`; `k:K ring`;
      `alg:A->K`; `thw:H->K`; `(S:((H->num)->A)->bool)`; `adjO:B#B->B#B`]
        QH_ML_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `AL:((B#B)#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:H->bool`; `k:K ring`; `alg:A->K`;
      `thw:H->K`; `h0:H`; `d:H`; `c:A`; `al:K`; `be:K`] QH_A1_UNITS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `W:C group`;
      `ew:A->C->C`; `iota:B->C`; `j:C->B`; `w:C->C`;
      `(opv:H->B->B) h0`; `(opv:H->B->B) d`; `(opw:H->C->C) d`; `c:A`;
      `iotaO:B#B->C`; `jO:C->B#B`] QH_DEG_AL_JOIOTAO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `opv:H->B->B`; `h0:H`; `d:H`;
      `Dvi:B->B`; `c:A`; `opu:H->B#B->B#B`; `opu':H->B#B->B#B`;
      `(\x:B. group_mul (V:B group) ((e:A->B->B) (ring_mul (r:A ring)
        (ring_add r (c:A) (ring_1 r))
          (ring_add r c (ring_1 r))) ((opv:H->B->B) (d:H) x))
        (group_inv V (opv (h0:H) (opv d (opv h0 (opv d x))))))`;
          `adjO:B#B->B#B`; `(\z:B#B. group_mul (V:B group) ((e:A->B->B)
          (ring_add (r:A ring) (c:A) (ring_1 r)) (FST z))
          ((opv:H->B->B) (h0:H) (opv (d:H) (SND z))),
        group_mul V (opv h0 (opv d (FST z))) (e (ring_add r c (ring_1 r)) (opv
          d (SND z))))`; `iotaO:B#B->C`; `jO:C->B#B`]
      QH_ADJ_BASE_IDS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `W:C group`;
      `ew:A->C->C`; `gens:H->bool`; `opw:H->C->C`; `h0:H`; `d:H`;
      `iota:B->C`; `j:C->B`; `w:C->C`] QH_JO_KERNEL_U) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `W:C group`; `ew:A->C->C`; `prod_group (V:B
      group) V`; `SND(prod_module (V:B group,e:A->B->B) (V,e))`;
      `gens:H->bool`; `opw:H->C->C`; `opu':H->B#B->B#B`; `jO:C->B#B`]
      QH_COHCARRIER_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `module (poly_ring (r:A ring) (gens:H->bool))
       (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
       group,e:A->B->B) (V,e)) gens (opu:H->B#B->B#B)) /\
      module (poly_ring (r:A ring) (gens:H->bool))
        (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
        group,e:A->B->B) (V,e)) gens (opu':H->B#B->B#B)) /\
      module (poly_ring (r:A ring) (gens:H->bool))
        (cohcarrier_heckedata_module (r:A ring) (W:C group,ew:A->C->C) gens
        (opw:H->C->C))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `prod_group (V:B group) V`;
         `SND(prod_module (V:B group,e:A->B->B) (V,e))`;
          `gens:H->bool`; `opu:H->B#B->B#B`]
            MODULE_COHCARRIER_HECKEDATA_MODULE);
        MP_TAC(ISPECL [`r:A ring`; `prod_group (V:B group) V`;
          `SND(prod_module (V:B group,e:A->B->B) (V,e))`;
          `gens:H->bool`; `opu':H->B#B->B#B`]
          MODULE_COHCARRIER_HECKEDATA_MODULE);
        MP_TAC(ISPECL [`r:A ring`; `W:C group`; `ew:A->C->C`; `gens:H->bool`;
          `opw:H->C->C`]
          MODULE_COHCARRIER_HECKEDATA_MODULE)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!z. z IN group_carrier (prod_group V V)
           ==> (iotaO:B#B->C) z IN group_carrier (W:C group)) /\
      (!y. y IN group_carrier W
           ==> (jO:C->B#B) y IN group_carrier (prod_group (V:B group) V)) /\
      (!z. z IN group_carrier (prod_group V V)
           ==> (adjO:B#B->B#B) z IN group_carrier (prod_group V V))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `module_homomorphism (r:A ring) (prod_module (V:B
         group,e:A->B->B) (V,e),(W:C group,ew:A->C->C))
          (iotaO:B#B->C)`;
        UNDISCH_TAC `module_homomorphism (r:A ring) ((W:C
          group,ew:A->C->C),prod_module (V:B group,e:A->B->B) (V,e))
          (jO:C->B#B)`;
        UNDISCH_TAC `module_homomorphism (r:A ring) (prod_module (V:B
          group,e:A->B->B) (V,e),prod_module (V:B group,e:A->B->B) (V,e))
          (adjO:B#B->B#B)`] THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
        FORALL_IN_IMAGE; FST] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier (prod_group V V)
           ==> SND(cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
             group,e:A->B->B) (V,e)) gens (opu:H->B#B->B#B)) (ring_mul
             (poly_ring (r:A ring) (gens:H->bool)) (ring_mul (poly_ring (r:A
             ring) (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A
             ring) (h0:H))) (ring_mul (poly_ring (r:A ring) (gens:H->bool))
             (poly_var (r:A ring) (d:H)) (poly_var (r:A ring) (h0:H))))
                 ((adjO:B#B->B#B) ((jO:C->B#B) ((iotaO:B#B->C) x))) =
               SND(cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
                 group,e:A->B->B) (V,e)) gens opu) (ring_sub (poly_ring (r:A
                 ring) (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (poly_const (r:A ring) (ring_mul (r:A ring)
                 (ring_add r (c:A) (ring_1 r)) (ring_add r c (ring_1 r))))
                 (ring_mul (poly_ring (r:A ring) (gens:H->bool)) (poly_var
                 (r:A ring) (d:H)) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A
                 ring) (h0:H))) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A
                 ring) (h0:H)))))) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A
                 ring) (d:H))) (ring_mul (poly_ring (r:A ring) (gens:H->bool))
                 (ring_add (poly_ring (r:A ring) (gens:H->bool)) (ring_mul
                 (poly_ring (r:A ring) (gens:H->bool)) (poly_var (r:A ring)
                 (d:H)) (ring_mul (poly_ring (r:A ring) (gens:H->bool))
                 (poly_var (r:A ring) (h0:H)) (poly_var (r:A ring) (h0:H))))
                 (poly_const (r:A ring) (c:A))) (ring_add (poly_ring (r:A
                 ring) (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (poly_var (r:A ring) (d:H)) (ring_mul
                 (poly_ring (r:A ring) (gens:H->bool)) (poly_var (r:A ring)
                 (h0:H)) (poly_var (r:A ring) (h0:H)))) (poly_const (r:A ring)
                 (c:A)))))) x) /\
      (!z. z IN group_carrier (prod_group V V)
           ==> SND(cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
             group,e:A->B->B) (V,e)) gens (opu':H->B#B->B#B)) (ring_mul
             (poly_ring (r:A ring) (gens:H->bool)) (ring_mul (poly_ring (r:A
             ring) (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A
             ring) (h0:H))) (ring_mul (poly_ring (r:A ring) (gens:H->bool))
             (poly_var (r:A ring) (d:H)) (poly_var (r:A ring) (h0:H))))
                 (jO (iotaO (adjO z))) =
               SND(cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
                 group,e:A->B->B) (V,e)) gens opu') (ring_sub (poly_ring (r:A
                 ring) (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (poly_const (r:A ring) (ring_mul (r:A ring)
                 (ring_add r (c:A) (ring_1 r)) (ring_add r c (ring_1 r))))
                 (ring_mul (poly_ring (r:A ring) (gens:H->bool)) (poly_var
                 (r:A ring) (d:H)) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A
                 ring) (h0:H))) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A
                 ring) (h0:H)))))) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A
                 ring) (d:H))) (ring_mul (poly_ring (r:A ring) (gens:H->bool))
                 (ring_add (poly_ring (r:A ring) (gens:H->bool)) (ring_mul
                 (poly_ring (r:A ring) (gens:H->bool)) (poly_var (r:A ring)
                 (d:H)) (ring_mul (poly_ring (r:A ring) (gens:H->bool))
                 (poly_var (r:A ring) (h0:H)) (poly_var (r:A ring) (h0:H))))
                 (poly_const (r:A ring) (c:A))) (ring_add (poly_ring (r:A
                 ring) (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
                 (gens:H->bool)) (poly_var (r:A ring) (d:H)) (ring_mul
                 (poly_ring (r:A ring) (gens:H->bool)) (poly_var (r:A ring)
                 (h0:H)) (poly_var (r:A ring) (h0:H)))) (poly_const (r:A ring)
                 (c:A)))))) z) /\
      (!y. y IN group_carrier (W:C group) /\ jO y = group_id (prod_group V V)
           ==> SND(cohcarrier_heckedata_module (r:A ring) (W,ew) gens
             (opw:H->C->C)) (ring_mul (poly_ring (r:A ring) (gens:H->bool))
             (poly_var (r:A ring) (d:H)) (ring_mul (poly_ring (r:A ring)
             (gens:H->bool)) (poly_var (r:A ring) (h0:H)) (poly_var (r:A ring)
             (h0:H)))) y = y)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN ASM_SIMP_TAC[];
        EXPAND_TAC "jO" THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(ring_sub (poly_ring (r:A ring) (gens:H->bool)) (ring_mul (poly_ring
       (r:A ring) (gens:H->bool)) (poly_const (r:A ring) (ring_mul (r:A ring)
       (ring_add r (c:A) (ring_1 r)) (ring_add r c (ring_1 r)))) (ring_mul
       (poly_ring (r:A ring) (gens:H->bool)) (poly_var (r:A ring) (d:H))
       (ring_mul (poly_ring (r:A ring) (gens:H->bool)) (ring_mul (poly_ring
       (r:A ring) (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A
       ring) (h0:H))) (ring_mul (poly_ring (r:A ring) (gens:H->bool))
       (poly_var (r:A ring) (d:H)) (poly_var (r:A ring) (h0:H)))))) (ring_mul
       (poly_ring (r:A ring) (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
       (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A ring)
       (d:H))) (ring_mul (poly_ring (r:A ring) (gens:H->bool)) (ring_add
       (poly_ring (r:A ring) (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
       (gens:H->bool)) (poly_var (r:A ring) (d:H)) (ring_mul (poly_ring (r:A
       ring) (gens:H->bool)) (poly_var (r:A ring) (h0:H)) (poly_var (r:A ring)
       (h0:H)))) (poly_const (r:A ring) (c:A))) (ring_add (poly_ring (r:A
       ring) (gens:H->bool)) (ring_mul (poly_ring (r:A ring) (gens:H->bool))
       (poly_var (r:A ring) (d:H)) (ring_mul (poly_ring (r:A ring)
       (gens:H->bool)) (poly_var (r:A ring) (h0:H)) (poly_var (r:A ring)
       (h0:H)))) (poly_const (r:A ring) (c:A)))))) IN ring_carrier (poly_ring
       (r:A ring) (gens:H->bool)) /\ (ring_mul (poly_ring (r:A ring)
       (gens:H->bool)) (ring_mul (poly_ring (r:A ring) (gens:H->bool))
       (poly_var (r:A ring) (d:H)) (poly_var (r:A ring) (h0:H))) (ring_mul
       (poly_ring (r:A ring) (gens:H->bool)) (poly_var (r:A ring) (d:H))
       (poly_var (r:A ring) (h0:H)))) IN ring_carrier (poly_ring (r:A ring)
       (gens:H->bool)) /\
      (ring_mul (poly_ring (r:A ring) (gens:H->bool)) (poly_var (r:A ring)
        (d:H)) (ring_mul (poly_ring (r:A ring) (gens:H->bool)) (poly_var (r:A
        ring) (h0:H)) (poly_var (r:A ring) (h0:H)))) IN ring_carrier
        (poly_ring (r:A ring) (gens:H->bool))`
    STRIP_ASSUME_TAC THENL
     [DEEP_ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_ADD; RING_1; POLY_VAR;
        POLY_CONST];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (gens:H->bool)`;
      `(S:((H->num)->A)->bool)`; `cohcarrier_heckedata_module (r:A ring)
      (prod_module (V:B group,e:A->B->B) (V,e)) gens (opu:H->B#B->B#B)`;
      `cohcarrier_heckedata_module (r:A ring) (W:C group,ew:A->C->C) gens
        (opw:H->C->C)`;
      `cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
        group,e:A->B->B) (V,e)) gens (opu':H->B#B->B#B)`;
        `FL:((B#B)#((H->num)->A)->bool)->(C#((H->num)->A)->bool)`;
        `GL:(C#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)`;
      `AL:((B#B)#((H->num)->A)->bool)->((B#B)#((H->num)->A)->bool)`;
        `iotaO:B#B->C`; `jO:C->B#B`; `adjO:B#B->B#B`;
      `ring_sub (poly_ring (r:A ring) (gens:H->bool)) (ring_mul (poly_ring
        (r:A ring) (gens:H->bool)) (poly_const (r:A ring) (ring_mul (r:A ring)
        (ring_add r (c:A) (ring_1 r)) (ring_add r c (ring_1 r)))) (ring_mul
        (poly_ring (r:A ring) (gens:H->bool)) (poly_var (r:A ring) (d:H))
        (ring_mul (poly_ring (r:A ring) (gens:H->bool)) (ring_mul (poly_ring
        (r:A ring) (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A
        ring) (h0:H))) (ring_mul (poly_ring (r:A ring) (gens:H->bool))
        (poly_var (r:A ring) (d:H)) (poly_var (r:A ring) (h0:H)))))) (ring_mul
        (poly_ring (r:A ring) (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
        (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A ring)
        (d:H))) (ring_mul (poly_ring (r:A ring) (gens:H->bool)) (ring_add
        (poly_ring (r:A ring) (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
        (gens:H->bool)) (poly_var (r:A ring) (d:H)) (ring_mul (poly_ring (r:A
        ring) (gens:H->bool)) (poly_var (r:A ring) (h0:H)) (poly_var (r:A
        ring) (h0:H)))) (poly_const (r:A ring) (c:A))) (ring_add (poly_ring
        (r:A ring) (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
        (gens:H->bool)) (poly_var (r:A ring) (d:H)) (ring_mul (poly_ring (r:A
        ring) (gens:H->bool)) (poly_var (r:A ring) (h0:H)) (poly_var (r:A
        ring) (h0:H)))) (poly_const (r:A ring) (c:A)))))`; `ring_mul
        (poly_ring (r:A ring) (gens:H->bool)) (ring_mul (poly_ring (r:A ring)
        (gens:H->bool)) (poly_var (r:A ring) (d:H)) (poly_var (r:A ring)
        (h0:H))) (ring_mul (poly_ring (r:A ring) (gens:H->bool)) (poly_var
        (r:A ring) (d:H)) (poly_var (r:A ring) (h0:H)))`; `ring_mul (poly_ring
        (r:A ring) (gens:H->bool)) (poly_var (r:A ring) (d:H)) (ring_mul
        (poly_ring (r:A ring) (gens:H->bool)) (poly_var (r:A ring) (h0:H))
        (poly_var (r:A ring) (h0:H)))`] QH_LOC_ISO_CRITERION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXISTS_TAC `FL:((B#B)#((H->num)->A)->bool)->(C#((H->num)->A)->bool)` THEN
      ASM_REWRITE_TAC[]) in
  prove
   (`!r (V:B group) (e:A->B->B) (W:C group) (ew:A->C->C) (k:K ring) (alg:A->K)
     m (gens:H->bool) h0 opv thv opw thw (iota:B->C) (j:C->B) (w:C->C) q d
     al be.
      noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
      adically_complete r m /\
      module r (V,e) /\ finitely_generated_module r (V,e) /\
      module r (W,ew) /\
      field k /\ ring_homomorphism (r,k) alg /\
      IMAGE alg (ring_carrier r) = ring_carrier k /\
      (!h. h IN gens ==> module_homomorphism r ((V,e),(V,e)) (opv h)) /\
      (!h h' x. h IN gens /\ h' IN gens /\ x IN group_carrier V
                ==> opv h (opv h' x) = opv h' (opv h x)) /\
      (!h. h IN gens ==> thv h IN ring_carrier k) /\
      (!h. h IN gens ==> module_homomorphism r ((W,ew),(W,ew)) (opw h)) /\
      (!h h' y. h IN gens /\ h' IN gens /\ y IN group_carrier W
                ==> opw h (opw h' y) = opw h' (opw h y)) /\
      (!h. h IN gens ==> thw h IN ring_carrier k) /\
      h0 IN gens /\ (!g. g IN gens /\ ~(g = h0) ==> thw g = thv g) /\
      module_homomorphism r ((V,e),(W,ew)) iota /\
      module_homomorphism r ((W,ew),(V,e)) j /\
      module_homomorphism r ((W,ew),(W,ew)) w /\
      (!g x. g IN gens /\ ~(g = h0) /\ x IN group_carrier V
             ==> iota (opv g x) = opw g (iota x)) /\
      (!g y. g IN gens /\ ~(g = h0) /\ y IN group_carrier W
             ==> j (opw g y) = opv g (j y)) /\
      (!g y. g IN gens /\ ~(g = h0) /\ y IN group_carrier W
             ==> w (opw g y) = opw g (w y)) /\
      d IN gens /\ ~(d = h0) /\
      (?Dvi. module_homomorphism r ((V,e),(V,e)) Dvi /\
             !x. x IN group_carrier V
                 ==> opv d (Dvi x) = x /\ Dvi (opv d x) = x) /\
      (?Dwi. module_homomorphism r ((W,ew),(W,ew)) Dwi /\
             !y. y IN group_carrier W
                 ==> opw d (Dwi y) = y /\ Dwi (opw d y) = y) /\
      (!x. x IN group_carrier V
           ==> w (iota x) =
               group_mul W (iota (opv h0 (opv d x)))
                           (group_inv W (opw h0 (iota (opv d x))))) /\
      (!x. x IN group_carrier V
           ==> j (iota x) = e (ring_add r (ring_of_num r q) (ring_1 r)) x) /\
      (!x. x IN group_carrier V ==> j (w (iota x)) = opv h0 (opv d x)) /\
      (!y. y IN group_carrier W ==> iota (j y) = group_mul W y (opw h0 (w y)))
        /\
      (!y. y IN group_carrier W ==> w (w y) = opw d y) /\
      ring_of_num k q = ring_1 k /\ thv d = ring_1 k /\
      al IN ring_carrier k /\ be IN ring_carrier k /\
      thw h0 = al /\ thv h0 = ring_add k al be /\
      ring_mul k al be = ring_1 k /\ ~(al = be)
      ==> ?f. module_isomorphism r
               ((FST(cohcarrier_heckedata_ml r (W,ew) gens opw k alg thw),
                 \a. SND(cohcarrier_heckedata_ml r (W,ew) gens opw k alg thw)
                       (ring_fractionate (poly_ring r gens)
                         (ring_carrier(poly_ring r gens) DIFF
                          cohcarrier_heckedata_mtheta r gens k alg thw)
                         (poly_const r a))),
                (FST(cohcarrier_heckedata_ml r (V,e) gens opv k alg thv),
                 \a. SND(cohcarrier_heckedata_ml r (V,e) gens opv k alg thv)
                       (ring_fractionate (poly_ring r gens)
                         (ring_carrier(poly_ring r gens) DIFF
                          cohcarrier_heckedata_mtheta r gens k alg thv)
                         (poly_const r a)))) f /\
              !g y. g IN gens /\ ~(g = h0) /\
                    y IN group_carrier(FST(cohcarrier_heckedata_ml r
                           (W,ew) gens opw k alg thw))
                    ==> f (SND(cohcarrier_heckedata_ml r (W,ew) gens opw k alg
                                thw)
                            (ring_fractionate (poly_ring r gens)
                              (ring_carrier(poly_ring r gens) DIFF
                               cohcarrier_heckedata_mtheta r gens k alg thw)
                              (poly_var r g)) y) =
                        SND(cohcarrier_heckedata_ml r (V,e) gens opv k alg thv)
                         (ring_fractionate (poly_ring r gens)
                           (ring_carrier(poly_ring r gens) DIFF
                            cohcarrier_heckedata_mtheta r gens k alg thv)
                           (poly_var r g)) (f y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num (r:A ring) q IN ring_carrier r /\
                  (alg:A->K) (ring_of_num r q) = ring_1 (k:K ring) /\
                  (thw:H->K) d = ring_1 k` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `alg:A->K`]
        RING_HOMOMORPHISM_RING_OF_NUM) THEN ASM_SIMP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    ABBREV_TAC `opu = (\(h:H) (z:B#B). if h = (h0:H)
        then group_mul (V:B group) ((opv:H->B->B) h0 (FST z))
               ((e:A->B->B) (ring_of_num (r:A ring) q) (SND z)),
             group_inv V ((Dvi:B->B) (FST z))
        else opv h (FST z),opv h (SND z))` THEN
    ABBREV_TAC `SW = ring_carrier (poly_ring (r:A ring) (gens:H->bool)) DIFF
      cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) (thw:H->K)` THEN
    ABBREV_TAC `SV = ring_carrier (poly_ring (r:A ring) (gens:H->bool)) DIFF
      cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) (thv:H->K)` THEN
    SUBGOAL_THEN
     `cohcarrier_heckedata_ml (r:A ring) (prod_module (V:B group,e:A->B->B)
       (V,e)) (gens:H->bool) (opu:H->B#B->B#B)
        (k:K ring) (alg:A->K) (thw:H->K) =
      module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SW:((H->num)->A)->bool) (cohcarrier_heckedata_module (r:A ring)
        (prod_module (V:B group,e:A->B->B) (V,e)) gens opu) /\
      cohcarrier_heckedata_ml r (W:C group,ew:A->C->C) gens (opw:H->C->C) k alg
        thw = module_localization (poly_ring (r:A ring) (gens:H->bool))
          (SW:((H->num)->A)->bool) (cohcarrier_heckedata_module (r:A ring)
          (W,ew) gens opw) /\
      cohcarrier_heckedata_ml r (V,e) gens (opv:H->B->B) k alg (thv:H->K) =
      module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module (r:A ring) (V:B
        group,e:A->B->B) gens (opv:H->B->B))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "SW" THEN EXPAND_TAC "SV" THEN
      REWRITE_TAC[prod_module; cohcarrier_heckedata_ml];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `k:K ring`;
      `alg:A->K`; `m:A->bool`; `gens:H->bool`;
      `h0:H`; `opv:H->B->B`; `thv:H->K`; `thw:H->K`; `d:H`; `Dvi:B->B`;
      `q:num`; `al:K`; `be:K`; `opu:H->B#B->B#B`] QH_DEG_AL_PROD_ISO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `f3:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool)`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `W:C group`;
      `ew:A->C->C`; `k:K ring`; `alg:A->K`; `gens:H->bool`; `h0:H`;
      `d:H`; `opv:H->B->B`; `opw:H->C->C`; `thw:H->K`; `iota:B->C`; `j:C->B`;
      `w:C->C`; `Dvi:B->B`; `Dwi:C->C`; `ring_of_num (r:A ring) q`; `al:K`;
      `be:K`; `opu:H->B#B->B#B`] QH_DEG_AL_IOTAO_LOC_BIJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `FL:((B#B)#((H->num)->A)->bool)->(C#((H->num)->A)->bool)`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:H->bool`;
      `opv:H->B->B`; `h0:H`; `d:H`;
      `Dvi:B->B`; `ring_of_num (r:A ring) q`; `opu:H->B#B->B#B`]
      QH_COMPANION_OPU) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(prod_group (V:B group) V,SND(prod_module (V:B
      group,e:A->B->B) (V,e))) = prod_module (V:B group,e:A->B->B) (V,e)`
    ASSUME_TAC THENL [REWRITE_TAC[prod_module]; ALL_TAC] THEN
    SUBGOAL_THEN `module (r:A ring) (prod_module (V:B group,e:A->B->B) (V,e))`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_PROD_MODULE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_multsys (poly_ring (r:A ring) (gens:H->bool))
       (SW:((H->num)->A)->bool) /\
      module (poly_ring (r:A ring) (gens:H->bool))
        (cohcarrier_heckedata_module (r:A ring) (prod_module (V:B
        group,e:A->B->B) (V,e)) gens (opu:H->B#B->B#B)) /\
      module (poly_ring (r:A ring) (gens:H->bool))
        (cohcarrier_heckedata_module (r:A ring) (W:C group,ew:A->C->C) gens
        (opw:H->C->C))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [EXPAND_TAC "SW" THEN MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
        MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`r:A ring`; `prod_group (V:B group) V`;
          `SND(prod_module (V:B group,e:A->B->B) (V,e))`;
          `gens:H->bool`; `opu:H->B#B->B#B`] MODULE_COHCARRIER_HECKEDATA_MODULE)
        THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`r:A ring`; `W:C group`; `ew:A->C->C`; `gens:H->bool`;
          `opw:H->C->C`]
          MODULE_COHCARRIER_HECKEDATA_MODULE) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (gens:H->bool)`;
      `(SW:((H->num)->A)->bool)`; `cohcarrier_heckedata_module (r:A ring)
      (prod_module (V:B group,e:A->B->B) (V,e)) gens (opu:H->B#B->B#B)`;
      `cohcarrier_heckedata_module (r:A ring) (W:C group,ew:A->C->C) gens
        (opw:H->C->C)`; `FST(module_localization (poly_ring (r:A ring)
        (gens:H->bool)) (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module
        (r:A ring) (V:B group,e:A->B->B) gens (opv:H->B->B)))`;
      `\a:A. SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module (r:A ring) (V:B
        group,e:A->B->B) gens (opv:H->B->B))) (ring_fractionate (poly_ring
        (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool) (poly_const r a))`;
      `\a:A. ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SW:((H->num)->A)->bool) (poly_const r a)`;
      `\g:H. ring_fractionate (poly_ring (r:A ring) (gens:H->bool))
        (SW:((H->num)->A)->bool) (poly_var r g)`;
      `\g:H. SND(module_localization (poly_ring (r:A ring) (gens:H->bool))
        (SV:((H->num)->A)->bool) (cohcarrier_heckedata_module (r:A ring) (V:B
        group,e:A->B->B) gens (opv:H->B->B))) (ring_fractionate (poly_ring
        (r:A ring) (gens:H->bool)) (SV:((H->num)->A)->bool) (poly_var r g))`;
      `\g:H. g IN gens /\ ~(g = h0)`;
        `FL:((B#B)#((H->num)->A)->bool)->(C#((H->num)->A)->bool)`;
        `f3:((B#B)#((H->num)->A)->bool)->(B#((H->num)->A)->bool)`]
      QH_LOC_ISO_TRANSFER) THEN
    REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; POLY_CONST; POLY_VAR];
      DISCH_THEN ACCEPT_TAC]);;
