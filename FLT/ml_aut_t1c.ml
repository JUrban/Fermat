(* ========================================================================= *)
(* Modularity lifting, the automorphic side: the corner realization at a     *)
(* level N (third file; the first is FLT/ml_aut_t1.ml).                      *)
(*                                                                           *)
(* Notation as in the first file: HA = gamma0_hecke_algebra N sp, Th =       *)
(* hecke_local_algebra O HA k pl theta, hT = hecke_local_structure ..; H1 =  *)
(* cohcarrier_h1 N top (ring_module O) with top the unit group of Z/N; Mo =  *)
(* cohcarrier_ml_at O N top sp k pl thetabar, the localization of H1 at the  *)
(* maximal ideal of thetabar; P = poly_ring O (cohcarrier_gens N sp), the    *)
(* polynomial ring of the Hecke data; mlt1_op N sp O c, the operator of a    *)
(* polynomial c on H1; TT, the operator subalgebra (the image of P).         *)
(*                                                                           *)
(* The main theorem, ML_T1_CORNER: under the hypotheses of ML_T1_RING (and   *)
(* because every local domain of characteristic 0 in which an odd prime is   *)
(* not a unit has a family of pairings with the block property cusp_form_    *)
(* bfam0_block: Q1a, MLJD_Q1A of FLT/mf_bfam.ml), there are the action       *)
(* eT of Th on Mo of ML_T1_RING, an idempotent splitting n, es, ms of TT     *)
(* with an index i0, a character pik of the corner ring of es i0 and an      *)
(* O-linear isomorphism e of Mo with the corner es i0 (H1) such that         *)
(*   - pik takes the values pl c on the scalars and thetabar gn on the       *)
(*     operators of the generators;                                          *)
(*   - the corner consists of parabolic classes;                             *)
(*   - e carries the action of the generators on Mo to their operators and   *)
(*     the action of the image of T_l in Th to the Hecke operator T_l;       *)
(*   - bT x y = cusp_form_bfam0 O N (e x) (e y) is O-bilinear, self-adjoint  *)
(*     for eT, nondegenerate and perfect.                                    *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   MLT1C_HML_<X>   seventeen local lemmas of the proof of                  *)
(*        COHCARRIER_HECKEDATA_ML_FINITE_FREE, copied to top level;          *)
(*   MLT1C_CORNER_DATA   the splitting, the index i0 and the isomorphism of  *)
(*        Mo with the corner over P;                                         *)
(*   MLT1C_CORNER_CHARACTER (general), MLT1C_CORNER_POINT   the character;   *)
(*   MLT1C_CORNER_PARABOLIC   the corner is parabolic (by the non-Eisenstein *)
(*        prime l0);                                                         *)
(*   MLT1C_SELF_ADJOINT_GENERATED, MLT1C_PAIRING_TRANSPORT   two general     *)
(*        lemmas on pairings of modules;                                     *)
(*   MLT1C_CORNER_PAIRING   the pairing of a family with the block property  *)
(*        is perfect on the corner;                                          *)
(*   MLT1C_CORNER_LINEAR, MLT1C_GENS_INL, MLT1C_SELF_ADJOINT_LOCAL,          *)
(*   MLT1C_OP_IN_SUBALGEBRA   the isomorphism over O and the                 *)
(*        self-adjointness of the whole action of Th.                        *)
(*                                                                           *)
(* No new constant. The file pins the numeral priorities after its needs     *)
(* lines and restores the interface of the parser at its end.                *)
(*                                                                           *)
(* Loading: the needs lines below: the first file (ML_T1_RING, MLT1_OP,      *)
(* MLT1_HECKEDATA, MLT1_HA_GENERATED, MLT1_NONEIS_DEN); the level raising    *)
(* combination (MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT, and with it    *)
(* the family cusp_form_bfam0 of FLT/mf_bfam.ml).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 29 theorems of this file are kept.  *)

(* Loading. These files do not pin their numeral priorities. The
   needs lines below stand in an order, and with calls of prioritize_<type>
   between them, such that a fresh load of this file reads every file of its
   closure under the priorities of a fresh load of the needs line that
   brings it (where that load has not yet met the complex numbers: the same
   order with complex last). Two lines are for theorems or constants cited
   in the text (named at the line). *)

let ml_aut_t1c_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ML_T1_RING, MLT1_OP, MLT1_HECKEDATA, MLT1_HA_GENERATED, MLT1_NONEIS_DEN *)
needs "FLT/ml_aut_t1.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT, cusp_form_bfam0 *)
needs "FLT/ml_aut_raisecomb.ml";;
type_invention_error := true;;

let ml_aut_t1c_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ========================================================================= *)
(* PART 3. The corner. The localized module Mo with its Hecke action and the *)
(* pairing cut out of the family cusp_form_bfam0 is a corner realization.    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* FLT/heckedatamlfree.ml proves COHCARRIER_HECKEDATA_ML_FINITE_FREE         *)
(* with local lemmas: two localizations of a module are isomorphic over the  *)
(* ring, compatibly with the maps of the module; the operator subalgebra is  *)
(* a finite algebra; the image of a maximal ideal under an epimorphism; the  *)
(* corner of an idempotent splitting of the operator subalgebra is the       *)
(* localization at the preimage of its maximal ideal; the trivial case.      *)
(* They are needed here by name, so they are copied to top level with their  *)
(* proofs: the text of that file, the names HML_<X> becoming MLT1C_HML_<X>,  *)
(* and the variables K, S, V, g (constants elsewhere in the tree) renamed    *)
(* K2, S2, V2, g2 inside the quotations. The first of them,                  *)
(* HML_MODULE_UNIT_SMUL_BIJECTIVE, is the library's                          *)
(* MODULE_UNIT_SMUL_BIJECTIVE and is cited under that name.                  *)
(* ------------------------------------------------------------------------- *)

(* Copy of HML_MODULE_FRACTIONATE_IS_LOCALIZED_MODULE,
   heckedatamlfree.ml. *)
let MLT1C_HML_MODULE_FRACTIONATE_IS_LOCALIZED_MODULE = prove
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
      MODULE_UNIT_SMUL_BIJECTIVE) THEN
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
    ASM_SIMP_TAC[RING_MUL_RID]]);;

(* Copy of HML_IS_LOCALIZED_MODULE_LIFT_WD, heckedatamlfree.ml. *)
let MLT1C_HML_IS_LOCALIZED_MODULE_LIFT_WD = prove
 (`!(r:A ring) S2 (G:B group) s (H:C group) t (N:D group) u f k
    y x a x' a' w w'.
        ring_multsys r S2 /\ module r (G,s) /\ module r (H,t) /\
        module r (N,u) /\
        module_homomorphism r ((G,s),(H,t)) f /\
        module_homomorphism r ((G,s),(N,u)) k /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ f x = f y
               ==> ?c. c IN S2 /\ s c x = s c y) /\
        (!a z1 z2. a IN S2 /\ z1 IN group_carrier N /\
                   z2 IN group_carrier N /\ u a z1 = u a z2 ==> z1 = z2) /\
        y IN group_carrier H /\ x IN group_carrier G /\
        x' IN group_carrier G /\ a IN S2 /\ a' IN S2 /\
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
  SUBGOAL_THEN `?c:A. c IN S2 /\ (s:A->B->B) c (s a' x) = s c (s a x')`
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
  SUBGOAL_THEN `ring_mul r (c:A) (ring_mul r a' a) IN S2` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MULTSYS]; ASM_SMT_TAC[]]);;

(* Copy of HML_LOCALIZED_LIFT_ALGEBRA, heckedatamlfree.ml. *)
let MLT1C_HML_LOCALIZED_LIFT_ALGEBRA = prove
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
    ASM_SMT_TAC[RING_MUL_SYM]]);;

(* Copy of HML_IS_LOCALIZED_MODULE_LIFT, heckedatamlfree.ml. *)
let MLT1C_HML_IS_LOCALIZED_MODULE_LIFT = prove
 (`!(r:A ring) S2 (G:B group) s (H:C group) t (N:D group) u f k.
        ring_multsys r S2 /\ module r (G,s) /\ module r (H,t) /\
        module r (N,u) /\
        module_homomorphism r ((G,s),(H,t)) f /\
        module_homomorphism r ((G,s),(N,u)) k /\
        is_localized_module r S2 (G,s) (H,t) f /\
        (!a z. a IN S2 /\ z IN group_carrier N
               ==> ?!w. w IN group_carrier N /\ u a w = z)
        ==> ?g2. module_homomorphism r ((H,t),(N,u)) g2 /\
                !x. x IN group_carrier G ==> g2 (f x) = k x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(DESTRUCT_TAC "Ssub units surj eqv" o
    REWRITE_RULE[is_localized_module]) THEN
  SUBGOAL_THEN `!a:A. a IN S2 ==> a IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  SUBGOAL_THEN
      `(!x:B. x IN group_carrier G ==> (f:B->C) x IN group_carrier H) /\
                (!x:B. x IN group_carrier G ==> (k:B->D) x IN
                    group_carrier N)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_ALT]; ALL_TAC] THEN
  SUBGOAL_THEN `!a z1 z2. a IN S2 /\ z1 IN group_carrier N /\
                          z2 IN group_carrier N /\ (u:A->D->D) a z1 = u a z2
                          ==> z1 = z2` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:A`; `(u:A->D->D) a z1`] (ASSUME
     `!a z. a IN S2 /\ z IN group_carrier N
            ==> ?!w. w IN group_carrier N /\ (u:A->D->D) a w = z`)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
        (ASSUME `module r (N:D group,u:A->D->D)`)];
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`z1:D`; `z2:D`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `g2 = \y:C. @w:D. w IN group_carrier N /\
                    ?x a. x IN group_carrier G /\ a IN S2 /\
                          (t:A->C->C) a y = (f:B->C) x /\ (u:A->D->D) a w =
                              (k:B->D) x` THEN
  SUBGOAL_THEN `!y w x a. y IN group_carrier H /\ w IN group_carrier N /\
                          x IN group_carrier G /\ a IN S2 /\
                          (t:A->C->C) a y = (f:B->C) x /\
                              (u:A->D->D) a w = k x
                          ==> (g2:C->D) y = w` (LABEL_TAC "char") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g2" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `w':D` THEN BETA_TAC THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x':B` (X_CHOOSE_THEN `a':A` STRIP_ASSUME_TAC))) THEN
      MP_TAC(ISPECL [`r:A ring`; `S2:A->bool`; `G:B group`; `s:A->B->B`;
                     `H:C group`; `t:A->C->C`; `N:D group`; `u:A->D->D`;
                     `f:B->C`; `k:B->D`; `y:C`; `x':B`; `a':A`; `x:B`; `a:A`;
                     `w':D`; `w:D`] MLT1C_HML_IS_LOCALIZED_MODULE_LIFT_WD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `a:A`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN group_carrier H
                    ==> ?x a. x IN group_carrier G /\ a IN S2 /\
                              (t:A->C->C) a y = (f:B->C) x /\
                              (g2:C->D) y IN group_carrier N /\
                              (u:A->D->D) a (g2 y) = (k:B->D)
                                  x` (LABEL_TAC "rep") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?x a. x IN group_carrier G /\ a IN S2 /\
                        (t:A->C->C) a y = (f:B->C) x` STRIP_ASSUME_TAC THENL
     [USE_THEN "surj" (fun th -> ACCEPT_TAC (MP (SPEC `y:C` th)
        (ASSUME `(y:C) IN group_carrier H`)));
      ALL_TAC] THEN
    SUBGOAL_THEN `?w. w IN group_carrier N /\ (u:A->D->D) a w = k (x:B)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`a:A`; `(k:B->D) x`] (ASSUME
       `!a z. a IN S2 /\ z IN group_carrier N
              ==> ?!w. w IN group_carrier N /\ (u:A->D->D) a w = z`)) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[]; REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`x:B`; `a:A`] THEN
    USE_THEN "char" (MP_TAC o SPECL [`y:C`; `w:D`; `x:B`; `a:A`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `g2:C->D` THEN REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN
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
        `!a:A. a IN S2 ==> a IN ring_carrier r`) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `H:C group`;
    `t:A->C->C`; `f:B->C`; `a1:A`; `a2:A`; `y1:C`; `y2:C`;
    `x1:B`; `x2:B`; `ring_1 r:A`] MLT1C_HML_LOCALIZED_LIFT_ALGEBRA) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `N:D group`;
    `u:A->D->D`; `k:B->D`; `a1:A`; `a2:A`;
    `(g2:C->D) y1`; `(g2:C->D) y2`; `x1:B`; `x2:B`; `ring_1 r:A`]
    MLT1C_HML_LOCALIZED_LIFT_ALGEBRA) THEN
    ASM_REWRITE_TAC[RING_1] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC GROUP_MUL THEN REPEAT CONJ_TAC) THEN
    TRY(MATCH_MP_TAC(MATCH_MP MODULE_SMUL
    (ASSUME `module r (G:B group,s:A->B->B)`)) THEN CONJ_TAC) THEN
    FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
    MESON_TAC[RING_MULTSYS; ASSUME `ring_multsys r (S2:A->bool)`;
    ASSUME `(a1:A) IN S2`; ASSUME `(a2:A) IN S2`]];
    MAP_EVERY X_GEN_TAC [`c:A`; `y:C`] THEN STRIP_TAC THEN
    USE_THEN "rep" (fun th -> MP_TAC (MP (SPEC `y:C` th)
    (ASSUME `(y:C) IN group_carrier H`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A`
        STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "char" MATCH_MP_TAC THEN REMOVE_THEN "rep" (K ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`(s:A->B->B) c x`; `a:A`] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
    [MATCH_MP_TAC(ASSUME `!a:A. a IN S2 ==> a IN ring_carrier r`) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `H:C group`;
    `t:A->C->C`; `f:B->C`; `a:A`; `a:A`; `y:C`; `y:C`;
    `x:B`; `x:B`; `c:A`] MLT1C_HML_LOCALIZED_LIFT_ALGEBRA) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `N:D group`;
    `u:A->D->D`; `k:B->D`; `a:A`; `a:A`;
    `(g2:C->D) y`; `(g2:C->D) y`; `x:B`; `x:B`; `c:A`]
    MLT1C_HML_LOCALIZED_LIFT_ALGEBRA) THEN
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
    (ASSUME `ring_multsys r (S2:A->bool)`)]]);;

(* Copy of HML_LOCALIZED_ROUNDTRIP, heckedatamlfree.ml. *)
let MLT1C_HML_LOCALIZED_ROUNDTRIP = prove
 (`!(r:A ring) S2 (G:B group) s (H:C group) t (N:D group) u f k g2 h.
        ring_multsys r S2 /\ module r (H,t) /\ module r (N,u) /\
        is_localized_module r S2 (G,s) (H,t) f /\
        module_homomorphism r ((H,t),(N,u)) g2 /\
        module_homomorphism r ((N,u),(H,t)) h /\
        (!x. x IN group_carrier G ==> g2 (f x) = k x) /\
        (!x. x IN group_carrier G ==> h (k x) = f x)
        ==> !y. y IN group_carrier H ==> h (g2 y) = y`,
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
        group,u:A->D->D)) g2`)) THEN
  MP_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT] (ASSUME
    `module_homomorphism r ((N:D group,u:A->D->D),(H:C
        group,t:A->C->C)) h`)) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g2:C->D) y IN group_carrier N /\
                (h:D->C) (g2 y) IN group_carrier H /\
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
  SUBGOAL_THEN `(t:A->C->C) a ((h:D->C) ((g2:C->D) y)) = t a y`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(h:D->C) ((g2:C->D) ((t:A->C->C) a y))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `(h:D->C) ((u:A->D->D) a ((g2:C->D) y))` THEN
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
  DISCH_THEN(MP_TAC o SPECL [`(h:D->C) ((g2:C->D) y)`; `y:C`] o CONJUNCT2) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC]);;

(* Copy of HML_IS_LOCALIZED_MODULE_ISOMORPHISM,
   heckedatamlfree.ml. *)
let MLT1C_HML_IS_LOCALIZED_MODULE_ISOMORPHISM = prove
 (`!(r:A ring) S2 (G:B group) s (H:C group) t (N:D group) u f k.
        ring_multsys r S2 /\ module r (G,s) /\ module r (H,t) /\
        module r (N,u) /\
        module_homomorphism r ((G,s),(H,t)) f /\
        module_homomorphism r ((G,s),(N,u)) k /\
        is_localized_module r S2 (G,s) (H,t) f /\
        is_localized_module r S2 (G,s) (N,u) k
        ==> ?g2. module_isomorphism r ((H,t),(N,u)) g2 /\
                !x. x IN group_carrier G ==> g2 (f x) = k x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `S2:A->bool`; `G:B group`; `s:A->B->B`;
                 `N:D group`; `u:A->D->D`; `H:C group`; `t:A->C->C`;
                 `k:B->D`; `f:B->C`] MLT1C_HML_IS_LOCALIZED_MODULE_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `S2:A->bool`; `G:B group`; `s:A->B->B`;
                 `H:C group`; `t:A->C->C`; `N:D group`; `u:A->D->D`;
                 `f:B->C`; `k:B->D`] MLT1C_HML_IS_LOCALIZED_MODULE_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ACCEPT_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[is_localized_module]
     (ASSUME `is_localized_module r S2 (G:B group,s:A->B->B)
                (N:D group,u:A->D->D) k`))));
    DISCH_THEN(X_CHOOSE_THEN `g12:C->D` STRIP_ASSUME_TAC)] THEN
  ANTS_TAC THENL
   [ACCEPT_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[is_localized_module]
     (ASSUME `is_localized_module r S2 (G:B group,s:A->B->B)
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
    MP_TAC(ISPECL [`r:A ring`; `S2:A->bool`; `G:B group`; `s:A->B->B`;
                   `H:C group`; `t:A->C->C`; `N:D group`; `u:A->D->D`;
                   `f:B->C`; `k:B->D`; `g12:C->D`; `g21:D->C`]
      MLT1C_HML_LOCALIZED_ROUNDTRIP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL [`r:A ring`; `S2:A->bool`; `G:B group`; `s:A->B->B`;
                   `N:D group`; `u:A->D->D`; `H:C group`; `t:A->C->C`;
                   `k:B->D`; `f:B->C`; `g21:D->C`; `g12:C->D`]
      MLT1C_HML_LOCALIZED_ROUNDTRIP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

(* Copy of HML_OP_SUBALGEBRA_SCALAR_HOM, heckedatamlfree.ml. *)
let MLT1C_HML_OP_SUBALGEBRA_SCALAR_HOM = prove
 (`!r (V2:B group) (e:A->B->B) (gens:G->bool) op.
        module r (V2,e) /\
        (!g2. g2 IN gens ==> module_homomorphism r ((V2,e),(V2,e)) (op g2)) /\
        (!g2 g' x. g2 IN gens /\ g' IN gens /\ x IN group_carrier V2
                  ==> op g2 (op g' x) = op g' (op g2 x))
        ==> ring_homomorphism
              (r,cohcarrier_heckedata_op_subalgebra r (V2,e) gens op)
              (\a. RESTRICTION (group_carrier V2) (e a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `V2:B group`; `e:A->B->B`;
                   `IMAGE (op:G->B->B) gens`]
      MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    SET_TAC[]]);;

(* Copy of HML_OP_SUBALGEBRA_ELEMENTS, heckedatamlfree.ml. *)
let MLT1C_HML_OP_SUBALGEBRA_ELEMENTS = prove
 (`!r (V2:B group) (e:A->B->B) (gens:G->bool) op.
        module r (V2,e) /\
        (!g2. g2 IN gens ==> module_homomorphism r ((V2,e),(V2,e)) (op g2)) /\
        (!g2 g' x. g2 IN gens /\ g' IN gens /\ x IN group_carrier V2
                  ==> op g2 (op g' x) = op g' (op g2 x))
        ==> (!f. f IN ring_carrier
                       (cohcarrier_heckedata_op_subalgebra r (V2,e) gens op)
                 ==> EXTENSIONAL (group_carrier V2) f /\
                     module_homomorphism r ((V2,e),(V2,e)) f) /\
            ring_add(cohcarrier_heckedata_op_subalgebra r (V2,e) gens op) =
              (\f g2. RESTRICTION (group_carrier V2)
                       (\x. group_mul V2 (f x) (g2 x))) /\
            ring_mul(cohcarrier_heckedata_op_subalgebra r (V2,e) gens op) =
              (\f g2. RESTRICTION (group_carrier V2) (\x. f(g2 x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V2:B group`; `e:A->B->B`;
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

(* Copy of HML_OP_SUBALGEBRA_FINITE, heckedatamlfree.ml. *)
let MLT1C_HML_OP_SUBALGEBRA_FINITE = prove
 (`!r (V2:B group) (e:A->B->B) (gens:G->bool) op.
        noetherian_ring r /\ module r (V2,e) /\
        finitely_generated_module r (V2,e) /\
        (!g2. g2 IN gens ==> module_homomorphism r ((V2,e),(V2,e)) (op g2)) /\
        (!g2 g' x. g2 IN gens /\ g' IN gens /\ x IN group_carrier V2
                  ==> op g2 (op g' x) = op g' (op g2 x))
        ==> finite_algebra
              (r,cohcarrier_heckedata_op_subalgebra r (V2,e) gens op)
              (\a. RESTRICTION (group_carrier V2) (e a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `V2:B group`; `e:A->B->B`; `gens:G->bool`;
                `op:G->B->B`] MLT1C_HML_OP_SUBALGEBRA_SCALAR_HOM) THEN
  MP_TAC(SPECL [`r:A ring`; `V2:B group`; `e:A->B->B`; `gens:G->bool`;
                `op:G->B->B`] MLT1C_HML_OP_SUBALGEBRA_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Ts = cohcarrier_heckedata_op_subalgebra r (V2:B group,e:A->B->B)
                     (gens:G->bool) (op:G->B->B)` THEN
  STRIP_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[finite_algebra] THEN
  SUBGOAL_THEN `!f:B->B x. f IN ring_carrier Ts /\ x IN group_carrier V2
                           ==> f x IN group_carrier V2` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP
      (ASSUME `(f:B->B) IN ring_carrier Ts`)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(V2:B group,e:A->B->B)`]
    NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Ts:(B->B) ring`;
                 `\a. RESTRICTION (group_carrier V2) ((e:A->B->B) a)`]
    MODULE_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
    `algebra_module (r,Ts)
       (\a. RESTRICTION (group_carrier V2) ((e:A->B->B) a))`]
    NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finitely_generated_module]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`;
    `algebra_module (r,Ts)
       (\a. RESTRICTION (group_carrier V2) ((e:A->B->B) a))`;
    `product_module b (\v:B. (V2:B group,e:A->B->B))`;
    `\x:B->B. RESTRICTION b (\i. x i)`]
    NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    MATCH_MP_TAC NOETHERIAN_PRODUCT_MODULE THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`;
    `algebra_module (r,Ts)
       (\a. RESTRICTION (group_carrier V2) ((e:A->B->B) a))`;
    `\v:B. (V2:B group,e:A->B->B)`; `\v:B (x:B->B). x v`; `b:B->bool`]
    MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:B) IN group_carrier V2` ASSUME_TAC THENL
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
  ASM_CASES_TAC `(z:B) IN group_carrier V2` THENL
   [MP_TAC(ISPECL [`r:A ring`; `V2:B group`; `e:A->B->B`; `V2:B group`;
                   `e:A->B->B`; `x:B->B`; `y:B->B`; `b:B->bool`]
      MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    SUBGOAL_THEN `(x:B->B) IN EXTENSIONAL (group_carrier V2) /\
                  (y:B->B) IN EXTENSIONAL (group_carrier V2)` MP_TAC THENL
     [REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_EXTENSIONAL] THEN
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `z:B`)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Copy of HML_EPIMORPHIC_IMAGE_MAXIMAL, heckedatamlfree.ml. *)
let MLT1C_HML_EPIMORPHIC_IMAGE_MAXIMAL = prove
 (`!(P:A ring) (Tr:B ring) h mt.
        ring_epimorphism (P,Tr) h /\ maximal_ideal P mt /\
        ~(ring_1 Tr IN IMAGE h mt)
        ==> maximal_ideal Tr (IMAGE h mt) /\
            !c. c IN ring_carrier P ==> (h c IN IMAGE h mt <=> c IN mt)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  UNDISCH_TAC `maximal_ideal (P:A ring) mt` THEN
  REWRITE_TAC[maximal_ideal; PROPER_IDEAL; NOT_EXISTS_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal Tr (IMAGE (h:A->B) mt)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN
    EXISTS_TAC `P:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!K2. ring_ideal Tr K2 /\ IMAGE (h:A->B) mt SUBSET K2 /\ ~(ring_1 Tr IN K2)
        ==> {x | x IN ring_carrier P /\ h x IN K2} = mt`
  ASSUME_TAC THENL
   [X_GEN_TAC `K2:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `{x | x IN ring_carrier P /\ (h:A->B) x IN K2}`) THEN
    REWRITE_TAC[PSUBSET; SUBSET; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`P:A ring`; `Tr:B ring`; `h:A->B`; `K2:B->bool`]
      RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!x. x IN mt ==> x IN ring_carrier P /\ (h:A->B) x IN K2`
      (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`P:A ring`; `mt:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        MP_TAC(ISPECL [`h:A->B`; `mt:A->bool`; `x:A`] FUN_IN_IMAGE) THEN
        ASM SET_TAC[]];
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN ring_carrier P /\ (h:A->B) x IN IMAGE h mt} = mt`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `{x | x IN ring_carrier P /\ (h:A->B) x IN IMAGE h mt} = mt` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[maximal_ideal; PROPER_IDEAL; NOT_EXISTS_THM; PSUBSET] THEN
  X_GEN_TAC `K2:B->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `K2:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(IMAGE (h:A->B) mt = K2)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN IMAGE (h:A->B) (ring_carrier P)` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`Tr:B ring`; `K2:B->bool`] RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `{x | x IN ring_carrier P /\ (h:A->B) x IN K2} = mt` THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `(y:B) IN K2` THEN ASM_REWRITE_TAC[]]);;

(* Copy of HML_CORNER_LOCALIZED, heckedatamlfree.ml. *)
let MLT1C_HML_CORNER_LOCALIZED = prove
 (`!r (V2:B group) (e:A->B->B) (gens:G->bool) op n ee mb i.
        module r (V2,e) /\
        (!g2. g2 IN gens ==> module_homomorphism r ((V2,e),(V2,e)) (op g2)) /\
        (!g2 g' x. g2 IN gens /\ g' IN gens /\ x IN group_carrier V2
                  ==> op g2 (op g' x) = op g' (op g2 x)) /\
        ihara_idempotent_splitting
          (cohcarrier_heckedata_op_subalgebra r (V2,e) gens op) n ee mb /\
        i < n
        ==> ring_homomorphism
              (poly_ring r gens,
               cohcarrier_heckedata_op_subalgebra r (V2,e) gens op)
              (cohcarrier_heckedata_op_alg_hom r (V2,e) gens op) /\
            module (cohcarrier_heckedata_op_subalgebra r (V2,e) gens op)
                   (V2,I) /\
            is_localized_module (poly_ring r gens)
              {c | c IN ring_carrier(poly_ring r gens) /\
                   ~(cohcarrier_heckedata_op_alg_hom r (V2,e) gens op c IN
                     mb i)}
              (V2,cohcarrier_heckedata_op_alg_hom r (V2,e) gens op)
              (subgroup_generated V2 (ihara_corner_submodule (V2,I) (ee i)),
               cohcarrier_heckedata_op_alg_hom r (V2,e) gens op)
              (ee i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `V2:B group`; `e:A->B->B`; `gens:G->bool`;
                `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  MP_TAC(SPECL [`r:A ring`; `V2:B group`; `e:A->B->B`; `gens:G->bool`;
                `op:G->B->B`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA) THEN
  MP_TAC(ISPECL [`r:A ring`; `V2:B group`; `e:A->B->B`;
                 `IMAGE (op:G->B->B) gens`]
    MODULE_BICOMMUTANT_FAMILY_MODULE) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (poly_ring r gens,
       cohcarrier_heckedata_op_subalgebra r (V2,e) gens op)
      (cohcarrier_heckedata_op_alg_hom r (V2:B group,e:A->B->B)
        (gens:G->bool) op)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (r:A ring) (gens:G->bool)`;
      `module_bicommutant_family r (V2:B group,e:A->B->B)
         (IMAGE (op:G->B->B) gens)`;
      `ring_carrier(cohcarrier_heckedata_op_subalgebra r (V2:B group,e:A->B->B)
         (gens:G->bool) op)`;
      `cohcarrier_heckedata_op_alg_hom r (V2:B group,e:A->B->B)
         (gens:G->bool) op`] RING_HOMOMORPHISM_INTO_SUBRING) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    REWRITE_TAC[cohcarrier_heckedata_op_subalgebra;
                SUBRING_GENERATED_BY_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (cohcarrier_heckedata_op_subalgebra r (V2:B group,e:A->B->B)
             (gens:G->bool) op)
           (V2:B group,I:(B->B)->B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`cohcarrier_heckedata_op_subalgebra r (V2:B group,e:A->B->B)
         (gens:G->bool) op`;
      `module_bicommutant_family r (V2:B group,e:A->B->B)
         (IMAGE (op:G->B->B) gens)`;
      `\x:B->B. x`; `V2:B group`; `I:(B->B)->B->B`]
     MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
     [REWRITE_TAC[cohcarrier_heckedata_op_subalgebra;
                  RING_HOMOMORPHISM_INCLUSION];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`cohcarrier_heckedata_op_subalgebra r (V2:B group,e:A->B->B)
       (gens:G->bool) op`;
    `n:num`; `ee:num->B->B`; `mb:num->(B->B)->bool`; `V2:B group`;
    `I:(B->B)->B->B`; `i:num`]
   IHARA_SPLITTING_CORNER_IS_LOCALIZED_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (gens:G->bool)`;
    `cohcarrier_heckedata_op_subalgebra r (V2:B group,e:A->B->B)
       (gens:G->bool) op`;
    `cohcarrier_heckedata_op_alg_hom r (V2:B group,e:A->B->B)
       (gens:G->bool) op`;
    `(mb:num->(B->B)->bool) i`; `V2:B group`; `I:(B->B)->B->B`;
    `subgroup_generated V2
       (ihara_corner_submodule (V2:B group,I:(B->B)->B->B)
         ((ee:num->B->B) i))`;
    `I:(B->B)->B->B`; `I ((ee:num->B->B) i)`]
   IS_LOCALIZED_MODULE_RESTRICT_SCALARS_COMAP) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[I_THM; ETA_AX]);;

(* Copy of HML_MTHETA_MAXIMAL, heckedatamlfree.ml. *)
let MLT1C_HML_MTHETA_MAXIMAL = prove
 (`!r (gens:G->bool) (k:K ring) (alg:A->K) thetabar.
        field k /\ ring_homomorphism (r,k) alg /\
        IMAGE alg (ring_carrier r) = ring_carrier k /\
        (!g2. g2 IN gens ==> thetabar g2 IN ring_carrier k)
        ==> maximal_ideal (poly_ring r gens)
             (cohcarrier_heckedata_mtheta r gens k alg thetabar)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_heckedata_mtheta] THEN
  MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHISM_KERNEL THEN
  ASM_REWRITE_TAC[ring_epimorphism] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring r (gens:G->bool),k:K ring)
      (poly_extend (r,k) (alg:A->K) thetabar)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
  DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `poly_const r (a:A):(G->num)->A` THEN
  ASM_SIMP_TAC[POLY_EXTEND_CONST] THEN
  MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`]
      RING_HOMOMORPHISM_POLY_CONST) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;
(* The corner index: a patched copy of the main proof of COHCARRIER_
   HECKEDATA_ML_FINITE_FREE, heckedatamlfree.ml (new
   statement; the two ends of the proof replaced). *)
let MLT1C_HML_CORNER_INDEX = prove
 (`!r (V2:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
    thetabar m.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        adically_complete r m /\
        module r (V2,e) /\ finitely_generated_module r (V2,e) /\
        (!g2. g2 IN gens ==> module_homomorphism r ((V2,e),(V2,e)) (op g2)) /\
        (!g2 g' x. g2 IN gens /\ g' IN gens /\ x IN group_carrier V2
                  ==> op g2 (op g' x) = op g' (op g2 x)) /\
        field k /\ ring_homomorphism (r,k) alg /\
        IMAGE alg (ring_carrier r) = ring_carrier k /\
        (!g2. g2 IN gens ==> thetabar g2 IN ring_carrier k) /\
        ~(group_carrier
           (FST(cohcarrier_heckedata_ml r (V2,e) gens op k alg thetabar)) =
          {group_id
            (FST(cohcarrier_heckedata_ml r (V2,e) gens op k alg thetabar))})
        ==> ?n ee mb i.
              ihara_idempotent_splitting
               (cohcarrier_heckedata_op_subalgebra r (V2,e) gens op) n ee mb /\
              i < n /\
              (!c. c IN ring_carrier(poly_ring r gens)
                   ==> (cohcarrier_heckedata_op_alg_hom r (V2,e) gens op c IN
                        mb i <=>
                        c IN cohcarrier_heckedata_mtheta r gens k alg
                              thetabar))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `V2:B group`; `e:A->B->B`; `gens:G->bool`;
                `op:G->B->B`] MLT1C_HML_OP_SUBALGEBRA_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `cohcarrier_heckedata_op_subalgebra r (V2:B group,e:A->B->B)
       (gens:G->bool) (op:G->B->B)`;
    `\a:A. RESTRICTION (group_carrier (V2:B group)) ((e:A->B->B) a)`;
    `m:A->bool`] IHARA_EXISTS_IDEMPOTENT_SPLITTING_OF_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `ee:num->B->B`
    (X_CHOOSE_TAC `mb:num->(B->B)->bool`))) THEN
  MP_TAC(SPECL [`r:A ring`; `V2:B group`; `e:A->B->B`; `gens:G->bool`;
                `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  MP_TAC(SPECL [`r:A ring`; `V2:B group`; `e:A->B->B`; `gens:G->bool`;
                `op:G->B->B`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (poly_ring r gens,
       cohcarrier_heckedata_op_subalgebra r (V2,e) gens op)
      (cohcarrier_heckedata_op_alg_hom r (V2:B group,e:A->B->B)
        (gens:G->bool) op)`
  (LABEL_TAC "hom") THENL
   [MP_TAC(ISPECL
     [`poly_ring (r:A ring) (gens:G->bool)`;
      `module_bicommutant_family r (V2:B group,e:A->B->B)
         (IMAGE (op:G->B->B) gens)`;
      `ring_carrier(cohcarrier_heckedata_op_subalgebra r (V2:B group,e:A->B->B)
         (gens:G->bool) op)`;
      `cohcarrier_heckedata_op_alg_hom r (V2:B group,e:A->B->B)
         (gens:G->bool) op`] RING_HOMOMORPHISM_INTO_SUBRING) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    REWRITE_TAC[cohcarrier_heckedata_op_subalgebra;
                SUBRING_GENERATED_BY_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_epimorphism
      (poly_ring r gens,
       cohcarrier_heckedata_op_subalgebra r (V2,e) gens op)
      (cohcarrier_heckedata_op_alg_hom r (V2:B group,e:A->B->B)
        (gens:G->bool) op)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ring_epimorphism]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `k:K ring`; `alg:A->K`;
                 `thetabar:G->K`] MLT1C_HML_MTHETA_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `ring_1 (cohcarrier_heckedata_op_subalgebra r (V2:B group,e:A->B->B)
             (gens:G->bool) (op:G->B->B)) IN
    IMAGE (cohcarrier_heckedata_op_alg_hom r (V2,e) gens op)
          (cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
             (thetabar:G->K))` THENL
   [ALL_TAC;
    MP_TAC(ISPECL
     [`poly_ring (r:A ring) (gens:G->bool)`;
      `cohcarrier_heckedata_op_subalgebra r (V2:B group,e:A->B->B)
         (gens:G->bool) (op:G->B->B)`;
      `cohcarrier_heckedata_op_alg_hom r (V2:B group,e:A->B->B)
         (gens:G->bool) (op:G->B->B)`;
      `cohcarrier_heckedata_mtheta r (gens:G->bool) (k:K ring) (alg:A->K)
         (thetabar:G->K)`] MLT1C_HML_EPIMORPHIC_IMAGE_MAXIMAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?i. i < n /\
          (mb:num->(B->B)->bool) i =
          IMAGE (cohcarrier_heckedata_op_alg_hom r (V2:B group,e:A->B->B)
                   (gens:G->bool) (op:G->B->B))
                (cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
                   (thetabar:G->K))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `ihara_idempotent_splitting
          (cohcarrier_heckedata_op_subalgebra r (V2:B group,e:A->B->B)
             (gens:G->bool) (op:G->B->B)) n (ee:num->B->B)
          (mb:num->(B->B)->bool)` THEN
      REWRITE_TAC[ihara_idempotent_splitting] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `ee:num->B->B`; `mb:num->(B->B)->bool`; `i:num`] THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:(G->num)->A`
    (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) o
    REWRITE_RULE[IN_IMAGE]) THEN
  SUBGOAL_THEN
   `ring_ideal (poly_ring r (gens:G->bool))
      (cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
         (thetabar:G->K)) /\
    ~(ring_1 (poly_ring r gens) IN
      cohcarrier_heckedata_mtheta r gens k alg thetabar)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `maximal_ideal (poly_ring r (gens:G->bool))
        (cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
           (thetabar:G->K))` THEN
    SIMP_TAC[maximal_ideal; PROPER_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:(G->num)->A) IN ring_carrier(poly_ring r (gens:G->bool))`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET;
      SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_heckedata_op_alg_hom r (V2:B group,e:A->B->B) (gens:G->bool)
      (op:G->B->B)
      (ring_sub (poly_ring r gens) (ring_1 (poly_ring r gens))
         (p:(G->num)->A)) =
    ring_0 (cohcarrier_heckedata_op_subalgebra r (V2,e) gens op)`
  ASSUME_TAC THENL
   [USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_1; RING_SUB_REFL]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub (poly_ring r (gens:G->bool)) (ring_1 (poly_ring r gens))
        (p:(G->num)->A) IN
      cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
        (thetabar:G->K))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_1 (poly_ring r (gens:G->bool)) IN
        cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
          (thetabar:G->K))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 (poly_ring r (gens:G->bool)) =
      ring_add (poly_ring r gens)
        (ring_sub (poly_ring r gens) (ring_1 (poly_ring r gens))
           (p:(G->num)->A)) p`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r (x:Z). x IN ring_carrier r
                  ==> ring_1 r = ring_add r (ring_sub r (ring_1 r) x) x`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (gens:G->bool)`;
    `ring_carrier(poly_ring r (gens:G->bool)) DIFF
     cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) thetabar`;
    `cohcarrier_heckedata_module r (V2:B group,e:A->B->B) (gens:G->bool)
       (op:G->B->B)`;
    `ring_sub (poly_ring r (gens:G->bool)) (ring_1 (poly_ring r gens))
       (p:(G->num)->A)`] TRIVIAL_MODULE_LOCALIZATION) THEN
  REWRITE_TAC[GSYM cohcarrier_heckedata_ml; trivial_group] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_HECKEDATA_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (ASM_SIMP_TAC[IN_DIFF; RING_SUB; RING_1] THEN
    REWRITE_TAC[cohcarrier_heckedata_module; module_annihilator;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    REWRITE_TAC[cohcarrier_heckedata_op_subalgebra; SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`r:A ring`; `V2:B group`; `e:A->B->B`;
                   `IMAGE (op:G->B->B) gens`] MODULE_BICOMMUTANT_FAMILY) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION]));;
(* The corner as a localization, over the polynomial ring: a patched
   copy of HML_CORNER_ISO, heckedatamlfree.ml (the
   isomorphism from the localized module to the corner, linear over
   the polynomial ring and compatible with the two maps). *)
let MLT1C_HML_CORNER_ISO2 = prove
 (`!r (V2:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
    thetabar n ee mb i h Ts P S2 ML.
        module r (V2,e) /\
        (!g2. g2 IN gens ==> module_homomorphism r ((V2,e),(V2,e)) (op g2)) /\
        (!g2 g' x. g2 IN gens /\ g' IN gens /\ x IN group_carrier V2
                  ==> op g2 (op g' x) = op g' (op g2 x)) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!g2. g2 IN gens ==> thetabar g2 IN ring_carrier k) /\
        cohcarrier_heckedata_op_alg_hom r (V2,e) gens op = h /\
        cohcarrier_heckedata_op_subalgebra r (V2,e) gens op = Ts /\
        poly_ring r gens = P /\
        ring_carrier P DIFF cohcarrier_heckedata_mtheta r gens
            k alg thetabar =
          S2 /\
        cohcarrier_heckedata_ml r (V2,e) gens op k alg thetabar = ML /\
        ihara_idempotent_splitting Ts n ee mb /\ i < n /\
        (!c. c IN ring_carrier P
             ==> (h c IN mb i <=>
                  c IN cohcarrier_heckedata_mtheta r gens k alg thetabar))
        ==> ?g2. module_isomorphism P
                  ((FST ML,\c. SND ML (ring_fractionate P S2 c)),
                   (subgroup_generated V2
                      (ihara_corner_submodule (V2,I) (ee i)),
                    h))
                  g2 /\
                !x. x IN group_carrier V2
                    ==> g2 (module_fractionate P S2 (V2,h) x) = ee i x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `V2:B group`; `e:A->B->B`; `gens:G->bool`;
                `op:G->B->B`; `n:num`; `ee:num->B->B`;
                `mb:num->(B->B)->bool`; `i:num`]
                  MLT1C_HML_CORNER_LOCALIZED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{c | c IN ring_carrier P /\
         ~((h:((G->num)->A)->B->B) c IN (mb:num->(B->B)->bool) i)} = S2`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [EXPAND_TAC "S2" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF] THEN
    X_GEN_TAC `c:(G->num)->A` THEN
    ASM_CASES_TAC `(c:(G->num)->A) IN ring_carrier P` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ee:num->B->B) i IN ring_carrier Ts /\
                ring_mul Ts (ee i) (ee i) = ee i` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ihara_idempotent_splitting (Ts:(B->B) ring) n ee mb` THEN
    REWRITE_TAC[ihara_idempotent_splitting] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_multsys P (S2:((G->num)->A)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S2" THEN EXPAND_TAC "P" THEN
    MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module P (V2:B group,h:((G->num)->A)->B->B)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`r:A ring`; `V2:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
    ASM_REWRITE_TAC[cohcarrier_heckedata_module];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:A ring`; `V2:B group`; `e:A->B->B`; `gens:G->bool`;
                `op:G->B->B`; `k:K ring`; `alg:A->K`; `thetabar:G->K`]
    MODULE_COHCARRIER_HECKEDATA_ML) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_localization P S2 (V2:B group,h:((G->num)->A)->B->B) = ML`
  ASSUME_TAC THENL
   [EXPAND_TAC "ML" THEN
    REWRITE_TAC[cohcarrier_heckedata_ml; cohcarrier_heckedata_module] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:((G->num)->A) ring`; `S2:((G->num)->A)->bool`;
                 `V2:B group`; `h:((G->num)->A)->B->B`]
    MLT1C_HML_MODULE_FRACTIONATE_IS_LOCALIZED_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`P:((G->num)->A) ring`; `S2:((G->num)->A)->bool`;
                 `(V2:B group,h:((G->num)->A)->B->B)`]
    MODULE_HOMOMORPHISM_FRACTIONATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`P:((G->num)->A) ring`; `ring_localization (P:((G->num)->A) ring) S2`;
    `ring_fractionate (P:((G->num)->A) ring) S2`;
    `FST(cohcarrier_heckedata_ml r (V2:B group,e:A->B->B) (gens:G->bool) op
           (k:K ring) (alg:A->K) thetabar)`;
    `SND(cohcarrier_heckedata_ml r (V2:B group,e:A->B->B) (gens:G->bool) op
           (k:K ring) (alg:A->K) thetabar)`] MODULE_RESTRICT_SCALARS) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`P:((G->num)->A) ring`; `Ts:(B->B) ring`;
                 `h:((G->num)->A)->B->B`; `V2:B group`;
                 `h:((G->num)->A)->B->B`; `I:(B->B)->B->B`;
                 `(ee:num->B->B) i`] IHARA_CORNER_SUBMODULE_RETRACT) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [module_epimorphism]) THEN
  MP_TAC(ISPECL
   [`P:((G->num)->A) ring`; `S2:((G->num)->A)->bool`; `V2:B group`;
    `h:((G->num)->A)->B->B`;
    `FST(cohcarrier_heckedata_ml r (V2:B group,e:A->B->B) (gens:G->bool) op
           (k:K ring) (alg:A->K) thetabar)`;
    `\c. SND(cohcarrier_heckedata_ml r (V2:B group,e:A->B->B) (gens:G->bool) op
           (k:K ring) (alg:A->K) thetabar)
          (ring_fractionate (P:((G->num)->A) ring) S2 c)`;
    `subgroup_generated V2 (ihara_corner_submodule (V2:B group,I:(B->B)->B->B)
       ((ee:num->B->B) i))`;
    `h:((G->num)->A)->B->B`;
    `module_fractionate (P:((G->num)->A) ring) S2
       (V2:B group,h:((G->num)->A)->B->B)`;
    `(ee:num->B->B) i`]
   MLT1C_HML_IS_LOCALIZED_MODULE_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The corner data of the Hecke data of level N: when Mo is not 0, the       *)
(* operator subalgebra of H^1 has an idempotent splitting with an index i0   *)
(* whose maximal ideal is the image of the kernel of the residual            *)
(* evaluation, and Mo is isomorphic to the corner es i0 (H^1) over the       *)
(* polynomial ring of the Hecke data, compatibly with the maps from H^1.     *)
(* ------------------------------------------------------------------------- *)

let MLT1C_CORNER_DATA = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K) thetabar.
     ~(N = 0) /\ DVR O /\ residue_map (O,k) pl /\
     adically_complete O (ring_kernel (O,k) pl) /\
     (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
     ia_modular_level O N sp k pl thetabar
     ==> ?n es ms i0 e.
          ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra (O:R
            ring) (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
            N))) (ring_module (O:R ring))) (cohcarrier_gens N sp)
            (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring
            N))) (ring_module (O:R ring)))) n es ms /\ i0 < n /\
          (!c. c IN ring_carrier (poly_ring (O:R ring) (cohcarrier_gens N sp))
            ==> ((mlt1_op N sp (O:R ring)) c IN ms i0 <=> c IN
            (cohcarrier_heckedata_mtheta (O:R ring) (cohcarrier_gens N sp)
            (k:K ring) pl thetabar))) /\
          module_isomorphism (poly_ring (O:R ring) (cohcarrier_gens N sp))
           ((FST (cohcarrier_ml_at (O:R ring) N
             (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
             thetabar),\c. SND (cohcarrier_ml_at (O:R ring) N
             (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
             thetabar) ((cohcarrier_ml_at_frac (O:R ring) N sp (k:K ring) pl
             thetabar) c)),((subgroup_generated (FST (cohcarrier_h1 N
             (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
             ring)))) (IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
             (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
             ring))))))),(mlt1_op N sp (O:R ring)))) e /\
          (!x. x IN (group_carrier(FST (cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
            ring)))))
               ==> e (module_fractionate (poly_ring (O:R ring)
                 (cohcarrier_gens N sp)) (ring_carrier (poly_ring (O:R ring)
                 (cohcarrier_gens N sp)) DIFF (cohcarrier_heckedata_mtheta
                 (O:R ring) (cohcarrier_gens N sp) (k:K ring) pl thetabar))
                 (FST (cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                 (O:R ring))),(mlt1_op N sp (O:R ring))) x) =
                   es i0 x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring (O:R ring) /\ local_ring O`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (O:R ring)` THEN
    SIMP_TAC[DVR; PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (k:K ring) /\ ring_homomorphism (O,k) (pl:R->K) /\
    IMAGE pl (ring_carrier O) = ring_carrier k /\
    maximal_ideal O (ring_kernel (O,k) pl)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[RESIDUE_MAP_FIELD];
      UNDISCH_TAC `residue_map (O:R ring,k:K ring) pl` THEN
      SIMP_TAC[residue_map; ring_epimorphism];
      UNDISCH_TAC `residue_map (O:R ring,k:K ring) pl` THEN
      SIMP_TAC[residue_map; ring_epimorphism];
      ASM_MESON_TAC[RESIDUE_MAP_MAXIMAL_IDEAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `sp:num->bool`; `O:R ring`] MLT1_HECKEDATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `O:R ring`; `k:K ring`; `pl:R->K`]
    MLT1_H1_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`O:R ring`; `FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `SND (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `(cohcarrier_gens N sp)`; `(cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `k:K ring`;
    `pl:R->K`; `thetabar:num+int->K`; `ring_kernel (O:R ring,k:K ring) pl`]
   MLT1C_HML_CORNER_INDEX) THEN
  PURE_REWRITE_TAC[GSYM cohcarrier_ml_at; GSYM mlt1_op] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ia_modular_level (O:R ring) N sp (k:K ring) pl thetabar` THEN
    REWRITE_TAC[ia_modular_level];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
   `es:num->(int^2^2->R)->int^2^2->R` (X_CHOOSE_THEN
   `ms:num->((int^2^2->R)->int^2^2->R)->bool` (X_CHOOSE_THEN `i0:num`
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
   [`O:R ring`; `FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `SND (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `(cohcarrier_gens N sp)`; `(cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `k:K ring`;
    `pl:R->K`; `thetabar:num+int->K`; `n:num`;
    `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
    `(mlt1_op N sp (O:R ring))`; `(cohcarrier_heckedata_op_subalgebra (O:R
      ring) (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring))) (cohcarrier_gens N sp) (cohcarrier_op_family N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring))))`; `(poly_ring (O:R ring) (cohcarrier_gens N sp))`;
      `(ring_carrier (poly_ring (O:R ring) (cohcarrier_gens N sp)) DIFF
      (cohcarrier_heckedata_mtheta (O:R ring) (cohcarrier_gens N sp) (k:K
      ring) pl thetabar))`; `(cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar)`]
   MLT1C_HML_CORNER_ISO2) THEN
  PURE_REWRITE_TAC[GSYM cohcarrier_ml_at; GSYM mlt1_op;
                   GSYM cohcarrier_ml_at_frac] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ihara_corner_submodule; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R`
    STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
    `e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The character of a corner (general).                                      *)
(* Let h : pr -> tb be an epimorphism, ev : pr -> k a homomorphism into a    *)
(* domain, and es i0 an idempotent of a splitting of tb whose maximal ideal  *)
(* ms i0 pulls back to the kernel of ev. Then ev factors through h, and the  *)
(* factor is a homomorphism pik of the corner ring of es i0 with             *)
(* pik (es i0 * h c) = ev c.                                                 *)
(* ------------------------------------------------------------------------- *)

let MLT1C_CORNER_CHARACTER = prove
 (`!(pr:A ring) (tb:B ring) (h:A->B) (k:K ring) (ev:A->K) n es ms i0.
     ring_epimorphism (pr,tb) h /\ ring_homomorphism (pr,k) ev /\
     integral_domain k /\
     ihara_idempotent_splitting tb n es ms /\ i0 < n /\
     (!c. c IN ring_carrier pr ==> (h c IN ms i0 <=> ev c = ring_0 k))
     ==> ?pik. ring_homomorphism (ihara_corner_ring tb (es i0),k) pik /\
               !c. c IN ring_carrier pr
                   ==> pik (ring_mul tb (es i0) (h c)) = ev c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hev")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cor")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ihara_idempotent_splitting]) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `i0:num` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `i0:num` (el 3 (CONJUNCTS th))) THEN
    MP_TAC(SPECL [`i0:num`; `i0:num`] (el 5 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier tb ==> ?c. c IN ring_carrier pr /\ (h:A->B) c = t`
  (LABEL_TAC "sur") THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhand(concl th))))) = "IMAGE"
       with Failure _ -> false))) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c c'. c IN ring_carrier pr /\ c' IN ring_carrier pr /\
           (h:A->B) c = h c'
           ==> (ev:A->K) c = ev c'`
  (LABEL_TAC "wd") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) (ring_sub pr c c') = ring_0 tb` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`pr:A ring`; `tb:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC RING_SUB_REFL THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    REMOVE_THEN "cor" (MP_TAC o SPEC `ring_sub pr c c':A`) THEN
    ASM_SIMP_TAC[RING_SUB; IN_RING_IDEAL_0; MAXIMAL_IMP_RING_IDEAL] THEN
    USE_THEN "hev" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RING_SUB_EQ_0 THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `chi = \t:B. (ev:A->K) (@c. c IN ring_carrier pr /\ (h:A->B) c = t)` THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier pr ==> (chi:B->K) ((h:A->B) c) = ev c`
  (LABEL_TAC "chih") THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXPAND_TAC "chi" THEN
    REWRITE_TAC[] THEN USE_THEN "wd" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "sur" (MP_TAC o SPEC `(es:num->B) i0`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(ev:A->K) c0 IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~((ev:A->K) c0 = ring_0 k)` ASSUME_TAC THENL
   [USE_THEN "cor" (MP_TAC o SPEC `c0:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ev:A->K) c0 = ring_1 k` (LABEL_TAC "one") THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `(ev:A->K) c0`] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN
    USE_THEN "hev" (fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP
      RING_HOMOMORPHISM_MUL th)]) THEN
    USE_THEN "wd" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`pr:A ring`; `tb:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  EXISTS_TAC `chi:B->K` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUB_MUL THEN
    MP_TAC(ISPECL [`tb:B ring`; `(es:num->B) i0`] IHARA_CORNER_RING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[ring_sub; th]) THEN
    REWRITE_TAC[GSYM ring_sub; IN_IMAGE] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_THEN(X_CHOOSE_THEN `b:B`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      REMOVE_THEN "sur" (MP_TAC o SPEC `ring_mul tb ((es:num->B) i0) b`) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      DISCH_THEN(X_CHOOSE_THEN `c1:A` (CONJUNCTS_THEN2 ASSUME_TAC
       (SUBST1_TAC o SYM))) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      USE_THEN "chih" (MP_TAC o SPEC `c0:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC;
      ALL_TAC];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(es:num->B) i0` &&
      is_var(rand(lhand(concl th))))) THEN
    MP_TAC(ISPECL [`pr:A ring`; `tb:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "hev" (fun th -> ASM_SIMP_TAC[MATCH_MP
      RING_HOMOMORPHISM_MUL th]) THEN
    ASM_SIMP_TAC[RING_MUL_LID] THEN
    ASM_SMT_TAC[RING_MUL_LID; RING_HOMOMORPHISM_IN_CARRIER]]
  THENL
  [(MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b1:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `b2:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    REMOVE_THEN "sur" (fun th ->
      MP_TAC(SPEC `ring_mul tb ((es:num->B) i0) b2` th) THEN
      MP_TAC(SPEC `ring_mul tb ((es:num->B) i0) b1` th)) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM))) THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM))) THEN
    MP_TAC(ISPECL [`pr:A ring`; `tb:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    USE_THEN "hev" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]));
   (MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b1:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `b2:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    REMOVE_THEN "sur" (fun th ->
      MP_TAC(SPEC `ring_mul tb ((es:num->B) i0) b2` th) THEN
      MP_TAC(SPEC `ring_mul tb ((es:num->B) i0) b1` th)) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM))) THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM))) THEN
    MP_TAC(ISPECL [`pr:A ring`; `tb:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "hev" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]))]);;

(* ------------------------------------------------------------------------- *)
(* The corner is parabolic: the polynomial d = X_l0 - (l0 + 1) of the        *)
(* non-Eisenstein prime acts invertibly on the corner (it lies outside the   *)
(* maximal ideal of the corner) and maps H^1 into the parabolic classes.     *)
(* ------------------------------------------------------------------------- *)

let MLT1C_CORNER_PARABOLIC = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K) thetabar l0 n es ms i0.
     ~(N = 0) /\ field k /\ ring_homomorphism (O,k) pl /\
     (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
     prime l0 /\ ~(l0 divides N) /\ ~(l0 IN sp) /\
     (!t. (t * t) divides N ==> (l0 == 1) (mod t)) /\
     ~(thetabar(INL l0) = ring_of_num k (l0 + 1)) /\
     ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra (O:R ring)
       (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module (O:R ring))) (cohcarrier_gens N sp) (cohcarrier_op_family
       N (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring)))) n es ms /\ i0 < n /\
     (!c. c IN ring_carrier (poly_ring (O:R ring) (cohcarrier_gens N sp)) ==>
       ((mlt1_op N sp (O:R ring)) c IN ms i0 <=> c IN
       (cohcarrier_heckedata_mtheta (O:R ring) (cohcarrier_gens N sp) (k:K
       ring) pl thetabar)))
     ==> IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))))) SUBSET (period_parabolic_homs (cohcarrier_gamma_h N
       (group_carrier(unit_group(integer_mod_ring N)))) (ring_module (O:R
       ring)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "corr" o check (fun th -> is_forall(concl th) &&
    free_in `ms:num->((int^2^2->R)->int^2^2->R)->bool` (concl th))) THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
    `thetabar:num+int->K`; `l0:num`] MLT1_NONEIS_DEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_DIFF] THEN
  ABBREV_TAC
   `dn = ring_sub (poly_ring (O:R ring) (cohcarrier_gens N sp)) (poly_var O
     (INL l0))
          (poly_const O (ring_of_num O (l0 + 1)))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "dpar")) THEN
  MP_TAC(ISPECL [`N:num`; `sp:num->bool`; `O:R ring`] MLT1_HECKEDATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`O:R ring`; `FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `SND (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `(cohcarrier_gens N sp)`; `(cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `n:num`;
    `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`]
   MLT1C_HML_CORNER_LOCALIZED) THEN
  PURE_REWRITE_TAC[GSYM mlt1_op] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hop")
   (CONJUNCTS_THEN2 (LABEL_TAC "tmod") (K ALL_TAC))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ihara_idempotent_splitting]) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `i0:num` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `i0:num` (el 3 (CONJUNCTS th))) THEN
    LABEL_TAC "e4" (el 4 (CONJUNCTS th)) THEN
    LABEL_TAC "e5" (el 5 (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!J. maximal_ideal (cohcarrier_heckedata_op_subalgebra (O:R ring)
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (ring_module (O:R ring))) (cohcarrier_gens N sp) (cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))) J /\
        ~(J = (ms:num->((int^2^2->R)->int^2^2->R)->bool) i0)
        ==> (es:num->(int^2^2->R)->int^2^2->R) i0 IN J`
  ASSUME_TAC THENL
   [X_GEN_TAC `J:((int^2^2->R)->int^2^2->R)->bool` THEN STRIP_TAC THEN
    USE_THEN "e4" (MP_TAC o SPEC `J:((int^2^2->R)->int^2^2->R)->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    USE_THEN "e5" (MP_TAC o SPECL [`i0:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~((ms:num->((int^2^2->R)->int^2^2->R)->bool) j = ms i0)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mlt1_op N sp (O:R ring)) dn IN ring_carrier
    (cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
    (cohcarrier_gens N sp) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring))))` ASSUME_TAC THENL
   [USE_THEN "hop" (fun th -> MATCH_MP_TAC(MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
     (cohcarrier_gens N sp) (cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))`; `(es:num->(int^2^2->R)->int^2^2->R) i0`;
    `(ms:num->((int^2^2->R)->int^2^2->R)->bool) i0`; `(mlt1_op N sp (O:R
      ring)) dn`]
   IHARA_EXISTS_MUL_MUL_EQ_OF_NOT_IN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "corr" (MP_TAC o SPEC `dn:((num+int)->num)->R`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(int^2^2->R)->int^2^2->R`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tse"))) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
  USE_THEN "tmod" (fun th ->
    ASSUME_TAC(REWRITE_RULE[I_THM] (MATCH_MP MODULE_SMUL th)) THEN
    LABEL_TAC "mul" (REWRITE_RULE[I_THM] (MATCH_MP MODULE_MUL_SMUL th)) THEN
    LABEL_TAC "sym"
     (REWRITE_RULE[I_THM] (MATCH_MP MODULE_SMUL_SMUL_SYM th))) THEN
  SUBGOAL_THEN
   `(es:num->(int^2^2->R)->int^2^2->R) i0 x IN (group_carrier(FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (ring_module (O:R ring))))) /\
    (t:(int^2^2->R)->int^2^2->R) (es i0 x) IN (group_carrier(FST
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring)))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(es:num->(int^2^2->R)->int^2^2->R) i0 x =
    (mlt1_op N sp (O:R ring)) dn ((t:(int^2^2->R)->int^2^2->R) (es i0 x))`
  SUBST1_TAC THENL
   [REMOVE_THEN "tse" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [SYM th]) THEN
    USE_THEN "mul" (fun th -> ASM_SIMP_TAC[th; RING_MUL]) THEN
    USE_THEN "sym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "dpar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Self-adjointness by generation (general).                                 *)
(* If the generators of a commutative ring act self-adjointly on a module    *)
(* for a biadditive pairing, the whole ring does.                            *)
(* ------------------------------------------------------------------------- *)

let MLT1C_SELF_ADJOINT_GENERATED = prove
 (`!(tr:T ring) (mg:X group) (eT:T->X->X) (ol:R ring) (bT:X->X->R) gs.
     module tr (mg,eT) /\
     (!y. y IN group_carrier mg
          ==> group_homomorphism (mg,ring_additive_group ol) (\x. bT x y)) /\
     (!x. x IN group_carrier mg
          ==> group_homomorphism (mg,ring_additive_group ol) (bT x)) /\
     ring_carrier(subring_generated tr gs) = ring_carrier tr /\
     (!a x y. a IN gs /\ a IN ring_carrier tr /\
              x IN group_carrier mg /\ y IN group_carrier mg
              ==> bT (eT a x) y = bT x (eT a y))
     ==> !a x y. a IN ring_carrier tr /\
                 x IN group_carrier mg /\ y IN group_carrier mg
                 ==> bT (eT a x) y = bT x (eT a y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mod") (CONJUNCTS_THEN2
   (LABEL_TAC "l1") (CONJUNCTS_THEN2 (LABEL_TAC "l2") (CONJUNCTS_THEN2
     (SUBST1_TAC o SYM) (LABEL_TAC "base"))))) THEN
  REMOVE_THEN "l1" (LABEL_TAC "a1" o REWRITE_RULE
   [group_homomorphism; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE]) THEN
  REMOVE_THEN "l2" (LABEL_TAC "a2" o REWRITE_RULE
   [group_homomorphism; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:T` THEN STRIP_TAC THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    USE_THEN "base" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    MODULE_ASM_SIMP_TAC[];
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    MODULE_ASM_SIMP_TAC[];
    X_GEN_TAC `a:T` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pa")) THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    MODULE_ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:T`; `b:T`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "pa") (LABEL_TAC "pb")))) THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    MODULE_ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:T`; `b:T`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "pa") (LABEL_TAC "pb")))) THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    MODULE_ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "mod" (fun th ->
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pairing on the corner. For a family bp with the block property the    *)
(* pairing bp N of the parabolic classes restricts to a perfect pairing of   *)
(* the corner es i0 (H^1), when the corner is parabolic: es i0 is an         *)
(* idempotent of the operator subalgebra, which preserves the parabolic      *)
(* classes and is self-adjoint                                               *)
(* (MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT), so                        *)
(* MODULE_PAIRING_FIRST_SLOT_IDEMPOTENT_CORNER applies.                      *)
(* ------------------------------------------------------------------------- *)

let MLT1C_CORNER_PAIRING = prove
 (`!N (sp:num->bool) (O:R ring) n es ms i0 bp.
     ~(N = 0) /\ cusp_form_bfam0_block O bp /\
     ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra (O:R ring)
       (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module (O:R ring))) (cohcarrier_gens N sp) (cohcarrier_op_family
       N (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring)))) n es ms /\ i0 < n /\
     IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))))) SUBSET (period_parabolic_homs (cohcarrier_gamma_h N
       (group_carrier(unit_group(integer_mod_ring N)))) (ring_module (O:R
       ring)))
     ==> submodule O (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))) (IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring)))))) /\
         (!x. x IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring)))))
              ==> module_homomorphism O
                   (((subgroup_generated (FST (cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (ring_module (O:R ring)))) (IMAGE (es i0)
                     (group_carrier(FST (cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (ring_module (O:R ring))))))),SND (cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (ring_module (O:R ring)))),ring_module O) (bp N x)) /\
         (!y. y IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring)))))
              ==> module_homomorphism O
                   (((subgroup_generated (FST (cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (ring_module (O:R ring)))) (IMAGE (es i0)
                     (group_carrier(FST (cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (ring_module (O:R ring))))))),SND (cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (ring_module (O:R ring)))),ring_module O) (\x. bp N x y))
                     /\
         (!x x'. x IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring))))) /\ x' IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1
           N (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring))))) /\
                 (!y. y IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N)))
                   (ring_module (O:R ring))))) ==> bp N x y = bp N x' y)
                 ==> x = x') /\
         (!f. module_homomorphism O (((subgroup_generated (FST (cohcarrier_h1
           N (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring)))) (IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring))))))),SND (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring)))),ring_module O) f
              ==> ?x. x IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                (O:R ring))))) /\
                      !y. y IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1
                        N (group_carrier(unit_group(integer_mod_ring N)))
                        (ring_module (O:R ring))))) ==> f y = bp N x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `sp:num->bool`; `O:R ring`] MLT1_HECKEDATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring)))`; `SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
    N))) (ring_module (O:R ring)))`; `(cohcarrier_gens N sp)`;
    `(cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module (O:R ring)))`]
    MLT1C_HML_OP_SUBALGEBRA_ELEMENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "elts" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`O:R ring`; `FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `SND (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `(cohcarrier_gens N sp)`; `(cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `n:num`;
    `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`]
   MLT1C_HML_CORNER_LOCALIZED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "tmod" o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ihara_idempotent_splitting]) THEN
  DISCH_THEN(MP_TAC o SPEC `i0:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`O:R ring`; `bp:num->(int^2^2->R)->(int^2^2->R)->R`; `N:num`;
    `sp:num->bool`; `(es:num->(int^2^2->R)->int^2^2->R) i0`]
   MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pres") (LABEL_TAC "sadj")) THEN
  MP_TAC(ISPECL [`N:num`; `O:R ring`] MLT1_PARABOLIC_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wsm")) THEN
  SUBGOAL_THEN `!x. x IN (period_parabolic_homs (cohcarrier_gamma_h N
    (group_carrier(unit_group(integer_mod_ring N)))) (ring_module (O:R ring)))
    ==> x IN (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring)))))` (LABEL_TAC "wsub") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN (group_carrier(FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))))
        ==> (es:num->(int^2^2->R)->int^2^2->R) i0 (es i0 v) = es i0 v`
  (LABEL_TAC "idem") THENL
   [X_GEN_TAC `v:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "tmod" (fun th -> MP_TAC(SPECL
     [`(es:num->(int^2^2->R)->int^2^2->R) i0`;
      `(es:num->(int^2^2->R)->int^2^2->R) i0`; `v:int^2^2->R`]
     (REWRITE_RULE[I_THM] (MATCH_MP MODULE_MUL_SMUL th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  UNDISCH_TAC `cusp_form_bfam0_block (O:R ring) bp` THEN
  REWRITE_TAC[cusp_form_bfam0_block] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`N:num`; `(group_carrier(unit_group(integer_mod_ring N)))`; `FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (ring_module (O:R ring)))`; `SND (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `(period_parabolic_homs (cohcarrier_gamma_h N
     (group_carrier(unit_group(integer_mod_ring N)))) (ring_module (O:R
     ring)))`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`O:R ring`; `FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `SND (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `(period_parabolic_homs (cohcarrier_gamma_h N
     (group_carrier(unit_group(integer_mod_ring N)))) (ring_module (O:R
     ring)))`;
    `IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring)))))`;
    `(bp:num->(int^2^2->R)->(int^2^2->R)->R) N`;
    `(es:num->(int^2^2->R)->int^2^2->R) i0`]
   MODULE_PAIRING_FIRST_SLOT_IDEMPOTENT_CORNER) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[submodule] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`O:R ring`; `(subgroup_generated (FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring)))) (period_parabolic_homs (cohcarrier_gamma_h N
       (group_carrier(unit_group(integer_mod_ring N)))) (ring_module (O:R
       ring))),SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
       N))) (ring_module (O:R ring))))`;
      `(FST (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
        (ring_module (O:R ring))),SND (cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
        ring))))`; `(period_parabolic_homs (cohcarrier_gamma_h N
        (group_carrier(unit_group(integer_mod_ring N)))) (ring_module (O:R
        ring)))`;
      `(es:num->(int^2^2->R)->int^2^2->R) i0`]
     MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      USE_THEN "elts" (MP_TAC o SPEC
       `(es:num->(int^2^2->R)->int^2^2->R) i0`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "pres" ACCEPT_TAC];
    X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "idem" MATCH_MP_TAC THEN
    USE_THEN "wsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:int^2^2->R` THEN EQ_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
           (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
           (ring_module (O:R ring))))) SUBSET
          (period_parabolic_homs (cohcarrier_gamma_h N
            (group_carrier(unit_group(integer_mod_ring N)))) (ring_module (O:R
            ring)))` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `v:int^2^2->R`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        USE_THEN "idem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `x:int^2^2->R` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "wsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Transport of a perfect pairing along a module isomorphism (general).      *)
(* ------------------------------------------------------------------------- *)

let MLT1C_PAIRING_TRANSPORT = prove
 (`!(ol:R ring) (m1:X group) (s1:R->X->X) (m2:Y group) (s2:R->Y->Y)
    (e:X->Y) (b:Y->Y->R).
     module ol (m1,s1) /\ module ol (m2,s2) /\
     module_isomorphism ol ((m1,s1),(m2,s2)) e /\
     (!x. x IN group_carrier m2
          ==> module_homomorphism ol ((m2,s2),ring_module ol) (b x)) /\
     (!y. y IN group_carrier m2
          ==> module_homomorphism ol ((m2,s2),ring_module ol) (\x. b x y)) /\
     (!x x'. x IN group_carrier m2 /\ x' IN group_carrier m2 /\
             (!y. y IN group_carrier m2 ==> b x y = b x' y)
             ==> x = x') /\
     (!f. module_homomorphism ol ((m2,s2),ring_module ol) f
          ==> ?x. x IN group_carrier m2 /\
                  !y. y IN group_carrier m2 ==> f y = b x y)
     ==> (!x. x IN group_carrier m1
              ==> module_homomorphism ol ((m1,s1),ring_module ol)
                   (\y. b (e x) (e y))) /\
         (!y. y IN group_carrier m1
              ==> module_homomorphism ol ((m1,s1),ring_module ol)
                   (\x. b (e x) (e y))) /\
         (!x. x IN group_carrier m1 /\
              (!y. y IN group_carrier m1 ==> b (e x) (e y) = ring_0 ol)
              ==> x = group_id m1) /\
         (!h. module_homomorphism ol ((m1,s1),ring_module ol) h
              ==> ?x. x IN group_carrier m1 /\
                      !y. y IN group_carrier m1 ==> b (e x) (e y) = h y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "iso") (CONJUNCTS_THEN2 (LABEL_TAC "b1")
     (CONJUNCTS_THEN2 (LABEL_TAC "b2") (CONJUNCTS_THEN2 (LABEL_TAC "nd")
       (LABEL_TAC "pf"))))))) THEN
  MP_TAC(ISPECL
   [`ol:R ring`; `m1:X group`; `s1:R->X->X`; `m2:Y group`; `s2:R->Y->Y`;
    `e:X->Y`] MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gi:Y->X` (CONJUNCTS_THEN2 (LABEL_TAC "giso")
   (CONJUNCTS_THEN2 (LABEL_TAC "ge") (LABEL_TAC "eg")))) THEN
  USE_THEN "iso" (LABEL_TAC "ehom" o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "giso" (LABEL_TAC "ghom" o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier m1 ==> (e:X->Y) x IN group_carrier m2) /\
    (!y. y IN group_carrier m2 ==> (gi:Y->X) y IN group_carrier m1) /\
    e (group_id m1) = group_id m2 /\ gi (group_id m2) = group_id m1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ehom" (MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    USE_THEN "ghom" (MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ol:R ring`; `(m1:X group,s1:R->X->X)`; `(m2:Y group,s2:R->Y->Y)`;
      `ring_module (ol:R ring)`; `e:X->Y`; `(b:Y->Y->R) (e (x:X))`]
     MODULE_HOMOMORPHISM_COMPOSE) THEN
    ASM_SIMP_TAC[o_DEF];
    X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ol:R ring`; `(m1:X group,s1:R->X->X)`; `(m2:Y group,s2:R->Y->Y)`;
      `ring_module (ol:R ring)`; `e:X->Y`; `\z:Y. (b:Y->Y->R) z (e (y:X))`]
     MODULE_HOMOMORPHISM_COMPOSE) THEN
    ASM_SIMP_TAC[o_DEF];
    X_GEN_TAC `x:X` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zero")) THEN
    SUBGOAL_THEN `(e:X->Y) x = group_id m2` ASSUME_TAC THENL
     [USE_THEN "nd" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_ID] THEN
      X_GEN_TAC `z:Y` THEN DISCH_TAC THEN
      USE_THEN "b2" (MP_TAC o SPEC `z:Y`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[module_homomorphism; ring_module; group_homomorphism;
                  RING_ADDITIVE_GROUP] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT1) THEN
      USE_THEN "eg" (MP_TAC o SPEC `z:Y`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      USE_THEN "zero" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "ge" (MP_TAC o SPEC `x:X`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    X_GEN_TAC `h:X->R` THEN DISCH_TAC THEN
    USE_THEN "pf" (MP_TAC o SPEC `(h:X->R) o (gi:Y->X)`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(m1:X group,s1:R->X->X)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:Y`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep"))) THEN
    EXISTS_TAC `(gi:Y->X) z` THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `(e:X->Y) y`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    USE_THEN "ge" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The isomorphism of Mo with the corner, read over O: it is additive and    *)
(* bijective, and it carries the action of a constant c to SND H1 c and the  *)
(* action of a generator to the operator of the generator.                   *)
(* ------------------------------------------------------------------------- *)

let MLT1C_CORNER_LINEAR = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K) thetabar
    (es:num->(int^2^2->R)->int^2^2->R) (i0:num)
      (e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R).
     ~(N = 0) /\ submodule O (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))) (IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring)))))) /\
     module_isomorphism (poly_ring (O:R ring) (cohcarrier_gens N sp))
      ((FST (cohcarrier_ml_at (O:R ring) N
        (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
        thetabar),\c. SND (cohcarrier_ml_at (O:R ring) N
        (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
        thetabar) ((cohcarrier_ml_at_frac (O:R ring) N sp (k:K ring) pl
        thetabar) c)),((subgroup_generated (FST (cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
        ring)))) (IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
        ring))))))),(mlt1_op N sp (O:R ring)))) e
     ==> group_carrier (subgroup_generated (FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring)))) (IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))))))) = IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))))) /\
         module O ((subgroup_generated (FST (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring)))) (IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring))))))),SND (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring)))) /\
         group_isomorphism (FST (cohcarrier_ml_at (O:R ring) N
           (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
           thetabar),(subgroup_generated (FST (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring)))) (IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring)))))))) e /\
         (!x. x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
           (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
           thetabar))) ==> e x IN IMAGE (es i0) (group_carrier(FST
           (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
           (ring_module (O:R ring)))))) /\
         (!x. x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
           (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
           thetabar))) ==> e x IN (group_carrier(FST (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
           ring)))))) /\
         (!c x. c IN ring_carrier (poly_ring (O:R ring) (cohcarrier_gens N
           sp)) /\ x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
           (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
           thetabar)))
                ==> e (SND (cohcarrier_ml_at (O:R ring) N
                  (group_carrier(unit_group(integer_mod_ring N))) sp (k:K
                  ring) pl thetabar) ((cohcarrier_ml_at_frac (O:R ring) N sp
                  (k:K ring) pl thetabar) c) x) = (mlt1_op N sp (O:R ring)) c
                  (e x)) /\
         (!c x. c IN ring_carrier O /\ x IN (group_carrier(FST
           (cohcarrier_ml_at (O:R ring) N
           (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
           thetabar)))
                ==> e (SND (cohcarrier_ml_at (O:R ring) N
                  (group_carrier(unit_group(integer_mod_ring N))) sp (k:K
                  ring) pl thetabar) ((cohcarrier_ml_at_frac (O:R ring) N sp
                  (k:K ring) pl thetabar) (poly_const O c)) x) =
                    SND (cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module (O:R ring))) c (e x)) /\
         (!gn x. gn IN (cohcarrier_gens N sp) /\ x IN (group_carrier(FST
           (cohcarrier_ml_at (O:R ring) N
           (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
           thetabar)))
                 ==> e (SND (cohcarrier_ml_at (O:R ring) N
                   (group_carrier(unit_group(integer_mod_ring N))) sp (k:K
                   ring) pl thetabar) ((cohcarrier_ml_at_frac (O:R ring) N sp
                   (k:K ring) pl thetabar) (poly_var O gn)) x) =
                     (cohcarrier_op_family N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module (O:R ring))) gn (e x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "iso"))) THEN
  MP_TAC(ISPECL [`N:num`; `sp:num->bool`; `O:R ring`] MLT1_HECKEDATA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "sub" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated (FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring))))
    (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module (O:R ring))))))) = (IMAGE ((es:num->(int^2^2->R)->int^2^2->R)
    i0) (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring))))))` (LABEL_TAC "car") THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0)
    (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring)))))) ==> y IN (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring)))))` (LABEL_TAC "csub") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  USE_THEN "iso" (MP_TAC o GEN_REWRITE_RULE I [module_isomorphism]) THEN
  REWRITE_TAC[module_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "gh") (LABEL_TAC "lin")) (LABEL_TAC "gi")) THEN
  SUBGOAL_THEN `!x. x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
    (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
    thetabar))) ==> (e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R)
    x IN (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module (O:R ring))))))`
  (LABEL_TAC "eim") THENL
   [USE_THEN "gh" (MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
    USE_THEN "car" SUBST1_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
    (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
    thetabar))) ==> (e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R)
    x IN (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring)))))`
  (LABEL_TAC "ecar") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "csub" MATCH_MP_TAC THEN
    USE_THEN "eim" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "car" ACCEPT_TAC;
    MP_TAC(ISPECL [`O:R ring`; `FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring)))`; `SND (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring)))`; `(IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0)
      (group_carrier(FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring))))))`]
      MODULE_SUBMODULE) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "gi" ACCEPT_TAC;
    USE_THEN "eim" ACCEPT_TAC;
    USE_THEN "ecar" ACCEPT_TAC;
    USE_THEN "lin" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`c:R`;
      `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`] THEN STRIP_TAC THEN
    USE_THEN "lin" (MP_TAC o SPECL
     [`poly_const (O:R ring) c:((num+int)->num)->R`;
       `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `sp:num->bool`; `O:R ring`] MLT1_OP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `c:R` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`gn:num+int`;
      `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`] THEN STRIP_TAC THEN
    USE_THEN "lin" (MP_TAC o SPECL
     [`poly_var (O:R ring) (gn:num+int)`;
       `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_VAR]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `sp:num->bool`; `O:R ring`] MLT1_OP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `gn:num+int` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The character of the corner ring: the residual evaluation of the          *)
(* polynomial ring factors through the corner ring of the index i0, with     *)
(* the values pl c on the scalars and thetabar gn on the generators.         *)
(* ------------------------------------------------------------------------- *)

let MLT1C_CORNER_POINT = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K) thetabar n es ms i0.
     ~(N = 0) /\ field k /\ ring_homomorphism (O,k) pl /\
     (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
     ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra (O:R ring)
       (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module (O:R ring))) (cohcarrier_gens N sp) (cohcarrier_op_family
       N (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring)))) n es ms /\ i0 < n /\
     (!c. c IN ring_carrier (poly_ring (O:R ring) (cohcarrier_gens N sp)) ==>
       ((mlt1_op N sp (O:R ring)) c IN ms i0 <=> c IN
       (cohcarrier_heckedata_mtheta (O:R ring) (cohcarrier_gens N sp) (k:K
       ring) pl thetabar)))
     ==> ?pik. ring_homomorphism (ihara_corner_ring
       (cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))) (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring)))) (es i0),k) pik /\
               (!c. c IN ring_carrier O
                    ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra (O:R
                      ring) (cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module (O:R ring))) (cohcarrier_gens N sp)
                      (cohcarrier_op_family N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module (O:R ring)))) (es i0)
                              (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                                (group_carrier(unit_group(integer_mod_ring
                                N))) (ring_module (O:R ring))))) (SND
                                (cohcarrier_h1 N
                                (group_carrier(unit_group(integer_mod_ring
                                N))) (ring_module (O:R ring))) c))) = pl c) /\
               (!gn. gn IN (cohcarrier_gens N sp)
                     ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra
                       (O:R ring) (cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module (O:R ring))) (cohcarrier_gens N sp)
                       (cohcarrier_op_family N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module (O:R ring)))) (es i0)
                               (RESTRICTION (group_carrier(FST (cohcarrier_h1
                                 N (group_carrier(unit_group(integer_mod_ring
                                 N))) (ring_module (O:R ring)))))
                                 ((cohcarrier_op_family N
                                 (group_carrier(unit_group(integer_mod_ring
                                 N))) (ring_module (O:R ring))) gn))) =
                         thetabar gn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "corr" o check (fun th -> is_forall(concl th) &&
    free_in `ms:num->((int^2^2->R)->int^2^2->R)->bool` (concl th))) THEN
  MP_TAC(ISPECL [`N:num`; `sp:num->bool`; `O:R ring`] MLT1_HECKEDATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `sp:num->bool`; `O:R ring`] MLT1_OP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "opv") (LABEL_TAC "opc"))) THEN
  MP_TAC(ISPECL
   [`O:R ring`; `FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `SND (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `(cohcarrier_gens N sp)`; `(cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `n:num`;
    `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`]
   MLT1C_HML_CORNER_LOCALIZED) THEN
  PURE_REWRITE_TAC[GSYM mlt1_op] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "hop" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`O:R ring`; `FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring)))`; `SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
    N))) (ring_module (O:R ring)))`; `(cohcarrier_gens N sp)`;
    `(cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module (O:R ring)))`]
    COHCARRIER_HECKEDATA_OP_SUBALGEBRA) THEN
  PURE_REWRITE_TAC[GSYM mlt1_op] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "opim") THEN
  MP_TAC(ISPECL
   [`(poly_ring (O:R ring) (cohcarrier_gens N sp))`;
     `(cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
     (cohcarrier_gens N sp) (cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))`; `(mlt1_op N sp (O:R ring))`; `k:K ring`; `(poly_extend ((O:R
     ring),(k:K ring)) pl (thetabar:num+int->K))`; `n:num`;
    `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`]
   MLT1C_CORNER_CHARACTER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ring_epimorphism] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      X_GEN_TAC `c:((num+int)->num)->R` THEN DISCH_TAC THEN
      USE_THEN "corr" (MP_TAC o SPEC `c:((num+int)->num)->R`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[cohcarrier_heckedata_mtheta; ring_kernel;
                      IN_ELIM_THM]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pik:((int^2^2->R)->int^2^2->R)->K`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pk"))) THEN
  EXISTS_TAC `pik:((int^2^2->R)->int^2^2->R)->K` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:R` THEN DISCH_TAC THEN
    USE_THEN "pk" (MP_TAC o SPEC
     `poly_const (O:R ring) c:((num+int)->num)->R`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
    USE_THEN "opc" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `(c:R) IN ring_carrier O`)]) THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC POLY_EXTEND_CONST THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `gn:num+int` THEN DISCH_TAC THEN
    USE_THEN "pk" (MP_TAC o SPEC `poly_var (O:R ring) (gn:num+int)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_VAR]; ALL_TAC] THEN
    USE_THEN "opv" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `(gn:num+int) IN (cohcarrier_gens N sp)`)]) THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC POLY_EXTEND_VAR THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Self-adjointness for the local Hecke algebra: a biadditive pairing of Mo  *)
(* for which the operators of the polynomial ring are self-adjoint is        *)
(* self-adjoint for the whole action eT, since the Hecke algebra is          *)
(* generated by the T_l with l outside sp and its localization by the        *)
(* scalars and the image of the Hecke algebra.                               *)
(* ------------------------------------------------------------------------- *)

let MLT1C_GENS_INL = prove
 (`!N sp l. prime l /\ ~(l IN sp) ==> INL l IN cohcarrier_gens N sp`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN DISJ1_TAC THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

let MLT1C_SELF_ADJOINT_LOCAL = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
    (theta:((complex->complex)->complex->complex)->K) thetabar eT
      (bT:((int^2^2->R)#(((num+int)->num)->R)->bool)->
      ((int^2^2->R)#(((num+int)->num)->R)->bool)->R).
     ~(N = 0) /\ (!q. prime q /\ q divides N ==> q IN sp) /\
     DVR O /\ residue_map (O,k) pl /\
     adically_complete O (ring_kernel (O,k) pl) /\
     ring_homomorphism ((gamma0_hecke_algebra N sp),k) theta /\
     module (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp) (k:K
       ring) pl theta) (FST (cohcarrier_ml_at (O:R ring) N
       (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
       thetabar),eT) /\
     (!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at
       (O:R ring) N (group_carrier(unit_group(integer_mod_ring N))) sp (k:K
       ring) pl thetabar)))
            ==> eT ((hecke_local_structure (O:R ring) (gamma0_hecke_algebra N
              sp) (k:K ring) pl theta) c) x = SND (cohcarrier_ml_at (O:R ring)
              N (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring)
              pl thetabar) ((cohcarrier_ml_at_frac (O:R ring) N sp (k:K ring)
              pl thetabar) (poly_const O c)) x) /\
     (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at
       (O:R ring) N (group_carrier(unit_group(integer_mod_ring N))) sp (k:K
       ring) pl thetabar)))
            ==> eT ((hecke_local_projection (O:R ring) (gamma0_hecke_algebra N
              sp) (k:K ring) pl theta) (heckerest N (hecke l 2))) x =
                SND (cohcarrier_ml_at (O:R ring) N
                  (group_carrier(unit_group(integer_mod_ring N))) sp (k:K
                  ring) pl thetabar) ((cohcarrier_ml_at_frac (O:R ring) N sp
                  (k:K ring) pl thetabar) (poly_var O (INL l))) x) /\
     (!y. y IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
       (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
       thetabar)))
          ==> group_homomorphism (FST (cohcarrier_ml_at (O:R ring) N
            (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
            thetabar),ring_additive_group O)
               (\x. bT x y)) /\
     (!x. x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
       (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
       thetabar)))
          ==> group_homomorphism (FST (cohcarrier_ml_at (O:R ring) N
            (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
            thetabar),ring_additive_group O) (bT x)) /\
     (!c x y. c IN ring_carrier (poly_ring (O:R ring) (cohcarrier_gens N sp))
       /\ x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
       (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
       thetabar))) /\ y IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
       (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
       thetabar)))
              ==> bT (SND (cohcarrier_ml_at (O:R ring) N
                (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring)
                pl thetabar) ((cohcarrier_ml_at_frac (O:R ring) N sp (k:K
                ring) pl thetabar) c) x) y =
                  bT x (SND (cohcarrier_ml_at (O:R ring) N
                    (group_carrier(unit_group(integer_mod_ring N))) sp (k:K
                    ring) pl thetabar) ((cohcarrier_ml_at_frac (O:R ring) N sp
                    (k:K ring) pl thetabar) c) y))
     ==> !a x y. a IN ring_carrier (hecke_local_algebra (O:R ring)
       (gamma0_hecke_algebra N sp) (k:K ring) pl theta) /\ x IN
       (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
       (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
       thetabar))) /\ y IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
       (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
       thetabar)))
                 ==> bT (eT a x) y = bT x (eT a y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lev")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "emod") (CONJUNCTS_THEN2 (LABEL_TAC "eO")
      (CONJUNCTS_THEN2 (LABEL_TAC "eT") (CONJUNCTS_THEN2 (LABEL_TAC "l1")
       (CONJUNCTS_THEN2 (LABEL_TAC "l2") (LABEL_TAC "base")))))))))))) THEN
  SUBGOAL_THEN `noetherian_ring (O:R ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (O:R ring)` THEN
    SIMP_TAC[DVR; PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `sp:num->bool`]
    GAMMA0_HECKE_ALGEBRA_INTEGER_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`O:R ring`; `(gamma0_hecke_algebra N sp)`; `k:K ring`; `pl:R->K`;
     `theta:((complex->complex)->complex->complex)->K`]
   HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
                       ASSUME_TAC(el 6 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`O:R ring`; `(gamma0_hecke_algebra N sp)`; `k:K ring`; `pl:R->K`;
     `theta:((complex->complex)->complex->complex)->K`]
   HECKE_LOCAL_ALGEBRA_ADJOIN_RANGE_PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "gen")] THEN
  SUBGOAL_THEN
   `!t x y. t IN ring_carrier (gamma0_hecke_algebra N sp) /\ x IN
     (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
     (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
     thetabar))) /\ y IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
     (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
     thetabar)))
            ==> (bT:((int^2^2->R)#(((num+int)->num)->R)->bool)->
              ((int^2^2->R)#(((num+int)->num)->R)->bool)->R) (eT
              ((hecke_local_projection (O:R ring) (gamma0_hecke_algebra N sp)
              (k:K ring) pl theta) t) x) y =
                bT x (eT ((hecke_local_projection (O:R ring)
                  (gamma0_hecke_algebra N sp) (k:K ring) pl theta) t) y)`
  (LABEL_TAC "s1") THENL
   [MP_TAC(ISPECL
     [`(gamma0_hecke_algebra N sp)`; `FST (cohcarrier_ml_at (O:R ring) N
       (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
       thetabar)`; `\t.
       (eT:(((R#((complex->complex)->complex->complex)->int)->bool)#
       ((R#((complex->complex)->complex->complex)->int)->bool)->bool)->
       ((int^2^2->R)#(((num+int)->num)->R)->bool)->
       ((int^2^2->R)#(((num+int)->num)->R)->bool)) ((hecke_local_projection
       (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring) pl theta) t)`;
      `O:R ring`; `bT:((int^2^2->R)#(((num+int)->num)->R)->bool)->
        ((int^2^2->R)#(((num+int)->num)->R)->bool)->R`;
      `{mlt1_ttl N sp p | p | prime p /\ ~(p IN sp)}`]
     MLT1C_SELF_ADJOINT_GENERATED) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`(gamma0_hecke_algebra N sp)`; `(hecke_local_algebra (O:R ring)
         (gamma0_hecke_algebra N sp) (k:K ring) pl theta)`;
         `(hecke_local_projection (O:R ring) (gamma0_hecke_algebra N sp) (k:K
         ring) pl theta)`; `FST (cohcarrier_ml_at (O:R ring) N
         (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
         thetabar)`;
        `eT:(((R#((complex->complex)->complex->complex)->int)->bool)#
          ((R#((complex->complex)->complex->complex)->int)->bool)->bool)->
          ((int^2^2->R)#(((num+int)->num)->R)->bool)->
          ((int^2^2->R)#(((num+int)->num)->R)->bool)`]
          MODULE_RESTRICT_SCALARS) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "l1" ACCEPT_TAC;
      USE_THEN "l2" ACCEPT_TAC;
      MATCH_MP_TAC MLT1_HA_GENERATED THEN USE_THEN "lev" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`a:((complex->complex)->complex->complex)`;
        `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`;
        `y:((int^2^2->R)#(((num+int)->num)->R)->bool)`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `poly_var (O:R ring) (INL q:num+int) IN ring_carrier
        (poly_ring (O:R ring) (cohcarrier_gens N sp))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[POLY_VAR; MLT1C_GENS_INL]; ALL_TAC] THEN
      ASM_SIMP_TAC[MLT1_TTL] THEN
      USE_THEN "base" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring) pl
     theta)`; `FST (cohcarrier_ml_at (O:R ring) N
     (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
     thetabar)`; `eT:(((R#((complex->complex)->complex->complex)->int)->bool)#
     ((R#((complex->complex)->complex->complex)->int)->bool)->bool)->
     ((int^2^2->R)#(((num+int)->num)->R)->bool)->
     ((int^2^2->R)#(((num+int)->num)->R)->bool)`; `O:R ring`;
    `bT:((int^2^2->R)#(((num+int)->num)->R)->bool)->
      ((int^2^2->R)#(((num+int)->num)->R)->bool)->R`;
    `IMAGE (hecke_local_structure (O:R ring) (gamma0_hecke_algebra N sp) (k:K
      ring) pl theta) (ring_carrier (O:R ring)) UNION
     IMAGE (hecke_local_projection (O:R ring) (gamma0_hecke_algebra N sp) (k:K
       ring) pl theta) (ring_carrier (gamma0_hecke_algebra N sp))`]
   MLT1C_SELF_ADJOINT_GENERATED) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "emod" ACCEPT_TAC;
    USE_THEN "l1" ACCEPT_TAC;
    USE_THEN "l2" ACCEPT_TAC;
    USE_THEN "gen" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC
      [`a:(((R#((complex->complex)->complex->complex)->int)->bool)#
      ((R#((complex->complex)->complex->complex)->int)->bool)->bool)`;
      `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`;
      `y:((int^2^2->R)#(((num+int)->num)->R)->bool)`] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN MP_TAC) STRIP_ASSUME_TAC) THENL
     [DISCH_THEN(X_CHOOSE_THEN `c:R`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `poly_const (O:R ring) c:((num+int)->num)->R IN ring_carrier (poly_ring
         (O:R ring) (cohcarrier_gens N sp))`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "base" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `t:((complex->complex)->complex->complex)`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
      USE_THEN "s1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The operator of a polynomial lies in the operator subalgebra.             *)
(* ------------------------------------------------------------------------- *)

let MLT1C_OP_IN_SUBALGEBRA = prove
 (`!N (sp:num->bool) (O:R ring) c.
     ~(N = 0) /\ c IN ring_carrier (poly_ring (O:R ring) (cohcarrier_gens N
       sp))
     ==> (mlt1_op N sp (O:R ring)) c IN ring_carrier
       (cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))) (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `sp:num->bool`; `O:R ring`] MLT1_HECKEDATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring)))`; `SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
    N))) (ring_module (O:R ring)))`; `(cohcarrier_gens N sp)`;
    `(cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module (O:R ring)))`]
    COHCARRIER_HECKEDATA_OP_SUBALGEBRA) THEN
  PURE_REWRITE_TAC[GSYM mlt1_op] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The corner realization at the level N: Mo with the action eT of the       *)
(* local Hecke algebra is isomorphic to the corner es i0 (H^1) of the        *)
(* operator subalgebra, the corner consists of parabolic classes, its ring   *)
(* has the character pik with the values pl c and thetabar gn, and the       *)
(* pairing of the family cusp_form_bfam0 transported to Mo is bilinear,      *)
(* self-adjoint for eT, nondegenerate and perfect. The existence of a        *)
(* family with the block property is MLJD_Q1A (FLT/mf_bfam.ml).              *)
(* ------------------------------------------------------------------------- *)

let ML_T1_CORNER = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
   (theta:((complex->complex)->complex->complex)->K)
   (thetabar:num+int->K) l0 p.
   ~(N = 0) /\ (!q. prime q /\ q divides N ==> q IN sp) /\
   DVR O /\ ring_char O = 0 /\ residue_map (O,k) pl /\
   adically_complete O (ring_kernel (O,k) pl) /\
   ring_homomorphism ((gamma0_hecke_algebra N sp),k) theta /\
   (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
   (!l. prime l /\ ~(l IN sp)
        ==> theta(heckerest N (hecke l 2)) = thetabar(INL l)) /\
   prime l0 /\ ~(l0 IN sp) /\
   (!t. (t * t) divides N ==> (l0 == 1) (mod t)) /\
   ~(thetabar(INL l0) = ring_of_num k (l0 + 1)) /\
   ia_modular_level O N sp k pl thetabar /\
   prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p)
   ==> ?eT bT n es ms i0 pik e.
    module (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp) (k:K
      ring) pl theta) (FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar),eT) /\
    (?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar),(\c x. eT (hecke_local_structure (O:R ring)
      (gamma0_hecke_algebra N sp) (k:K ring) pl theta c) x)) s) /\
    (!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at
      (O:R ring) N (group_carrier(unit_group(integer_mod_ring N))) sp (k:K
      ring) pl thetabar)))
           ==> eT ((hecke_local_structure (O:R ring) (gamma0_hecke_algebra N
             sp) (k:K ring) pl theta) c) x = SND (cohcarrier_ml_at (O:R ring)
             N (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring)
             pl thetabar) ((cohcarrier_ml_at_frac (O:R ring) N sp (k:K ring)
             pl thetabar) (poly_const O c)) x) /\
    (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at
      (O:R ring) N (group_carrier(unit_group(integer_mod_ring N))) sp (k:K
      ring) pl thetabar)))
           ==> eT ((hecke_local_projection (O:R ring) (gamma0_hecke_algebra N
             sp) (k:K ring) pl theta) (heckerest N (hecke l 2))) x =
               SND (cohcarrier_ml_at (O:R ring) N
                 (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring)
                 pl thetabar) ((cohcarrier_ml_at_frac (O:R ring) N sp (k:K
                 ring) pl thetabar) (poly_var O (INL l))) x) /\
    ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra (O:R ring)
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring))) (cohcarrier_gens N sp) (cohcarrier_op_family N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring)))) n es ms /\
    i0 < n /\
    ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra
      (O:R ring) (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
      N))) (ring_module (O:R ring))) (cohcarrier_gens N sp)
      (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring)))) (es i0),k) pik /\
    (!c. c IN ring_carrier O
         ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra (O:R ring)
           (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
           (ring_module (O:R ring))) (cohcarrier_gens N sp)
           (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring
           N))) (ring_module (O:R ring)))) (es i0)
                   (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (ring_module (O:R ring))))) (SND (cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (ring_module (O:R ring))) c))) = pl c) /\
    (!gn. gn IN cohcarrier_gens N sp
          ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra (O:R ring)
            (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (ring_module (O:R ring))) (cohcarrier_gens N sp)
            (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring
            N))) (ring_module (O:R ring)))) (es i0)
                    (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module (O:R ring))))) ((cohcarrier_op_family N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module (O:R ring))) gn))) = thetabar gn) /\
    IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring))))) SUBSET (period_parabolic_homs (cohcarrier_gamma_h N
      (group_carrier(unit_group(integer_mod_ring N)))) (ring_module (O:R
      ring))) /\
    module_isomorphism O
     ((FST (cohcarrier_ml_at (O:R ring) N
       (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
       thetabar),(\c x. eT (hecke_local_structure (O:R ring)
       (gamma0_hecke_algebra N sp) (k:K ring) pl theta c) x)),
      (subgroup_generated (FST (cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
        ring)))) (IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
        ring)))))),SND (cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
        ring))))) e /\
    (!gn x. gn IN cohcarrier_gens N sp /\ x IN (group_carrier(FST
      (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar)))
            ==> e (SND (cohcarrier_ml_at (O:R ring) N
              (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
              thetabar) ((cohcarrier_ml_at_frac (O:R ring) N sp (k:K ring) pl
              thetabar) (poly_var O gn)) x) = (cohcarrier_op_family N
              (group_carrier(unit_group(integer_mod_ring N))) (ring_module
              (O:R ring))) gn (e x)) /\
    (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at
      (O:R ring) N (group_carrier(unit_group(integer_mod_ring N))) sp (k:K
      ring) pl thetabar)))
           ==> e (eT ((hecke_local_projection (O:R ring) (gamma0_hecke_algebra
             N sp) (k:K ring) pl theta) (heckerest N (hecke l 2))) x) =
               cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                 N))) l (ring_module O) (e x)) /\
    (!x y. x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar))) /\ y IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar)))
           ==> bT x y = cusp_form_bfam0 O N (e x) (e y)) /\
    (!x. x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar)))
         ==> module_homomorphism O ((FST (cohcarrier_ml_at (O:R ring) N
           (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
           thetabar),(\c x. eT (hecke_local_structure (O:R ring)
           (gamma0_hecke_algebra N sp) (k:K ring) pl theta c) x)),ring_module
           O) (bT x)) /\
    (!y. y IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar)))
         ==> module_homomorphism O ((FST (cohcarrier_ml_at (O:R ring) N
           (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
           thetabar),(\c x. eT (hecke_local_structure (O:R ring)
           (gamma0_hecke_algebra N sp) (k:K ring) pl theta c) x)),ring_module
           O) (\x. bT x y)) /\
    (!a x y. a IN ring_carrier (hecke_local_algebra (O:R ring)
      (gamma0_hecke_algebra N sp) (k:K ring) pl theta) /\ x IN
      (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar))) /\ y IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar)))
             ==> bT (eT a x) y = bT x (eT a y)) /\
    (!x. x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar))) /\ (!y. y IN (group_carrier(FST (cohcarrier_ml_at (O:R ring)
      N (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar))) ==> bT x y = ring_0 O)
         ==> x = group_id (FST (cohcarrier_ml_at (O:R ring) N
           (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
           thetabar))) /\
    (!h. module_homomorphism O ((FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar),(\c x. eT (hecke_local_structure (O:R ring)
      (gamma0_hecke_algebra N sp) (k:K ring) pl theta c) x)),ring_module O) h
         ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
           (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
           thetabar))) /\ !y. y IN (group_carrier(FST (cohcarrier_ml_at (O:R
           ring) N (group_carrier(unit_group(integer_mod_ring N))) sp (k:K
           ring) pl thetabar))) ==> bT x y = h y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJ (INST_TYPE [`:R`,`:L`] MLJD_Q1A)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "q1a") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `noetherian_ring (O:R ring) /\ integral_domain O /\ local_ring O`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (O:R ring)` THEN
    SIMP_TAC[DVR; PID_IMP_NOETHERIAN_RING; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (k:K ring) /\ ring_homomorphism (O,k) (pl:R->K)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RESIDUE_MAP_FIELD];
      UNDISCH_TAC `residue_map (O:R ring,k:K ring) pl` THEN
      SIMP_TAC[residue_map; ring_epimorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l0 divides N)` ASSUME_TAC THENL
   [MP_TAC(SPEC `l0:num` (ASSUME
     `!q. prime q /\ q divides N ==> q IN (sp:num->bool)`)) THEN
    REWRITE_TAC[ASSUME `prime l0`; ASSUME `~(l0 IN (sp:num->bool))`];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form_bfam0_block (O:R ring) (cusp_form_bfam0 O)`
  ASSUME_TAC THENL
   [REWRITE_TAC[cusp_form_bfam0] THEN CONV_TAC SELECT_CONV THEN
    USE_THEN "q1a" MATCH_MP_TAC THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
    `theta:((complex->complex)->complex->complex)->K`; `thetabar:num+int->K`;
      `l0:num`] ML_T1_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
                       MP_TAC(last(CONJUNCTS th))) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `eT:(((R#((complex->complex)->complex->complex)->int)->bool)#
    ((R#((complex->complex)->complex->complex)->int)->bool)->bool)->
    ((int^2^2->R)#(((num+int)->num)->R)->bool)->
    ((int^2^2->R)#(((num+int)->num)->R)->bool)` (CONJUNCTS_THEN2 (LABEL_TAC
    "emod")
   (CONJUNCTS_THEN2 (LABEL_TAC "ebas") (CONJUNCTS_THEN2 (LABEL_TAC "eO")
     (LABEL_TAC "eT"))))) THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
    `thetabar:num+int->K`] MLT1C_CORNER_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
   `es:num->(int^2^2->R)->int^2^2->R` (X_CHOOSE_THEN
   `ms:num->((int^2^2->R)->int^2^2->R)->bool` (X_CHOOSE_THEN `i0:num`
    (X_CHOOSE_THEN `e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R`
      (CONJUNCTS_THEN2 (LABEL_TAC "split") (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "corr") (CONJUNCTS_THEN2
          (LABEL_TAC "eiso") (K ALL_TAC)))))))))) THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
    `thetabar:num+int->K`; `l0:num`; `n:num`;
    `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`]
   MLT1C_CORNER_PARABOLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "par")] THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `O:R ring`; `n:num`;
    `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
    `cusp_form_bfam0 (O:R ring)`] MLT1C_CORNER_PAIRING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
   (LABEL_TAC "p1") (CONJUNCTS_THEN2 (LABEL_TAC "p2") (CONJUNCTS_THEN2
     (LABEL_TAC "nd") (LABEL_TAC "pf"))))) THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
    `thetabar:num+int->K`; `es:num->(int^2^2->R)->int^2^2->R`; `i0:num`;
    `e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R`]
      MLT1C_CORNER_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
   (LABEL_TAC "cmod") (CONJUNCTS_THEN2 (LABEL_TAC "gi") (CONJUNCTS_THEN2
    (LABEL_TAC "eim") (CONJUNCTS_THEN2 (LABEL_TAC "ecar") (CONJUNCTS_THEN2
     (LABEL_TAC "lin") (CONJUNCTS_THEN2 (LABEL_TAC "linO")
       (LABEL_TAC "ling")))))))) THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
    `thetabar:num+int->K`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`]
   MLT1C_CORNER_POINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pik:((int^2^2->R)->int^2^2->R)->K`
   (CONJUNCTS_THEN2 (LABEL_TAC "pk0")
     (CONJUNCTS_THEN2 (LABEL_TAC "pk1") (LABEL_TAC "pk2")))) THEN
  SUBGOAL_THEN `module (O:R ring) (FST (cohcarrier_ml_at (O:R ring) N
    (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
    thetabar),(\c x. eT (hecke_local_structure (O:R ring)
    (gamma0_hecke_algebra N sp) (k:K ring) pl theta c) x))` (LABEL_TAC "omod")
    THENL
   [MP_TAC(ISPECL [`O:R ring`; `(hecke_local_algebra (O:R ring)
     (gamma0_hecke_algebra N sp) (k:K ring) pl theta)`;
     `(hecke_local_structure (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring)
     pl theta)`; `FST (cohcarrier_ml_at (O:R ring) N
     (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
     thetabar)`; `eT:(((R#((complex->complex)->complex->complex)->int)->bool)#
     ((R#((complex->complex)->complex->complex)->int)->bool)->bool)->
     ((int^2^2->R)#(((num+int)->num)->R)->bool)->
     ((int^2^2->R)#(((num+int)->num)->R)->bool)`]
      MODULE_RESTRICT_SCALARS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism (O:R ring) ((FST (cohcarrier_ml_at (O:R ring) N
     (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
     thetabar),(\c x. eT (hecke_local_structure (O:R ring)
     (gamma0_hecke_algebra N sp) (k:K ring) pl theta c)
     x)),((subgroup_generated (FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))) (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0)
     (group_carrier(FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))))),SND (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))))
     (e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R)`
  (LABEL_TAC "oiso") THENL
   [REWRITE_TAC[module_isomorphism; module_homomorphism] THEN
    USE_THEN "gi" (fun th -> REWRITE_TAC
     [th; MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM th]) THEN
    MAP_EVERY X_GEN_TAC [`c:R`;
      `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`] THEN STRIP_TAC THEN
    USE_THEN "eO" (MP_TAC o SPECL [`c:R`;
      `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "linO" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at
     (O:R ring) N (group_carrier(unit_group(integer_mod_ring N))) sp (k:K
     ring) pl thetabar)))
          ==> (e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R)
                (eT ((hecke_local_projection (O:R ring) (gamma0_hecke_algebra
                  N sp) (k:K ring) pl theta) (heckerest N (hecke l 2))) x) =
              cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                N))) l (ring_module (O:R ring)) (e x)`
  (LABEL_TAC "eTl") THENL
   [MAP_EVERY X_GEN_TAC [`l:num`;
     `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`] THEN STRIP_TAC THEN
    USE_THEN "eT" (MP_TAC o SPECL [`l:num`;
      `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ling" (MP_TAC o SPECL [`INL l:num+int`;
      `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLT1C_GENS_INL THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COHCARRIER_OP_FAMILY];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
    (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
    thetabar))) ==> (e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R)
    x IN (period_parabolic_homs (cohcarrier_gamma_h N
    (group_carrier(unit_group(integer_mod_ring N)))) (ring_module (O:R ring)))`
  (LABEL_TAC "wp") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "par" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    USE_THEN "eim" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:R ring`; `FST (cohcarrier_ml_at (O:R ring) N
     (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
     thetabar)`; `\c x.
     (eT:(((R#((complex->complex)->complex->complex)->int)->bool)#
     ((R#((complex->complex)->complex->complex)->int)->bool)->bool)->
     ((int^2^2->R)#(((num+int)->num)->R)->bool)->
     ((int^2^2->R)#(((num+int)->num)->R)->bool)) ((hecke_local_structure (O:R
     ring) (gamma0_hecke_algebra N sp) (k:K ring) pl theta) c) x`;
     `(subgroup_generated (FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))) (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0)
     (group_carrier(FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))))))`;
    `SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring)))`;
      `e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R`;
      `cusp_form_bfam0 (O:R ring) N`]
   MLT1C_PAIRING_TRANSPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "omod" ACCEPT_TAC;
      USE_THEN "cmod" ACCEPT_TAC;
      USE_THEN "oiso" ACCEPT_TAC;
      USE_THEN "car" SUBST1_TAC THEN USE_THEN "p1" ACCEPT_TAC;
      USE_THEN "car" SUBST1_TAC THEN USE_THEN "p2" ACCEPT_TAC;
      USE_THEN "car" SUBST1_TAC THEN USE_THEN "nd" ACCEPT_TAC;
      USE_THEN "car" SUBST1_TAC THEN USE_THEN "pf" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "P1") (CONJUNCTS_THEN2
   (LABEL_TAC "P2") (CONJUNCTS_THEN2 (LABEL_TAC "P4") (LABEL_TAC "P5")))) THEN
  MP_TAC(ISPECL
   [`N:num`; `sp:num->bool`; `O:R ring`; `k:K ring`; `pl:R->K`;
    `theta:((complex->complex)->complex->complex)->K`; `thetabar:num+int->K`;
      `eT:(((R#((complex->complex)->complex->complex)->int)->bool)#
      ((R#((complex->complex)->complex->complex)->int)->bool)->bool)->
      ((int^2^2->R)#(((num+int)->num)->R)->bool)->
      ((int^2^2->R)#(((num+int)->num)->R)->bool)`;
    `\x y. cusp_form_bfam0 (O:R ring) N
      ((e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R) x) (e y)`]
   MLT1C_SELF_ADJOINT_LOCAL) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `y:((int^2^2->R)#(((num+int)->num)->R)->bool)` THEN DISCH_TAC
       THEN
      USE_THEN "P2" (MP_TAC o SPEC
        `y:((int^2^2->R)#(((num+int)->num)->R)->bool)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[ring_module; module_homomorphism] THEN SIMP_TAC[];
      X_GEN_TAC `x:((int^2^2->R)#(((num+int)->num)->R)->bool)` THEN DISCH_TAC
        THEN
      USE_THEN "P1" (MP_TAC o SPEC
        `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[ring_module; module_homomorphism] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC
       [`c:((num+int)->num)->R`;
         `x:((int^2^2->R)#(((num+int)->num)->R)->bool)`;
         `y:((int^2^2->R)#(((num+int)->num)->R)->bool)`] THEN
      STRIP_TAC THEN
      USE_THEN "lin" (fun th -> REWRITE_TAC
       [MATCH_MP th (CONJ (ASSUME `c IN ring_carrier (poly_ring (O:R ring)
         (cohcarrier_gens N sp))`)
                          (ASSUME `x IN (group_carrier(FST (cohcarrier_ml_at
                            (O:R ring) N
                            (group_carrier(unit_group(integer_mod_ring N))) sp
                            (k:K ring) pl thetabar)))`));
        MATCH_MP th (CONJ (ASSUME `c IN ring_carrier (poly_ring (O:R ring)
          (cohcarrier_gens N sp))`)
                          (ASSUME `y IN (group_carrier(FST (cohcarrier_ml_at
                            (O:R ring) N
                            (group_carrier(unit_group(integer_mod_ring N))) sp
                            (k:K ring) pl thetabar)))`))]) THEN
      MP_TAC(ISPECL
       [`O:R ring`; `cusp_form_bfam0 (O:R ring)`; `N:num`; `sp:num->bool`;
        `(mlt1_op N sp (O:R ring)) c`]
          MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC MLT1C_OP_IN_SUBALGEBRA THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      CONJ_TAC THEN USE_THEN "wp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "P3")] THEN
  MAP_EVERY EXISTS_TAC
   [`eT:(((R#((complex->complex)->complex->complex)->int)->bool)#
     ((R#((complex->complex)->complex->complex)->int)->bool)->bool)->
     ((int^2^2->R)#(((num+int)->num)->R)->bool)->
     ((int^2^2->R)#(((num+int)->num)->R)->bool)`;
    `\x y. cusp_form_bfam0 (O:R ring) N
      ((e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R) x) (e y)`;
    `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
    `pik:((int^2^2->R)->int^2^2->R)->K`;
      `e:((int^2^2->R)#(((num+int)->num)->R)->bool)->int^2^2->R`] THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_t1c_saved_interface;;
type_invention_error := ml_aut_t1c_saved_tie;;
