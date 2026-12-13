(* ========================================================================= *)
(* The numerical criterion with the rank clause as an inequality.            *)
(*                                                                           *)
(* The freeness half of the numerical criterion of FLT/numcrit.ml            *)
(* (Diamond's form: FREE_OF_TORSION_EQ_ANNIHILATOR_SMUL, and the two         *)
(* theorems that pass it on, ISOMORPHISM_AND_FREE_OF_LENGTH_LE and           *)
(* ISOMORPHISM_AND_FREE_OF_LENGTH_LE_LEVEL_CHANGE) asks that the rank of the *)
(* module M over the coefficient ring l is the rank of its eigenspace        *)
(* M[ker y0] times the rank of the Hecke ring T. Its proof uses the clause   *)
(* once, as an inequality: the span U of the l-basis {b m_p} of the image    *)
(* of T^bP in M has rank (rank M[ker y0]) * (rank T), U and the kernel K of  *)
(* the left inverse are complementary l-submodules of M, and                 *)
(* rank M <= rank U forces K = 0 (PID_MODULE_COMPLEMENT_TRIVIAL of           *)
(* Library/linear_algebra.ml). So                                            *)
(*                                                                           *)
(*      rank M <= rank M[ker y0] * rank T                                    *)
(*                                                                           *)
(* suffices, and that is what holds on a direct summand of a module of       *)
(* modular symbols on which every eigenspace has rank at most two. The       *)
(* three theorems below are the three theorems of FLT/numcrit.ml with        *)
(* "<=" in the place of "=" in that one clause; their proofs are the proofs  *)
(* there, changed where the clause is used (twice in the first: where it is  *)
(* turned into a statement on the cardinalities of the bases, and where the  *)
(* complement is shown to be trivial). The equation is the special case.     *)
(*                                                                           *)
(*   FREE_OF_TORSION_EQ_ANNIHILATOR_SMUL_LE                                  *)
(*   ISOMORPHISM_AND_FREE_OF_LENGTH_LE_RANK_LE                               *)
(*   ISOMORPHISM_AND_FREE_OF_LENGTH_LE_LEVEL_CHANGE_RANK_LE                  *)
(* ========================================================================= *)

needs "FLT/numcrit.ml";;
needs "Library/ringtheory_lemmas.ml";;

let ml_rt_numcrit_le_saved_interface = !the_interface;;
let ml_rt_numcrit_le_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Diamond's criterion: a module over a Gorenstein l-algebra T with a        *)
(* perfect T-bilinear pairing, whose eigenspace at a point y0 with nonzero   *)
(* congruence ideal is the product of the module by the annihilator of the   *)
(* kernel of y0, has a finite T-basis as soon as its rank over l is at most  *)
(* the rank of the eigenspace times the rank of T.                           *)
(* ------------------------------------------------------------------------- *)

let FREE_OF_TORSION_EQ_ANNIHILATOR_SMUL_LE = prove
 (`!(l:L ring) (t:T ring) ht y0 Ct (G:M group) smT Bm.
        PID l /\ local_ring l /\ local_ring t /\
        ring_homomorphism(l,t) ht /\ ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\
        (?s. FINITE s /\ module_basis l (algebra_module (l,t) ht) s) /\
        ~(IMAGE y0 {a | a IN ring_carrier t /\
                        !b. b IN ring_kernel(t,l) y0
                            ==> ring_mul t a b = ring_0 t} = {ring_0 l}) /\
        (!x. x IN ring_carrier t
             ==> module_homomorphism l
                   (algebra_module (l,t) ht,ring_module l) (Ct x)) /\
        (!y. y IN ring_carrier t
             ==> module_homomorphism l
                   (algebra_module (l,t) ht,ring_module l) (\x. Ct x y)) /\
        (!a x y. a IN ring_carrier t /\ x IN ring_carrier t /\
                 y IN ring_carrier t
                 ==> Ct (ring_mul t a x) y = Ct x (ring_mul t a y)) /\
        (!x. x IN ring_carrier t /\
             (!y. y IN ring_carrier t ==> Ct x y = ring_0 l)
             ==> x = ring_0 t) /\
        (!gh. module_homomorphism l (algebra_module (l,t) ht,ring_module l) gh
             ==> ?x. x IN ring_carrier t /\
                     !y. y IN ring_carrier t ==> Ct x y = gh y) /\
        module t (G,smT) /\
        (?s. FINITE s /\ module_basis l (G,\c. smT (ht c)) s) /\
        (!m. m IN group_carrier G
             ==> module_homomorphism l ((G,\c. smT (ht c)),ring_module l)
                   (Bm m)) /\
        (!n. n IN group_carrier G
             ==> module_homomorphism l ((G,\c. smT (ht c)),ring_module l)
                   (\m. Bm m n)) /\
        (!a m n. a IN ring_carrier t /\ m IN group_carrier G /\
                 n IN group_carrier G
                 ==> Bm (smT a m) n = Bm m (smT a n)) /\
        (!m. m IN group_carrier G /\
             (!n. n IN group_carrier G ==> Bm m n = ring_0 l)
             ==> m = group_id G) /\
        (!gh. module_homomorphism l ((G,\c. smT (ht c)),ring_module l) gh
             ==> ?m. m IN group_carrier G /\
                     !n. n IN group_carrier G ==> Bm m n = gh n) /\
        module_dimension l (G,\c. smT (ht c)) <=
        module_dimension l
          (subgroup_generated G
             {m | m IN group_carrier G /\
                  !a. a IN ring_kernel(t,l) y0 ==> smT a m = group_id G},
           \c. smT (ht c)) *
        module_dimension l (algebra_module (l,t) ht) /\
        {m | m IN group_carrier G /\
             !a. a IN ring_kernel(t,l) y0 ==> smT a m = group_id G} =
        module_ideal_product t (G,smT)
          {a | a IN ring_carrier t /\
               !b. b IN ring_kernel(t,l) y0 ==> ring_mul t a b = ring_0 t}
          (group_carrier G)
        ==> ?b. FINITE b /\ module_basis t (G,smT) b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,th) -> LABEL_TAC s th)
    (zip ["PID";"LL";"LT";"HT";"Y0";"YH";"S0";"ETA";"C1";"C2";"C3";"C4";
          "C5";"MT";"SM";"B1";"B2";"B3";"B4";"B5";"DIM";"SAT"]
         (CONJUNCTS th))) THEN
  REMOVE_THEN "S0" (X_CHOOSE_THEN `s0:T->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "SM" (X_CHOOSE_THEN `sM:M->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `kerT = ring_kernel(t,l) (y0:T->L)` THEN
  ABBREV_TAC
   `Ann = {a | a IN ring_carrier t /\
               !b. b IN kerT ==> ring_mul (t:T ring) a b = ring_0 t}` THEN
  ABBREV_TAC
   `PP = {m | m IN group_carrier G /\
              !a. a IN kerT ==> (smT:T->M->M) a m = group_id G}` THEN
  SUBGOAL_THEN `integral_domain (l:L ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `PID (l:L ring)` THEN SIMP_TAC[PID]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 l = ring_0 (l:L ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING; TRIVIAL_RING_10];
    ALL_TAC] THEN
  SUBGOAL_THEN `module l (G,\c. (smT:T->M->M) ((ht:L->T) c))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `t:T ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP o check (fun th ->
    concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
  SUBGOAL_THEN `(s0:T->bool) SUBSET ring_carrier t` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis l (algebra_module (l,t) (ht:L->T)) s0` THEN
    REWRITE_TAC[algebra_module; module_basis] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET o CONJUNCT1)
      THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`t:T ring`; `l:L ring`; `y0:T->L`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\ x IN ring_carrier t /\
          ring_mul t ((ht:L->T) c) x = ring_0 t
          ==> x = ring_0 t`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `ring_additive_group (t:T ring)`;
                   `\a x. ring_mul (t:T ring) ((ht:L->T) a) x`; `s0:T->bool`]
      MODULE_BASIS_TORSION_FREE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`]
          MODULE_ALGEBRA_MODULE) THEN
        ASM_REWRITE_TAC[algebra_module];
        UNDISCH_TAC `module_basis l (algebra_module (l,t) (ht:L->T)) s0` THEN
        REWRITE_TAC[algebra_module]];
      ALL_TAC] THEN
    REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING;
                RING_ADDITIVE_GROUP] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c m. c IN ring_carrier l /\ ~(c = ring_0 l) /\ m IN group_carrier G /\
          (smT:T->M->M) ((ht:L->T) c) m = group_id G
          ==> m = group_id G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `G:M group`;
                   `\c. (smT:T->M->M) ((ht:L->T) c)`; `sM:M->bool`]
      MODULE_BASIS_TORSION_FREE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `y0:T->L`]
    CONGRUENCE_IDEAL_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x0:T`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "X0K")
     (CONJUNCTS_THEN2 (LABEL_TAC "X0E")
       (CONJUNCTS_THEN2 (LABEL_TAC "ETAI") (LABEL_TAC "ANNX"))))))) THEN
  SUBGOAL_THEN
   `!b:T. b IN kerT ==> b IN ring_carrier t /\ (y0:T->L) b = ring_0 l`
  (LABEL_TAC "KT") THENL
   [EXPAND_TAC "kerT" THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "C4" (LABEL_TAC "C4" o
    (fun th -> EQ_MP (SYM(ISPEC (concl th) I_THM)) th)) THEN
  REMOVE_THEN "B4" (LABEL_TAC "B4" o
    (fun th -> EQ_MP (SYM(ISPEC (concl th) I_THM)) th)) THEN
  FIRST_X_ASSUM(LABEL_TAC "TFT" o
    (fun th -> EQ_MP (SYM(ISPEC (concl th) I_THM)) th) o
    check (fun th -> aconv (concl th)
     `!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\ x IN ring_carrier t /\
            ring_mul t ((ht:L->T) c) x = ring_0 t ==> x = ring_0 t`)) THEN
  FIRST_X_ASSUM(LABEL_TAC "TFM" o
    (fun th -> EQ_MP (SYM(ISPEC (concl th) I_THM)) th) o
    check (fun th -> aconv (concl th)
     `!c m. c IN ring_carrier l /\ ~(c = ring_0 l) /\ m IN group_carrier G /\
            (smT:T->M->M) ((ht:L->T) c) m = group_id G ==> m = group_id
              G`)) THEN
  SUBGOAL_THEN
   `!u:T. u IN ring_carrier t ==> ring_sub t u ((ht:L->T) (y0 u)) IN kerT`
  (LABEL_TAC "KD") THENL
   [EXPAND_TAC "kerT" THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
      (ASSUME `ring_homomorphism(t,l) (y0:T->L)`)] THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:T. u IN ring_carrier t
          ==> ring_mul t (ring_sub t u ((ht:L->T) (y0 u))) x0 = ring_0 t`
  (LABEL_TAC "XK") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`t:T ring`; `ring_sub t u ((ht:L->T) (y0 u))`; `x0:T`]
      RING_MUL_SYM) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "X0K" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "C1" (LABEL_TAC "C1F" o REWRITE_RULE[algebra_module; ring_module;
    module_homomorphism; group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
    FORALL_IN_IMAGE]) THEN
  USE_THEN "C2" (LABEL_TAC "C2F" o REWRITE_RULE[algebra_module; ring_module;
    module_homomorphism; group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
    FORALL_IN_IMAGE]) THEN
  USE_THEN "B1" (LABEL_TAC "B1F" o REWRITE_RULE[ring_module;
    module_homomorphism; group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
    FORALL_IN_IMAGE]) THEN
  USE_THEN "B2" (LABEL_TAC "B2F" o REWRITE_RULE[ring_module;
    module_homomorphism; group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
    FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `(Ct:T->T->L) (ring_1 t) x0 IN ring_carrier l` ASSUME_TAC THENL
   [USE_THEN "C1F" (fun th -> ASM_SIMP_TAC[th; RING_1]); ALL_TAC] THEN
  ABBREV_TAC `c1 = (Ct:T->T->L) (ring_1 t) x0` THEN
  SUBGOAL_THEN
   `!x x'. x IN ring_carrier t /\ x' IN ring_carrier t /\
           (!u. u IN ring_carrier t ==> (Ct:T->T->L) x u = Ct x' u)
           ==> x = x'`
  (LABEL_TAC "CU") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`t:T ring`; `x:T`; `x':T`] RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "C4" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
    ASM_SIMP_TAC[RING_SUB] THEN X_GEN_TAC `u:T` THEN DISCH_TAC THEN
    REWRITE_TAC[ring_sub] THEN
    USE_THEN "C2F" (fun th -> ASM_SIMP_TAC[th; RING_NEG]) THEN
    MATCH_MP_TAC RING_ADD_RNEG THEN USE_THEN "C2F" (fun th ->
      ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  REMOVE_THEN "CU" (LABEL_TAC "CU" o
    (fun th -> EQ_MP (SYM(ISPEC (concl th) I_THM)) th)) THEN
  SUBGOAL_THEN
   `!u:T. u IN ring_carrier t ==> (Ct:T->T->L) u x0 = ring_mul l (y0 u) c1`
  (LABEL_TAC "CX") THENL
   [X_GEN_TAC `u:T` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(Ct:T->T->L) u x0 = Ct (ring_1 t) (ring_mul t u x0)`
    SUBST1_TAC THENL
     [USE_THEN "C3" (ACCEPT_TAC o
        REWRITE_RULE[MATCH_MP RING_MUL_RID
          (ASSUME `(u:T) IN ring_carrier t`)] o
        C MP (CONJ (ASSUME `(u:T) IN ring_carrier t`)
               (CONJ (ISPEC `t:T ring` RING_1)
                     (ASSUME `(x0:T) IN ring_carrier t`))) o
        SPECL [`u:T`; `ring_1 t:T`; `x0:T`]);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul t u x0 = ring_mul t ((ht:L->T) (y0 u)) x0`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`t:T ring`; `u:T`; `(ht:L->T) ((y0:T->L) u)`; `x0:T`]
        (RING_RULE `!r u h x:A. ring_mul r (ring_sub r u h) x = ring_0 r
                                ==> ring_mul r u x = ring_mul r h x`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "C1F" (fun th -> ASM_SIMP_TAC[th; RING_1]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism l (algebra_module (l,t) (ht:L->T),ring_module l) y0`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_module; ring_module; module_homomorphism;
                group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
                   (ASSUME `ring_homomorphism(t,l) (y0:T->L)`);
                 MATCH_MP RING_HOMOMORPHISM_NEG
                   (ASSUME `ring_homomorphism(t,l) (y0:T->L)`);
                 MATCH_MP RING_HOMOMORPHISM_ADD
                   (ASSUME `ring_homomorphism(t,l) (y0:T->L)`);
                 MATCH_MP RING_HOMOMORPHISM_MUL
                   (ASSUME `ring_homomorphism(t,l) (y0:T->L)`)];
    ALL_TAC] THEN
  USE_THEN "C5" (MP_TAC o C MATCH_MP (ASSUME
   `module_homomorphism l (algebra_module (l,t) (ht:L->T),ring_module l) y0`))
  THEN DISCH_THEN(X_CHOOSE_THEN `t1:T` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!b:T. b IN kerT ==> ring_mul t t1 b = ring_0 t` ASSUME_TAC
  THENL
   [X_GEN_TAC `b:T` THEN DISCH_TAC THEN
    USE_THEN "KT" (STRIP_ASSUME_TAC o C MP (ASSUME `(b:T) IN kerT`) o
      SPEC `b:T`) THEN
    USE_THEN "C4" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    X_GEN_TAC `u:T` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(Ct:T->T->L) (ring_mul t t1 b) u = Ct t1 (ring_mul t b u)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`t:T ring`; `t1:T`; `b:T`] RING_MUL_SYM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "C3" (ACCEPT_TAC o
        C MP (CONJ (ASSUME `(b:T) IN ring_carrier t`)
               (CONJ (ASSUME `(t1:T) IN ring_carrier t`)
                     (ASSUME `(u:T) IN ring_carrier t`))) o
        SPECL [`b:T`; `t1:T`; `u:T`]);
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(t,l) (y0:T->L)`); RING_MUL_LZERO];
    ALL_TAC] THEN
  USE_THEN "ANNX" (MP_TAC o
    C MP (CONJ (ASSUME `(t1:T) IN ring_carrier t`)
               (ASSUME `!b:T. b IN kerT ==> ring_mul t t1 b = ring_0 t`)) o
    SPEC `t1:T`) THEN
  DISCH_THEN(X_CHOOSE_THEN `cq:L` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(Ct:T->T->L) x0 (ring_1 t) = c1` ASSUME_TAC THENL
   [EXPAND_TAC "c1" THEN
    USE_THEN "C3" (ACCEPT_TAC o
      REWRITE_RULE[MATCH_MP RING_MUL_RID
        (ASSUME `(x0:T) IN ring_carrier t`)] o
      C MP (CONJ (ASSUME `(x0:T) IN ring_carrier t`)
             (CONJ (ISPEC `t:T ring` RING_1) (ISPEC `t:T ring` RING_1))) o
      SPECL [`x0:T`; `ring_1 t:T`; `ring_1 t:T`]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l (c1:L)` (LABEL_TAC "C1U") THENL
   [REWRITE_TAC[ring_unit] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `cq:L` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `ring_mul l cq (c1:L)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(Ct:T->T->L) t1 (ring_1 t)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `t1:T`)) THEN
      USE_THEN "C2F" (fun th -> ASM_SIMP_TAC[th; RING_1]);
      ASM_SIMP_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(t,l) (y0:T->L)`)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:M. m IN group_carrier G ==> (smT:T->M->M) x0 m IN PP`
  (LABEL_TAC "XP") THENL
   [X_GEN_TAC `m:M` THEN DISCH_TAC THEN EXPAND_TAC "PP" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
        concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `a:T` THEN DISCH_TAC THEN
    USE_THEN "KT" (STRIP_ASSUME_TAC o C MP (ASSUME `(a:T) IN kerT`) o
      SPEC `a:T`) THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`a:T`; `x0:T`; `m:M`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`t:T ring`; `a:T`; `x0:T`] RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "X0K" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(a:T) IN kerT`)]) THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_0_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:M. p IN PP ==> ?m. m IN group_carrier G /\ (smT:T->M->M) x0 m = p`
  (LABEL_TAC "PX") THENL
   [SUBGOAL_THEN
     `(PP:M->bool) SUBSET {(smT:T->M->M) x0 m | m IN group_carrier G}`
    MP_TAC THENL
     [USE_THEN "SAT" SUBST1_TAC THEN REWRITE_TAC[module_ideal_product] THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[submodule; subgroup_of; SUBSET; FORALL_IN_GSPEC;
                    IN_ELIM_THM] THEN
        FIRST_ASSUM((fun th -> ASSUME_TAC(MATCH_MP MODULE_SMUL th) THEN
          ASSUME_TAC(MATCH_MP MODULE_SMUL_ID th) THEN
          ASSUME_TAC(MATCH_MP MODULE_SMUL_INV th) THEN
          ASSUME_TAC(MATCH_MP MODULE_SMUL_MUL th) THEN
          ASSUME_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) o check (fun th ->
          concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
        REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          EXISTS_TAC `group_id G:M` THEN ASM_SIMP_TAC[GROUP_ID];
          X_GEN_TAC `m:M` THEN DISCH_TAC THEN
          EXISTS_TAC `group_inv G m:M` THEN ASM_SIMP_TAC[GROUP_INV];
          REPEAT GEN_TAC THEN
          DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:M` STRIP_ASSUME_TAC)
            (X_CHOOSE_THEN `n:M` STRIP_ASSUME_TAC)) THEN
          EXISTS_TAC `group_mul G m n:M` THEN ASM_SIMP_TAC[GROUP_MUL];
          REPEAT GEN_TAC THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
            (X_CHOOSE_THEN `m:M` STRIP_ASSUME_TAC)) THEN
          EXISTS_TAC `(smT:T->M->M) a m` THEN ASM_SIMP_TAC[]];
        REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
        X_GEN_TAC `y:M` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a:T` (X_CHOOSE_THEN `n:M` STRIP_ASSUME_TAC))) THEN
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `y:M`)) THEN
        UNDISCH_TAC `(a:T) IN Ann` THEN EXPAND_TAC "Ann" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        USE_THEN "ANNX" (MP_TAC o C MP (CONJ (ASSUME `(a:T) IN ring_carrier t`)
          (ASSUME `!b:T. b IN kerT ==> ring_mul t a b = ring_0 t`)) o
          SPEC `a:T`) THEN
        DISCH_THEN(X_CHOOSE_THEN `c:L` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `(smT:T->M->M) ((ht:L->T) c) n` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
            concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `a:T`)) THEN
        MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
          MODULE_MUL_SMUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`(ht:L->T) c`; `x0:T`; `n:M`]) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
          MODULE_SMUL_SMUL_SYM) THEN
        ASM_SIMP_TAC[]];
      SET_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "SAT" (LABEL_TAC "SAT" o
    (fun th -> EQ_MP (SYM(ISPEC (concl th) I_THM)) th)) THEN
  SUBGOAL_THEN `submodule t (G,(smT:T->M->M)) PP` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`; `kerT:T->bool`]
      SUBMODULE_TORSION_BY_SET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[SUBSET] THEN USE_THEN "KT" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule l (G,\c. (smT:T->M->M) ((ht:L->T) c)) PP`
  ASSUME_TAC THENL
   [UNDISCH_TAC `submodule t (G,(smT:T->M->M)) PP` THEN
    REWRITE_TAC[submodule] THEN SIMP_TAC[] THEN
    STRIP_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:M group`; `\c. (smT:T->M->M) ((ht:L->T) c)`;
                 `sM:M->bool`; `PP:M->bool`] PID_SUBMODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bP:M->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:L ring`; `G:M group`; `\c. (smT:T->M->M) ((ht:L->T) c)`;
                 `PP:M->bool`; `bP:M->bool`] MODULE_BASIS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `CARD (sM:M->bool) <= CARD (bP:M->bool) * CARD (s0:T->bool)`
  (LABEL_TAC "DIMN") THENL
   [MP_TAC(ISPECL [`l:L ring`; `(G:M group,\c. (smT:T->M->M) ((ht:L->T) c))`;
                   `sM:M->bool`] MODULE_DIMENSION_FINITE_BASIS) THEN
    MP_TAC(ISPECL [`l:L ring`;
      `(subgroup_generated (G:M group) PP,\c. (smT:T->M->M) ((ht:L->T) c))`;
      `bP:M->bool`] MODULE_DIMENSION_FINITE_BASIS) THEN
    MP_TAC(ISPECL [`l:L ring`; `algebra_module (l,t) (ht:L->T)`;
                   `s0:T->bool`] MODULE_DIMENSION_FINITE_BASIS) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_SUBMODULE] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?mm:M->M. !p. p IN bP
                  ==> mm p IN group_carrier G /\ (smT:T->M->M) x0 (mm p) = p`
  (X_CHOOSE_THEN `mm:M->M` (LABEL_TAC "MM")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `p:M` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    USE_THEN "PX" MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:M. n IN group_carrier G
          ==> module_homomorphism l
               (algebra_module (l,t) (ht:L->T),
                (G,\c. (smT:T->M->M) (ht c))) (\u. smT u n)`
  (LABEL_TAC "SL") THENL
   [X_GEN_TAC `n:M` THEN DISCH_TAC THEN
    REWRITE_TAC[algebra_module; module_homomorphism; group_homomorphism;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`] MODULE_SMUL) THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`] MODULE_0_SMUL) THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_NEG_SMUL) THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_ADD_SMUL) THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (f:M->M). n IN group_carrier G /\
                 (!q. q IN bP ==> f q IN group_carrier G)
                 ==> (Bm:M->M->L) (group_sum G bP f) n =
                     ring_sum l bP (\q. Bm (f q) n)`
  (LABEL_TAC "BSUM") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:M group`; `ring_additive_group (l:L ring)`;
                   `\m:M. (Bm:M->M->L) m n`; `bP:M->bool`; `f:M->M`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; FINITE_RESTRICT;
                 GROUP_SUM_RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [USE_THEN "B2" (MP_TAC o C MP (ASSUME `(n:M) IN group_carrier G`) o
        SPEC `n:M`) THEN
      REWRITE_TAC[ring_module] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP
              MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM);
      REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u (gh:M->T). u IN ring_carrier t /\
                 (!q. q IN bP ==> gh q IN ring_carrier t)
                 ==> (Ct:T->T->L) (ring_sum t bP gh) u =
                     ring_sum l bP (\q. Ct (gh q) u)`
  (LABEL_TAC "CSUM") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_additive_group (t:T ring)`;
                   `ring_additive_group (l:L ring)`;
                   `\x:T. (Ct:T->T->L) x u`; `bP:M->bool`; `gh:M->T`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; FINITE_RESTRICT;
                 GROUP_SUM_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [USE_THEN "C2" (MP_TAC o C MP (ASSUME `(u:T) IN ring_carrier t`) o
        SPEC `u:T`) THEN
      REWRITE_TAC[ring_module; algebra_module] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP
              MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM);
      REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?AA:M->M->T. !m p. m IN group_carrier G /\ p IN (bP:M->bool)
        ==> AA m p IN ring_carrier t /\
            !u. u IN ring_carrier t
                ==> (Ct:T->T->L) (AA m p) u =
                    (Bm:M->M->L) m ((smT:T->M->M) u ((mm:M->M) p))`
  (X_CHOOSE_THEN `AA:M->M->T` (LABEL_TAC "AA")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN MAP_EVERY X_GEN_TAC [`m:M`; `p:M`] THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN STRIP_TAC THEN
    USE_THEN "C5" (MP_TAC o SPEC
     `(Bm:M->M->L) m o (\u:T. (smT:T->M->M) u ((mm:M->M) p))`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(G:M group,\c. (smT:T->M->M) ((ht:L->T) c))` THEN
      CONJ_TAC THENL
       [USE_THEN "SL" MATCH_MP_TAC THEN USE_THEN "MM" (fun th ->
          ASM_SIMP_TAC[th]);
        USE_THEN "B1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[o_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a m p. a IN ring_carrier t /\ m IN group_carrier G /\ p IN bP
            ==> (AA:M->M->T) ((smT:T->M->M) a m) p = ring_mul t a (AA m p)`
  (LABEL_TAC "AAL") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(smT:T->M->M) a m IN group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
        concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "CU" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
    USE_THEN "AA" (fun th -> ASM_SIMP_TAC[th; RING_MUL]) THEN
    X_GEN_TAC `u:T` THEN DISCH_TAC THEN
    USE_THEN "MM" (MP_TAC o C MP (ASSUME `(p:M) IN bP`) o SPEC `p:M`) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_MUL_SMUL) THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`] MODULE_SMUL) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m1 m2 p. m1 IN group_carrier G /\ m2 IN group_carrier G /\ p IN bP
              ==> (AA:M->M->T) (group_mul G m1 m2) p =
                  ring_add t (AA m1 p) (AA m2 p)`
  (LABEL_TAC "AAD") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "CU" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
    USE_THEN "AA" (fun th -> ASM_SIMP_TAC[th; RING_ADD; GROUP_MUL]) THEN
    X_GEN_TAC `u:T` THEN DISCH_TAC THEN
    USE_THEN "MM" (MP_TAC o C MP (ASSUME `(p:M) IN bP`) o SPEC `p:M`) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`] MODULE_SMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    USE_THEN "C2F" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "AA" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "B2F" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN bP ==> (AA:M->M->T) (group_id G) p = ring_0 t`
  (LABEL_TAC "AA0") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "CU" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
    USE_THEN "AA" (fun th -> ASM_SIMP_TAC[th; RING_0; GROUP_ID]) THEN
    X_GEN_TAC `u:T` THEN DISCH_TAC THEN
    USE_THEN "MM" (MP_TAC o C MP (ASSUME `(p:M) IN bP`) o SPEC `p:M`) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`] MODULE_SMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    USE_THEN "C2F" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "B2F" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v p. (!q:M. q IN bP ==> v q IN ring_carrier t) /\ p IN bP
          ==> (AA:M->M->T) (group_sum G bP (\q. (smT:T->M->M) (v q) (mm q))) p
            =
              ring_sum t bP (\q. ring_mul t (v q) (AA (mm q) p))`
  (LABEL_TAC "AAS") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!q:M. q IN bP ==> (smT:T->M->M) (v q) (mm q) IN group_carrier G`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
        concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
      USE_THEN "MM" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q:M. q IN bP ==> (AA:M->M->T) (mm q) p IN ring_carrier t`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "AA" (fun th ->
        USE_THEN "MM" (fun mm -> ASM_SIMP_TAC[th; mm]));
      ALL_TAC] THEN
    USE_THEN "CU" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
    USE_THEN "AA" (fun th -> ASM_SIMP_TAC[th; GROUP_SUM; RING_SUM]) THEN
    X_GEN_TAC `u:T` THEN DISCH_TAC THEN
    USE_THEN "MM" (MP_TAC o C MP (ASSUME `(p:M) IN bP`) o SPEC `p:M`) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(smT:T->M->M) u (mm(p:M)) IN group_carrier G` ASSUME_TAC
    THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
        concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "BSUM" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "CSUM" (fun th -> ASM_SIMP_TAC[th; RING_MUL]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:M` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "MM" (MP_TAC o C MP (ASSUME `(q:M) IN bP`) o SPEC `q:M`) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    USE_THEN "AA" (fun th -> ASM_SIMP_TAC[th; RING_MUL]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p IN bP /\ q IN bP
          ==> ring_mul l ((y0:T->L) ((AA:M->M->T) (mm q) p)) c1 =
              (Bm:M->M->L) q (mm p)`
  (LABEL_TAC "RED") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "MM" (STRIP_ASSUME_TAC o C MP (ASSUME `(p:M) IN bP`) o
      SPEC `p:M`) THEN
    USE_THEN "MM" (STRIP_ASSUME_TAC o C MP (ASSUME `(q:M) IN bP`) o
      SPEC `q:M`) THEN
    SUBGOAL_THEN `(AA:M->M->T) (mm(q:M)) p IN ring_carrier t` ASSUME_TAC THENL
     [USE_THEN "AA" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(Ct:T->T->L) ((AA:M->M->T) (mm(q:M)) p) x0` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "CX" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(Bm:M->M->L) (mm(q:M)) ((smT:T->M->M) x0 (mm(p:M)))` THEN
    CONJ_TAC THENL
     [USE_THEN "AA" (fun th -> MP_TAC(SPEC `x0:T` (CONJUNCT2(MP
        (SPECL [`mm(q:M):M`; `p:M`] th)
        (CONJ (ASSUME `(mm:M->M) q IN group_carrier G`)
              (ASSUME `(p:M) IN bP`)))))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "B3" (fun th -> MP_TAC(MP
      (SPECL [`x0:T`; `mm(q:M):M`; `mm(p:M):M`] th)
      (CONJ (ASSUME `(x0:T) IN ring_carrier t`)
            (CONJ (ASSUME `(mm:M->M) q IN group_carrier G`)
                  (ASSUME `(mm:M->M) p IN group_carrier G`))))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism l
      ((G,\c. (smT:T->M->M) ((ht:L->T) c)),
       (subgroup_generated G PP,\c. smT (ht c))) (smT x0)`
  (LABEL_TAC "XH") THENL
   [MP_TAC(ISPECL [`l:L ring`; `(G:M group,\c. (smT:T->M->M) ((ht:L->T) c))`;
                   `(G:M group,\c. (smT:T->M->M) ((ht:L->T) c))`;
                   `PP:M->bool`; `(smT:T->M->M) x0`]
      MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
      EXISTS_TAC `t:T ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN USE_THEN "XP" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(PP:M->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:M. p IN bP
          ==> group_sum (subgroup_generated G PP) bP
                (\b. (smT:T->M->M) ((ht:L->T)
                       (if b = p then ring_1 l else ring_0 l)) b) = p`
  (LABEL_TAC "PSUM") THENL
   [X_GEN_TAC `p:M` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!b:M. b IN bP ==> b IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:M group`; `PP:M->bool`; `bP:M->bool`;
      `\b:M. (smT:T->M->M) ((ht:L->T)
               (if b = p then ring_1 l else ring_0 l)) b`]
      GROUP_SUM_SUBGROUP_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:M` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      UNDISCH_TAC `submodule t (G,(smT:T->M->M)) PP` THEN
      REWRITE_TAC[submodule] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      CONJ_TAC THENL [COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1];
                      ASM SET_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G {p:M}
        (\b:M. (smT:T->M->M) ((ht:L->T)
                 (if b = p then ring_1 l else ring_0 l)) b)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `b:M` THEN REWRITE_TAC[IN_SING] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism(l,t) (ht:L->T)`)] THEN
      MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
        MODULE_0_SMUL) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[GROUP_SUM_SING] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(l,t) (ht:L->T)`)] THEN
      MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
        MODULE_1_SMUL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?nn:M->M. !q. q IN bP
        ==> nn q IN PP /\
            !p. p IN bP
                ==> (Bm:M->M->L) (nn q) (mm p) =
                    if p = q then ring_1 l else ring_0 l`
  (X_CHOOSE_THEN `nn:M->M` (LABEL_TAC "NN")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `q:M` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `subgroup_generated G (PP:M->bool)`;
                   `\c. (smT:T->M->M) ((ht:L->T) c)`; `bP:M->bool`; `q:M`]
      MODULE_BASIS_COORDINATE_FUNCTIONAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_SUBMODULE]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `lam:M->L` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "LQ"))) THEN
    SUBGOAL_THEN `!p:M. p IN bP ==> (lam:M->L) p =
                         if p = q then ring_1 l else ring_0 l`
    (LABEL_TAC "LP") THENL
     [X_GEN_TAC `p:M` THEN DISCH_TAC THEN
      USE_THEN "LQ" (MP_TAC o SPEC
        `\b:M. if b = p then ring_1 l else ring_0 (l:L ring)`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[RING_0; RING_1];
        ALL_TAC] THEN
      USE_THEN "PSUM" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(p:M) IN bP`)]) THEN
      DISCH_THEN SUBST1_TAC THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism l ((G,\c. (smT:T->M->M) ((ht:L->T) c)),ring_module l)
        ((lam:M->L) o smT x0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `(subgroup_generated G (PP:M->bool),\c. (smT:T->M->M) ((ht:L->T) c))`
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "B5" (MP_TAC o C MATCH_MP (ASSUME
     `module_homomorphism l ((G,\c. (smT:T->M->M) ((ht:L->T) c)),ring_module l)
        ((lam:M->L) o smT x0)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:M` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `n:M` THEN CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `p:M` THEN DISCH_TAC THEN
      USE_THEN "MM" (STRIP_ASSUME_TAC o C MP (ASSUME `(p:M) IN bP`) o
        SPEC `p:M`) THEN
      ASM_SIMP_TAC[o_THM]] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `PP:M->bool` &&
                       is_comb(lhs(concl th)) &&
                       fst(dest_const(rator(lhs(concl th)))) = "GSPEC")) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:T` THEN DISCH_TAC THEN
    USE_THEN "KT" (STRIP_ASSUME_TAC o C MP (ASSUME `(a:T) IN kerT`) o
      SPEC `a:T`) THEN
    SUBGOAL_THEN `(smT:T->M->M) a n IN group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
        concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "B4" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n':M` THEN DISCH_TAC THEN
    USE_THEN "B3" (fun th -> REWRITE_TAC[MP
      (SPECL [`a:T`; `n:M`; `n':M`] th)
      (CONJ (ASSUME `(a:T) IN ring_carrier t`)
            (CONJ (ASSUME `(n:M) IN group_carrier G`)
                  (ASSUME `(n':M) IN group_carrier G`)))]) THEN
    SUBGOAL_THEN `(smT:T->M->M) a n' IN group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
        concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[o_THM] THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`x0:T`; `a:T`; `n':M`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "X0K" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(a:T) IN kerT`)]) THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_0_SMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `module_homomorphism l
      ((subgroup_generated G (PP:M->bool),\c. (smT:T->M->M) ((ht:L->T) c)),
       ring_module l) (lam:M->L)` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; ring_module;
                SUBGROUP_GENERATED; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?aq:M->M->L. !q. q IN bP
       ==> (!b. b IN bP ==> aq q b IN ring_carrier l) /\
           (nn:M->M) q =
           group_sum G bP (\b. (smT:T->M->M) ((ht:L->T) (aq q b)) b)`
  (X_CHOOSE_THEN `aq:M->M->L` (LABEL_TAC "AAQ")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `q:M` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    USE_THEN "NN" (STRIP_ASSUME_TAC o C MP (ASSUME `(q:M) IN bP`) o
      SPEC `q:M`) THEN
    MP_TAC(ISPECL [`l:L ring`;
      `(subgroup_generated G (PP:M->bool),\c. (smT:T->M->M) ((ht:L->T) c))`;
      `bP:M->bool`; `(nn:M->M) q`] MODULE_BASIS_COORDINATES) THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE; FST; SND;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:M->L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:M->L` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:M` THEN DISCH_TAC THEN
    UNDISCH_TAC `submodule t (G,(smT:T->M->M)) PP` THEN
    REWRITE_TAC[submodule] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p IN bP /\ q IN bP
          ==> ring_sum l bP (\b. ring_mul l ((Bm:M->M->L) b (mm p)) (aq q b)) =
              if p = q then ring_1 l else ring_0 l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "NN" (MP_TAC o SPEC `p:M` o CONJUNCT2 o
      C MP (ASSUME `(q:M) IN bP`) o SPEC `q:M`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "AAQ" (STRIP_ASSUME_TAC o C MP (ASSUME `(q:M) IN bP`) o
      SPEC `q:M`) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(nn:M->M) q`)) THEN
    USE_THEN "MM" (STRIP_ASSUME_TAC o C MP (ASSUME `(p:M) IN bP`) o
      SPEC `p:M`) THEN
    SUBGOAL_THEN `!b:M. b IN bP ==> b IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    USE_THEN "BSUM" (fun th -> MP_TAC(ISPECL [`mm(p:M):M`;
      `\b:M. (smT:T->M->M) ((ht:L->T) ((aq:M->M->L) q b)) b`] th)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
        concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:M` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "B2F" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC RING_MUL_SYM THEN USE_THEN "B1F" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit l (ring_det l (bP:M->bool) (\p q. (Bm:M->M->L) q ((mm:M->M) p)))`
  (LABEL_TAC "GU") THENL
   [SUBGOAL_THEN `!b:M. b IN bP ==> b IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `bP:M->bool`;
                   `\(p:M) (b:M). (Bm:M->M->L) b ((mm:M->M) p)`;
                   `\(b:M) (q:M). (aq:M->M->L) q b`] RING_DET_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [USE_THEN "B1F" (fun th -> USE_THEN "MM" (fun mm ->
          ASM_SIMP_TAC[th; mm]));
        USE_THEN "AAQ" (fun th -> ASM_SIMP_TAC[th])];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_det l bP (\i j. ring_sum l bP
        (\k. ring_mul l ((Bm:M->M->L) k ((mm:M->M) i)) ((aq:M->M->L) j k))) =
      ring_1 l`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_det l (bP:M->bool)
          (\i j. if i = j then ring_1 l else ring_0 (l:L ring))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_DET_EQ THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[RING_DET_I]];
      ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[ring_unit; RING_DET] THEN
    EXISTS_TAC `ring_det l (bP:M->bool) (\(b:M) (q:M). (aq:M->M->L) q b)` THEN
    ASM_REWRITE_TAC[RING_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q:M. p IN bP /\ q IN bP ==> (AA:M->M->T) (mm q) p IN ring_carrier t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "AA" (fun th ->
      USE_THEN "MM" (fun mm -> ASM_SIMP_TAC[th; mm]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit t (ring_det t (bP:M->bool) (\p q. (AA:M->M->T) (mm q) p))`
  (LABEL_TAC "GMU") THENL
   [MATCH_MP_TAC LOCAL_RING_UNIT_RETRACTION THEN
    MAP_EVERY EXISTS_TAC [`l:L ring`; `ht:L->T`; `y0:T->L`] THEN
    ASM_REWRITE_TAC[RING_DET] THEN
    MP_TAC(ISPECL [`t:T ring`; `l:L ring`; `y0:T->L`; `bP:M->bool`;
                   `\(p:M) (q:M). (AA:M->M->T) ((mm:M->M) q) p`]
      RING_DET_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_det l (bP:M->bool)
        (\p q. (y0:T->L) ((AA:M->M->T) ((mm:M->M) q) p)) =
      ring_det l bP
        (\p q. ring_mul l (ring_inv l c1) ((Bm:M->M->L) q (mm p)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_DET_EQ THEN MAP_EVERY X_GEN_TAC [`p:M`; `q:M`] THEN
      STRIP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "RED" (fun th -> REWRITE_TAC[GSYM(MP (SPECL [`p:M`; `q:M`] th)
        (CONJ (ASSUME `(p:M) IN bP`) (ASSUME `(q:M) IN bP`)))]) THEN
      SUBGOAL_THEN `(y0:T->L) ((AA:M->M->T) ((mm:M->M) q) p) IN ring_carrier l`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:L ring`; `ring_inv l (c1:L)`;
        `(y0:T->L) ((AA:M->M->T) ((mm:M->M) q) p)`; `c1:L`]
        (RING_RULE `!r a y c:A. ring_mul r a (ring_mul r y c) =
                                ring_mul r y (ring_mul r a c)`)) THEN
      USE_THEN "C1U" (fun th -> ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; th;
                                             RING_MUL_RID]);
      ALL_TAC] THEN
    SUBGOAL_THEN `!b:M. b IN bP ==> b IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `bP:M->bool`;
                   `\(p:M) (q:M). (Bm:M->M->L) q ((mm:M->M) p)`;
                   `ring_inv l (c1:L)`] RING_DET_CMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV] THEN REPEAT STRIP_TAC THEN
      USE_THEN "B1F" (fun th -> USE_THEN "MM" (fun mm ->
        ASM_SIMP_TAC[th; mm]));
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_UNIT_MUL THEN
    USE_THEN "GU" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_UNIT_POW THEN MATCH_MP_TAC RING_UNIT_INV THEN
    USE_THEN "C1U" ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `di = ring_inv t
     (ring_det t (bP:M->bool) (\p q. (AA:M->M->T) ((mm:M->M) q) p))`
  THEN
  ABBREV_TAC
   `cf = ring_cofactor t (bP:M->bool) (\p q. (AA:M->M->T) ((mm:M->M) q) p)`
     THEN
  SUBGOAL_THEN `(di:T) IN ring_carrier t /\ !p k:M. (cf:M->M->T) p k IN
    ring_carrier t`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "di" THEN EXPAND_TAC "cf" THEN
    REWRITE_TAC[RING_COFACTOR] THEN MATCH_MP_TAC RING_INV THEN
    REWRITE_TAC[RING_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k q:M. k IN bP /\ q IN bP
          ==> ring_sum t bP
                (\p. ring_mul t (ring_mul t di ((cf:M->M->T) p k))
                                ((AA:M->M->T) ((mm:M->M) q) p)) =
              if k = q then ring_1 t else ring_0 t`
  (LABEL_TAC "GL") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul t di (ring_sum t (bP:M->bool)
        (\p. ring_mul t ((cf:M->M->T) p k) ((AA:M->M->T) ((mm:M->M) q) p))
            )` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`t:T ring`;
        `\p:M. ring_mul t ((cf:M->M->T) p k) ((AA:M->M->T) ((mm:M->M) q) p)`;
        `di:T`; `bP:M->bool`] RING_SUM_LMUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)]
        THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:M` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC
        THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`t:T ring`; `bP:M->bool`;
                   `\(p:M) (q:M). (AA:M->M->T) ((mm:M->M) q) p`;
                   `k:M`; `q:M`] RING_DET_ADJUGATE_COLUMNS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    EXPAND_TAC "di" THEN MATCH_MP_TAC RING_MUL_LINV THEN
    USE_THEN "GMU" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p k:M. p IN bP /\ k IN bP
          ==> ring_sum t bP
                (\q. ring_mul t ((AA:M->M->T) ((mm:M->M) q) p)
                                (ring_mul t di ((cf:M->M->T) k q))) =
              if p = k then ring_1 t else ring_0 t`
  (LABEL_TAC "GR") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul t di (ring_sum t (bP:M->bool)
        (\q. ring_mul t ((AA:M->M->T) ((mm:M->M) q) p) ((cf:M->M->T) k q))
            )` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`t:T ring`;
        `\q:M. ring_mul t ((AA:M->M->T) ((mm:M->M) q) p) ((cf:M->M->T) k q)`;
        `di:T`; `bP:M->bool`] RING_SUM_LMUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)]
        THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:M` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`t:T ring`; `(AA:M->M->T) ((mm:M->M) q) p`; `di:T`;
                     `(cf:M->M->T) k q`]
        (RING_RULE `!r x d y:A. ring_mul r x (ring_mul r d y) =
                                ring_mul r d (ring_mul r x y)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`t:T ring`; `bP:M->bool`;
                   `\(p:M) (q:M). (AA:M->M->T) ((mm:M->M) q) p`;
                   `p:M`; `k:M`] RING_DET_ADJUGATE_ROWS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    EXPAND_TAC "di" THEN MATCH_MP_TAC RING_MUL_LINV THEN
    USE_THEN "GMU" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!q:M. q IN bP ==> (mm:M->M) q IN group_carrier G` ASSUME_TAC
  THENL [USE_THEN "MM" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!v w. (!q:M. q IN bP ==> v q IN ring_carrier t /\ w q IN ring_carrier t)
          ==> group_mul G (group_sum G bP (\q. (smT:T->M->M) (v q) (mm q)))
                          (group_sum G bP (\q. smT (w q) (mm q))) =
              group_sum G bP (\q. smT (ring_add t (v q) (w q)) (mm q))`
  (LABEL_TAC "EADD") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:M group`; `bP:M->bool`;
                   `\q:M. (smT:T->M->M) (v q) (mm q)`;
                   `\q:M. (smT:T->M->M) (w q) (mm q)`]
                     ABELIAN_GROUP_SUM_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
        concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:M` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_ADD_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. (!q:M. q IN bP ==> v q IN ring_carrier t)
        ==> group_inv G (group_sum G bP (\q. (smT:T->M->M) (v q) (mm q))) =
            group_sum G bP (\q. smT (ring_neg t (v q)) (mm q))`
  (LABEL_TAC "ENEG") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:M group`; `bP:M->bool`;
                   `\q:M. (smT:T->M->M) (v q) (mm q)`]
                     ABELIAN_GROUP_SUM_INV) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
        concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:M` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_NEG_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a v. a IN ring_carrier t /\ (!q:M. q IN bP ==> v q IN ring_carrier t)
          ==> (smT:T->M->M) a (group_sum G bP (\q. smT (v q) (mm q))) =
              group_sum G bP (\q. smT (ring_mul t a (v q)) (mm q))`
  (LABEL_TAC "ESC") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:M group`; `G:M group`; `(smT:T->M->M) a`; `bP:M->bool`;
                   `\q:M. (smT:T->M->M) (v q) (mm q)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
        EXISTS_TAC `t:T ring` THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
          concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:M` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G bP (\q:M. (smT:T->M->M) (ring_0 t) (mm q)) = group_id G`
  (LABEL_TAC "EID") THENL
   [TRANS_TAC EQ_TRANS `group_sum (G:M group) (bP:M->bool)
    (\q:M. group_id G)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[GROUP_SUM_ID]] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:M` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_0_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p b. p IN bP /\ b IN ring_carrier t
          ==> group_sum G bP
                (\q:M. (smT:T->M->M) (if q = p then b else ring_0 t) (mm q)) =
              smT b (mm p)`
  (LABEL_TAC "EPT") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum G {p:M}
        (\q:M. (smT:T->M->M) (if q = p then b else ring_0 t) (mm q))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `q:M` THEN REWRITE_TAC[IN_SING] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
        MODULE_0_SMUL) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[GROUP_SUM_SING] THEN
      FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]) o
        check (fun th -> concl th = `module t (G:M group,(smT:T->M->M))`))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. (!q:M. q IN bP ==> v q IN ring_carrier t) /\
        (!p. p IN bP
             ==> (AA:M->M->T)
                   (group_sum G bP (\q. (smT:T->M->M) (v q) (mm q))) p =
                 ring_0 t)
        ==> !k. k IN bP ==> v k = ring_0 t`
  (LABEL_TAC "FAMA") THENL
   [GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:M` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!p:M. p IN bP
            ==> ring_sum t bP (\q:M. ring_mul t (v q) ((AA:M->M->T) (mm q) p))
              =
                ring_0 t`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "AAS" (fun th -> REWRITE_TAC[GSYM(MP (SPECL [`v:M->T`; `p:M`]
        th)
        (CONJ (ASSUME `!q:M. q IN bP ==> (v:M->T) q IN ring_carrier t`)
              (ASSUME `(p:M) IN bP`)))]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum t bP (\p:M. ring_mul t (ring_mul t di ((cf:M->M->T) p k))
        (ring_sum t bP (\q:M. ring_mul t (v q) ((AA:M->M->T) (mm q) p))))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `p:M` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL]] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum t bP (\q:M. ring_mul t (v q)
        (ring_sum t bP (\p:M. ring_mul t (ring_mul t di ((cf:M->M->T) p k))
                                         ((AA:M->M->T) (mm q) p))))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum t bP (\q:M. if k = q then (v:M->T) q else ring_0 t)` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUM_DELTA_GEN]; ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:M` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "GL" (fun th -> ASM_SIMP_TAC[th]) THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`t:T ring`;
      `\(q:M) (p:M). ring_mul t ((v:M->T) q)
         (ring_mul t (ring_mul t di ((cf:M->M->T) p k))
                     ((AA:M->M->T) ((mm:M->M) q) p))`;
      `bP:M->bool`; `bP:M->bool`] RING_SUM_SWAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; REWRITE_TAC[] THEN DISCH_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum t bP (\q:M. ring_sum t bP (\p:M. ring_mul t ((v:M->T) q)
         (ring_mul t (ring_mul t di ((cf:M->M->T) p k))
                     ((AA:M->M->T) ((mm:M->M) q) p))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:M` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:M` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum t bP (\q:M. ring_mul t (ring_mul t di ((cf:M->M->T) p k))
         (ring_mul t ((v:M->T) q) ((AA:M->M->T) ((mm:M->M) q) p)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:M` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`t:T ring`; `(v:M->T) q`;
                     `ring_mul t di ((cf:M->M->T) p k)`;
                     `(AA:M->M->T) ((mm:M->M) q) p`]
        (RING_RULE `!r x gh a:A. ring_mul r x (ring_mul r gh a) =
                                ring_mul r gh (ring_mul r x a)`)) THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  REMOVE_THEN "FAMA" (LABEL_TAC "FAMA" o
    (fun th -> EQ_MP (SYM(ISPEC (concl th) I_THM)) th)) THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier G
        ==> !q:M. q IN bP
                  ==> ring_sum t bP (\p:M. ring_mul t
                        (ring_mul t di ((cf:M->M->T) p q))
                        ((AA:M->M->T) m p)) IN ring_carrier t`
  (LABEL_TAC "RRC") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier G
        ==> !p. p IN bP
                ==> (AA:M->M->T)
                      (group_sum G bP (\q:M. (smT:T->M->M)
                         (ring_sum t bP (\p':M. ring_mul t
                            (ring_mul t di ((cf:M->M->T) p' q))
                            (AA m p'))) (mm q))) p =
                    AA m p`
  (LABEL_TAC "RES") THENL
   [X_GEN_TAC `m:M` THEN DISCH_TAC THEN X_GEN_TAC `p:M` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!p':M. p' IN bP ==> (AA:M->M->T) m p' IN ring_carrier t`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "AA" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "AAS" (fun th -> MP_TAC(SPECL
      [`\q:M. ring_sum t bP (\p':M. ring_mul t
          (ring_mul t di ((cf:M->M->T) p' q)) ((AA:M->M->T) m p'))`;
       `p:M`] th)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM];
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum t bP (\q:M. ring_sum t bP (\p':M.
        ring_mul t (ring_mul t (ring_mul t di ((cf:M->M->T) p' q))
                               ((AA:M->M->T) m p'))
                   ((AA:M->M->T) ((mm:M->M) q) p)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:M` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`t:T ring`;
      `\(q:M) (p':M). ring_mul t (ring_mul t (ring_mul t di ((cf:M->M->T) p'
        q))
                                             ((AA:M->M->T) m p'))
                                 ((AA:M->M->T) ((mm:M->M) q) p)`;
      `bP:M->bool`; `bP:M->bool`] RING_SUM_SWAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum t bP (\p':M. if p = p' then (AA:M->M->T) m p' else ring_0 t)`
    THEN CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_SUM_DELTA_GEN]] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p':M` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul t ((AA:M->M->T) m p')
        (ring_sum t bP (\q:M. ring_mul t ((AA:M->M->T) ((mm:M->M) q) p)
                                         (ring_mul t di ((cf:M->M->T) p' q))))`
    THEN CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum t bP (\q:M. ring_mul t ((AA:M->M->T) m p')
          (ring_mul t ((AA:M->M->T) ((mm:M->M) q) p)
                      (ring_mul t di ((cf:M->M->T) p' q))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:M` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`t:T ring`; `ring_mul t di ((cf:M->M->T) p' q)`;
                       `(AA:M->M->T) m p'`; `(AA:M->M->T) ((mm:M->M) q) p`]
          (RING_RULE `!r gh x a:A. ring_mul r (ring_mul r gh x) a =
                                  ring_mul r x (ring_mul r a gh)`)) THEN
        ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL]];
      USE_THEN "GR" (fun th -> ASM_SIMP_TAC[th]) THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]];
    ALL_TAC] THEN
  ABBREV_TAC
   `EE = IMAGE (\z:M#T. (smT:T->M->M) (SND z) (mm (FST z))) (bP CROSS s0)` THEN
  ABBREV_TAC `U = module_span l (G,\c. (smT:T->M->M) ((ht:L->T) c)) EE` THEN
  SUBGOAL_THEN `submodule l (G,\c. (smT:T->M->M) ((ht:L->T) c)) U` ASSUME_TAC
  THENL
   [EXPAND_TAC "U" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(EE:M->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "EE" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                                      IN_CROSS; FST; SND] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
      concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:M->bool) subgroup_of G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `G:M group`;
                   `\c. (smT:T->M->M) ((ht:L->T) c)`; `U:M->bool`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b:T. b IN s0 ==> b IN ring_carrier t` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. (!q:M. q IN bP ==> v q IN ring_carrier t)
        ==> group_sum G bP (\q. (smT:T->M->M) (v q) (mm q)) IN U`
  (LABEL_TAC "EU") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_SUM THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `q:M` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `algebra_module (l,t) (ht:L->T)`; `s0:T->bool`;
                   `(v:M->T) q`] MODULE_BASIS_COORDINATES) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 GROUP_SUM_RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:T->L` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(v:M->T) q`)) THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`; `s0:T->bool`;
                   `\b:T. ring_mul t ((ht:L->T) (c b)) b`; `(mm:M->M) q`]
      MODULE_RING_SUM_SMUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `b:T` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`t:T ring`; `G:M group`; `smT:T->M->M`]
      MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(ht:L->T) (c(b:T))`; `b:T`; `(mm:M->M) q`])
      THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `submodule l (G,\c. (smT:T->M->M) ((ht:L->T) c)) U` THEN
    REWRITE_TAC[submodule] THEN
    DISCH_THEN(MP_TAC o SPECL [`(c:T->L) b`; `(smT:T->M->M) b (mm(q:M))`] o
      CONJUNCT2) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    EXPAND_TAC "U" THEN MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "EE" THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FST; SND] THEN
    MAP_EVERY EXISTS_TAC [`q:M`; `b:T`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:M. x IN U
          ==> ?v. (!q:M. q IN bP ==> v q IN ring_carrier t) /\
                  x = group_sum G bP (\q. (smT:T->M->M) (v q) (mm q))`
  (LABEL_TAC "UE") THENL
   [SUBGOAL_THEN
     `(U:M->bool) SUBSET
      {group_sum G bP (\q:M. (smT:T->M->M) (v q) (mm q)) | v |
       !q. q IN bP ==> v q IN ring_carrier t}`
    MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    EXPAND_TAC "U" THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[submodule; subgroup_of; SUBSET; FORALL_IN_GSPEC;
                  IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GROUP_SUM];
        EXISTS_TAC `\q:M. ring_0 (t:T ring)` THEN
        USE_THEN "EID" (fun th -> REWRITE_TAC[th; RING_0]);
        X_GEN_TAC `v:M->T` THEN DISCH_TAC THEN
        EXISTS_TAC `\q:M. ring_neg t ((v:M->T) q)` THEN
        USE_THEN "ENEG" (fun th -> ASM_SIMP_TAC[th; RING_NEG]);
        REPEAT GEN_TAC THEN
        DISCH_THEN(CONJUNCTS_THEN2
          (X_CHOOSE_THEN `v:M->T` STRIP_ASSUME_TAC)
          (X_CHOOSE_THEN `w:M->T` STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `\q:M. ring_add t ((v:M->T) q) (w q)` THEN
        USE_THEN "EADD" (fun th -> ASM_SIMP_TAC[th; RING_ADD]);
        REPEAT GEN_TAC THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `v:M->T` STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `\q:M. ring_mul t ((ht:L->T) a) ((v:M->T) q)` THEN
        USE_THEN "ESC" (fun th -> ASM_SIMP_TAC[th; RING_MUL])];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `x:M` THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN EXPAND_TAC "EE" THEN
      REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FST; SND] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:M`
              (X_CHOOSE_THEN `b:T` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `\q:M. if q = p then (b:T) else ring_0 t` THEN
      CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_0];
        USE_THEN "EPT" (fun th -> ASM_SIMP_TAC[th])]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m p:M. m IN group_carrier G /\ p IN bP
            ==> (AA:M->M->T) (group_inv G m) p = ring_neg t (AA m p)`
  (LABEL_TAC "AAN") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "AAD" (MP_TAC o
      C MP (CONJ (MATCH_MP GROUP_INV (ASSUME `(m:M) IN group_carrier G`))
             (CONJ (ASSUME `(m:M) IN group_carrier G`)
                   (ASSUME `(p:M) IN bP`))) o
      SPECL [`group_inv G m:M`; `m:M`; `p:M`]) THEN
    REWRITE_TAC[MATCH_MP GROUP_MUL_LINV
      (ASSUME `(m:M) IN group_carrier G`)] THEN
    USE_THEN "AA0" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(p:M) IN bP`)]) THEN
    MP_TAC(ISPECL [`t:T ring`; `(AA:M->M->T) (group_inv G m) p`;
                   `(AA:M->M->T) m p`]
      (RING_RULE `!r x y:A. ring_0 r = ring_add r x y ==> x = ring_neg r
       y`)) THEN
    USE_THEN "AA" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]);
    ALL_TAC] THEN
  ABBREV_TAC
   `Kn = {m | m IN group_carrier G /\
             !p:M. p IN bP ==> (AA:M->M->T) m p = ring_0 t}` THEN
  SUBGOAL_THEN `submodule l (G,\c. (smT:T->M->M) ((ht:L->T) c)) Kn`
  ASSUME_TAC THENL
   [EXPAND_TAC "Kn" THEN
    REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REWRITE_TAC[GROUP_ID];
      USE_THEN "AA0" ACCEPT_TAC;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
      USE_THEN "AAN" (fun th -> ASM_SIMP_TAC[th; RING_NEG_0]);
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
      USE_THEN "AAD" (fun th -> ASM_SIMP_TAC[th; RING_ADD_LZERO; RING_0]);
      MAP_EVERY X_GEN_TAC [`a:L`; `m:M`] THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
          concl th = `module t (G:M group,(smT:T->M->M))`)) THEN
        ASM_SIMP_TAC[];
        USE_THEN "AAL" (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO])]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Kn:M->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "Kn" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(U:M->bool) INTER Kn = {group_id G}` ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:M` THEN
    REWRITE_TAC[IN_INTER; IN_SING] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      USE_THEN "UE" (MP_TAC o C MP (ASSUME `(x:M) IN U`) o SPEC `x:M`) THEN
      DISCH_THEN(X_CHOOSE_THEN `v:M->T` STRIP_ASSUME_TAC) THEN
      USE_THEN "FAMA" (MP_TAC o SPEC `v:M->T` o REWRITE_RULE[I_THM]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `x:M`)) THEN
        UNDISCH_TAC `(x:M) IN Kn` THEN EXPAND_TAC "Kn" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
        DISCH_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `x:M`)) THEN
      USE_THEN "EID" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "Kn" THEN REWRITE_TAC[IN_ELIM_THM; GROUP_ID] THEN
        USE_THEN "AA0" ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:M. x IN U ==> x IN group_carrier G` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:M. x IN Kn ==> x IN group_carrier G` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `group_setmul G U Kn = group_carrier (G:M group)` ASSUME_TAC
    THENL
   [REWRITE_TAC[group_setmul] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `m:M` THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    ABBREV_TAC
     `x = group_sum G bP (\q:M. (smT:T->M->M)
            (ring_sum t bP (\p':M. ring_mul t
               (ring_mul t di ((cf:M->M->T) p' q)) ((AA:M->M->T) m p')))
            (mm q))` THEN
    SUBGOAL_THEN `(x:M) IN U` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN USE_THEN "EU" MATCH_MP_TAC THEN
      USE_THEN "RRC" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:M) IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`x:M`; `group_mul G (group_inv G x) (m:M)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "Kn" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN X_GEN_TAC `p:M` THEN
        DISCH_TAC THEN
      USE_THEN "AAD" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]) THEN
      USE_THEN "AAN" (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN `(AA:M->M->T) x p = AA m p` SUBST1_TAC THENL
       [EXPAND_TAC "x" THEN USE_THEN "RES" (fun th -> ASM_SIMP_TAC[th]);
        ALL_TAC] THEN
      MATCH_MP_TAC RING_ADD_LNEG THEN USE_THEN "AA"
        (fun th -> ASM_SIMP_TAC[th]);
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `G:M group`;
                 `smT:T->M->M`; `s0:T->bool`; `bP:M->bool`; `mm:M->M`]
    MODULE_INDEPENDENT_RESTRICT_SCALARS_PRODUCTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:M->T` THEN STRIP_TAC THEN
    USE_THEN "FAMA" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "AA0" ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `module_basis l (subgroup_generated G U,\c. (smT:T->M->M) ((ht:L->T) c)) EE`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `G:M group`;
                   `\c. (smT:T->M->M) ((ht:L->T) c)`; `U:M->bool`;
                   `EE:M->bool`] MODULE_BASIS_SUBMODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "U" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:M group`; `\c. (smT:T->M->M) ((ht:L->T) c)`;
                 `sM:M->bool`; `U:M->bool`; `Kn:M->bool`; `EE:M->bool`]
    PID_MODULE_COMPLEMENT_TRIVIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "DIMN" (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "EE" THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_SIMP_TAC[FINITE_CROSS];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!m:M. m IN group_carrier G
          ==> m = group_sum G bP (\q:M. (smT:T->M->M)
                    (ring_sum t bP (\p':M. ring_mul t
                       (ring_mul t di ((cf:M->M->T) p' q))
                       ((AA:M->M->T) m p')))
                    (mm q))`
  (LABEL_TAC "SPAN") THENL
   [X_GEN_TAC `m:M` THEN DISCH_TAC THEN
    ABBREV_TAC
     `x = group_sum G bP (\q:M. (smT:T->M->M)
            (ring_sum t bP (\p':M. ring_mul t
               (ring_mul t di ((cf:M->M->T) p' q)) ((AA:M->M->T) m p')))
            (mm q))` THEN
    SUBGOAL_THEN `(x:M) IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (group_inv G x) (m:M) IN Kn` MP_TAC THENL
     [EXPAND_TAC "Kn" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN X_GEN_TAC `p:M` THEN
      DISCH_TAC THEN
      USE_THEN "AAD" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]) THEN
      USE_THEN "AAN" (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN `(AA:M->M->T) x p = AA m p` SUBST1_TAC THENL
       [EXPAND_TAC "x" THEN USE_THEN "RES" (fun th -> ASM_SIMP_TAC[th]);
        ALL_TAC] THEN
      MATCH_MP_TAC RING_ADD_LNEG THEN USE_THEN "AA"
        (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:M group`; `group_inv G x:M`; `m:M`] GROUP_LINV_EQ) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (mm:M->M) bP` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[module_basis] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_IMAGE_INJECTIVE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`p:M`; `q:M`] THEN STRIP_TAC THEN
      USE_THEN "MM" (fun th -> MP_TAC(CONJUNCT2(MP (SPEC `p:M` th)
        (ASSUME `(p:M) IN bP`))) THEN MP_TAC(CONJUNCT2(MP (SPEC `q:M` th)
        (ASSUME `(q:M) IN bP`)))) THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `c:M->T` THEN STRIP_TAC THEN
      USE_THEN "FAMA" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "AA0" ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `m:M` THEN DISCH_TAC THEN
  USE_THEN "SPAN" (fun th -> ONCE_REWRITE_TAC[MATCH_MP th
    (ASSUME `(m:M) IN group_carrier G`)]) THEN
  SUBGOAL_THEN
   `module_span t (G,(smT:T->M->M)) (IMAGE (mm:M->M) bP) subgroup_of G /\
    submodule t (G,smT) (module_span t (G,smT) (IMAGE mm bP))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(q ==> p) /\ q ==> p /\ q`) THEN
    REWRITE_TAC[SUBMODULE_IMP_SUBGROUP] THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:M` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  UNDISCH_TAC
   `submodule t (G,(smT:T->M->M))
      (module_span t (G,smT) (IMAGE (mm:M->M) bP))` THEN
  REWRITE_TAC[submodule] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  USE_THEN "RRC" (fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; FUN_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The numerical criterion: R -> T is an isomorphism, T is a complete        *)
(* intersection and the module is free, from the inequality of lengths and   *)
(* the rank clause as an inequality.                                         *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHISM_AND_FREE_OF_LENGTH_LE_RANK_LE = prove
 (`!(l:L ring) m (r:A ring) h x0 (t:T ring) ht y0 (u:A->T) (G:M group) smT Bm.
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        adically_complete l m /\ FINITE(ring_carrier(quotient_ring l m)) /\
        local_ring r /\ noetherian_ring r /\
        adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        local_ring t /\ ring_homomorphism(l,t) ht /\
        (?s. FINITE s /\ module_basis l (algebra_module (l,t) ht) s) /\
        ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\
        ring_homomorphism(r,t) u /\
        IMAGE u (ring_carrier r) = ring_carrier t /\
        (!c. c IN ring_carrier l ==> u(h c) = ht c) /\
        (!a. a IN ring_carrier r ==> y0(u a) = x0 a) /\
        ~(IMAGE y0 {a | a IN ring_carrier t /\
                        !b. b IN ring_kernel(t,l) y0
                            ==> ring_mul t a b = ring_0 t} = {ring_0 l}) /\
        module t (G,smT) /\
        (?s. FINITE s /\ module_basis l (G,\c. smT (ht c)) s) /\
        (!x. x IN group_carrier G
             ==> module_homomorphism l ((G,\c. smT (ht c)),ring_module l)
                   (Bm x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism l ((G,\c. smT (ht c)),ring_module l)
                   (\x. Bm x y)) /\
        (!a x y. a IN ring_carrier t /\ x IN group_carrier G /\
                 y IN group_carrier G
                 ==> Bm (smT a x) y = Bm x (smT a y)) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G ==> Bm x y = ring_0 l)
             ==> x = group_id G) /\
        (!gh. module_homomorphism l ((G,\c. smT (ht c)),ring_module l) gh
             ==> ?x. x IN group_carrier G /\
                     !y. y IN group_carrier G ==> Bm x y = gh y) /\
        ~({x | x IN group_carrier G /\
               !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G} =
          {group_id G}) /\
        module_dimension l (G,\c. smT (ht c)) <=
        module_dimension l
          (subgroup_generated G
             {x | x IN group_carrier G /\
                  !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G},
           \c. smT (ht c)) *
        module_dimension l (algebra_module (l,t) ht) /\
        finite_length_module l (cotangent_module l (r,h) x0) /\
        module_dimension l
          (subgroup_generated G
             {x | x IN group_carrier G /\
                  !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G},
           \c. smT (ht c)) *
        module_length l (cotangent_module l (r,h) x0) <=
        module_length l
          (quotient_module (G,\c. smT (ht c))
             (group_setmul G
                {x | x IN group_carrier G /\
                     !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G}
                {x | x IN group_carrier G /\
                     !a. a IN {a | a IN ring_carrier t /\
                                   !b. b IN ring_kernel(t,l) y0
                                       ==> ring_mul t a b = ring_0 t}
                         ==> smT a x = group_id G}))
        ==> ring_isomorphism(r,t) u /\
            (?n f k.
              (!i. i < n
                   ==> f i IN ring_carrier(powser_ring l {i:num | i < n})) /\
              ring_isomorphism
                (quotient_ring (powser_ring l {i:num | i < n})
                   (ideal_generated (powser_ring l {i:num | i < n})
                      {f i | i | i < n}),t) k /\
              (!c. c IN ring_carrier l
                   ==> k(ring_coset (powser_ring l {i:num | i < n})
                           (ideal_generated (powser_ring l {i:num | i < n})
                              {f i | i | i < n})
                           (poly_const l c)) = ht c)) /\
            (?b. FINITE b /\ module_basis t (G,smT) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `r:A ring`; `h:L->A`; `x0:A->L`;
                 `t:T ring`; `ht:L->T`; `y0:T->L`; `u:A->T`; `G:M group`;
                 `smT:T->M->M`]
    ISOMORPHISM_AND_TORSION_EQ_SMUL_OF_LENGTH_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f:num->(num->num)->L`
    (X_CHOOSE_THEN `k:(((num->num)->L)->bool)->T` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`n:num`; `f:num->(num->num)->L`;
                          `k:(((num->num)->L)->bool)->T`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `n:num`;
                 `f:num->(num->num)->L`; `k:(((num->num)->L)->bool)->T`]
    GORENSTEIN_PAIRING_OF_PRESENTATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ct:T->T->L` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FREE_OF_TORSION_EQ_ANNIHILATOR_SMUL_LE THEN
  MAP_EVERY EXISTS_TAC
   [`l:L ring`; `ht:L->T`; `y0:T->L`; `Ct:T->T->L`; `Bm:M->M->L`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The criterion along a change of level: the inequality of lengths at the   *)
(* upper level follows from the one at the lower level and the maps i, j     *)
(* between the modules with j o i = dl.                                      *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHISM_AND_FREE_OF_LENGTH_LE_LEVEL_CHANGE_RANK_LE = prove
 (`!(l:L ring) m (t:T ring) ht y0 (G:M group) smT Bm (r0:S ring) hz x00
    (r:A ring) h x0 (t':U ring) ht' y0' (u:A->U) (G':N group) smT' B'
    (i:M->N) (j:N->M) dl.
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        adically_complete l m /\ FINITE(ring_carrier(quotient_ring l m)) /\
        ring_homomorphism(l,t) ht /\ ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\
        (!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\ x IN ring_carrier t /\
               ring_mul t (ht c) x = ring_0 t
               ==> x = ring_0 t) /\
        ~(IMAGE y0 {a | a IN ring_carrier t /\
                        !b. b IN ring_kernel(t,l) y0
                            ==> ring_mul t a b = ring_0 t} = {ring_0 l}) /\
        module t (G,smT) /\
        (?s. FINITE s /\ module_basis l (G,\c. smT (ht c)) s) /\
        (!x. x IN group_carrier G
             ==> module_homomorphism l ((G,\c. smT (ht c)),ring_module l)
                   (Bm x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism l ((G,\c. smT (ht c)),ring_module l)
                   (\x. Bm x y)) /\
        (!a x y. a IN ring_carrier t /\ x IN group_carrier G /\
                 y IN group_carrier G
                 ==> Bm (smT a x) y = Bm x (smT a y)) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G ==> Bm x y = ring_0 l)
             ==> x = group_id G) /\
        (!gh. module_homomorphism l ((G,\c. smT (ht c)),ring_module l) gh
             ==> ?x. x IN group_carrier G /\
                     !y. y IN group_carrier G ==> Bm x y = gh y) /\
        module_dimension l
          (subgroup_generated G
             {x | x IN group_carrier G /\
                  !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G},
           \c. smT (ht c)) *
        module_length l (cotangent_module l (r0,hz) x00) <=
        module_length l
          (quotient_module (G,\c. smT (ht c))
             (group_setmul G
                {x | x IN group_carrier G /\
                     !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G}
                {x | x IN group_carrier G /\
                     !a. a IN {a | a IN ring_carrier t /\
                                   !b. b IN ring_kernel(t,l) y0
                                       ==> ring_mul t a b = ring_0 t}
                         ==> smT a x = group_id G})) /\
        local_ring r /\ noetherian_ring r /\
        adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,l) x0 /\
        (!c. c IN ring_carrier l ==> x0(h c) = c) /\
        local_ring t' /\ ring_homomorphism(l,t') ht' /\
        (?s. FINITE s /\ module_basis l (algebra_module (l,t') ht') s) /\
        ring_homomorphism(t',l) y0' /\
        (!c. c IN ring_carrier l ==> y0'(ht' c) = c) /\
        ring_homomorphism(r,t') u /\
        IMAGE u (ring_carrier r) = ring_carrier t' /\
        (!c. c IN ring_carrier l ==> u(h c) = ht' c) /\
        (!a. a IN ring_carrier r ==> y0'(u a) = x0 a) /\
        ~(IMAGE y0' {a | a IN ring_carrier t' /\
                        !b. b IN ring_kernel(t',l) y0'
                            ==> ring_mul t' a b = ring_0 t'} = {ring_0 l}) /\
        module t' (G',smT') /\
        (?s. FINITE s /\ module_basis l (G',\c. smT' (ht' c)) s) /\
        (!x. x IN group_carrier G'
             ==> module_homomorphism l ((G',\c. smT' (ht' c)),ring_module l)
                   (B' x)) /\
        (!y. y IN group_carrier G'
             ==> module_homomorphism l ((G',\c. smT' (ht' c)),ring_module l)
                   (\x. B' x y)) /\
        (!a x y. a IN ring_carrier t' /\ x IN group_carrier G' /\
                 y IN group_carrier G'
                 ==> B' (smT' a x) y = B' x (smT' a y)) /\
        (!x. x IN group_carrier G' /\
             (!y. y IN group_carrier G' ==> B' x y = ring_0 l)
             ==> x = group_id G') /\
        (!gh. module_homomorphism l ((G',\c. smT' (ht' c)),ring_module l) gh
             ==> ?x. x IN group_carrier G' /\
                     !y. y IN group_carrier G' ==> B' x y = gh y) /\
        ~({x | x IN group_carrier G' /\
               !a. a IN ring_kernel(t',l) y0' ==> smT' a x = group_id G'} =
          {group_id G'}) /\
        module_dimension l (G',\c. smT' (ht' c)) <=
        module_dimension l
          (subgroup_generated G'
             {x | x IN group_carrier G' /\
                  !a. a IN ring_kernel(t',l) y0' ==> smT' a x = group_id G'},
           \c. smT' (ht' c)) *
        module_dimension l (algebra_module (l,t') ht') /\
        finite_length_module l (cotangent_module l (r,h) x0) /\
        module_homomorphism l ((G,\c. smT (ht c)),(G',\c. smT' (ht' c))) i /\
        module_homomorphism l ((G',\c. smT' (ht' c)),(G,\c. smT (ht c))) j /\
        (!y x. y IN group_carrier G' /\ x IN group_carrier G
               ==> Bm (j y) x = B' y (i x)) /\
        dl IN ring_carrier t /\
        (!x. x IN group_carrier G ==> j (i x) = smT dl x) /\
        ~(y0 dl = ring_0 l) /\
        IMAGE i {x | x IN group_carrier G /\
                       !a. a IN ring_kernel(t,l) y0 ==> smT a x = group_id G} =
        {x | x IN group_carrier G' /\
             !a. a IN ring_kernel(t',l) y0' ==> smT' a x = group_id G'} /\
        module_length l (cotangent_module l (r,h) x0) <=
        module_length l (cotangent_module l (r0,hz) x00) +
        module_length l
          (quotient_module (ring_module l) (ideal_generated l {y0 dl}))
        ==> ring_isomorphism(r,t') u /\
            (?n f k.
              (!i. i < n
                   ==> f i IN ring_carrier(powser_ring l {i:num | i < n})) /\
              ring_isomorphism
                (quotient_ring (powser_ring l {i:num | i < n})
                   (ideal_generated (powser_ring l {i:num | i < n})
                      {f i | i | i < n}),t') k /\
              (!c. c IN ring_carrier l
                   ==> k(ring_coset (powser_ring l {i:num | i < n})
                           (ideal_generated (powser_ring l {i:num | i < n})
                              {f i | i | i < n})
                           (poly_const l c)) = ht' c)) /\
            (?b. FINITE b /\ module_basis t' (G',smT') b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:L ring`; `t:T ring`; `ht:L->T`; `y0:T->L`; `G:M group`;
    `smT:T->M->M`; `Bm:M->M->L`;
    `{a | a IN ring_carrier (t:T ring) /\
          !b. b IN ring_kernel(t,l:L ring) (y0:T->L)
              ==> ring_mul t a b = ring_0 t}`;
    `{x | x IN group_carrier (G:M group) /\
          !a. a IN ring_kernel(t:T ring,l:L ring) (y0:T->L)
              ==> (smT:T->M->M) a x = group_id G}`;
    `{x | x IN group_carrier (G:M group) /\
          !a. a IN {a | a IN ring_carrier (t:T ring) /\
                        !b. b IN ring_kernel(t,l:L ring) (y0:T->L)
                            ==> ring_mul t a b = ring_0 t}
              ==> (smT:T->M->M) a x = group_id G}`;
    `t':U ring`; `ht':L->U`; `y0':U->L`; `G':N group`;
    `smT':U->N->N`; `B':N->N->L`;
    `{a | a IN ring_carrier (t':U ring) /\
          !b. b IN ring_kernel(t',l:L ring) (y0':U->L)
              ==> ring_mul t' a b = ring_0 t'}`;
    `{x | x IN group_carrier (G':N group) /\
          !a. a IN ring_kernel(t':U ring,l:L ring) (y0':U->L)
              ==> (smT':U->N->N) a x = group_id G'}`;
    `{x | x IN group_carrier (G':N group) /\
          !a. a IN {a | a IN ring_carrier (t':U ring) /\
                        !b. b IN ring_kernel(t',l:L ring) (y0':U->L)
                            ==> ring_mul t' a b = ring_0 t'}
              ==> (smT':U->N->N) a x = group_id G'}`;
    `i:M->N`; `j:N->M`; `dl:T`]
   MODULE_LENGTH_QUOTIENT_TORSION_SUP_LEVEL_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `module_dimension l
      (subgroup_generated G'
         {x | x IN group_carrier (G':N group) /\
              !a. a IN ring_kernel(t':U ring,l:L ring) (y0':U->L)
                  ==> (smT':U->N->N) a x = group_id G'},
       \c. smT' ((ht':L->U) c)) *
    module_length l (cotangent_module l (r:A ring,h) (x0:A->L)) <=
    module_length l
      (quotient_module (G',\c. smT' (ht' c))
         (group_setmul G'
            {x | x IN group_carrier G' /\
                 !a. a IN ring_kernel(t',l) y0' ==> smT' a x = group_id G'}
            {x | x IN group_carrier G' /\
                 !a. a IN {a | a IN ring_carrier t' /\
                               !b. b IN ring_kernel(t',l) y0'
                                   ==> ring_mul t' a b = ring_0 t'}
                     ==> smT' a x = group_id G'}))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(prove
     (`!d c c0 e Xl:num. c <= c0 + e /\ d * c0 <= Xl ==> d * c <= Xl + d * e`,
      REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `(d:num) * (c0 + e)` THEN
      CONJ_TAC THEN ASM_REWRITE_TAC[LE_MULT_LCANCEL; LEFT_ADD_DISTRIB] THEN
      ASM_ARITH_TAC)) THEN
    EXISTS_TAC `module_length l (cotangent_module l (r0,hz) (x00:S->L))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `r:A ring`; `h:L->A`; `x0:A->L`;
                 `t':U ring`; `ht':L->U`; `y0':U->L`; `u:A->U`; `G':N group`;
                 `smT':U->N->N`; `B':N->N->L`]
    ISOMORPHISM_AND_FREE_OF_LENGTH_LE_RANK_LE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

the_interface := ml_rt_numcrit_le_saved_interface;;
type_invention_error := ml_rt_numcrit_le_saved_tie;;
