(* ========================================================================= *)
(* Idempotent splittings of a ring, corner submodules, and the statements on *)
(* them: an element killed by u lies in the corner of e i0 when u lies in no *)
(* other m j; corners of finite modules are finite; an element of finite     *)
(* order k, k a unit, congruent to 1 modulo m i acts trivially on the i-th   *)
(* corner; a self-adjoint submodule splits orthogonally along an idempotent; *)
(* and the restriction of a reduction square is injective modulo the         *)
(* uniformizer. Pure algebra, the file needs Library/modules.ml.             *)
(*                                                                           *)
(*   ihara_idempotent_splitting, ihara_corner_submodule,                     *)
(*   IHARA_EXISTS_MUL_MUL_EQ_OF_NOT_IN,                                      *)
(*   IHARA_IDEMPOTENT_SPLITTING_OTHER_MAXIMAL and                            *)
(*   IHARA_IDEMPOTENT_SPLITTING_EQ_SMUL_OF_SMUL_EQ_ZERO: idempotent          *)
(*   splittings.                                                             *)
(*                                                                           *)
(*   IHARA_TOWER_SMUL_COMMUTE, IHARA_CORNER_SUBMODULE_SUBMODULE,             *)
(*   IHARA_FINITE_CORNER_SUBMODULE, IHARA_POW_SUB_1_IN_IDEAL,                *)
(*   IHARA_SMUL_EQ_SELF_OF_CORNER_OF_POW_EQ_1 and                            *)
(*   IHARA_EXISTS_ORTHOGONAL_COMPLEMENT_OF_IDEMPOTENT: corner submodules.    *)
(*                                                                           *)
(*   IHARA_RES_INJ_OF_REDUCTION: injectivity modulo the uniformizer.         *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 10 theorems of this file are kept.   *)

needs "Library/modules.ml";;

(* ------------------------------------------------------------------------- *)
(* Idempotent splittings. ihara_idempotent_splitting B n e m, with i < n:    *)
(* the e i are complete orthogonal idempotents of B (idempotent, with e i e  *)
(* j = 0 for i <> j and sum 1), the m i are maximal ideals, every maximal    *)
(* ideal is some m i, and e i lies in m j exactly when i <> j.               *)
(* ihara_corner_submodule (G,s) e is the image of the scalar multiplication  *)
(* by e. For an idempotent e lying in every maximal ideal other than m and   *)
(* for s not in m, t s e = e for some t (IHARA_EXISTS_MUL_MUL_EQ_OF_NOT_IN): *)
(* s e + (1 - e) lies in no maximal ideal, so it is a unit. In a splitting,  *)
(* e i lies in every maximal ideal other than m i                            *)
(* (IHARA_IDEMPOTENT_SPLITTING_OTHER_MAXIMAL).                               *)
(* If u y = 0 and u lies in no m j with j <> i0, then y = e i0 y             *)
(* (IHARA_IDEMPOTENT_SPLITTING_EQ_SMUL_OF_SMUL_EQ_ZERO): for j <> i0, t u e  *)
(* j = e j for some t, so e j y = 0, and (1 - e i0) y is the sum of the e j  *)
(* y over j <> i0.                                                           *)
(* ------------------------------------------------------------------------- *)

let ihara_idempotent_splitting = new_definition
 `ihara_idempotent_splitting (B:A ring) n (e:num->A) (m:num->A->bool) <=>
        (!i. i < n
             ==> e i IN ring_carrier B /\ ring_mul B (e i) (e i) = e i) /\
        (!i j. i < n /\ j < n /\ ~(i = j)
               ==> ring_mul B (e i) (e j) = ring_0 B) /\
        ring_sum B {i | i < n} e = ring_1 B /\
        (!i. i < n ==> maximal_ideal B (m i)) /\
        (!J. maximal_ideal B J ==> ?i. i < n /\ m i = J) /\
        (!i j. i < n /\ j < n ==> (e i IN m j <=> ~(i = j)))`;;

let ihara_corner_submodule = new_definition
 `ihara_corner_submodule (G:M group,s:A->M->M) e =
        IMAGE (s e) (group_carrier G)`;;

let IHARA_EXISTS_MUL_MUL_EQ_OF_NOT_IN = prove
 (`!(B:A ring) e m s.
        e IN ring_carrier B /\ ring_mul B e e = e /\ maximal_ideal B m /\
        (!J. maximal_ideal B J /\ ~(J = m) ==> e IN J) /\
        s IN ring_carrier B /\ ~(s IN m)
        ==> ?t. t IN ring_carrier B /\ ring_mul B (ring_mul B t s) e = e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `a = ring_add B (ring_mul B s e) (ring_sub B (ring_1 B) (e:A))` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier B` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUB; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul B (ring_sub B (ring_1 B) e) a = ring_sub B (ring_1 B) (e:A) /\
    ring_mul B e a = ring_mul B s e`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    MP_TAC(RING_RULE
     `!(r:A ring) e s. e IN ring_carrier r /\ s IN ring_carrier r /\
                       ring_mul r e e = e
        ==> ring_mul r (ring_sub r (ring_1 r) e)
              (ring_add r (ring_mul r s e) (ring_sub r (ring_1 r) e)) =
            ring_sub r (ring_1 r) e /\
            ring_mul r e
              (ring_add r (ring_mul r s e) (ring_sub r (ring_1 r) e)) =
            ring_mul r s e`) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit B (a:A)` MP_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`B:A ring`; `a:A`] MAXIMAL_CONTAINING_IDEAL_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `J:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_ideal B (J:A->bool) /\ ~(ring_1 B IN J)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `maximal_ideal B (J:A->bool)` THEN
      SIMP_TAC[maximal_ideal; PROPER_IDEAL];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_ideal] o check (fun th ->
      concl th = `ring_ideal B (J:A->bool)`)) THEN
    SUBGOAL_THEN `ring_sub B (ring_1 B) (e:A) IN J` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_mul B (ring_sub B (ring_1 B) e) a =
                    ring_sub B (ring_1 B) (e:A)`)) THEN
      ASM_SIMP_TAC[RING_SUB; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((e:A) IN J)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 B IN (J:A->bool))` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_1 B = ring_add B (e:A) (ring_sub B (ring_1 B) e)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE `!(r:A ring) e. e IN ring_carrier r
          ==> ring_1 r = ring_add r e (ring_sub r (ring_1 r) e)`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `J:A->bool = m` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`B:A ring`; `m:A->bool`] MAXIMAL_IMP_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[prime_ideal] THEN
      DISCH_THEN(MP_TAC o SPECL [`s:A`; `e:A`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_mul B e a = ring_mul B s (e:A)`)) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `J:A->bool` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `m:A->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(RING_RULE `!(r:A ring) e a b s.
     e IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
     s IN ring_carrier r /\ ring_mul r a b = ring_1 r /\
     ring_mul r e a = ring_mul r s e
     ==> ring_mul r (ring_mul r b s) e = e`) THEN
  DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]);;

let IHARA_IDEMPOTENT_SPLITTING_OTHER_MAXIMAL = prove
 (`!(B:A ring) n e m i J.
        ihara_idempotent_splitting B n e m /\ i < n /\
        maximal_ideal B J /\ ~(J = m i)
        ==> e i IN J`,
  REWRITE_TAC[ihara_idempotent_splitting] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `J:A->bool` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `(m:num->A->bool) j = J`)) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Corner submodules. For a B-module (G,sb) that is also a module (G,so)     *)
(* over a ring ro through a ring map h : ro -> B (sb (h c) x = so c x),      *)
(* scalar multiplication by e commutes with that by ro                       *)
(* (IHARA_TOWER_SMUL_COMMUTE), so the corner of e is an ro-submodule         *)
(* (IHARA_CORNER_SUBMODULE_SUBMODULE), finitely generated when (G,so) is     *)
(* (IHARA_FINITE_CORNER_SUBMODULE; the image of a module map). If t^k = 1,   *)
(* the image of k is a unit of B and t - 1 lies in m i, then t acts as the   *)
(* identity on the corner of e i (IHARA_SMUL_EQ_SELF_OF_CORNER_OF_POW_EQ_1): *)
(* u = 1 + t                                                                 *)
(* + ... + t^(k-1) has (t - 1) u = 0 and u - k in m i                        *)
(* (IHARA_POW_SUB_1_IN_IDEAL), so u is not in m i, t' u e i = e i for some   *)
(* t', and t e i = e i. For a submodule U with a form Bf vanishing at 0 on U *)
(* for which every scalar is self-adjoint, and for an idempotent e, the      *)
(* image C of U under 1 - e is a submodule inside U that splits U as the     *)
(* e-fixed part plus C, meets the e-fixed part only in 0, and is orthogonal  *)
(* to it on both sides (IHARA_EXISTS_ORTHOGONAL_COMPLEMENT_OF_IDEMPOTENT).   *)
(* ------------------------------------------------------------------------- *)

let IHARA_TOWER_SMUL_COMMUTE = prove
 (`!(ro:R ring) (B:A ring) h (G:M group) so sb e c x.
        ring_homomorphism(ro,B) h /\ module ro (G,so) /\ module B (G,sb) /\
        (!c x. c IN ring_carrier ro /\ x IN group_carrier G
               ==> sb (h c) x = so c x) /\
        e IN ring_carrier B /\ c IN ring_carrier ro /\ x IN group_carrier G
        ==> so c (sb e x) = sb e (so c x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP MODULE_SMUL
    (ASSUME `module (ro:R ring) (G:M group,so)`)) THEN
  MP_TAC(MATCH_MP MODULE_SMUL
    (ASSUME `module (B:A ring) (G:M group,sb)`)) THEN
  MP_TAC(MATCH_MP MODULE_MUL_SMUL
    (ASSUME `module (B:A ring) (G:M group,sb)`)) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(h:R->A) c IN ring_carrier B` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(sb:A->M->M) (h(c:R)) (sb e x)` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(sb:A->M->M) e (sb (h(c:R)) x)` THEN CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `(sb:A->M->M) (ring_mul B (h(c:R)) e) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`B:A ring`; `(h:R->A) c`; `e:A`] RING_MUL_SYM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[]]);;

let IHARA_CORNER_SUBMODULE_SUBMODULE = prove
 (`!(ro:R ring) (B:A ring) h (G:M group) so sb e.
        ring_homomorphism(ro,B) h /\ module ro (G,so) /\ module B (G,sb) /\
        (!c x. c IN ring_carrier ro /\ x IN group_carrier G
               ==> sb (h c) x = so c x) /\
        e IN ring_carrier B
        ==> submodule ro (G,so) (ihara_corner_submodule (G,sb) e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[submodule; ihara_corner_submodule] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:M group`; `G:M group`; `(sb:A->M->M) e`]
      SUBGROUP_GROUP_IMAGE) THEN
    REWRITE_TAC[group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
    EXISTS_TAC `B:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `c:R` THEN DISCH_TAC THEN X_GEN_TAC `x:M` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(so:R->M->M) c x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IHARA_TOWER_SMUL_COMMUTE THEN
    MAP_EVERY EXISTS_TAC [`ro:R ring`; `B:A ring`; `h:R->A`; `G:M group`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(MATCH_MP MODULE_SMUL
      (ASSUME `module (ro:R ring) (G:M group,so)`)) THEN
    ASM_SIMP_TAC[]]);;

let IHARA_FINITE_CORNER_SUBMODULE = prove
 (`!(ro:R ring) (B:A ring) h (G:M group) so sb e.
        ring_homomorphism(ro,B) h /\ module ro (G,so) /\ module B (G,sb) /\
        (!c x. c IN ring_carrier ro /\ x IN group_carrier G
               ==> sb (h c) x = so c x) /\
        e IN ring_carrier B /\ finitely_generated_module ro (G,so)
        ==> finitely_generated_module ro
             (subgroup_generated G (ihara_corner_submodule (G,sb) e),so)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `B:A ring`; `h:R->A`; `G:M group`;
                 `so:R->M->M`; `sb:A->M->M`; `e:A`]
    IHARA_CORNER_SUBMODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  MATCH_MP_TAC(ISPECL [`ro:R ring`; `(G:M group,so:R->M->M)`]
    FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
  EXISTS_TAC `(sb:A->M->M) e` THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
  REWRITE_TAC[module_epimorphism; group_epimorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[ihara_corner_submodule] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[FST; SND] (ISPECL
      [`ro:R ring`; `(G:M group,so:R->M->M)`; `(G:M group,so:R->M->M)`]
      MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
    REWRITE_TAC[SUBSET_REFL] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `B:A ring` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC IHARA_TOWER_SMUL_COMMUTE THEN
      MAP_EVERY EXISTS_TAC
       [`ro:R ring`; `B:A ring`; `h:R->A`; `G:M group`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[module_homomorphism] THEN SIMP_TAC[]]);;
