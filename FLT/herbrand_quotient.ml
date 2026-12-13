(* ========================================================================= *)
(* Indices of subgroups and the Herbrand quotient of a cyclic action, as     *)
(* used for the units in Hilbert's Theorem 92.                               *)
(*                                                                           *)
(* Indices are written [k : h] = CARD {right_coset G h x | x | x IN k} for   *)
(* subgroups h <= k of an abelian group G, so no quotient groups are needed. *)
(* Main results on indices: the tower law [k : h] = [k : j][j : h]           *)
(* (GROUP_INDEX_TOWER) with the finiteness of the pieces                     *)
(* (GROUP_INDEX_TOWER_FINITE); the image under a homomorphism f, [f k : f h] *)
(* = [k : h (k INTER ker f)] (GROUP_INDEX_HOMOMORPHIC_IMAGE); the second     *)
(* isomorphism theorem (GROUP_INDEX_INTER, GROUP_RIGHT_COSETS_SETMUL);       *)
(* monotonicity (GROUP_INDEX_MONO_LE); [X : f^n X] <= [X : f X]^n for an     *)
(* endomorphism f (GROUP_INDEX_ITER_LE); [X : X^p] = [Y : Y^p] for Y <= X of *)
(* finite index and X without p-torsion (GROUP_INDEX_POW_SUBGROUP);          *)
(* [X : X^m] = m^|t| for the group X of the products of integer powers of an *)
(* independent finite family indexed by t (GROUP_INDEX_POW_INDEPENDENT).     *)
(*                                                                           *)
(* Norms and differences: for an endomorphism s of an abelian group, the     *)
(* norm N x = prod_(j<n) s^j x and the difference D x = x / s x are          *)
(* endomorphisms (GROUP_HOMOMORPHISM_ITER_SUM,                               *)
(* ABELIAN_GROUP_HOMOMORPHISM_DIV_APPLY); N(s x) = N x when s^n x = x        *)
(* (GROUP_ITER_NORM_SHIFT); N x = x^n at the fixed points                    *)
(* (GROUP_ITER_NORM_FIXED); x^n / N x = D(prod_(m<n) prod_(j<m) s^j x)       *)
(* (GROUP_ITER_NORM_TELESCOPE); D^m x = prod_(j<=m) (s^j x)^((-1)^j C(m,j))  *)
(* (GROUP_ITER_DIV_BINOMIAL), hence D^(p-1) x = N(x) y^p for a prime p       *)
(* (GROUP_ITER_DIV_PRIME), as (-1)^j C(p-1,j) == 1 (mod p)                   *)
(* (INT_BINOM_PRIME_PRED_CONG).                                              *)
(*                                                                           *)
(* Herbrand quotients: for endomorphisms f and g with f g = g f = 1 the      *)
(* quotient [ker g : f G] / [ker f : g G] is unchanged on a stable subgroup  *)
(* of finite index (GROUP_HERBRAND_INDEX_SUBGROUP, cross-multiplied). Let    *)
(* s^p = 1 with p prime, M a stable subgroup of finite index without         *)
(* p-torsion and A a subgroup of finite index of the fixed points of M with  *)
(* [M:M^p] = [A:A^p]^p p^(p-1), that is rank M + 1 = p (rank A + 1). Then    *)
(* the Herbrand quotient of G is at most 1/p: p [F : N G] <= [U : D G] for   *)
(* the fixed points F and the kernel U of the norm                           *)
(* (GROUP_CYCLIC_HERBRAND_INDEX_LE), so some x of norm 1 is not of the form  *)
(* y / s y (GROUP_CYCLIC_HERBRAND_NORM_ONE). The index inequality holds for  *)
(* any endomorphisms N, D with the relevant properties                       *)
(* (GROUP_HERBRAND_INDEX_LE).                                                *)
(*                                                                           *)
(* Routes. Finite index: [N G : N M] = [G : M U], [D G : D M] = [G : M F],   *)
(* [F : F INTER M] = [M F : M] and [U : U INTER M] = [M U : M], with the     *)
(* tower law over M. The bound on M, with FM = ker D and UM = ker N in M:    *)
(* [M : M^p] = [N M : (N M)^p] [UM : UM^p] (the image of M^p under N, and UM *)
(* INTER M^p = UM^p in the absence of p-torsion); [N M : (N M)^p] =          *)
(* [FM : FM^p] = [A : A^p]; [UM : D UM] = [UM : D M] [N M : FM^p] (D on UM,  *)
(* N on FM); and [UM : UM^p] <= [UM : D^(p-1) UM] <= [UM : D UM]^(p-1), as   *)
(* D^(p-1) UM <= UM^p.                                                       *)
(*                                                                           *)
(* Use: Hilbert's Theorem 92 for the units, and through it Hilbert's Theorem *)
(* 94, for Kummer's lemma by the self-contained route (Herbrand quotient,    *)
(* Hilbert's Theorems 90, 92 and 94; no class field theory).                 *)
(*                                                                           *)
(* Uses (the needs lines): Library/grouptheory.ml (cosets, group_sum,        *)
(* homomorphisms; it loads Library/card.ml for =_c and CARD_EQ_IMAGES, and   *)
(* Library/prime.ml), Library/iter.ml (ITER) and Library/binomial.ml (binom, *)
(* DIVIDES_PRIME_BINOM). No new constant.                                    *)
(* ========================================================================= *)

needs "Library/grouptheory.ml";;
needs "Library/iter.ml";;
needs "Library/binomial.ml";;
needs "Library/binomial_lemmas.ml";;
needs "Library/grouptheory_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Indices of subgroups of abelian groups.                                   *)
(* ------------------------------------------------------------------------- *)

(* The tower law for the index, in an abelian group, for possibly infinite   *)
(* subgroups h <= j <= k of finite indices.                                  *)
let GROUP_INDEX_TOWER =
  let lemma = prove
   (`!G (s:A->bool). right_coset (subgroup_generated G s) = right_coset G`,
    REWRITE_TAC[FUN_EQ_THM; RIGHT_COSET_SUBGROUP_GENERATED]) in
  prove
 (`!G h j k:A->bool.
        abelian_group G /\ h subgroup_of G /\ j subgroup_of G /\
        k subgroup_of G /\ h SUBSET j /\ j SUBSET k /\
        FINITE {right_coset G j x | x | x IN k} /\
        FINITE {right_coset G h x | x | x IN j}
        ==> FINITE {right_coset G h x | x | x IN k} /\
            CARD {right_coset G h x | x | x IN k} =
            CARD {right_coset G j x | x | x IN k} *
            CARD {right_coset G h x | x | x IN j}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `K = subgroup_generated G (k:A->bool)` THEN
  SUBGOAL_THEN `group_carrier K = (k:A->bool) /\ abelian_group K`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 ABELIAN_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->bool) normal_subgroup_of K /\ (j:A->bool) subgroup_of K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN EXPAND_TAC "K" THEN
    CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Q = quotient_group K (h:A->bool)` THEN
  SUBGOAL_THEN
   `group_carrier Q = {right_coset G h x | x | x IN k} /\
    IMAGE (right_coset K h) j = {right_coset G (h:A->bool) x | x | x IN j} /\
    group_cosets K j = {right_coset G (j:A->bool) x | x | x IN k}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[QUOTIENT_GROUP_CARRIER] THEN
    REWRITE_TAC[group_cosets; SIMPLE_IMAGE] THEN EXPAND_TAC "K" THEN
    REWRITE_TAC[lemma] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (right_coset K h) (j:A->bool) subgroup_of Q`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `K:A group` THEN
    ASM_SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET;
                 GROUP_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Q:(A->bool)group`; `IMAGE (right_coset K h) (j:A->bool)`]
    LAGRANGE_THEOREM_RIGHT_GEN) THEN
  REWRITE_TAC[GSYM group_cosets] THEN
  MP_TAC(ISPECL [`K:A group`; `h:A->bool`; `j:A->bool`]
    CARD_EQ_GROUP_COSETS_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `C1 = {right_coset G (j:A->bool) x | x | x IN k}` THEN
  ABBREV_TAC `C2 = {right_coset G (h:A->bool) x | x | x IN k}` THEN
  ABBREV_TAC `D = {right_coset G (h:A->bool) x | x | x IN j}` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(C2:(A->bool)->bool) =_c (C1:(A->bool)->bool) *_c (D:(A->bool)->bool)`
  ASSUME_TAC THENL
   [TRANS_TAC CARD_EQ_TRANS
     `group_cosets Q (D:(A->bool)->bool) *_c (D:(A->bool)->bool)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[CARD_EQ_SYM];
      MATCH_MP_TAC CARD_MUL_CONG THEN ASM_REWRITE_TAC[CARD_EQ_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE((C1:(A->bool)->bool) *_c (D:(A->bool)->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CARD_MUL_FINITE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_FINITE_CONG];
    ASM_SMT_TAC[CARD_EQ_CARD_IMP; CARD_MUL_C]]);;

(* The cosets of IMAGE f h in IMAGE f k correspond to those of h (k INTER    *)
(* ker f) in k.                                                              *)
let GROUP_INDEX_HOMOMORPHIC_IMAGE =
  let lemma = prove
   (`!G (s:A->bool). right_coset (subgroup_generated G s) = right_coset G`,
    REWRITE_TAC[FUN_EQ_THM; RIGHT_COSET_SUBGROUP_GENERATED]) in
  prove
 (`!G G' (f:A->B) h k.
        abelian_group G /\ group_homomorphism (G,G') f /\
        h subgroup_of G /\ k subgroup_of G /\ h SUBSET k
        ==> {right_coset G' (IMAGE f h) y | y | y IN IMAGE f k} =_c
            {right_coset G (group_setmul G h (k INTER group_kernel (G,G') f))
                         x | x | x IN k}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->B) k subgroup_of G' /\ IMAGE f h subgroup_of G'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (k:A->bool)`;
                 `subgroup_generated G' (IMAGE (f:A->B) k)`; `f:A->B`;
                 `IMAGE (f:A->B) h`] CARD_EQ_GROUP_COSETS_PREIMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_EPIMORPHISM_BETWEEN_SUBGROUPS THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM_SIMP_TAC[GROUP_SETMUL_KERNEL_PREIMAGE] THEN
  REWRITE_TAC[group_cosets; lemma] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  SMT_TAC[CARD_EQ_SYM]);;

(* Iterates of an endomorphism are endomorphisms.                            *)
let GROUP_HOMOMORPHISM_ITER = prove
 (`!G (f:A->A) n.
        group_homomorphism (G,G) f ==> group_homomorphism (G,G) (ITER n f)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ITER_POINTLESS; I_DEF; GROUP_HOMOMORPHISM_ID] THEN
  ASM_MESON_TAC[GROUP_HOMOMORPHISM_COMPOSE]);;

(* The index of f^n X in X is at most [X : f X]^n.                           *)
let GROUP_INDEX_ITER_LE = prove
 (`!G (f:A->A) X n.
        abelian_group G /\ group_homomorphism (G,G) f /\ X subgroup_of G /\
        IMAGE f X SUBSET X /\
        FINITE {right_coset G (IMAGE f X) x | x | x IN X}
        ==> FINITE {right_coset G (IMAGE (ITER n f) X) x | x | x IN X} /\
            CARD {right_coset G (IMAGE (ITER n f) X) x | x | x IN X} <=
            CARD {right_coset G (IMAGE f X) x | x | x IN X} EXP n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. IMAGE (ITER n (f:A->A)) X SUBSET X` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER_POINTLESS; IMAGE_I; SUBSET_REFL] THEN
    REWRITE_TAC[IMAGE_o] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. IMAGE (ITER n (f:A->A)) X subgroup_of G` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ITER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(X:A->bool) SUBSET group_carrier G /\
                IMAGE (f:A->A) X subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = CARD {right_coset G (IMAGE (f:A->A) X) x | x | x IN X}` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ITER_POINTLESS; IMAGE_I; EXP] THEN
    SUBGOAL_THEN `{right_coset G X x | x | x IN X} = {X:A->bool}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `t:A->bool` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[RIGHT_COSET_EQ_SUBGROUP; SUBSET];
        DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `group_id G:A` THEN
        ASM_SIMP_TAC[IN_SUBGROUP_ID; RIGHT_COSET_ID]];
      REWRITE_TAC[FINITE_SING; CARD_SING; LE_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ABBREV_TAC `g = ITER n (f:A->A)` THEN
  SUBGOAL_THEN `group_homomorphism (G,G) (g:A->A)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ITER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ITER (SUC n) f) X = IMAGE (g:A->A) (IMAGE (f:A->A) X)`
  SUBST1_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[ITER_ALT_POINTLESS; IMAGE_o]; ALL_TAC] THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `j = group_setmul G (IMAGE (f:A->A) X) (X INTER group_kernel (G,G) g)` THEN
  SUBGOAL_THEN `(j:A->bool) subgroup_of G /\ IMAGE (f:A->A) X SUBSET j`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN
    SUBGOAL_THEN `(X INTER group_kernel (G,G) (g:A->A)) subgroup_of G`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_GROUP_KERNEL]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUBGROUP_SETMUL; GROUP_SETMUL_INC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `IMAGE (f:A->A) X`; `j:A->bool`; `X:A->bool`]
    GROUP_INDEX_MONO_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `g:A->A`; `IMAGE (f:A->A) X`;
                 `X:A->bool`] GROUP_INDEX_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE {right_coset G (IMAGE (g:A->A) (IMAGE (f:A->A) X)) y | y |
            y IN IMAGE g X} /\
    CARD {right_coset G (IMAGE (g:A->A) (IMAGE (f:A->A) X)) y | y |
          y IN IMAGE g X} <= c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[CARD_FINITE_CONG];
      TRANS_TAC LE_TRANS
       `CARD {right_coset G (j:A->bool) x | x | x IN X}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC EQ_IMP_LE THEN MATCH_MP_TAC CARD_EQ_CARD_IMP THEN
        ASM_REWRITE_TAC[];
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `IMAGE (g:A->A) (IMAGE (f:A->A) X)`;
                 `IMAGE (g:A->A) X`; `X:A->bool`] GROUP_INDEX_TOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[];
      ASM SET_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[EXP] THEN
  GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN MATCH_MP_TAC LE_MULT2 THEN
  ASM_REWRITE_TAC[]);;

(* The index of the p-th powers is the same in a subgroup of finite index,   *)
(* in the absence of p-torsion.                                              *)
let GROUP_INDEX_POW_SUBGROUP = prove
 (`!G X Y:A->bool p.
        abelian_group G /\ X subgroup_of G /\ Y subgroup_of G /\
        Y SUBSET X /\ FINITE {right_coset G Y x | x | x IN X} /\
        (!x. x IN X /\ group_pow G x p = group_id G ==> x = group_id G)
        ==> (FINITE {right_coset G {group_pow G x p | x IN X} y | y |
                     y IN X} <=>
             FINITE {right_coset G {group_pow G x p | x IN Y} y | y |
                     y IN Y}) /\
            (FINITE {right_coset G {group_pow G x p | x IN Y} y | y | y IN Y}
             ==> CARD {right_coset G {group_pow G x p | x IN X} y | y |
                       y IN X} =
                 CARD {right_coset G {group_pow G x p | x IN Y} y | y |
                       y IN Y})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = \x:A. group_pow G x p` THEN
  SUBGOAL_THEN
   `{group_pow G x p | x IN X} = IMAGE (P:A->A) X /\
    {group_pow G x p | x IN Y} = IMAGE (P:A->A) Y`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[SIMPLE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism (G,G) (P:A->A)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(X:A->bool) SUBSET group_carrier G /\
                (Y:A->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (P:A->A) X subgroup_of G /\ IMAGE (P:A->A) Y subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (P:A->A) Y SUBSET Y /\ IMAGE P Y SUBSET IMAGE P X /\
    IMAGE (P:A->A) X SUBSET X`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_POW] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `X INTER group_kernel (G,G) (P:A->A) = {group_id G}`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; EXTENSION; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    EXPAND_TAC "P" THEN X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_POW_ID; GROUP_ID] THEN
      MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `P:A->A`; `Y:A->bool`;
                 `X:A->bool`] GROUP_INDEX_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_SETMUL_RID] THEN DISCH_TAC THEN
  ABBREV_TAC `xy = {right_coset G (Y:A->bool) x | x | x IN X}` THEN
  ABBREV_TAC `xpx = {right_coset G (IMAGE (P:A->A) X) x | x | x IN X}` THEN
  ABBREV_TAC `ypy = {right_coset G (IMAGE (P:A->A) Y) x | x | x IN Y}` THEN
  ABBREV_TAC `xpy = {right_coset G (IMAGE (P:A->A) Y) x | x | x IN X}` THEN
  ABBREV_TAC
   `pxpy = {right_coset G (IMAGE (P:A->A) Y) x | x | x IN IMAGE P X}` THEN
  SUBGOAL_THEN
   `FINITE(pxpy:(A->bool)->bool) /\ CARD pxpy = CARD(xy:(A->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_FINITE_CONG; CARD_EQ_CARD_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(xy:(A->bool)->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN EXPAND_TAC "xy" THEN
    REWRITE_TAC[SIMPLE_IMAGE; IMAGE_EQ_EMPTY] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_NONEMPTY THEN EXISTS_TAC `G:A group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(prove
   (`!fx fy fz (a:num) (b:num) (c:num) (d:num).
        ~(c = 0) /\ (fy ==> fz /\ d = c * b) /\ (fx ==> fz /\ d = a * c) /\
        (fz ==> fx /\ fy)
        ==> (fx <=> fy) /\ (fy ==> a = b)`,
    REPEAT GEN_TAC THEN
    MAP_EVERY ASM_CASES_TAC [`fx:bool`; `fy:bool`; `fz:bool`] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(d:num) = a * c` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
    ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN MESON_TAC[])) THEN
  MAP_EVERY EXISTS_TAC
   [`FINITE(xpy:(A->bool)->bool)`; `CARD(xy:(A->bool)->bool)`;
    `CARD(xpy:(A->bool)->bool)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `IMAGE (P:A->A) Y`; `Y:A->bool`; `X:A->bool`]
      GROUP_INDEX_TOWER) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `IMAGE (P:A->A) Y`; `IMAGE (P:A->A) X`;
                   `X:A->bool`] GROUP_INDEX_TOWER) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `IMAGE (P:A->A) Y`; `Y:A->bool`; `X:A->bool`]
      GROUP_INDEX_TOWER_FINITE) THEN
    MP_TAC(ISPECL [`G:A group`; `IMAGE (P:A->A) Y`; `IMAGE (P:A->A) X`;
                   `X:A->bool`] GROUP_INDEX_TOWER_FINITE) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Products of integer powers of an independent finite family.               *)
(* ------------------------------------------------------------------------- *)

(* For an independent finite family e, the group X of the products of        *)
(* integer powers of the e i is free, with [X : X^m] = m^|t|.                *)
let GROUP_INDEX_POW_INDEPENDENT = prove
 (`!G (e:K->A) t m X.
        abelian_group G /\ FINITE t /\
        (!i. i IN t ==> e i IN group_carrier G) /\
        (!n. group_sum G t (\i. group_zpow G (e i) (n i)) = group_id G
             ==> !i. i IN t ==> n i = &0) /\
        ~(m = 0) /\
        X = {group_sum G t (\i. group_zpow G (e i) (n i)) | n | T}
        ==> X subgroup_of G /\
            FINITE {right_coset G {group_pow G x m | x IN X} y | y | y IN X} /\
            CARD {right_coset G {group_pow G x m | x IN X} y | y | y IN X} =
            m EXP CARD t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `S = \n:K->int.
          group_sum (G:A group) t (\i. group_zpow G ((e:K->A) i) (n i))`
  THEN
  SUBGOAL_THEN `X = IMAGE (S:(K->int)->A) (:K->int)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (S:(K->int)->A) n = group_id G ==> !i. i IN t ==> n i = &0`
  ASSUME_TAC THENL [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. (S:(K->int)->A) n IN group_carrier G) /\
    (!n n'. S (\i. n i + n' i) = group_mul G (S n) (S n')) /\
    (!n. S (\i. --(n i)) = group_inv G (S n)) /\
    (!n. group_pow G (S n) m = S (\i. &m * n i)) /\
    (!n n'. (!i. i IN t ==> n i = n' i) ==> S n = S n') /\
    S (\i. &0) = group_id G`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    ASM_SIMP_TAC[GROUP_SUM; ABELIAN_GROUP_SUM_ZPOW_ADD;
                 ABELIAN_GROUP_SUM_ZPOW_NEG; ABELIAN_GROUP_SUM_ZPOW_POW] THEN
    REWRITE_TAC[GROUP_ZPOW_0; GROUP_SUM_ID] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n n'. (S:(K->int)->A) n = S n' ==> !i. i IN t ==> n i = n' i`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(S:(K->int)->A) (\i. n i + --(n' i)) = group_id G`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL_RINV THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o MATCH_MP (ASSUME
       `!n. (S:(K->int)->A) n = group_id G ==> !i. i IN t ==> n i = &0`)) THEN
      REWRITE_TAC[INT_ARITH `a + --b:int = &0 <=> a = b`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (S:(K->int)->A) (:K->int) subgroup_of G` ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE; IN_UNIV] THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      X_GEN_TAC `n:K->int` THEN EXISTS_TAC `\i. --((n:K->int) i)` THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`n:K->int`; `n':K->int`] THEN
      EXISTS_TAC `\i. (n:K->int) i + n' i` THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `{group_pow G x m | x IN IMAGE (S:(K->int)->A) (:K->int)} =
    IMAGE (\n. S (\i. &m * n i)) (:K->int)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF]; ALL_TAC] THEN
  ABBREV_TAC `Xm = IMAGE (\n. (S:(K->int)->A) (\i. &m * n i)) (:K->int)` THEN
  SUBGOAL_THEN `(Xm:A->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "Xm" THEN
    REWRITE_TAC[subgroup_of; SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE; IN_UNIV] THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `\i:K. &0:int` THEN ASM_REWRITE_TAC[INT_MUL_RZERO];
      X_GEN_TAC `n:K->int` THEN EXISTS_TAC `\i. --((n:K->int) i)` THEN
      REWRITE_TAC[INT_MUL_RNEG] THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`n:K->int`; `n':K->int`] THEN
      EXISTS_TAC `\i. (n:K->int) i + n' i` THEN
      ASM_REWRITE_TAC[INT_ADD_LDISTRIB]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. group_div G ((S:(K->int)->A) a) (S b) = S (\i. a i - b i)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_div; INT_ARITH `a - b:int = a + --b`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `R = {r:K->num | (!i. i IN t ==> r i IN {k | k < m}) /\
                    (!i. ~(i IN t) ==> r i = 0)}` THEN
  SUBGOAL_THEN `(R:(K->num)->bool) HAS_SIZE m EXP CARD(t:K->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC HAS_SIZE_FUNSPACE THEN
    ASM_REWRITE_TAC[HAS_SIZE_NUMSEG_LT; HAS_SIZE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{right_coset G Xm y | y | y IN IMAGE (S:(K->int)->A) (:K->int)} =
    IMAGE (\r. right_coset G Xm (S (\i. &(r i)))) R`
  SUBST1_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THENL
     [X_GEN_TAC `n:K->int` THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `\i. if i IN t then num_of_int((n:K->int) i rem &m) else 0` THEN
      CONJ_TAC THENL
       [ALL_TAC;
        EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        CONJ_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS; INT_OF_NUM_EQ] THEN
        ASM_SIMP_TAC[INT_LT_REM; INT_OF_NUM_LT; LE_1]] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
      EXPAND_TAC "Xm" THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
      EXISTS_TAC `\i. (n:K->int) i div &m` THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS; INT_OF_NUM_EQ] THEN
      MP_TAC(SPECL [`(n:K->int) i`; `&m:int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
      X_GEN_TAC `r:K->num` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
      EXISTS_TAC `\i. &((r:K->num) i):int` THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM HAS_SIZE] THEN MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`r1:K->num`; `r2:K->num`] THEN
  EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
  ASM_CASES_TAC `(i:K) IN t` THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  UNDISCH_TAC
   `right_coset G Xm ((S:(K->int)->A) (\i. &(r1 i))) =
    right_coset G Xm (S (\i. &(r2 i)))` THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
  EXPAND_TAC "Xm" THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:K->int` MP_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `i:K` o MATCH_MP (ASSUME
   `!n n'. (S:(K->int)->A) n = S n' ==> !i. i IN t ==> n i = n' i`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
  EXISTS_TAC `&m:int` THEN REWRITE_TAC[int_congruent] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  SUBGOAL_THEN `(r1:K->num) i < m /\ (r2:K->num) i < m` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Norms and differences of an endomorphism.                                 *)
(* ------------------------------------------------------------------------- *)

(* For an endomorphism s, the partial norms x |-> prod_(j < n) s^j x are     *)
(* endomorphisms.                                                            *)
let GROUP_HOMOMORPHISM_ITER_SUM = prove
 (`!G (s:A->A) n.
        abelian_group G /\ group_homomorphism (G,G) s
        ==> group_homomorphism (G,G)
             (\x. group_sum G {j | j < n} (\j. ITER j s x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. group_homomorphism (G,G) (ITER j (s:A->A))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ITER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j x. x IN group_carrier G ==> ITER j (s:A->A) x IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; GROUP_SUM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum G {j | j < n}
      (\j. group_mul G (ITER j (s:A->A) x) (ITER j s y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_MESON_TAC[GROUP_HOMOMORPHISM_MUL];
    MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT]]);;

let GROUP_HOMOMORPHISM_ITER_IN = prove
 (`!G (s:A->A) n x.
        group_homomorphism (G,G) s /\ x IN group_carrier G
        ==> ITER n s x IN group_carrier G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP GROUP_HOMOMORPHISM_ITER) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* s(prod_(j<m) s^j x) = prod_(j<m) s^j(s x).                                *)
let GROUP_ITER_SUM_IMAGE = prove
 (`!G (s:A->A) m x.
        abelian_group G /\ group_homomorphism (G,G) s /\ x IN group_carrier G
        ==> s(group_sum G {j | j < m} (\j. ITER j s x)) =
            group_sum G {j | j < m} (\j. ITER j s (s x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `s:A->A`; `{j:num | j < m}`;
                 `\j. ITER j (s:A->A) x`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT;
                 GROUP_HOMOMORPHISM_ITER_IN];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN
  REWRITE_TAC[o_THM; GSYM(CONJUNCT2 ITER_ALT); ITER]);;

(* prod_(j<m) s^j(s x) * x = prod_(j<m) s^j x * s^m x.                       *)
let GROUP_ITER_SUM_SHIFT = prove
 (`!G (s:A->A) m x.
        abelian_group G /\ group_homomorphism (G,G) s /\ x IN group_carrier G
        ==> group_mul G (group_sum G {j | j < m} (\j. ITER j s (s x))) x =
            group_mul G (group_sum G {j | j < m} (\j. ITER j s x))
                        (ITER m s x)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[NUMSEG_CLAUSES_LT; GROUP_SUM_CLAUSES_EXISTS; ITER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j y. y IN group_carrier G ==> ITER j (s:A->A) y IN group_carrier G`
  ASSUME_TAC THENL [ASM_MESON_TAC[GROUP_HOMOMORPHISM_ITER_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_ITER_IN; ITER_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_NUMSEG_LT_SUC] THEN
  SUBGOAL_THEN `ITER m (s:A->A) (s x) = s(ITER m s x)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 ITER_ALT); ITER]; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 ITER] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = group_sum G {j | j < m} (\j. ITER j (s:A->A) (s x))` THEN
  ABBREV_TAC `b = group_sum G {j | j < m} (\j. ITER j (s:A->A) x)` THEN
  ABBREV_TAC `u = ITER m (s:A->A) x` THEN
  SUBGOAL_THEN
   `(a:A) IN group_carrier G /\ (b:A) IN group_carrier G /\
    (u:A) IN group_carrier G /\ (s:A->A) u IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"; "u"] THEN
    ASM_SIMP_TAC[GROUP_SUM; GSYM(CONJUNCT2 ITER)];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
  TRANS_TAC EQ_TRANS `group_mul G ((s:A->A) u) (group_mul G a x)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

(* If s^n x = x then the norm prod_(j<n) s^j x is invariant under s.         *)
let GROUP_ITER_NORM_SHIFT = prove
 (`!G (s:A->A) n x.
        abelian_group G /\ group_homomorphism (G,G) s /\
        x IN group_carrier G /\ ITER n s x = x
        ==> group_sum G {j | j < n} (\j. ITER j s (s x)) =
            group_sum G {j | j < n} (\j. ITER j s x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `n:num`; `x:A`]
    GROUP_ITER_SUM_SHIFT) THEN
  ASM_SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_SUM]);;

(* The norm of a fixed point is its n-th power.                              *)
let GROUP_ITER_NORM_FIXED = prove
 (`!G (s:A->A) n x.
        abelian_group G /\ x IN group_carrier G /\ s x = x
        ==> group_sum G {j | j < n} (\j. ITER j s x) = group_pow G x n`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `group_sum G {j | j < n} (\j:num. x:A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[ITER_FIXPOINT];
    ASM_SIMP_TAC[ABELIAN_GROUP_SUM_NUMSEG_LT_CONST]]);;

(* phi(prod_(j<m) s^j x) = x / s^m x for phi y = y / s y.                    *)
let GROUP_ITER_SUM_DIV = prove
 (`!G (s:A->A) m x.
        abelian_group G /\ group_homomorphism (G,G) s /\ x IN group_carrier G
        ==> group_div G (group_sum G {j | j < m} (\j. ITER j s x))
                        (s(group_sum G {j | j < m} (\j. ITER j s x))) =
            group_div G x (ITER m s x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ITER_SUM_IMAGE] THEN
  SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_ITER_IN; ITER_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ_DIV; GROUP_SUM;
               GROUP_HOMOMORPHISM_ITER_IN] THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `m:num`; `x:A`]
    GROUP_ITER_SUM_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
  ASM_SIMP_TAC[GROUP_SUM]);;

(* Telescoping: x^n / N x = phi(W x), W x = prod_(m<n) prod_(j<m) s^j x.     *)
let GROUP_ITER_NORM_TELESCOPE = prove
 (`!G (s:A->A) n x.
        abelian_group G /\ group_homomorphism (G,G) s /\ x IN group_carrier G
        ==> group_div G (group_pow G x n)
                        (group_sum G {j | j < n} (\j. ITER j s x)) =
            group_div G
             (group_sum G {m | m < n}
               (\m. group_sum G {j | j < m} (\j. ITER j s x)))
             (s(group_sum G {m | m < n}
                 (\m. group_sum G {j | j < m} (\j. ITER j s x))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`]
    ABELIAN_GROUP_HOMOMORPHISM_DIV_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `\y:A. group_div G y (s y)`;
                 `{m:num | m < n}`;
                 `\m. group_sum G {j | j < m} (\j. ITER j (s:A->A) x)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; GROUP_SUM];
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN ASM_SIMP_TAC[GROUP_ITER_SUM_DIV] THEN
  REWRITE_TAC[group_div] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_MUL; FINITE_RESTRICT; FINITE_NUMSEG_LT;
               GROUP_INV; GROUP_HOMOMORPHISM_ITER_IN] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_INV; FINITE_RESTRICT; FINITE_NUMSEG_LT;
               GROUP_HOMOMORPHISM_ITER_IN] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_NUMSEG_LT_CONST]);;

let GROUP_ITER_DIV_BINOMIAL = prove
 (`!G (s:A->A) m x.
        abelian_group G /\ group_homomorphism (G,G) s /\ x IN group_carrier G
        ==> ITER m (\y. group_div G y (s y)) x =
            group_sum G {j | j < SUC m}
             (\j. group_zpow G (ITER j s x) ((-- &1) pow j * &(binom(m,j))))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_SUM_NUMSEG_LT_SUC; GROUP_ZPOW;
                 GROUP_HOMOMORPHISM_ITER_IN] THEN
    REWRITE_TAC[NUMSEG_CLAUSES_LT; GROUP_SUM_CLAUSES_EXISTS; ITER; binom;
                INT_POW; INT_MUL_LID] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_1; GROUP_MUL_RID];
    REPEAT STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[CONJUNCT2 ITER] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!j y. y IN group_carrier G ==> ITER j (s:A->A) y IN group_carrier G`
  ASSUME_TAC THENL [ASM_MESON_TAC[GROUP_HOMOMORPHISM_ITER_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN group_carrier G ==> (s:A->A) y IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = \j. group_zpow G (ITER j (s:A->A) x)
                        ((-- &1) pow j * &(binom(m,j)))` THEN
  SUBGOAL_THEN `!j. (a:num->A) j IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G {j | j < SUC m}
     (\j. group_zpow G (ITER j (s:A->A) x) ((-- &1) pow j * &(binom(m,j)))) =
    group_sum G {j | j < SUC m} a`
  SUBST1_TAC THENL [EXPAND_TAC "a" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `A = group_sum G {j | j < SUC m} (a:num->A)` THEN
  SUBGOAL_THEN `(A:A) IN group_carrier G /\ (s:A->A) A IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN ASM_SIMP_TAC[GROUP_SUM]; ALL_TAC] THEN
  (* The coefficients of (1 - s)^(m+1) by Pascal's rule *)
  SUBGOAL_THEN
   `!j. group_zpow G (ITER (SUC j) (s:A->A) x)
                    ((-- &1) pow (SUC j) * &(binom(SUC m,SUC j))) =
        group_mul G ((a:num->A) (SUC j))
         (group_zpow G (ITER (SUC j) s x)
                       (--((-- &1) pow j * &(binom(m,j)))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "a" THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[binom; GSYM INT_OF_NUM_ADD; INT_POW] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  (* The inverse of s A *)
  SUBGOAL_THEN
   `group_sum G {j | j < SUC m}
     (\j. group_zpow G (ITER (SUC j) (s:A->A) x)
                       (--((-- &1) pow j * &(binom(m,j))))) =
    group_inv G (s A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN
    MP_TAC(ISPECL [`G:A group`; `G:A group`; `s:A->A`; `{j:num | j < SUC m}`;
                   `a:num->A`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_INV o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; o_THM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    EXPAND_TAC "a" THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`G:A group`; `G:A group`; `s:A->A`]
      GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_NEG; ITER];
    ALL_TAC] THEN
  (* x times the shifted sum of the a j is A *)
  SUBGOAL_THEN
   `group_mul G x
     (group_sum G {j | j < SUC m} (\j. (a:num->A) (SUC j))) = A`
  (LABEL_TAC "s2") THENL
   [MP_TAC(ISPECL [`G:A group`; `a:num->A`; `SUC m`]
      ABELIAN_GROUP_SUM_NUMSEG_LT_SUC_SHIFT) THEN
    MP_TAC(ISPECL [`G:A group`; `a:num->A`; `SUC m`]
      ABELIAN_GROUP_SUM_NUMSEG_LT_SUC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(a:num->A) 0 = x /\ a(SUC m) = group_id G`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [EXPAND_TAC "a" THEN
      ASM_SIMP_TAC[binom; BINOM_LT; ARITH_RULE `m < SUC m`; INT_MUL_RZERO;
                   INT_POW; INT_MUL_LID; ITER; GROUP_ZPOW_0; GROUP_ZPOW_1];
      ASM_SIMP_TAC[GROUP_MUL_LID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REFL_TAC];
    ALL_TAC] THEN
  (* Assemble *)
  MP_TAC(ISPECL
   [`G:A group`;
    `\j. group_zpow G (ITER j (s:A->A) x)
                     ((-- &1) pow j * &(binom(SUC m,j)))`;
    `SUC m`] ABELIAN_GROUP_SUM_NUMSEG_LT_SUC_SHIFT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_zpow G (ITER 0 (s:A->A) x) ((-- &1) pow 0 * &(binom(SUC m,0))) = x`
  SUBST1_TAC THENL
   [REWRITE_TAC[ITER; binom; INT_POW; INT_MUL_LID] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_MUL o
    rand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; GROUP_ZPOW]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_div] THEN
  USE_THEN "s2"
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  ASM_SIMP_TAC[GROUP_SUM; GROUP_INV]);;

(* (1 - s)^(p-1) x = N(x) y^p for a prime p, y a product of powers of the    *)
(* s^j x.                                                                    *)
let GROUP_ITER_DIV_PRIME = prove
 (`!G (s:A->A) p.
        abelian_group G /\ group_homomorphism (G,G) s /\ prime p
        ==> ?d. !x. x IN group_carrier G
                    ==> ITER (p - 1) (\y. group_div G y (s y)) x =
                        group_mul G
                         (group_sum G {j | j < p} (\j. ITER j s x))
                         (group_pow G
                           (group_sum G {j | j < p}
                             (\j. group_zpow G (ITER j s x) (d j))) p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. ?k. j < p ==> (-- &1:int) pow j * &(binom(p - 1,j)) = &1 + &p * k`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j:num < p` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:num`; `j:num`] INT_BINOM_PRIME_PRED_CONG) THEN
    ASM_REWRITE_TAC[int_divides] THEN MATCH_MP_TAC MONO_EXISTS THEN
    INT_ARITH_TAC;
    REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS] THEN
  X_GEN_TAC `d:num->int` THEN DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `SUC(p - 1) = p` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ITER_DIV_BINOMIAL] THEN
  SUBGOAL_THEN
   `!j. ITER j (s:A->A) x IN group_carrier G`
  ASSUME_TAC THENL [ASM_MESON_TAC[GROUP_HOMOMORPHISM_ITER_IN]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G {j | j < p}
     (\j. group_mul G (ITER j (s:A->A) x)
                      (group_pow G (group_zpow G (ITER j s x) (d j)) p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_1; GSYM GROUP_NPOW] THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL; INT_MUL_SYM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_MUL; FINITE_RESTRICT; FINITE_NUMSEG_LT;
               GROUP_POW; GROUP_ZPOW] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC ABELIAN_GROUP_SUM_POW THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; GROUP_ZPOW]);;

(* ------------------------------------------------------------------------- *)
(* Herbrand quotients.                                                       *)
(* ------------------------------------------------------------------------- *)

(* For endomorphisms f, g with f g = g f = 1, and a stable subgroup M of     *)
(* finite index, [ker g : f G][ker f INTER M : g M] =                        *)
(* [ker g INTER M : f M][ker f : g G] (the two Herbrand quotients agree).    *)
let GROUP_HERBRAND_INDEX_SUBGROUP =
  let lemma = prove
   (`!a b c d n u e x1 x2 y1 y2 x1' x2' y1' y2':num.
          n = y1 * c /\ n = a * x1 /\ u = y2 * b /\ u = d * x2 /\
          e = x2' * y1' /\ e = x1' * y2' /\
          x1 = x1' /\ x2 = x2' /\ y1 = y1' /\ y2 = y2' /\ ~(e = 0)
          ==> a * b = c * d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a * b) * e = (c * d) * (e:num)` MP_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC NUM_RING;
      ASM_REWRITE_TAC[EQ_MULT_RCANCEL]]) in
  prove
 (`!G (f:A->A) g M.
        abelian_group G /\ group_homomorphism (G,G) f /\
        group_homomorphism (G,G) g /\
        (!x. x IN group_carrier G
             ==> f(g x) = group_id G /\ g(f x) = group_id G) /\
        M subgroup_of G /\ IMAGE f M SUBSET M /\ IMAGE g M SUBSET M /\
        FINITE {right_coset G M x | x | x IN group_carrier G} /\
        FINITE {right_coset G (IMAGE f M) x | x |
                x IN M INTER group_kernel (G,G) g} /\
        FINITE {right_coset G (IMAGE g M) x | x |
                x IN M INTER group_kernel (G,G) f}
        ==> FINITE {right_coset G (IMAGE f (group_carrier G)) x | x |
                    x IN group_kernel (G,G) g} /\
            FINITE {right_coset G (IMAGE g (group_carrier G)) x | x |
                    x IN group_kernel (G,G) f} /\
            CARD {right_coset G (IMAGE f (group_carrier G)) x | x |
                  x IN group_kernel (G,G) g} *
            CARD {right_coset G (IMAGE g M) x | x |
                  x IN M INTER group_kernel (G,G) f} =
            CARD {right_coset G (IMAGE f M) x | x |
                  x IN M INTER group_kernel (G,G) g} *
            CARD {right_coset G (IMAGE g (group_carrier G)) x | x |
                  x IN group_kernel (G,G) f}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(M:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (G,G) (g:A->A) subgroup_of G /\
    group_kernel (G,G) (f:A->A) subgroup_of G /\
    IMAGE (f:A->A) (group_carrier G) subgroup_of G /\
    IMAGE (f:A->A) M subgroup_of G /\
    IMAGE (g:A->A) (group_carrier G) subgroup_of G /\
    IMAGE (g:A->A) M subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier G INTER group_kernel (G,G) (f:A->A) =
    group_kernel (G,G) f /\
    group_carrier G INTER group_kernel (G,G) (g:A->A) =
    group_kernel (G,G) g`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel] THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `f:A->A`; `M:A->bool`;
                 `group_carrier G:A->bool`] GROUP_INDEX_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `g:A->A`; `M:A->bool`;
                 `group_carrier G:A->bool`] GROUP_INDEX_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (f:A->A) (group_carrier G) SUBSET group_kernel (G,G) g /\
    IMAGE (f:A->A) M SUBSET IMAGE f (group_carrier G) /\
    IMAGE (f:A->A) M SUBSET M INTER group_kernel (G,G) g /\
    IMAGE (g:A->A) (group_carrier G) SUBSET group_kernel (G,G) f /\
    IMAGE (g:A->A) M SUBSET IMAGE g (group_carrier G) /\
    IMAGE (g:A->A) M SUBSET M INTER group_kernel (G,G) f`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th = `group_homomorphism (G,G) (f:A->A)`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th = `group_homomorphism (G,G) (g:A->A)`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    REWRITE_TAC[group_kernel; SUBSET; FORALL_IN_IMAGE; IN_INTER;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC `FE = group_kernel (G,G) (g:A->A)` THEN
  ABBREV_TAC `UE = group_kernel (G,G) (f:A->A)` THEN
  ABBREV_TAC `NE = IMAGE (f:A->A) (group_carrier G)` THEN
  ABBREV_TAC `NM = IMAGE (f:A->A) M` THEN
  ABBREV_TAC `PE = IMAGE (g:A->A) (group_carrier G)` THEN
  ABBREV_TAC `PM = IMAGE (g:A->A) M` THEN
  ABBREV_TAC `FM = (M:A->bool) INTER FE` THEN
  ABBREV_TAC `UM = (M:A->bool) INTER UE` THEN
  ABBREV_TAC `MF = group_setmul G M (FE:A->bool)` THEN
  ABBREV_TAC `MU = group_setmul G M (UE:A->bool)` THEN
  SUBGOAL_THEN
   `(FM:A->bool) subgroup_of G /\ (UM:A->bool) subgroup_of G /\
    (MF:A->bool) subgroup_of G /\ (MU:A->bool) subgroup_of G /\
    (M:A->bool) SUBSET MF /\ (M:A->bool) SUBSET MU /\
    (MF:A->bool) SUBSET group_carrier G /\
    (MU:A->bool) SUBSET group_carrier G /\
    (FE:A->bool) SUBSET group_carrier G /\
    (UE:A->bool) SUBSET group_carrier G /\
    (FM:A->bool) SUBSET FE /\ (UM:A->bool) SUBSET UE`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["MF"; "MU"; "FM"; "UM"] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_SETMUL; GROUP_SETMUL_INC;
                 INTER_SUBSET; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{right_coset G FM y | y | y IN FE} =_c
    {right_coset G (M:A->bool) x | x | x IN MF} /\
    {right_coset G UM y | y | y IN UE} =_c
    {right_coset G (M:A->bool) x | x | x IN MU}`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["MF"; "MU"] THEN
    ASM_SIMP_TAC[GROUP_RIGHT_COSETS_SETMUL] THEN
    MAP_EVERY EXPAND_TAC ["FM"; "UM"] THEN
    ONCE_REWRITE_TAC[INTER_COMM] THEN CONJ_TAC THEN
    MATCH_MP_TAC GROUP_INDEX_INTER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Towers over M *)
  MP_TAC(ISPECL [`G:A group`; `M:A->bool`; `MF:A->bool`;
                 `group_carrier G:A->bool`] GROUP_INDEX_TOWER_FINITE) THEN
  MP_TAC(ISPECL [`G:A group`; `M:A->bool`; `MU:A->bool`;
                 `group_carrier G:A->bool`] GROUP_INDEX_TOWER_FINITE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `M:A->bool`; `MF:A->bool`;
                 `group_carrier G:A->bool`] GROUP_INDEX_TOWER) THEN
  MP_TAC(ISPECL [`G:A group`; `M:A->bool`; `MU:A->bool`;
                 `group_carrier G:A->bool`] GROUP_INDEX_TOWER) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBSET_REFL] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  (* Finiteness of the pieces *)
  SUBGOAL_THEN
   `FINITE {right_coset G NM y | y | y IN NE} /\
    FINITE {right_coset G PM y | y | y IN PE} /\
    FINITE {right_coset G FM y | y | y IN FE} /\
    FINITE {right_coset G (UM:A->bool) y | y | y IN UE}`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CARD_FINITE_CONG]; ALL_TAC] THEN
  (* Towers in F(G) and U(G) *)
  MP_TAC(ISPECL [`G:A group`; `NM:A->bool`; `FM:A->bool`; `FE:A->bool`]
    GROUP_INDEX_TOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`G:A group`; `PM:A->bool`; `UM:A->bool`; `UE:A->bool`]
    GROUP_INDEX_TOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`G:A group`; `NM:A->bool`; `NE:A->bool`; `FE:A->bool`]
    GROUP_INDEX_TOWER_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`G:A group`; `PM:A->bool`; `PE:A->bool`; `UE:A->bool`]
    GROUP_INDEX_TOWER_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`G:A group`; `NM:A->bool`; `NE:A->bool`; `FE:A->bool`]
    GROUP_INDEX_TOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`G:A group`; `PM:A->bool`; `PE:A->bool`; `UE:A->bool`]
    GROUP_INDEX_TOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC)] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  (* Arithmetic *)
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC
   [`CARD {right_coset G (NM:A->bool) x | x | x IN FE}`;
    `CARD {right_coset G (PM:A->bool) x | x | x IN UE}`;
    `CARD {right_coset G (M:A->bool) x | x | x IN group_carrier G}`;
    `CARD {right_coset G (NM:A->bool) x | x | x IN NE}`;
    `CARD {right_coset G (PM:A->bool) x | x | x IN PE}`;
    `CARD {right_coset G (FM:A->bool) x | x | x IN FE}`;
    `CARD {right_coset G (UM:A->bool) x | x | x IN UE}`;
    `CARD {right_coset G (MU:A->bool) x | x | x IN group_carrier G}`;
    `CARD {right_coset G (MF:A->bool) x | x | x IN group_carrier G}`;
    `CARD {right_coset G (M:A->bool) x | x | x IN MF}`;
    `CARD {right_coset G (M:A->bool) x | x | x IN MU}`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CARD_EQ_0; SIMPLE_IMAGE; IMAGE_EQ_EMPTY;
                 GROUP_CARRIER_NONEMPTY]]);;

(* For endomorphisms N, D of an abelian group with N D = D N = 1 on a stable *)
(* subgroup M without p-torsion, FM = ker D and UM = ker N in M, N a = a^p   *)
(* on FM, UM^p <= D M and D^(p-1) UM <= UM^p, and a subgroup A <= FM of      *)
(* finite index with [M:M^p] = [A:A^p]^p p^(p-1): p [FM : N M] <=            *)
(* [UM : D M].                                                               *)
let GROUP_HERBRAND_INDEX_LE =
  let arith = prove
   (`!a b c q r t p:num.
          a = r * t /\ b = a EXP (p - 1) * p EXP (p - 1) /\ b <= c /\
          c <= (q * t) EXP (p - 1) /\ ~(t = 0) /\ 2 <= p
          ==> p * r <= q`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `((p * r) * t) EXP (p - 1) <= (q * t) EXP (p - 1)` MP_TAC THENL
     [TRANS_TAC LE_TRANS `c:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(b:num) <= c` THEN ASM_REWRITE_TAC[GSYM MULT_EXP] THEN
      REWRITE_TAC[MULT_AC];
      ASM_SIMP_TAC[EXP_MONO_LE; ARITH_RULE `2 <= p ==> ~(p - 1 = 0)`] THEN
      ASM_REWRITE_TAC[LE_MULT_RCANCEL]])
  and cardeq = prove
   (`!(s:A->bool) (t:B->bool).
          s =_c t /\ (FINITE s \/ FINITE t)
          ==> FINITE s /\ FINITE t /\ CARD s = CARD t`,
    MESON_TAC[CARD_FINITE_CONG; CARD_EQ_CARD_IMP])
  and powset = prove
   (`!G p (X:A->bool).
          {group_pow G x p | x IN X} = IMAGE (\x. group_pow G x p) X`,
    REWRITE_TAC[SIMPLE_IMAGE]) in
  prove
 (`!G (N:A->A) D M A p.
        abelian_group G /\ group_homomorphism (G,G) N /\
        group_homomorphism (G,G) D /\ 2 <= p /\
        M subgroup_of G /\ IMAGE N M SUBSET M /\ IMAGE D M SUBSET M /\
        (!x. x IN M ==> N(D x) = group_id G /\ D(N x) = group_id G) /\
        (!x. x IN M ==> (group_pow G x p = group_id G <=> x = group_id G)) /\
        (!x. x IN M INTER group_kernel (G,G) D ==> N x = group_pow G x p) /\
        (!x. x IN M INTER group_kernel (G,G) N
             ==> group_pow G x p IN IMAGE D M) /\
        (!x. x IN M INTER group_kernel (G,G) N
             ==> ITER (p - 1) D x IN
                 IMAGE (\y. group_pow G y p) (M INTER group_kernel (G,G) N)) /\
        A subgroup_of G /\ A SUBSET M INTER group_kernel (G,G) D /\
        FINITE {right_coset G A x | x | x IN M INTER group_kernel (G,G) D} /\
        FINITE {right_coset G {group_pow G x p | x IN A} y | y | y IN A} /\
        FINITE {right_coset G {group_pow G x p | x IN M} y | y | y IN M} /\
        CARD {right_coset G {group_pow G x p | x IN M} y | y | y IN M} =
        CARD {right_coset G {group_pow G x p | x IN A} y | y | y IN A}
        EXP p * p EXP (p - 1)
        ==> FINITE {right_coset G (IMAGE N M) y | y |
                    y IN M INTER group_kernel (G,G) D} /\
            FINITE {right_coset G (IMAGE D M) y | y |
                    y IN M INTER group_kernel (G,G) N} /\
            p * CARD {right_coset G (IMAGE N M) y | y |
                      y IN M INTER group_kernel (G,G) D} <=
            CARD {right_coset G (IMAGE D M) y | y |
                  y IN M INTER group_kernel (G,G) N}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = \x:A. group_pow G x p` THEN
  SUBGOAL_THEN
   `!X:A->bool. {group_pow G x p | x IN X} = IMAGE (P:A->A) X`
  (fun th -> REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[SIMPLE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism (G,G) (P:A->A)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(M:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN M ==> (N:A->A) x IN M) /\ (!x. x IN M ==> (D:A->A) x IN M) /\
    (!x. x IN M ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `FM = (M:A->bool) INTER group_kernel (G,G) D` THEN
  ABBREV_TAC `UM = (M:A->bool) INTER group_kernel (G,G) N` THEN
  SUBGOAL_THEN
   `!x:A. (x IN FM <=> x IN M /\ (D:A->A) x = group_id G) /\
          (x IN UM <=> x IN M /\ (N:A->A) x = group_id G)`
  (LABEL_TAC "mem") THENL
   [MAP_EVERY EXPAND_TAC ["FM"; "UM"] THEN
    REWRITE_TAC[IN_INTER; group_kernel; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* Subgroups *)
  SUBGOAL_THEN
   `!h:A->bool. h subgroup_of G
                ==> IMAGE N h subgroup_of G /\ IMAGE D h subgroup_of G /\
                    IMAGE P h subgroup_of G /\
                    IMAGE (ITER (p - 1) D) h subgroup_of G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ITER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(FM:A->bool) subgroup_of G /\ (UM:A->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["FM"; "UM"] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_GROUP_KERNEL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (N:A->A) M subgroup_of G /\ IMAGE (D:A->A) M subgroup_of G /\
    IMAGE (D:A->A) UM subgroup_of G /\ IMAGE (P:A->A) M subgroup_of G /\
    IMAGE (P:A->A) FM subgroup_of G /\ IMAGE (P:A->A) UM subgroup_of G /\
    IMAGE (P:A->A) A subgroup_of G /\
    IMAGE (P:A->A) (IMAGE N M) subgroup_of G /\
    IMAGE (ITER (p - 1) D) (UM:A->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* Inclusions *)
  SUBGOAL_THEN
   `!h:A->bool. h subgroup_of G ==> IMAGE P h SUBSET h`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[IN_SUBGROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(FM:A->bool) SUBSET M /\ (UM:A->bool) SUBSET M /\
    IMAGE (N:A->A) M SUBSET FM /\ IMAGE (D:A->A) M SUBSET UM /\
    IMAGE (P:A->A) FM SUBSET IMAGE N M /\ IMAGE (P:A->A) UM SUBSET IMAGE D M /\
    IMAGE (D:A->A) UM SUBSET IMAGE D M /\
    IMAGE (ITER (p - 1) D) UM SUBSET IMAGE P UM`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "P" THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:A` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* p-torsion consequences *)
  SUBGOAL_THEN `(UM:A->bool) INTER IMAGE P M = IMAGE P UM` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN X_GEN_TAC `z:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
       (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `y:A` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_pow G ((N:A->A) y) p = group_id G` MP_TAC THENL
       [UNDISCH_TAC `(N:A->A) (P(y:A)) = group_id G` THEN
        EXPAND_TAC "P" THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `G:A group`; `N:A->A`]
          GROUP_HOMOMORPHISM_POW) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      REWRITE_TAC[SUBSET_INTER] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(FM:A->bool) SUBSET group_carrier G /\ (UM:A->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN FM ==> (group_pow G x p = group_id G <=> x = group_id G)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "mem" (K ALL_TAC) THEN
  (* [FM : FM^p] = [A : A^p] *)
  MP_TAC(ISPECL [`G:A group`; `FM:A->bool`; `A:A->bool`; `p:num`]
    GROUP_INDEX_POW_SUBGROUP) THEN
  ASM_REWRITE_TAC[powset] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
  (* [FM : N M] and [N M : FM^p] are finite *)
  MP_TAC(ISPECL [`G:A group`; `IMAGE (P:A->A) FM`; `IMAGE (N:A->A) M`;
                 `FM:A->bool`] GROUP_INDEX_TOWER_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* [N M : (N M)^p] = [FM : FM^p] *)
  MP_TAC(ISPECL [`G:A group`; `FM:A->bool`; `IMAGE (N:A->A) M`; `p:num`]
    GROUP_INDEX_POW_SUBGROUP) THEN
  ASM_REWRITE_TAC[powset] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMP_CONJ] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* [M : M^p] = [N M : (N M)^p] [UM : UM^p] *)
  SUBGOAL_THEN
   `group_setmul G (IMAGE (P:A->A) M) UM subgroup_of G /\
    IMAGE (P:A->A) M SUBSET group_setmul G (IMAGE P M) UM /\
    group_setmul G (IMAGE (P:A->A) M) UM SUBSET M`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_SETMUL; GROUP_SETMUL_INC] THEN
    REWRITE_TAC[group_setmul; SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `IMAGE (P:A->A) M`;
                 `group_setmul G (IMAGE (P:A->A) M) UM`; `M:A->bool`]
    GROUP_INDEX_TOWER_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `IMAGE (P:A->A) M`;
                 `group_setmul G (IMAGE (P:A->A) M) UM`; `M:A->bool`]
    GROUP_INDEX_TOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `IMAGE (N:A->A) (IMAGE P M) = IMAGE P (IMAGE N M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    EXPAND_TAC "P" THEN
    MP_TAC(ISPECL [`G:A group`; `G:A group`; `N:A->A`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `N:A->A`; `IMAGE (P:A->A) M`;
                 `M:A->bool`] GROUP_INDEX_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `IMAGE (P:A->A) M`; `UM:A->bool`]
    GROUP_RIGHT_COSETS_SETMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL [`G:A group`; `UM:A->bool`; `IMAGE (P:A->A) M`]
    GROUP_INDEX_INTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE {right_coset G (IMAGE (P:A->A) UM) x | x | x IN UM} /\
    CARD {right_coset G (IMAGE (P:A->A) UM) x | x | x IN UM} =
    CARD {right_coset G (IMAGE (P:A->A) M) x | x | x IN UM} /\
    CARD {right_coset G (IMAGE (P:A->A) (IMAGE N M)) x | x | x IN IMAGE N M} =
    CARD {right_coset G (group_setmul G (IMAGE (P:A->A) M) UM) x | x | x IN M}`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
       [`{right_coset G (IMAGE (P:A->A) UM) x | x | x IN UM}`;
        `{right_coset G (IMAGE (P:A->A) M) x | x | x IN UM}`]
       cardeq) THEN
    MP_TAC(ISPECL
       [`{right_coset G (IMAGE (P:A->A) (IMAGE (N:A->A) M)) x | x |
          x IN IMAGE (N:A->A) M}`;
        `{right_coset G (group_setmul G (IMAGE (P:A->A) M) UM) x | x |
          x IN M}`]
       cardeq) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* [UM : UM^p] = [FM : FM^p]^(p-1) p^(p-1) *)
  SUBGOAL_THEN
   `CARD {right_coset G (IMAGE (P:A->A) A) y | y | y IN A} *
    CARD {right_coset G (IMAGE (P:A->A) UM) x | x | x IN UM} =
    CARD {right_coset G (IMAGE (P:A->A) A) y | y | y IN A} EXP p *
    p EXP (p - 1)`
  MP_TAC THENL
   [REWRITE_TAC[SYM(ASSUME
     `CARD {right_coset G (IMAGE (P:A->A) M) y | y | y IN M} =
      CARD {right_coset G (IMAGE (P:A->A) A) y | y | y IN A} EXP p *
      p EXP (p - 1)`)] THEN
    REWRITE_TAC[ASSUME
     `CARD {right_coset G (IMAGE (P:A->A) M) x | x | x IN M} =
      CARD {right_coset G (group_setmul G (IMAGE (P:A->A) M) UM) x | x |
            x IN M} *
      CARD {right_coset G (IMAGE (P:A->A) M) x | x | x IN UM}`] THEN
    REWRITE_TAC[ASSUME
     `CARD {right_coset G (IMAGE (P:A->A) A) y | y | y IN A} =
      CARD {right_coset G (IMAGE (P:A->A) (IMAGE (N:A->A) M)) y | y |
            y IN IMAGE N M}`] THEN
    REWRITE_TAC[ASSUME
     `CARD {right_coset G (IMAGE (P:A->A) (IMAGE (N:A->A) M)) x | x |
            x IN IMAGE N M} =
      CARD {right_coset G (group_setmul G (IMAGE (P:A->A) M) UM) x | x |
            x IN M}`] THEN
    REWRITE_TAC[ASSUME
     `CARD {right_coset G (IMAGE (P:A->A) UM) x | x | x IN UM} =
      CARD {right_coset G (IMAGE (P:A->A) M) x | x | x IN UM}`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(CARD {right_coset G (IMAGE (P:A->A) A) y | y | y IN A} = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[SIMPLE_IMAGE; IMAGE_EQ_EMPTY] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_NONEMPTY THEN EXISTS_TAC `G:A group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x EXP p = x * x EXP (p - 1)` (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  REWRITE_TAC[EQ_MULT_LCANCEL; ASSUME
   `~(CARD {right_coset G (IMAGE (P:A->A) A) y | y | y IN A} = 0)`] THEN
  REWRITE_TAC[SYM(ASSUME
   `CARD {right_coset G (IMAGE (P:A->A) FM) y | y | y IN FM} =
    CARD {right_coset G (IMAGE (P:A->A) A) y | y | y IN A}`)] THEN
  DISCH_THEN(LABEL_TAC "b") THEN
  (* [UM : D M] is finite *)
  MP_TAC(ISPECL [`G:A group`; `IMAGE (P:A->A) UM`; `IMAGE (D:A->A) M`;
                 `UM:A->bool`] GROUP_INDEX_TOWER_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* [D M : D UM] = [M : FM UM] = [N M : FM^p] *)
  SUBGOAL_THEN `IMAGE (N:A->A) FM = IMAGE P FM` ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_EQ THEN EXPAND_TAC "P" THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_setmul G UM FM = group_setmul G FM (UM:A->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_SETMUL_SYM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `D:A->A`; `UM:A->bool`;
                 `M:A->bool`] GROUP_INDEX_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `N:A->A`; `FM:A->bool`;
                 `M:A->bool`] GROUP_INDEX_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`{right_coset G (IMAGE (P:A->A) FM) y | y | y IN IMAGE (N:A->A) M}`;
    `{right_coset G (group_setmul G FM (UM:A->bool)) x | x | x IN M}`]
   cardeq) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{right_coset G (IMAGE (D:A->A) UM) y | y | y IN IMAGE (D:A->A) M}`;
    `{right_coset G (group_setmul G FM (UM:A->bool)) x | x | x IN M}`]
   cardeq) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* [UM : D UM] = [UM : D M] [D M : D UM] *)
  MP_TAC(ISPECL [`G:A group`; `IMAGE (D:A->A) UM`; `IMAGE (D:A->A) M`;
                 `UM:A->bool`] GROUP_INDEX_TOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h"))] THEN
  (* [UM : D^(p-1) UM] <= [UM : D UM]^(p-1) *)
  MP_TAC(ISPECL [`G:A group`; `D:A->A`; `UM:A->bool`; `p - 1`]
    GROUP_INDEX_ITER_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "i"))] THEN
  (* [UM : UM^p] <= [UM : D^(p-1) UM] *)
  MP_TAC(ISPECL [`G:A group`; `IMAGE (ITER (p - 1) (D:A->A)) UM`;
                 `IMAGE (P:A->A) UM`; `UM:A->bool`] GROUP_INDEX_MONO_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "j"))] THEN
  (* [FM : FM^p] = [FM : N M] [N M : FM^p] *)
  MP_TAC(ISPECL [`G:A group`; `IMAGE (P:A->A) FM`; `IMAGE (N:A->A) M`;
                 `FM:A->bool`] GROUP_INDEX_TOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "k"))] THEN
  SUBGOAL_THEN
   `~(CARD {right_coset G (IMAGE (P:A->A) FM) y | y |
            y IN IMAGE (N:A->A) M} = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[SIMPLE_IMAGE; IMAGE_EQ_EMPTY] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_NONEMPTY THEN EXISTS_TAC `G:A group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC arith THEN
  MAP_EVERY EXISTS_TAC
   [`CARD {right_coset G (IMAGE (P:A->A) FM) y | y | y IN FM}`;
    `CARD {right_coset G (IMAGE (P:A->A) UM) y | y | y IN UM}`;
    `CARD {right_coset G (IMAGE (ITER (p - 1) (D:A->A)) UM) y | y |
           y IN UM}`;
    `CARD {right_coset G (IMAGE (P:A->A) FM) y | y |
           y IN IMAGE (N:A->A) M}`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "k" ACCEPT_TAC;
    USE_THEN "b" ACCEPT_TAC;
    USE_THEN "j" ACCEPT_TAC;
    USE_THEN "i" MP_TAC THEN USE_THEN "h" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[ASSUME
     `CARD {right_coset G (IMAGE (D:A->A) UM) y | y | y IN IMAGE D M} =
      CARD {right_coset G (group_setmul G FM (UM:A->bool)) x | x | x IN M}`]
    THEN
    REWRITE_TAC[SYM(ASSUME
     `CARD {right_coset G (IMAGE (P:A->A) FM) y | y |
            y IN IMAGE (N:A->A) M} =
      CARD {right_coset G (group_setmul G FM (UM:A->bool)) x | x | x IN M}`)];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* For an endomorphism s of an abelian group G with s^p = 1, p prime, and a  *)
(* stable subgroup M of finite index without p-torsion whose fixed part      *)
(* contains a subgroup A of finite index with [M:M^p] = [A:A^p]^p p^(p-1)    *)
(* (that is, rank M + 1 = p (rank A + 1)), the Herbrand quotient of G is at  *)
(* most 1 / p: p [F : N G] <= [U : (1 - s) G], with F the fixed points, U    *)
(* the kernel of the norm N x = prod_(j<p) s^j x.                            *)
let GROUP_CYCLIC_HERBRAND_INDEX_LE =
  let lemma = prove
   (`!a1 a2 b1 b2 p:num.
          p * a2 <= b2 /\ a1 * b2 = a2 * b1 /\ ~(a2 = 0) ==> p * a1 <= b1`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `a2 * (p * a1) <= a2 * (b1:num)` MP_TAC THENL
     [TRANS_TAC LE_TRANS `a1 * b2:num` THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[ARITH_RULE `a2 * p * a1 = a1 * p * a2:num`] THEN
        ASM_REWRITE_TAC[LE_MULT_LCANCEL];
        ASM_REWRITE_TAC[LE_REFL]];
      ASM_REWRITE_TAC[LE_MULT_LCANCEL]]) in
  prove
 (`!G (s:A->A) p M A.
        abelian_group G /\ group_homomorphism (G,G) s /\ prime p /\
        (!x. x IN group_carrier G ==> ITER p s x = x) /\
        M subgroup_of G /\ IMAGE s M SUBSET M /\
        FINITE {right_coset G M x | x | x IN group_carrier G} /\
        (!x. x IN M /\ group_pow G x p = group_id G ==> x = group_id G) /\
        A subgroup_of G /\ A SUBSET {x | x IN M /\ s x = x} /\
        FINITE {right_coset G A x | x | x IN {x | x IN M /\ s x = x}} /\
        FINITE {right_coset G {group_pow G x p | x IN A} y | y | y IN A} /\
        FINITE {right_coset G {group_pow G x p | x IN M} y | y | y IN M} /\
        CARD {right_coset G {group_pow G x p | x IN M} y | y | y IN M} =
        CARD {right_coset G {group_pow G x p | x IN A} y | y | y IN A}
        EXP p * p EXP (p - 1)
        ==> FINITE {right_coset G
                     (IMAGE (\x. group_sum G {j | j < p} (\j. ITER j s x))
                            (group_carrier G)) y | y |
                    y IN {x | x IN group_carrier G /\ s x = x}} /\
            FINITE {right_coset G
                     (IMAGE (\x. group_div G x (s x)) (group_carrier G)) y |
                    y | y IN {x | x IN group_carrier G /\
                                  group_sum G {j | j < p} (\j. ITER j s x) =
                                  group_id G}} /\
            p * CARD {right_coset G
                       (IMAGE (\x. group_sum G {j | j < p} (\j. ITER j s x))
                              (group_carrier G)) y | y |
                      y IN {x | x IN group_carrier G /\ s x = x}} <=
            CARD {right_coset G
                   (IMAGE (\x. group_div G x (s x)) (group_carrier G)) y |
                  y | y IN {x | x IN group_carrier G /\
                                group_sum G {j | j < p} (\j. ITER j s x) =
                                group_id G}}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(M:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (s:A->A) x IN group_carrier G) /\
    (!n x. x IN group_carrier G ==> ITER n (s:A->A) x IN group_carrier G) /\
    (!n x. x IN M ==> ITER n (s:A->A) x IN M)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
      SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ASM_SMT_TAC[GROUP_HOMOMORPHISM_ITER_IN];
      INDUCT_TAC THEN ASM_SIMP_TAC[ITER] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  (* The set conversions, before abbreviating *)
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\ (s:A->A) x = x} =
    group_kernel (G,G) (\x. group_div G x (s x)) /\
    {x | x IN M /\ (s:A->A) x = x} =
    M INTER group_kernel (G,G) (\x. group_div G x (s x)) /\
    {x | x IN group_carrier G /\
         group_sum G {j | j < p} (\j. ITER j (s:A->A) x) = group_id G} =
    group_kernel (G,G) (\x. group_sum G {j | j < p} (\j. ITER j s x))`
  (fun th -> REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM; IN_INTER] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    TRY(ASM_CASES_TAC `(x:A) IN M`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN TRY(ASM_SMT_TAC[]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `N = \x:A. group_sum G {j | j < p} (\j. ITER j (s:A->A) x)` THEN
  ABBREV_TAC `D = \x:A. group_div G x ((s:A->A) x)` THEN
  SUBGOAL_THEN
   `group_homomorphism (G,G) (N:A->A) /\ group_homomorphism (G,G) (D:A->A)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["N"; "D"] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ITER_SUM;
                 ABELIAN_GROUP_HOMOMORPHISM_DIV_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (N:A->A) x IN group_carrier G) /\
    (!x. x IN group_carrier G ==> (D:A->A) x IN group_carrier G) /\
    (!x. x IN M ==> (s:A->A) x IN M)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,G) (N:A->A)`;
      UNDISCH_TAC `group_homomorphism (G,G) (D:A->A)`;
      ASM SET_TAC[]] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (N:A->A)(s x) = N x /\ (s:A->A)(N x) = N x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "N" THEN
    ASM_SIMP_TAC[GROUP_ITER_SUM_IMAGE; GROUP_ITER_NORM_SHIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (N:A->A)(D x) = group_id G /\ (D:A->A)(N x) = group_id G`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [EXPAND_TAC "D" THEN
      MP_TAC(ISPECL [`G:A group`; `G:A group`; `N:A->A`]
        GROUP_HOMOMORPHISM_DIV) THEN
      ASM_SIMP_TAC[GROUP_DIV_REFL];
      EXPAND_TAC "D" THEN ASM_SIMP_TAC[GROUP_DIV_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (N:A->A) M SUBSET M /\ IMAGE (D:A->A) M SUBSET M`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MAP_EVERY EXPAND_TAC ["N"; "D"] THEN
    CONJ_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN M ==> (group_pow G x p = group_id G <=> x = group_id G)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SIMP_TAC[GROUP_POW_ID]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `!x:A. x IN M /\ group_pow G x p = group_id G
                      ==> x = group_id G`)) THEN
  (* Fixed points: N a = a^p *)
  SUBGOAL_THEN
   `!x:A. x IN M INTER group_kernel (G,G) D ==> N x = group_pow G x p`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTER; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN EXPAND_TAC "N" THEN
    MATCH_MP_TAC GROUP_ITER_NORM_FIXED THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(D:A->A) x = group_id G` THEN EXPAND_TAC "D" THEN
    ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* Telescoping: x^p = D(W x) for x of norm 1 *)
  SUBGOAL_THEN
   `!x:A. x IN M INTER group_kernel (G,G) N
          ==> group_pow G x p IN IMAGE D M`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTER; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum G {j | j < p} (\j. ITER j (s:A->A) x) = group_id G`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(N:A->A) x = group_id G` THEN EXPAND_TAC "N" THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `s:A->A`; `p:num`; `x:A`]
      GROUP_ITER_NORM_TELESCOPE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_div; GROUP_INV_ID] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_POW] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `group_sum G {m | m < p}
       (\m. group_sum G {j | j < m} (\j. ITER j (s:A->A) x))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "D" THEN REWRITE_TAC[group_div];
      MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_SUM THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* Binomial: D^(p-1) x is the p-th power of a norm-1 element *)
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `p:num`] GROUP_ITER_DIV_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:num->int`) THEN
  SUBGOAL_THEN
   `!x:A. x IN M INTER group_kernel (G,G) N
          ==> ITER (p - 1) D x IN
              IMAGE (\y. group_pow G y p) (M INTER group_kernel (G,G) N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTER; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `y = group_sum G {j | j < p}
           (\j. group_zpow G (ITER j (s:A->A) x) (d j))` THEN
    SUBGOAL_THEN `(y:A) IN M` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN MATCH_MP_TAC IN_SUBGROUP_SUM THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ZPOW];
      ALL_TAC] THEN
    SUBGOAL_THEN `ITER (p - 1) (D:A->A) x = group_pow G y p` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `group_sum G {j | j < p} (\j. ITER j (s:A->A) x) = group_id G`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(N:A->A) x = group_id G` THEN EXPAND_TAC "N" THEN
        REWRITE_TAC[];
        MATCH_MP_TAC GROUP_MUL_LID THEN MATCH_MP_TAC GROUP_POW THEN
        ASM SET_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:A` THEN
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G ((N:A->A) y) p = group_id G` MP_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `G:A group`; `N:A->A`]
        GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        W(MP_TAC o PART_MATCH (rand o rand) th o lhand o snd))
      THEN ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      UNDISCH_THEN `ITER (p - 1) (D:A->A) x = group_pow G y p`
       (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `p - 1 = SUC(p - 2)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[ITER]] THEN
      MP_TAC(SPEC `ITER (p - 2) (D:A->A) x` (ASSUME
       `!x. x IN group_carrier G
            ==> (N:A->A)((D:A->A) x) = group_id G /\ D(N x) = group_id G`))
      THEN
      ANTS_TAC THENL [ASM_SMT_TAC[GROUP_HOMOMORPHISM_ITER_IN]; SIMP_TAC[]];
      MP_TAC(SPEC `(N:A->A) y` (ASSUME
       `!x:A. x IN M ==> (group_pow G x p = group_id G <=> x = group_id G)`))
      THEN ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  (* The index inequality in M and the transfer *)
  MP_TAC(ISPECL [`G:A group`; `N:A->A`; `D:A->A`; `M:A->bool`; `A:A->bool`;
                 `p:num`] GROUP_HERBRAND_INDEX_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "le")))] THEN
  MP_TAC(ISPECL [`G:A group`; `N:A->A`; `D:A->A`; `M:A->bool`]
    GROUP_HERBRAND_INDEX_SUBGROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")))] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC
   [`CARD {right_coset G (IMAGE (N:A->A) M) x | x |
           x IN M INTER group_kernel (G,G) D}`;
    `CARD {right_coset G (IMAGE (D:A->A) M) x | x |
           x IN M INTER group_kernel (G,G) N}`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "le" ACCEPT_TAC;
    USE_THEN "eq" ACCEPT_TAC;
    ASM_SIMP_TAC[CARD_EQ_0; SIMPLE_IMAGE; IMAGE_EQ_EMPTY] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_NONEMPTY THEN EXISTS_TAC `G:A group` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_GROUP_KERNEL]]);;

(* Hence some element of norm 1 is not of the form x / s x (Hilbert 92).     *)
let GROUP_CYCLIC_HERBRAND_NORM_ONE = prove
 (`!G (s:A->A) p M A.
        abelian_group G /\ group_homomorphism (G,G) s /\ prime p /\
        (!x. x IN group_carrier G ==> ITER p s x = x) /\
        M subgroup_of G /\ IMAGE s M SUBSET M /\
        FINITE {right_coset G M x | x | x IN group_carrier G} /\
        (!x. x IN M /\ group_pow G x p = group_id G ==> x = group_id G) /\
        A subgroup_of G /\ A SUBSET {x | x IN M /\ s x = x} /\
        FINITE {right_coset G A x | x | x IN {x | x IN M /\ s x = x}} /\
        FINITE {right_coset G {group_pow G x p | x IN A} y | y | y IN A} /\
        FINITE {right_coset G {group_pow G x p | x IN M} y | y | y IN M} /\
        CARD {right_coset G {group_pow G x p | x IN M} y | y | y IN M} =
        CARD {right_coset G {group_pow G x p | x IN A} y | y | y IN A}
        EXP p * p EXP (p - 1)
        ==> ?y. y IN group_carrier G /\
                group_sum G {j | j < p} (\j. ITER j s y) = group_id G /\
                !x. x IN group_carrier G ==> ~(y = group_div G x (s x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_CYCLIC_HERBRAND_INDEX_LE) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[GSYM CONJ_ASSOC]) THEN
  SUBGOAL_THEN `(s:A->A)(group_id G) = group_id G /\
                (!x. x IN group_carrier G ==> s x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `N = \x:A. group_sum G {j | j < p} (\j. ITER j (s:A->A) x)` THEN
  ABBREV_TAC `D = \x:A. group_div G x ((s:A->A) x)` THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\
         group_sum G {j | j < p} (\j. ITER j (s:A->A) x) = group_id G} =
    group_kernel (G,G) N /\
    {x | x IN group_carrier G /\ (s:A->A) x = x} =
    group_kernel (G,G) D`
  (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY EXPAND_TAC ["N"; "D"] THEN
    REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
    ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `!y:A. y IN group_kernel (G,G) N ==> y IN IMAGE D (group_carrier G)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; IN_ELIM_THM; IN_IMAGE] THEN
    EXPAND_TAC "N" THEN EXPAND_TAC "D" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (D:A->A) (group_carrier G) subgroup_of G` ASSUME_TAC
  THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    EXPAND_TAC "D" THEN ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_DIV_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{right_coset G (IMAGE (D:A->A) (group_carrier G)) y | y |
     y IN group_kernel (G,G) N} = {IMAGE D (group_carrier G)}`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `c:A->bool` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
       [UNDISCH_TAC `(y:A) IN group_kernel (G,G) N` THEN
        SIMP_TAC[group_kernel; IN_ELIM_THM];
        ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]];
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `group_id G:A` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[group_kernel; IN_ELIM_THM; GROUP_ID] THEN
        EXPAND_TAC "N" THEN
        MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC ITER_FIXPOINT THEN ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RIGHT_COSET_ID THEN
        ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(CARD {right_coset G (IMAGE (N:A->A) (group_carrier G)) y | y |
            y IN group_kernel (G,G) D} = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; SIMPLE_IMAGE; IMAGE_EQ_EMPTY] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_NONEMPTY THEN EXISTS_TAC `G:A group` THEN
    MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
    EXPAND_TAC "D" THEN ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_DIV_APPLY];
    ALL_TAC] THEN
  UNDISCH_TAC
   `p * CARD {right_coset G (IMAGE (N:A->A) (group_carrier G)) y | y |
              y IN group_kernel (G,G) D} <=
    CARD {right_coset G (IMAGE (D:A->A) (group_carrier G)) y | y |
          y IN group_kernel (G,G) N}` THEN
  ASM_REWRITE_TAC[CARD_SING] THEN
  MP_TAC(SPECL
   [`2`; `p:num`; `1`;
    `CARD {right_coset G (IMAGE (N:A->A) (group_carrier G)) y | y |
           y IN group_kernel (G,G) D}`] LE_MULT2) THEN
  ASM_SIMP_TAC[PRIME_GE_2; LE_1] THEN ARITH_TAC);;
