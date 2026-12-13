(* ========================================================================= *)
(* Hecke seams: sums over Hecke coset systems and the Hecke tree walk count. *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   HECKE_COSET_SYSTEM_EXISTS_BIJECTION_MUL_EQ                              *)
(*   HECKE_COSET_SYSTEM_SUM_APPLY_MUL_PROD                                   *)
(*   HECKE_TREE_WALK_COUNT_CENTRAL_BINOM                                     *)
(*                                                                           *)
(* Words are the functions w in the cartesian product of k copies of s       *)
(* indexed by 1..k; the product of the representatives along a word is       *)
(* group_product G (<=) (1..k) (\j. reps(w j)), as in FLT/localgl2hecke.ml;  *)
(* the walk count is an abstract W:num->num->num with its four recursion     *)
(* equations.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 11 theorems of this file is kept.    *)

needs "Library/isum.ml";;
needs "FLT/localgl2.ml";;

(* ------------------------------------------------------------------------- *)
(* Hecke coset systems: left multiplication by u permutes the cosets, and    *)
(* sums over words are invariant under right multiplication by u.            *)
(* ------------------------------------------------------------------------- *)

let HECKE_COSET_SYSTEM_EXISTS_BIJECTION_MUL_EQ = prove
 (`!(G:A group) (u:A->bool) (g:A) (s:K->bool) (reps:K->A) (v:A).
        u subgroup_of G /\ g IN group_carrier G /\
        hecke_coset_system G u g s reps /\ v IN u
        ==> ?p:K->K.
              BIJ p s s /\
              !i. i IN s
                  ==> ?w. w IN u /\
                          group_mul G v (reps i) = group_mul G (reps(p i)) w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coset_system] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_setmul G (right_coset G u g) u <=>
          ?a b. a IN u /\ b IN u /\ x = group_mul G (group_mul G a g) b`
  (LABEL_TAC "dc") THENL
   [REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_setmul G (right_coset G u g) u ==> x IN group_carrier G`
  ASSUME_TAC THENL
   [USE_THEN "dc" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z x:A. z IN u /\ x IN group_setmul G (right_coset G u g) u
            ==> group_mul G z x IN group_setmul G (right_coset G u g) u`
  ASSUME_TAC THENL
   [USE_THEN "dc" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`group_mul G (z:A) a`; `b:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
    ALL_TAC] THEN
  REMOVE_THEN "dc" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!x y:A. x IN group_carrier G /\ y IN group_carrier G
            ==> (left_coset G (group_mul G v x) u =
                 left_coset G (group_mul G v y) u <=>
                 left_coset G x u = left_coset G y u)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> group_mul G v (group_mul G (group_inv G v) y) = y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?p:K->K. !i. i IN s
                 ==> p i IN s /\
                     left_coset G (group_mul G v ((reps:K->A) i)) u =
                     left_coset G (reps(p i)) u`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `p:K->K` THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_SMT_TAC[];
    ASM_MESON_TAC[];
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G v) (reps(y:K)):A IN
      group_setmul G (right_coset G u g) u`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?i:K. i IN s /\
            left_coset G (group_mul G (group_inv G v) (reps(y:K))) u =
            left_coset G ((reps:K->A) i) u`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `i:K` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[GROUP_MUL; GROUP_INV];
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    EXISTS_TAC `group_mul G (group_inv G (reps((p:K->K) i)))
                  (group_mul G v (reps i)):A` THEN
    SUBGOAL_THEN `(reps:K->A)((p:K->K) i) IN group_carrier G /\
                  reps i IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `(reps:K->A)((p:K->K) i)`;
                     `group_mul G v ((reps:K->A) i)`] LEFT_COSET_EQ) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_RINV;
                   GROUP_MUL_LID]]]);;
