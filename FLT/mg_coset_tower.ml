(* ========================================================================= *)
(* LEFT COSETS OF TWO SUBGROUPS B < B' OF A GROUP WHEN B' IS B TIMES THE     *)
(* POWERS OF ONE ELEMENT t THAT NORMALIZES B, AND CHAINS OF SUBGROUPS OF A   *)
(* FINITE ABELIAN GROUP WITH STEPS OF PRIME INDEX p.                         *)
(*                                                                           *)
(* No modular notion; the file needs two library files only:                 *)
(* Library/group_cohomology.ml (for ABELIAN_GROUP_MUL_MUL_SWAP; it           *)
(* brings the library of groups) and Library/iter.ml (ITER).                 *)
(*                                                                           *)
(* Part 1. G a group, B a subgroup, t an element with t^-1 B t and t B t^-1  *)
(* inside B. The right translation by t maps the left coset g B onto the     *)
(* left coset (g t) B (LEFT_COSET_RIGHT_TRANSLATE, _ITER for its iterates),  *)
(* and for a subgroup B' that contains B the product of the sets g B and B'  *)
(* is g B' (LEFT_COSET_SETMUL_SUBGROUP).                                     *)
(*                                                                           *)
(*   LEFT_COSET_CYCLIC_TOWER   Let moreover t lie in B', every element of B' *)
(*        be t^i b with i < n and b in B, and t^i lie in B for no i with     *)
(*        0 < i < n. On the sets G/B and G/B' of the left cosets, with G     *)
(*        acting by multiplication on the left: sg = the right translation   *)
(*        by t maps G/B to itself and commutes with the action; pr = "times  *)
(*        B'" maps G/B onto G/B', is a map of sets with action, pr o sg =    *)
(*        pr, and two points of a fibre of pr differ by exactly one sg^i     *)
(*        with i < n. (These are the hypotheses on a pair of sets with       *)
(*        action of PERMUTATION_DIFFERENCE_SEQUENCE of FLT/                  *)
(*        gl2_central_sums.ml, the filtration of the functions on G/B by     *)
(*        the powers of sg - 1, when n is a power of a prime.)               *)
(*                                                                           *)
(* Part 2. G a group, h a subgroup, p a prime.                               *)
(*   SUBGROUP_PRIME_POWER_STEP   an element u outside h with a p-power       *)
(*        iterate u^(p^e) in h has an iterate g outside h with g^p in h.     *)
(*   SUBGROUP_PRIME_EXTENSION    G abelian, g outside h with g^p in h: the   *)
(*        set of the g^i c, i < p, c in h, is a subgroup that contains h and *)
(*        g, and g^i lies in h for no i with 0 < i < p.                      *)
(*   SUBGROUP_PRIME_CHAIN_INDUCT G finite abelian: a property of subgroups   *)
(*        that passes from h to such an extension, and holds for a subgroup  *)
(*        h in which every element of G has a p-power iterate, holds for G.  *)
(*                                                                           *)
(* No new constant. It pins the numeral priorities after its needs lines and *)
(* restores the interface and the type invention flag at its end.            *)
(* ========================================================================= *)

let mg_coset_tower_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/group_cohomology.ml";;
type_invention_error := false;;
needs "Library/iter.ml";;

let mg_coset_tower_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. LEFT COSETS AND THE RIGHT TRANSLATION BY AN ELEMENT THAT NORMALIZES.   *)
(* ========================================================================= *)

(* The right translation by t maps g B onto (g t) B.                         *)

let LEFT_COSET_RIGHT_TRANSLATE = prove
 (`!G (B:A->bool) t g.
        B subgroup_of G /\ t IN group_carrier G /\ g IN group_carrier G /\
        (!b. b IN B
             ==> group_mul G (group_inv G t) (group_mul G b t) IN B) /\
        (!b. b IN B
             ==> group_mul G t (group_mul G b (group_inv G t)) IN B)
        ==> IMAGE (\u. group_mul G u t) (left_coset G g B) =
            left_coset G (group_mul G g t) B`,
  REPEAT GEN_TAC THEN INTRO_TAC "sub tc gc n1 n2" THEN
  USE_THEN "sub" (LABEL_TAC "bc" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[LEFT_COSET_AS_IMAGE; GSYM IMAGE_o; o_DEF] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A`
    (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "bb"))) THEN
  USE_THEN "bc" (fun th -> USE_THEN "bb" (LABEL_TAC "bg" o MATCH_MP th))
  THENL
   [EXISTS_TAC `group_mul G (group_inv G t) (group_mul G (b:A) t)` THEN
    CONJ_TAC THENL
     [GROUP_TAC;
      USE_THEN "n1" MATCH_MP_TAC THEN USE_THEN "bb" ACCEPT_TAC];
    EXISTS_TAC `group_mul G t (group_mul G (b:A) (group_inv G t))` THEN
    CONJ_TAC THENL
     [GROUP_TAC;
      USE_THEN "n2" MATCH_MP_TAC THEN USE_THEN "bb" ACCEPT_TAC]]);;

(* The i-th iterate of the right translation by t maps g B onto (g t^i) B.   *)

let LEFT_COSET_RIGHT_TRANSLATE_ITER = prove
 (`!G (B:A->bool) t g.
        B subgroup_of G /\ t IN group_carrier G /\ g IN group_carrier G /\
        (!b. b IN B
             ==> group_mul G (group_inv G t) (group_mul G b t) IN B) /\
        (!b. b IN B
             ==> group_mul G t (group_mul G b (group_inv G t)) IN B)
        ==> !i. ITER i (\y. IMAGE (\u. group_mul G u t) y)
                     (left_coset G g B) =
                left_coset G (group_mul G g (group_pow G t i)) B`,
  REPEAT GEN_TAC THEN INTRO_TAC "sub tc gc n1 n2" THEN INDUCT_TAC THENL
   [REWRITE_TAC[ITER; group_pow] THEN ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  REWRITE_TAC[ITER] THEN FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `B:A->bool`; `t:A`;
    `group_mul G g (group_pow G (t:A) i)`] LEFT_COSET_RIGHT_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[ADD1] THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1; GROUP_MUL_ASSOC; GROUP_POW]);;

(* For subgroups B inside B': the product of the sets g B and B' is g B'.    *)

let LEFT_COSET_SETMUL_SUBGROUP = prove
 (`!G (B:A->bool) B' g.
        B subgroup_of G /\ B' subgroup_of G /\ B SUBSET B' /\
        g IN group_carrier G
        ==> group_setmul G (left_coset G g B) B' = left_coset G g B'`,
  REPEAT GEN_TAC THEN INTRO_TAC "sub sub' inc gc" THEN
  USE_THEN "sub'" (LABEL_TAC "bc'" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "inc" (LABEL_TAC "inc'" o REWRITE_RULE[SUBSET]) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[group_setmul; SUBSET; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE] THEN
    X_GEN_TAC `b:A` THEN DISCH_THEN(LABEL_TAC "bb") THEN
    X_GEN_TAC `c:A` THEN DISCH_THEN(LABEL_TAC "cb") THEN
    USE_THEN "inc'" (fun th -> USE_THEN "bb" (LABEL_TAC "bb'" o MATCH_MP th))
    THEN
    USE_THEN "bc'" (fun th -> USE_THEN "bb'" (LABEL_TAC "bg" o MATCH_MP th))
    THEN
    USE_THEN "bc'" (fun th -> USE_THEN "cb" (LABEL_TAC "cg" o MATCH_MP th))
    THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_mul G (b:A) c` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:A` THEN DISCH_THEN(LABEL_TAC "cb") THEN
    REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`group_mul G (g:A) (group_id G)`; `c:A`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
      USE_THEN "sub" ACCEPT_TAC;
      USE_THEN "cb" ACCEPT_TAC;
      ASM_SIMP_TAC[GROUP_MUL_RID]]]);;

(* ------------------------------------------------------------------------- *)
(* The tower G/B -> G/B' when B' is the union of the t^i B, i < n. The sets  *)
(* of the left cosets, the action of G by multiplication on the left         *)
(* (IMAGE o group_mul G), the right translation by t, the map "times B'".    *)
(* ------------------------------------------------------------------------- *)

let LEFT_COSET_CYCLIC_TOWER = prove
 (`!G (B:A->bool) B' t n.
        B subgroup_of G /\ B' subgroup_of G /\ B SUBSET B' /\ t IN B' /\
        (!b. b IN B
             ==> group_mul G (group_inv G t) (group_mul G b t) IN B) /\
        (!b. b IN B
             ==> group_mul G t (group_mul G b (group_inv G t)) IN B) /\
        (!b. b IN B'
             ==> ?i. i < n /\
                     group_mul G (group_inv G (group_pow G t i)) b IN B) /\
        (!i. i < n /\ group_pow G t i IN B ==> i = 0)
        ==> group_action G {left_coset G x B | x | x IN group_carrier G}
                         (IMAGE o group_mul G) /\
            group_action G {left_coset G x B' | x | x IN group_carrier G}
                         (IMAGE o group_mul G) /\
            (!y. y IN {left_coset G x B | x | x IN group_carrier G}
                 ==> IMAGE (\u. group_mul G u t) y IN
                     {left_coset G x B | x | x IN group_carrier G}) /\
            (!s y. s IN group_carrier G /\
                   y IN {left_coset G x B | x | x IN group_carrier G}
                   ==> IMAGE (\u. group_mul G u t)
                         ((IMAGE o group_mul G) s y) =
                       (IMAGE o group_mul G) s
                         (IMAGE (\u. group_mul G u t) y)) /\
            (!y. y IN {left_coset G x B | x | x IN group_carrier G}
                 ==> group_setmul G y B' IN
                     {left_coset G x B' | x | x IN group_carrier G}) /\
            (!z. z IN {left_coset G x B' | x | x IN group_carrier G}
                 ==> ?y. y IN {left_coset G x B | x |
                               x IN group_carrier G} /\
                         group_setmul G y B' = z) /\
            (!s y. s IN group_carrier G /\
                   y IN {left_coset G x B | x | x IN group_carrier G}
                   ==> group_setmul G ((IMAGE o group_mul G) s y) B' =
                       (IMAGE o group_mul G) s (group_setmul G y B')) /\
            (!y. y IN {left_coset G x B | x | x IN group_carrier G}
                 ==> group_setmul G (IMAGE (\u. group_mul G u t) y) B' =
                     group_setmul G y B') /\
            (!y y'. y IN {left_coset G x B | x | x IN group_carrier G} /\
                    y' IN {left_coset G x B | x | x IN group_carrier G} /\
                    group_setmul G y B' = group_setmul G y' B'
                    ==> ?!i. i < n /\
                             y' = ITER i (\y. IMAGE (\u. group_mul G u t) y)
                                         y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun hth ->
  let free = el 7 (CONJUNCTS hth) in
  MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
   (zip ["sub"; "sub'"; "inc"; "tb"; "n1"; "n2"; "cov"]
        (fst(chop_list 7 (CONJUNCTS hth)))) THEN
  USE_THEN "sub" (LABEL_TAC "bs" o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "sub'" (LABEL_TAC "bs'" o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "bs'" (fun th -> USE_THEN "tb" (LABEL_TAC "tc" o
    MATCH_MP (REWRITE_RULE[SUBSET] th))) THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier G
         ==> IMAGE (\u. group_mul G u t) (left_coset G g (B:A->bool)) =
             left_coset G (group_mul G g t) B) /\
    (!g i. g IN group_carrier G
           ==> ITER i (\y. IMAGE (\u. group_mul G u t) y)
                    (left_coset G g (B:A->bool)) =
               left_coset G (group_mul G g (group_pow G t i)) B) /\
    (!g. g IN group_carrier G
         ==> group_setmul G (left_coset G g (B:A->bool)) B' =
             left_coset G g B') /\
    (!s g (C:A->bool).
         s IN group_carrier G /\ g IN group_carrier G /\
         C SUBSET group_carrier G
         ==> (IMAGE o group_mul G) s (left_coset G g C) =
             left_coset G (group_mul G s g) C)`
  (CONJUNCTS_THEN2 (LABEL_TAC "f1") (CONJUNCTS_THEN2 (LABEL_TAC "f2")
    (CONJUNCTS_THEN2 (LABEL_TAC "f3") (LABEL_TAC "f4")))) THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC LEFT_COSET_RIGHT_TRANSLATE THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`G:A group`; `B:A->bool`; `t:A`; `g:A`]
        LEFT_COSET_RIGHT_TRANSLATE_ITER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      MATCH_MP_TAC LEFT_COSET_SETMUL_SUBGROUP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[o_THM; GSYM LEFT_COSET_AS_IMAGE] THEN
      MATCH_MP_TAC LEFT_COSET_LEFT_COSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_LEFT_COSET_MULTIPLICATION THEN
    USE_THEN "bs" ACCEPT_TAC;
    MATCH_MP_TAC GROUP_ACTION_LEFT_COSET_MULTIPLICATION THEN
    USE_THEN "bs'" ACCEPT_TAC;
    (* the translation maps G/B to itself *)
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `group_mul G (g:A) t` THEN ASM_SIMP_TAC[GROUP_MUL];
    (* it commutes with the action *)
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `s:A` THEN DISCH_TAC THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC];
    (* "times B'" maps G/B to G/B' *)
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `g:A` THEN ASM_REWRITE_TAC[];
    (* onto *)
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    EXISTS_TAC `left_coset G (g:A) B` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `g:A` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    (* a map of sets with action *)
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `s:A` THEN DISCH_TAC THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL];
    (* constant on the orbits of the translation *)
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; LEFT_COSET_EQ] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G (group_mul G g t)) g:A = group_inv G t`
    SUBST1_TAC THENL
     [GROUP_TAC;
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* two points of a fibre differ by exactly one iterate *)
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `g:A` THEN DISCH_THEN(LABEL_TAC "gc") THEN
  X_GEN_TAC `g':A` THEN DISCH_THEN(LABEL_TAC "gc'") THEN
  ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL; GROUP_POW] THEN
  DISCH_THEN(LABEL_TAC "cb") THEN
  SUBGOAL_THEN
   `!i d. i + d < n /\
          group_mul G (group_inv G (group_pow G t i))
                      (group_pow G t (i + d)) IN (B:A->bool)
          ==> d = 0`
  (LABEL_TAC "uq") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lt") (LABEL_TAC "mem")) THEN
    MATCH_MP_TAC free THEN CONJ_TAC THENL
     [USE_THEN "lt" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "mem" MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_MUL_ASSOC; GROUP_INV; GROUP_POW;
                 GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a c:A. a IN group_carrier G /\ c IN group_carrier G /\
            group_mul G (group_inv G g') (group_mul G g a) IN B /\
            group_mul G (group_inv G g') (group_mul G g c) IN B
            ==> group_mul G (group_inv G a) c IN B`
  (LABEL_TAC "quo") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G a) (c:A) =
      group_mul G
       (group_inv G (group_mul G (group_inv G g') (group_mul G g a)))
       (group_mul G (group_inv G g') (group_mul G g c))`
    SUBST1_TAC THENL
     [GROUP_TAC;
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [USE_THEN "cov" (MP_TAC o SPEC `group_mul G (group_inv G g) (g':A)`) THEN
    ANTS_TAC THENL [USE_THEN "cb" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ib")) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!a:A. a IN group_carrier G
            ==> group_mul G (group_inv G g') (group_mul G g a) =
                group_inv G (group_mul G (group_inv G a)
                               (group_mul G (group_inv G g) g'))`
     (fun th -> ASM_SIMP_TAC[th; GROUP_POW]) THENL
     [GEN_TAC THEN DISCH_TAC THEN GROUP_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "il") (LABEL_TAC "im"))
   (CONJUNCTS_THEN2 (LABEL_TAC "jl") (LABEL_TAC "jm"))) THEN
  DISJ_CASES_TAC(ARITH_RULE `i <= j \/ j <= i:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [LE_EXISTS]) THENL
   [USE_THEN "uq" (MP_TAC o SPECL [`i:num`; `d:num`]);
    USE_THEN "uq" (MP_TAC o SPECL [`j:num`; `d:num`])] THEN
  (ANTS_TAC THENL
    [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     USE_THEN "quo" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW];
     DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD_CLAUSES]])));;

(* ========================================================================= *)
(* 2. STEPS OF PRIME INDEX IN AN ABELIAN GROUP.                              *)
(* ========================================================================= *)

(* An element u outside h with a p-power iterate in h has an iterate g       *)
(* outside h with g^p in h (the last p-power iterate of u outside h).        *)

let SUBGROUP_PRIME_POWER_STEP = prove
 (`!G (h:A->bool) p u.
        u IN group_carrier G /\ ~(u IN h) /\
        (?e. group_pow G u (p EXP e) IN h)
        ==> ?g. g IN group_carrier G /\ ~(g IN h) /\
                group_pow G g p IN h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uc") (CONJUNCTS_THEN2
    (LABEL_TAC "un") MP_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2
    (LABEL_TAC "eh") (LABEL_TAC "emin"))) THEN
  SUBGOAL_THEN `~(e = 0)` MP_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "eh" MP_TAC THEN
    ASM_SIMP_TAC[EXP; GROUP_POW_1];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
    MATCH_MP (MESON[num_CASES] `~(e = 0) ==> ?d. e = SUC d`)) THEN
  EXISTS_TAC `group_pow G (u:A) (p EXP d)` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_POW THEN USE_THEN "uc" ACCEPT_TAC;
    USE_THEN "emin" MATCH_MP_TAC THEN ARITH_TAC;
    ASM_SIMP_TAC[GROUP_POW_POW] THEN
    SUBGOAL_THEN `p EXP d * p = p EXP (SUC d)` SUBST1_TAC THENL
     [REWRITE_TAC[EXP; MULT_AC]; USE_THEN "eh" ACCEPT_TAC]]);;

(* G finite abelian, h a subgroup, g outside h with g^p in h, p a prime: the *)
(* set of the g^i c, i < p, c in h, is a subgroup with h and g in it; its    *)
(* elements are the g^i c; and g^i lies in h for no i with 0 < i < p.        *)

let SUBGROUP_PRIME_EXTENSION = prove
 (`!G (h:A->bool) p g.
        abelian_group G /\ FINITE(group_carrier G) /\ h subgroup_of G /\
        prime p /\ g IN group_carrier G /\ ~(g IN h) /\
        group_pow G g p IN h
        ==> {group_mul G (group_pow G g i) c | i,c | i < p /\ c IN h}
            subgroup_of G /\
            h SUBSET
            {group_mul G (group_pow G g i) c | i,c | i < p /\ c IN h} /\
            g IN {group_mul G (group_pow G g i) c | i,c | i < p /\ c IN h} /\
            (!b. b IN {group_mul G (group_pow G g i) c | i,c |
                       i < p /\ c IN h}
                 ==> ?i. i < p /\
                         group_mul G (group_inv G (group_pow G g i)) b
                         IN h) /\
            (!i. i < p /\ group_pow G g i IN h ==> i = 0)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab fin hs pp gc gn gp" THEN
  USE_THEN "hs" (LABEL_TAC "hc" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!i. group_pow G (g:A) i IN group_carrier G`
  (LABEL_TAC "pc") THENL
   [GEN_TAC THEN MATCH_MP_TAC GROUP_POW THEN USE_THEN "gc" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "pp" (LABEL_TAC "p2" o MATCH_MP PRIME_GE_2) THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`0`; `c:A`] THEN
    ASM_SIMP_TAC[group_pow; GROUP_MUL_LID] THEN
    USE_THEN "p2" MP_TAC THEN ARITH_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`1`; `group_id G:A`] THEN
    ASM_SIMP_TAC[GROUP_POW_1; GROUP_MUL_RID; IN_SUBGROUP_ID] THEN
    USE_THEN "p2" MP_TAC THEN ARITH_TAC;
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `c:A`] THEN STRIP_TAC THEN
    EXISTS_TAC `i:num` THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    (* g^i in h with 0 < i < p: then g = (g^(p y))^-1 g^(i x) lies in h *)
    X_GEN_TAC `i:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ip") (LABEL_TAC "ih")) THEN
    ASM_CASES_TAC `i = 0` THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(g:A) IN h` MP_TAC THENL
     [ALL_TAC; USE_THEN "gn" (fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(SPECL [`i:num`; `p:num`] BEZOUT_GCD_STRONG) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `gcd(i,p) = 1` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COPRIME_GCD] THEN MATCH_MP_TAC PRIME_COPRIME_LT THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(i = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num` (X_CHOOSE_THEN `y:num`
      (LABEL_TAC "bz"))) THEN
    SUBGOAL_THEN
     `group_pow G (g:A) (i * x) IN h /\ group_pow G g (p * y) IN h`
    (CONJUNCTS_THEN2 (LABEL_TAC "m1") (LABEL_TAC "m2")) THENL
     [USE_THEN "gc" (fun th -> REWRITE_TAC[MATCH_MP GROUP_POW_MUL th]) THEN
      CONJ_TAC THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:A) = group_mul G (group_inv G (group_pow G g (p * y)))
                         (group_pow G g (i * x))`
    SUBST1_TAC THENL
     [USE_THEN "bz" SUBST1_TAC THEN
      USE_THEN "gc" (fun th -> SIMP_TAC
       [th; GROUP_POW_ADD; GROUP_POW_1; GROUP_MUL_ASSOC; GROUP_INV;
        GROUP_POW; GROUP_MUL_LINV; GROUP_MUL_LID]);
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THENL
       [USE_THEN "hs" ACCEPT_TAC;
        MATCH_MP_TAC IN_SUBGROUP_INV THEN CONJ_TAC THENL
         [USE_THEN "hs" ACCEPT_TAC; USE_THEN "m2" ACCEPT_TAC];
        USE_THEN "m1" ACCEPT_TAC]]] THEN
  (* the set is finite, not empty and closed under products *)
  MP_TAC(ISPECL
   [`G:A group`;
    `{group_mul G (group_pow G g i) c | i,c | i < p /\ c IN (h:A->bool)}`]
   FINITE_SUBGROUP_OF_SETWISE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier (G:A group)` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`group_mul G (group_pow G (g:A) 0) (group_id G)`; `0`;
      `group_id G:A`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN USE_THEN "p2" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[group_setmul; SUBSET; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "ip") (LABEL_TAC "ch")) SUBST1_TAC)))
   (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "jp") (LABEL_TAC "dh")) SUBST1_TAC)))) THEN
  USE_THEN "hc" (fun th -> USE_THEN "ch" (LABEL_TAC "cg" o MATCH_MP th)) THEN
  USE_THEN "hc" (fun th -> USE_THEN "dh" (LABEL_TAC "dg" o MATCH_MP th)) THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G (group_pow G g i) c)
                (group_mul G (group_pow G g j) d):A =
    group_mul G (group_pow G g (i + j)) (group_mul G c d)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_ADD] THEN
    MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (c:A) d IN h` (LABEL_TAC "cdh") THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISJ_CASES_TAC(ARITH_RULE `i + j < p \/ p <= i + j`) THENL
   [MAP_EVERY EXISTS_TAC [`i + j`; `group_mul G (c:A) d`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(i + j) - p`; `group_mul G (group_pow G g p) (group_mul G (c:A) d)`] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["ip"; "jp"] THEN ARITH_TAC;
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `i + j = ((i + j) - p) + p`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
    THENL [UNDISCH_TAC `p <= i + j` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_MUL_ASSOC; GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Induction along steps of index p. G finite abelian, p a prime, P a        *)
(* property of subgroups that passes from h to the set of the g^i c, i < p,  *)
(* c in h, for every g outside h with g^p in h. If P holds for a subgroup h  *)
(* in which every element of G has a p-power iterate, it holds for G.        *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_PRIME_CHAIN_INDUCT = prove
 (`!G p (P:(A->bool)->bool).
        abelian_group G /\ FINITE(group_carrier G) /\ prime p /\
        (!h g. h subgroup_of G /\ g IN group_carrier G /\ ~(g IN h) /\
               group_pow G g p IN h /\ P h
               ==> P {group_mul G (group_pow G g i) c | i,c |
                      i < p /\ c IN h})
        ==> !h. h subgroup_of G /\
                (!u. u IN group_carrier G
                     ==> ?e. group_pow G u (p EXP e) IN h) /\
                P h
                ==> P (group_carrier G)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab fin pp step" THEN
  SUBGOAL_THEN
   `!n (h:A->bool).
        CARD(group_carrier G DIFF h) = n /\ h subgroup_of G /\
        (!u. u IN group_carrier G
             ==> ?e. group_pow G u (p EXP e) IN h) /\
        P h
        ==> P (group_carrier G)`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN X_GEN_TAC `h:A->bool` THEN
  INTRO_TAC "cn hs pw ph" THEN
  ASM_CASES_TAC `h = group_carrier (G:A group)` THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN USE_THEN "ph" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "hs" (LABEL_TAC "hsub" o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `?u:A. u IN group_carrier G /\ ~(u IN h)`
  (X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 (LABEL_TAC "uc") (LABEL_TAC "un")))
  THENL
   [MATCH_MP_TAC(SET_RULE
     `!s (t:A->bool). t SUBSET s /\ ~(t = s) ==> ?u. u IN s /\ ~(u IN t)`)
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `p:num`; `u:A`]
    SUBGROUP_PRIME_POWER_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "pw" MATCH_MP_TAC THEN
    USE_THEN "uc" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 (LABEL_TAC "gc")
    (CONJUNCTS_THEN2 (LABEL_TAC "gn") (LABEL_TAC "gp")))) THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `p:num`; `g:A`]
    SUBGROUP_PRIME_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `h' = {group_mul G (group_pow G g i) c | i,c | i < p /\ c IN (h:A->bool)}`
  THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hs'") (CONJUNCTS_THEN2
    (LABEL_TAC "hh'") (CONJUNCTS_THEN2 (LABEL_TAC "gh'") (K ALL_TAC)))) THEN
  USE_THEN "hs'" (LABEL_TAC "hsub'" o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "ih" (MP_TAC o SPEC `CARD(group_carrier G DIFF (h':A->bool))`) THEN
  ANTS_TAC THENL
   [USE_THEN "cn" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC CARD_PSUBSET THEN
    ASM_SIMP_TAC[FINITE_DIFF] THEN
    MATCH_MP_TAC(SET_RULE
     `!s t t' (x:A). t SUBSET t' /\ x IN t' /\ ~(x IN t) /\ x IN s
                     ==> (s DIFF t') PSUBSET (s DIFF t)`) THEN
    EXISTS_TAC `g:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `h':A->bool`) THEN REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "hs'" ACCEPT_TAC;
    X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    USE_THEN "pw" (MP_TAC o SPEC `v:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    USE_THEN "hh'" (fun th -> MP_TAC(REWRITE_RULE[SUBSET] th)) THEN
    MESON_TAC[];
    EXPAND_TAC "h'" THEN USE_THEN "step" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tower of two preimages. Bf a subgroup of G, rh a homomorphism of Bf   *)
(* into a finite abelian group U, h a subgroup of U, g outside h with g^p in *)
(* h, p a prime, t in Bf with rh t = g. For B = the preimage of h and B' =   *)
(* the preimage of the set of the g^i c (i < p, c in h): the eight           *)
(* hypotheses of LEFT_COSET_CYCLIC_TOWER, at n = p.                          *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_PREIMAGE_PRIME_TOWER = prove
 (`!G (U:C group) (Bf:A->bool) (rh:A->C) h g p t.
        Bf subgroup_of G /\ abelian_group U /\ FINITE(group_carrier U) /\
        group_homomorphism (subgroup_generated G Bf,U) rh /\
        h subgroup_of U /\ prime p /\ g IN group_carrier U /\ ~(g IN h) /\
        group_pow U g p IN h /\ t IN Bf /\ rh t = g
        ==> {s | s IN Bf /\ rh s IN h} subgroup_of G /\
            {s | s IN Bf /\
                 rh s IN {group_mul U (group_pow U g i) c | i,c |
                          i < p /\ c IN h}} subgroup_of G /\
            {s | s IN Bf /\ rh s IN h} SUBSET
            {s | s IN Bf /\
                 rh s IN {group_mul U (group_pow U g i) c | i,c |
                          i < p /\ c IN h}} /\
            t IN {s | s IN Bf /\
                      rh s IN {group_mul U (group_pow U g i) c | i,c |
                               i < p /\ c IN h}} /\
            (!b. b IN {s | s IN Bf /\ rh s IN h}
                 ==> group_mul G (group_inv G t) (group_mul G b t) IN
                     {s | s IN Bf /\ rh s IN h}) /\
            (!b. b IN {s | s IN Bf /\ rh s IN h}
                 ==> group_mul G t (group_mul G b (group_inv G t)) IN
                     {s | s IN Bf /\ rh s IN h}) /\
            (!b. b IN {s | s IN Bf /\
                           rh s IN {group_mul U (group_pow U g i) c | i,c |
                                    i < p /\ c IN h}}
                 ==> ?i. i < p /\
                         group_mul G (group_inv G (group_pow G t i)) b IN
                         {s | s IN Bf /\ rh s IN h}) /\
            (!i. i < p /\ group_pow G t i IN {s | s IN Bf /\ rh s IN h}
                 ==> i = 0)`,
  REPEAT GEN_TAC THEN INTRO_TAC "bf ab fin hom hs pp gc gn gp tb rt" THEN
  MP_TAC(ISPECL [`U:C group`; `h:C->bool`; `p:num`; `g:C`]
    SUBGROUP_PRIME_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `h' = {group_mul U (group_pow U g i) c | i,c | i < p /\ c IN (h:C->bool)}`
  THEN DISCH_THEN(fun eth ->
  let fr = el 4 (CONJUNCTS eth) in
  MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
   (zip ["hs'"; "hh'"; "gh'"; "cov"] (fst(chop_list 4 (CONJUNCTS eth)))) THEN
  USE_THEN "bf" (LABEL_TAC "kc" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  (* the homomorphism on products, inverses, powers; its values *)
  USE_THEN "hom" (fun hom -> USE_THEN "kc" (fun kc ->
    LABEL_TAC "rm" (REWRITE_RULE[CONJUNCT2 SUBGROUP_GENERATED; kc]
      (MATCH_MP GROUP_HOMOMORPHISM_MUL hom)) THEN
    LABEL_TAC "ri" (REWRITE_RULE[CONJUNCT2 SUBGROUP_GENERATED; kc]
      (MATCH_MP GROUP_HOMOMORPHISM_INV hom)) THEN
    LABEL_TAC "rp" (REWRITE_RULE[GROUP_POW_SUBGROUP_GENERATED; kc]
      (MATCH_MP GROUP_HOMOMORPHISM_POW hom)) THEN
    LABEL_TAC "rc" (REWRITE_RULE[kc; SUBSET; FORALL_IN_IMAGE]
      (CONJUNCT1(GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] hom))))) THEN
  (* Bf is closed under products, inverses, powers *)
  USE_THEN "bf" (fun bf ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [subgroup_of] bf) in
    LABEL_TAC "bi" (el 2 cs) THEN LABEL_TAC "bm" (el 3 cs)) THEN
  SUBGOAL_THEN `!x n. (x:A) IN Bf ==> group_pow G x n IN Bf`
  (LABEL_TAC "bp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THEN
    EXISTS_TAC `Bf:A->bool` THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (Bf:A->bool)`; `U:C group`; `rh:A->C`;
      `h:C->bool`] SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THEN
    EXISTS_TAC `Bf:A->bool` THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (Bf:A->bool)`; `U:C group`; `rh:A->C`;
      `h':C->bool`] SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "hh'" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    (* t^-1 b t *)
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `b:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bb") (LABEL_TAC "bh")) THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "ab" (fun ab -> MP_TAC(SPECL [`(rh:A->C) b`; `g:C`]
      (GEN_REWRITE_RULE I [abelian_group] ab))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    (* t b t^-1 *)
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `b:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bb") (LABEL_TAC "bh")) THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "ab" (fun ab -> MP_TAC(SPECL
      [`(rh:A->C) b`; `group_inv U (g:C)`]
      (GEN_REWRITE_RULE I [abelian_group] ab))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    (* the covering *)
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `b:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bb") (LABEL_TAC "bh")) THEN
    USE_THEN "cov" (MP_TAC o SPEC `(rh:A->C) b`) THEN
    ANTS_TAC THENL [USE_THEN "bh" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    (* no power of t in between *)
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "il")
      (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "th"))) THEN
    MATCH_MP_TAC fr THEN CONJ_TAC THENL
     [USE_THEN "il" ACCEPT_TAC; ALL_TAC] THEN
    REMOVE_THEN "th" MP_TAC THEN ASM_SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_coset_tower_saved_interface;;
type_invention_error := mg_coset_tower_saved_tie;;
