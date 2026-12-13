(* ========================================================================= *)
(* GROUPS ACTING ON FINITE ABELIAN GROUPS: FIXED POINTS, SIMPLE MODULES WITH *)
(* A QUADRATIC RELATION, AND CHAINS WITH STEPS OF PRIME ORDER.               *)
(*                                                                           *)
(* A group G (finite or not) acts on a set s by act (group_action of         *)
(* Library/grouptheory.ml). The file proves:                                 *)
(*  - GROUP_ACTION_HOMOMORPHISM_SYMMETRIC_GROUP: an action of G on s is a    *)
(*    homomorphism of G into symmetric_group s.                              *)
(*  - GROUP_ACTION_PRIME_POWER_FIXPOINTS: if s is finite and every element   *)
(*    of G acts on s with an order that is a power of the prime p, the fixed *)
(*    points number CARD s modulo p (PGROUP_ACTION_FIXPOINTS for the image   *)
(*    of G in the symmetric group, a finite p-group).                        *)
(*  - GROUP_ACTION_SIMPLE_QUADRATIC_CHARACTER: let M be a finite abelian     *)
(*    group, not trivial, of exponent a power of the prime l, on which G     *)
(*    acts by automorphisms without stable subgroups other than 1 and M, and *)
(*    chi a map of G into the integers that is multiplicative modulo l. If   *)
(*    for every a in G some f in G generates the same cyclic group as a, as  *)
(*    far as the action on M and chi modulo l see it (f acts as a power of   *)
(*    a, a as a power of f, and likewise for chi), and satisfies             *)
(*    f(f x) * x^chi(f) = (f x)^(1 + chi f) on M, that is (f - 1)(f - chi f) *)
(*    = 0, then M has l elements and G acts on M trivially, or by            *)
(*    x |-> x^chi(a). The proof: the elements killed by l form a stable      *)
(*    subgroup, so l kills M; the kernel of chi modulo l acts with           *)
(*    (h - 1)^2 = 0, so by elements of order 1 or l, and has a fixed point   *)
(*    other than 1 by the count above; its fixed points are stable, so it    *)
(*    acts trivially and the action of G on M is commutative; then the fixed *)
(*    points of f are stable: f is 1 or the power chi f, and so is a;        *)
(*    every subgroup is now stable, so M has prime order; and G is not the   *)
(*    union of two proper subgroups.                                         *)
(*  - GROUP_ACTION_SIMPLE_QUADRATIC_CHARACTER_COPRIME: the same in the       *)
(*    classical form: every a has a power f = a^e, e prime to the order of   *)
(*    a, with the quadratic relation.                                        *)
(*  - GROUP_ACTION_CHARACTER_CHAIN: let G act by automorphisms on an abelian *)
(*    group M with stable subgroups fil 0 = 1, fil 1, fil 2, ... increasing, *)
(*    such that every a has an f as above on the union with                  *)
(*    f(f x) * (f x)^-(1 + c) * x^c in fil d for x in fil (d + 1), c = chi f *)
(*    modulo l. Then every finite stable subgroup u of the union, of         *)
(*    exponent a power of l, is the end of a chain 1 = wc 0, wc 1, ..., wc n *)
(*    = u of stable subgroups whose steps have order l and carry the trivial *)
(*    action or the action by chi. (A step is found between u and its        *)
(*    intersection with the last fil d that does not hold u, as a maximal    *)
(*    stable subgroup; no composition series is compared with another.)      *)
(* Numeral priority: num, then int, then real, pinned after the needs lines; *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 22 theorems of this file are kept.  *)

let mg_eisenstein_chain_group_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/grouptheory.ml";;
type_invention_error := false;;
needs "Library/symmetric_group.ml";;

let mg_eisenstein_chain_group_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An action of G on s is a homomorphism into the symmetric group of s.      *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_HOMOMORPHISM_SYMMETRIC_GROUP = prove
 (`!(G:K group) (s:X->bool) (act:K->X->X).
        group_action G s act
        ==> group_homomorphism (G,symmetric_group s)
              (\a x. if x IN s then act a x else x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTES_INVERSE_FUNCTION] THEN
    EXISTS_TAC `(act:K->X->X) (group_inv G a)` THEN
    SUBGOAL_THEN `!x:X. x IN s ==> act (group_inv G (a:K)) x IN s`
    ASSUME_TAC THENL [ASM_MESON_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[GROUP_ACTION_LINV; GROUP_ACTION_RINV];
    MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `z:X` THEN
    ASM_CASES_TAC `(z:X) IN s` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fixed points of a group (of any size) that acts on a finite set through   *)
(* elements of p-power order.                                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_PRIME_POWER_FIXPOINTS = prove
 (`!(G:K group) (s:X->bool) (act:K->X->X) p.
        group_action G s act /\ FINITE s /\ prime p /\
        (!a. a IN group_carrier G
             ==> ?n. !x. x IN s ==> act (group_pow G a (p EXP n)) x = x)
        ==> (CARD {x | x IN s /\ !a. a IN group_carrier G ==> act a x = x} ==
             CARD s) (mod p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pw")))) THEN
  ABBREV_TAC `f = \(a:K) (x:X). if x IN s then (act:K->X->X) a x else x` THEN
  SUBGOAL_THEN `!(a:K) (x:X). f a x = if x IN s then act a x else x`
  ASSUME_TAC THENL [EXPAND_TAC "f" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (G,symmetric_group (s:X->bool)) (f:K->X->X)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN
    MATCH_MP_TAC GROUP_ACTION_HOMOMORPHISM_SYMMETRIC_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = subgroup_generated (symmetric_group (s:X->bool))
          (group_image (G,symmetric_group s) (f:K->X->X))` THEN
  SUBGOAL_THEN
   `group_carrier (P:(X->X)group) = IMAGE (f:K->X->X) (group_carrier G)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_GROUP_IMAGE] THEN
    REWRITE_TAC[group_image];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier (P:(X->X)group))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(symmetric_group (s:X->bool))` THEN
    ASM_SIMP_TAC[FINITE_SYMMETRIC_GROUP] THEN
    ASM_SMT_TAC[group_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (P:(X->X)group) (s:X->bool) (\(q:X->X) (x:X). q x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP THEN
    REWRITE_TAC[SYMMETRIC_GROUP_ACTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `pgroup {p} (P:(X->X)group)` ASSUME_TAC THENL
   [REWRITE_TAC[pgroup; IN_SING] THEN
    MAP_EVERY X_GEN_TAC [`r:num`; `y:X->X`] THEN
    ASM_REWRITE_TAC[IN_IMAGE; IMP_CONJ] THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    USE_THEN "pw" (MP_TAC o SPEC `a:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    SUBGOAL_THEN `group_pow P ((f:K->X->X) a) (p EXP n) = group_id P`
    MP_TAC THENL
     [EXPAND_TAC "P" THEN
      REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; SUBGROUP_GENERATED] THEN
      REWRITE_TAC[SYMMETRIC_GROUP_ID] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
      ASM_REWRITE_TAC[FUN_EQ_THM; I_THM] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:K->X->X) a IN group_carrier P` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`r:num`; `p:num`] DIVIDES_PRIME_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `group_element_order P ((f:K->X->X) a)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN s /\ !a. a IN group_carrier G ==> (act:K->X->X) a x = x} =
    {x | x IN s /\ !q. q IN group_carrier (P:(X->X)group) ==> q x = x}`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:X` THEN ASM_CASES_TAC `(x:X) IN s` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:(X->X)group`; `s:X->bool`; `\(q:X->X) (x:X). q x`;
                 `p:num`] PGROUP_ACTION_FIXPOINTS) THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Elements with the same action have powers with the same action.           *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_POW_EQ = prove
 (`!(G:K group) (s:X->bool) (act:K->X->X) a b.
        group_action G s act /\
        a IN group_carrier G /\ b IN group_carrier G /\
        (!x. x IN s ==> act a x = act b x)
        ==> !n x. x IN s
                  ==> act (group_pow G a n) x = act (group_pow G b n) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  INDUCT_TAC THEN REWRITE_TAC[group_pow] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* An element f that acts on an abelian group by a homomorphism and fixes    *)
(* every f x / x: its n-th power sends x to x * (f x / x)^n.                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_POW_UNIPOTENT = prove
 (`!(G:K group) (M:A group) (act:K->A->A) f.
        abelian_group M /\ group_action G (group_carrier M) act /\
        f IN group_carrier G /\ group_homomorphism (M,M) (act f) /\
        (!x. x IN group_carrier M
             ==> act f (group_div M (act f x) x) = group_div M (act f x) x)
        ==> !n x. x IN group_carrier M
                  ==> act (group_pow G f n) x =
                      group_mul M x
                       (group_pow M (group_div M (act f x) x) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier M ==> act (f:K) x IN group_carrier M`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[group_pow; GROUP_MUL_RID];
    POP_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `x:A` THEN DISCH_TAC] THEN
  REWRITE_TAC[group_pow] THEN
  ABBREV_TAC `d = group_div M (act (f:K) (x:A)) x` THEN
  SUBGOAL_THEN `(d:A) IN group_carrier M` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul M (x:A) d = act (f:K) x` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC ABELIAN_GROUP_MUL_DIV_CANCEL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `act (f:K) (d:A) = d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[GROUP_POW; GROUP_MUL_ASSOC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th;
                 MATCH_MP GROUP_HOMOMORPHISM_MUL th; GROUP_POW]));;

(* ------------------------------------------------------------------------- *)
(* A map into the integers that is multiplicative modulo l: its values at    *)
(* powers. Powers with exponents congruent modulo an exponent of x. An       *)
(* element of prime-power order has a power of order l.                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_ZPOW_CONG_EXPONENT = prove
 (`!(M:A group) l x m n.
        x IN group_carrier M /\ group_pow M x l = group_id M /\
        (m == n) (mod &l)
        ==> group_zpow M x m = group_zpow M x n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_EQ] THEN
  UNDISCH_TAC `group_pow M (x:A) l = group_id M` THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID; num_divides] THEN
  UNDISCH_TAC `(m:int == n) (mod &l)` THEN CONV_TAC INTEGER_RULE);;

let GROUP_PRIME_POWER_TORSION_ELEMENT = prove
 (`!(M:A group) l x.
        x IN group_carrier M /\ ~(x = group_id M) /\
        (?e. group_pow M x (l EXP e) = group_id M)
        ==> ?y. y IN group_carrier M /\ ~(y = group_id M) /\
                group_pow M y l = group_id M`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
   (SPEC `e:num` num_CASES)
  THENL
   [UNDISCH_TAC `group_pow M (x:A) (l EXP 0) = group_id M` THEN
    ASM_SIMP_TAC[EXP; GROUP_POW_1];
    ALL_TAC] THEN
  EXISTS_TAC `group_pow M (x:A) (l EXP k)` THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[GSYM(CONJUNCT2 EXP)]]);;

(* ------------------------------------------------------------------------- *)
(* A simple module of exponent a power of l is killed by l: the elements     *)
(* killed by l form a stable subgroup, which is not trivial.                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_SIMPLE_PRIME_EXPONENT = prove
 (`!(G:K group) (M:A group) (act:K->A->A) l.
        abelian_group M /\ ~(group_carrier M = {group_id M}) /\
        (!x. x IN group_carrier M
             ==> ?e. group_pow M x (l EXP e) = group_id M) /\
        group_action G (group_carrier M) act /\
        (!a. a IN group_carrier G ==> group_homomorphism (M,M) (act a)) /\
        (!s. s subgroup_of M /\
             (!a x. a IN group_carrier G /\ x IN s ==> act a x IN s)
             ==> s = {group_id M} \/ s = group_carrier M)
        ==> !x. x IN group_carrier M ==> group_pow M x l = group_id M`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab nt tor ga hom sim" THEN
  USE_THEN "ga" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  USE_THEN "sim" (MP_TAC o SPEC
   `{x:A | x IN group_carrier M /\ group_pow M x l = group_id M}`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_POW_ID; GROUP_INV; GROUP_MUL;
                   ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID;
                   GSYM GROUP_INV_POW; GROUP_INV_ID];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:K`; `x:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `group_homomorphism (M,M) ((act:K->A->A) a)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "cs")) THENL
   [SUBGOAL_THEN `?x:A. x IN group_carrier M /\ ~(x = group_id M)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `M:A group` GROUP_ID) THEN USE_THEN "nt" MP_TAC THEN
      SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:A group`; `l:num`; `x:A`]
      GROUP_PRIME_POWER_TORSION_ELEMENT) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "cs" (MP_TAC o SPEC `y:A` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING];
    REMOVE_THEN "cs" (MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element with (f - 1)^2 = 0 on a group killed by l acts with an order   *)
(* that divides l.                                                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_UNIPOTENT_PRIME_ORDER = prove
 (`!(G:K group) (M:A group) (act:K->A->A) f l.
        abelian_group M /\ group_action G (group_carrier M) act /\
        f IN group_carrier G /\ group_homomorphism (M,M) (act f) /\
        (!x. x IN group_carrier M ==> group_pow M x l = group_id M) /\
        (!x. x IN group_carrier M
             ==> group_mul M (act f (act f x)) x =
                 group_mul M (act f x) (act f x))
        ==> !x. x IN group_carrier M ==> act (group_pow G f l) x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier M ==> act (f:K) x IN group_carrier M`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `M:A group`; `act:K->A->A`; `f:K`]
    GROUP_ACTION_POW_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ_DIV];
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; GROUP_DIV; GROUP_MUL_RID])]);;

(* ------------------------------------------------------------------------- *)
(* A normal subgroup h of G whose elements act with l-power order on a       *)
(* simple module M of l-power exponent acts trivially: the points fixed by h *)
(* number CARD M modulo l, so there is one other than 1, and they form a     *)
(* stable subgroup.                                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_NORMAL_PRIME_POWER_TRIVIAL = prove
 (`!(G:K group) (M:A group) (act:K->A->A) l h.
        prime l /\ abelian_group M /\ FINITE(group_carrier M) /\
        ~(group_carrier M = {group_id M}) /\
        (!x. x IN group_carrier M
             ==> ?e. group_pow M x (l EXP e) = group_id M) /\
        group_action G (group_carrier M) act /\
        (!a. a IN group_carrier G ==> group_homomorphism (M,M) (act a)) /\
        (!s. s subgroup_of M /\
             (!a x. a IN group_carrier G /\ x IN s ==> act a x IN s)
             ==> s = {group_id M} \/ s = group_carrier M) /\
        h normal_subgroup_of G /\
        (!a. a IN h
             ==> ?n. !x. x IN group_carrier M
                         ==> act (group_pow G a (l EXP n)) x = x)
        ==> !a x. a IN h /\ x IN group_carrier M ==> act a x = x`,
  REPEAT GEN_TAC THEN INTRO_TAC "pl ab fin nt tor ga hom sim nh pw" THEN
  USE_THEN "ga" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  SUBGOAL_THEN `(h:K->bool) subgroup_of G` ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:K. a IN h ==> a IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `l divides CARD(group_carrier(M:A group))` ASSUME_TAC THENL
   [SUBGOAL_THEN `?x:A. x IN group_carrier M /\ ~(x = group_id M)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `M:A group` GROUP_ID) THEN USE_THEN "nt" MP_TAC THEN
      SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:A group`; `l:num`; `x:A`]
      GROUP_PRIME_POWER_TORSION_ELEMENT) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`M:A group`; `y:A`]
      GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_element_order M (y:A) = l`
     (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`M:A group`; `y:A`; `l:num`] GROUP_POW_EQ_ID) THEN
    MP_TAC(ISPECL [`M:A group`; `y:A`] GROUP_ELEMENT_ORDER_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "pl" MP_TAC THEN
    REWRITE_TAC[prime] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `fx = {x:A | x IN group_carrier M /\ !a:K. a IN h ==> act a x = x}` THEN
  SUBGOAL_THEN
   `(CARD(fx:A->bool) == CARD(group_carrier(M:A group))) (mod l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fx" THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (h:K->bool)`; `group_carrier(M:A group)`;
      `act:K->A->A`; `l:num`] GROUP_ACTION_PRIME_POWER_FIXPOINTS) THEN
    ASM_SIMP_TAC[GROUP_ACTION_FROM_SUBGROUP;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  USE_THEN "sim" (MP_TAC o SPEC `fx:A->bool`) THEN ANTS_TAC THENL
   [EXPAND_TAC "fx" THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `!a:K. a IN h
              ==> act a (group_id M:A) = group_id M /\
                  (!x. x IN group_carrier M
                       ==> act a (group_inv M x) = group_inv M (act a x)) /\
                  (!x y. x IN group_carrier M /\ y IN group_carrier M
                         ==> act a (group_mul M x y) =
                             group_mul M (act a x) (act a y))`
      ASSUME_TAC THENL
       [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
        SUBGOAL_THEN `group_homomorphism (M,M) ((act:K->A->A) a)`
        MP_TAC THENL
         [USE_THEN "hom" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
          SIMP_TAC[group_homomorphism]];
        ALL_TAC] THEN
      REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`b:K`; `x:A`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(act:K->A->A) (group_mul G a b) x` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?c:K. c IN h /\ group_mul G a b = group_mul G b c`
     (X_CHOOSE_THEN `c:K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
    THENL
     [EXISTS_TAC `group_mul G (group_inv G b) (group_mul G (a:K) b)` THEN
      CONJ_TAC THENL
       [USE_THEN "nh" (MP_TAC o
          SPECL [`group_inv G (b:K)`; `group_mul G (a:K) b`] o
          CONJUNCT2 o GEN_REWRITE_RULE I [NORMAL_SUBGROUP_MUL_SYM]) THEN
        ASM_SIMP_TAC[GROUP_INV; GROUP_MUL] THEN
        DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID];
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL;
                     GROUP_MUL_RINV; GROUP_MUL_LID]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "cs")) THENL
   [UNDISCH_TAC
     `(CARD(fx:A->bool) == CARD(group_carrier(M:A group))) (mod l)` THEN
    USE_THEN "cs" SUBST1_TAC THEN REWRITE_TAC[CARD_SING] THEN
    UNDISCH_TAC `l divides CARD(group_carrier(M:A group))` THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `l divides 1` MP_TAC THENL
     [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[DIVIDES_ONE] THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "pl" MP_TAC THEN REWRITE_TAC[PRIME_1];
    REMOVE_THEN "cs" MP_TAC THEN EXPAND_TAC "fx" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element f that commutes with the action of G on a simple module and    *)
(* satisfies (f - 1)(f - c) = 0 acts as 1 or as the power c: its fixed       *)
(* points form a stable subgroup, and f x / x^c is fixed.                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_SIMPLE_CENTRAL_QUADRATIC = prove
 (`!(G:K group) (M:A group) (act:K->A->A) f c.
        abelian_group M /\ group_action G (group_carrier M) act /\
        (!s. s subgroup_of M /\
             (!a x. a IN group_carrier G /\ x IN s ==> act a x IN s)
             ==> s = {group_id M} \/ s = group_carrier M) /\
        f IN group_carrier G /\ group_homomorphism (M,M) (act f) /\
        (!a x. a IN group_carrier G /\ x IN group_carrier M
               ==> act f (act a x) = act a (act f x)) /\
        (!x. x IN group_carrier M
             ==> group_mul M (act f (act f x)) (group_zpow M x c) =
                 group_zpow M (act f x) (&1 + c))
        ==> (!x. x IN group_carrier M ==> act f x = x) \/
            (!x. x IN group_carrier M ==> act f x = group_zpow M x c)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab ga sim fg fh com qd" THEN
  USE_THEN "ga" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier M ==> act (f:K) x IN group_carrier M`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "sim" (MP_TAC o SPEC
   `{x:A | x IN group_carrier M /\ (act:K->A->A) f x = x}`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "fh" (STRIP_ASSUME_TAC o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:K`; `x:A`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "com" (fun th -> SUBST1_TAC(MATCH_MP th
       (CONJ (ASSUME `(a:K) IN group_carrier G`)
             (ASSUME `(x:A) IN group_carrier M`)))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "com" (K ALL_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "cs")) THENL
   [DISJ2_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "cs" (MP_TAC o SPEC
      `group_div M ((act:K->A->A) f x) (group_zpow M x c)` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_ZPOW; GROUP_DIV_EQ_ID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "fh" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th;
                   MATCH_MP GROUP_HOMOMORPHISM_ZPOW th; GROUP_ZPOW]) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ_DIV; GROUP_ZPOW] THEN
    USE_THEN "qd" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:A) IN group_carrier M`)]) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_1];
    DISJ1_TAC THEN REMOVE_THEN "cs" MP_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If a acts as the power chi a, then a^n acts as the power chi (a^n), for a *)
(* map chi that is multiplicative modulo an exponent l of the module.        *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_CHARACTER_POW = prove
 (`!(G:K group) (M:A group) (act:K->A->A) (chi:K->int) l a.
        group_action G (group_carrier M) act /\
        (!x. x IN group_carrier M ==> group_pow M x l = group_id M) /\
        (chi (group_id G) == &1) (mod &l) /\
        (!a b. a IN group_carrier G /\ b IN group_carrier G
               ==> (chi (group_mul G a b) == chi a * chi b) (mod &l)) /\
        a IN group_carrier G /\
        (!x. x IN group_carrier M ==> act a x = group_zpow M x (chi a))
        ==> !n x. x IN group_carrier M
                  ==> act (group_pow G a n) x =
                      group_zpow M x (chi (group_pow G a n))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ga kl c1 cm ag sc" THEN
  USE_THEN "ga" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[group_pow] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`M:A group`; `l:num`; `x:A`;
                   `(chi:K->int) (group_id G)`; `&1:int`]
      GROUP_ZPOW_CONG_EXPONENT) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_1];
    POP_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `x:A` THEN DISCH_TAC] THEN
  REWRITE_TAC[group_pow] THEN
  ABBREV_TAC `b = group_pow G (a:K) n` THEN
  SUBGOAL_THEN `(b:K) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->A->A) (group_mul G a b) x = group_zpow M x (chi b * chi a)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW; GSYM GROUP_ZPOW_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_ZPOW_CONG_EXPONENT THEN EXISTS_TAC `l:num` THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "cm" (fun th -> MP_TAC(MATCH_MP th
   (CONJ (ASSUME `(a:K) IN group_carrier G`)
         (ASSUME `(b:K) IN group_carrier G`)))) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* A simple module killed by the prime l on which every element of G acts by *)
(* a power map has l elements: every subgroup is stable.                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_SIMPLE_SCALAR_PRIME_ORDER = prove
 (`!(G:K group) (M:A group) (act:K->A->A) l.
        prime l /\ FINITE(group_carrier M) /\
        ~(group_carrier M = {group_id M}) /\
        (!x. x IN group_carrier M ==> group_pow M x l = group_id M) /\
        (!s. s subgroup_of M /\
             (!a x. a IN group_carrier G /\ x IN s ==> act a x IN s)
             ==> s = {group_id M} \/ s = group_carrier M) /\
        (!a. a IN group_carrier G
             ==> ?c. !x. x IN group_carrier M
                         ==> act a x = group_zpow M x c)
        ==> CARD(group_carrier M) = l`,
  REPEAT GEN_TAC THEN INTRO_TAC "pl fin nt kl sim sc" THEN
  SUBGOAL_THEN `?y:A. y IN group_carrier M /\ ~(y = group_id M)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `M:A group` GROUP_ID) THEN USE_THEN "nt" MP_TAC THEN
    SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "sim" (MP_TAC o SPEC
   `group_carrier(subgroup_generated M {y:A})`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `x:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier M` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:A group`; `{y:A}`]
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "sc" (fun th -> X_CHOOSE_TAC `c:int`
     (MATCH_MP th (ASSUME `(a:K) IN group_carrier G`))) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN
    ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "cs")) THENL
   [MP_TAC(ISPECL [`M:A group`; `{y:A}`; `y:A`] SUBGROUP_GENERATED_INC) THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
    MP_TAC(ISPECL [`M:A group`; `y:A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`M:A group`; `y:A`; `l:num`] GROUP_POW_EQ_ID) THEN
    MP_TAC(ISPECL [`M:A group`; `y:A`] GROUP_ELEMENT_ORDER_EQ_1) THEN
    ASM_SIMP_TAC[] THEN USE_THEN "pl" MP_TAC THEN
    REWRITE_TAC[prime] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE LEMMA: a simple module of l-power exponent on which every element a   *)
(* of G has a generator f of its cyclic group (as far as the action and chi  *)
(* modulo l see it) with (f - 1)(f - chi f) = 0 has l elements, and G acts   *)
(* on it trivially or through chi.                                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_SIMPLE_QUADRATIC_CHARACTER = prove
 (`!(G:K group) (M:A group) (act:K->A->A) (chi:K->int) l.
        prime l /\ abelian_group M /\ FINITE(group_carrier M) /\
        ~(group_carrier M = {group_id M}) /\
        (!x. x IN group_carrier M
             ==> ?e. group_pow M x (l EXP e) = group_id M) /\
        group_action G (group_carrier M) act /\
        (!a. a IN group_carrier G ==> group_homomorphism (M,M) (act a)) /\
        (!s. s subgroup_of M /\
             (!a x. a IN group_carrier G /\ x IN s ==> act a x IN s)
             ==> s = {group_id M} \/ s = group_carrier M) /\
        (chi (group_id G) == &1) (mod &l) /\
        (!a b. a IN group_carrier G /\ b IN group_carrier G
               ==> (chi (group_mul G a b) == chi a * chi b) (mod &l)) /\
        (!a. a IN group_carrier G
             ==> ?f i j.
                   f IN group_carrier G /\
                   (chi f == chi (group_pow G a i)) (mod &l) /\
                   (chi a == chi (group_pow G f j)) (mod &l) /\
                   (!x. x IN group_carrier M
                        ==> act a x = act (group_pow G f j) x) /\
                   (!x. x IN group_carrier M
                        ==> group_mul M (act f (act f x))
                                        (group_zpow M x (chi f)) =
                            group_zpow M (act f x) (&1 + chi f)))
        ==> CARD(group_carrier M) = l /\
            ((!a x. a IN group_carrier G /\ x IN group_carrier M
                    ==> act a x = x) \/
             (!a x. a IN group_carrier G /\ x IN group_carrier M
                    ==> act a x = group_zpow M x (chi a)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "pl ab fin nt tor ga hom sim c1 cm q" THEN
  USE_THEN "ga" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier M ==> group_pow M x l = group_id M`
   (LABEL_TAC "kl")
  THENL
   [MATCH_MP_TAC GROUP_ACTION_SIMPLE_PRIME_EXPONENT THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `act:K->A->A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:K. a IN group_carrier G
          ==> ((chi:K->int) (group_inv G a) * chi a == &1) (mod &l)`
   (LABEL_TAC "ci")
  THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REMOVE_THEN "cm" (MP_TAC o SPECL [`group_inv G (a:K)`; `a:K`]) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV] THEN
    USE_THEN "c1" MP_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  (* The kernel hk of chi modulo l: a normal subgroup.                       *)
  ABBREV_TAC
   `hk = {a:K | a IN group_carrier G /\ ((chi:K->int) a == &1) (mod &l)}` THEN
  SUBGOAL_THEN
   `!a:K. a IN hk <=>
          a IN group_carrier G /\ ((chi:K->int) a == &1) (mod &l)`
   (LABEL_TAC "hkd")
  THENL [EXPAND_TAC "hk" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:K. a IN hk ==> a IN group_carrier G` (LABEL_TAC "h1")
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_id G:K IN hk` (LABEL_TAC "h2") THENL
   [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:K. a IN hk ==> group_inv G a IN hk` (LABEL_TAC "h3")
  THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:K` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    USE_THEN "ci" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(a:K) IN group_carrier G`))) THEN
    UNDISCH_TAC `((chi:K->int) a == &1) (mod &l)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b:K. a IN hk /\ b IN hk ==> group_mul G a b IN hk`
   (LABEL_TAC "h4")
  THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    USE_THEN "cm" (fun th -> MP_TAC(MATCH_MP th
     (CONJ (ASSUME `(a:K) IN group_carrier G`)
           (ASSUME `(b:K) IN group_carrier G`)))) THEN
    UNDISCH_TAC `((chi:K->int) a == &1) (mod &l)` THEN
    UNDISCH_TAC `((chi:K->int) b == &1) (mod &l)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:K. a IN group_carrier G /\ b IN group_carrier G
            ==> (group_mul G a b IN hk <=> group_mul G b a IN hk)`
   (LABEL_TAC "h5")
  THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN EQ_TAC THEN
    USE_THEN "cm" (fun th -> MP_TAC(MATCH_MP th
     (CONJ (ASSUME `(a:K) IN group_carrier G`)
           (ASSUME `(b:K) IN group_carrier G`)))) THEN
    USE_THEN "cm" (fun th -> MP_TAC(MATCH_MP th
     (CONJ (ASSUME `(b:K) IN group_carrier G`)
           (ASSUME `(a:K) IN group_carrier G`)))) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:K. a IN hk ==> ((chi:K->int) a == &1) (mod &l)`
   (LABEL_TAC "h7")
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:K. a IN group_carrier G /\ ((chi:K->int) a == &1) (mod &l)
          ==> a IN hk`
   (LABEL_TAC "h6")
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "hkd" (K ALL_TAC) THEN
  SUBGOAL_THEN `(hk:K->bool) normal_subgroup_of G` (LABEL_TAC "hn") THENL
   [REWRITE_TAC[NORMAL_SUBGROUP_MUL_SYM; subgroup_of; SUBSET] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* The kernel acts trivially.                                              *)
  SUBGOAL_THEN
   `!a x. a IN hk /\ x IN group_carrier M ==> (act:K->A->A) a x = x`
   (LABEL_TAC "ht")
  THENL
   [MATCH_MP_TAC GROUP_ACTION_NORMAL_PRIME_POWER_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `l:num`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:K) IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "h1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `1` THEN REWRITE_TAC[EXP_1] THEN
    USE_THEN "q" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(b:K) IN group_carrier G`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `f:K` (X_CHOOSE_THEN `i:num`
     (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "cf") (CONJUNCTS_THEN2 (LABEL_TAC "ca")
         (CONJUNCTS_THEN2 (LABEL_TAC "af") (LABEL_TAC "qd")))))))) THEN
    SUBGOAL_THEN `((chi:K->int) f == &1) (mod &l)` ASSUME_TAC THENL
     [SUBGOAL_THEN `((chi:K->int) (group_pow G b i) == &1) (mod &l)`
      MP_TAC THENL
       [USE_THEN "h7" MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        USE_THEN "cf" MP_TAC THEN CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN group_carrier M
            ==> group_mul M (act (f:K) (act f x)) x =
                group_mul M (act f x) (act f x)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(act:K->A->A) f x IN group_carrier M` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `group_zpow M (x:A) ((chi:K->int) f) = x` ASSUME_TAC
      THENL
       [MP_TAC(ISPECL [`M:A group`; `l:num`; `x:A`; `(chi:K->int) f`;
                       `&1:int`] GROUP_ZPOW_CONG_EXPONENT) THEN
        ASM_SIMP_TAC[GROUP_ZPOW_1];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_zpow M ((act:K->A->A) f x) (&1 + chi f) =
        group_mul M (act f x) (act f x)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`M:A group`; `l:num`; `(act:K->A->A) f x`;
                       `&1 + (chi:K->int) f`; `&2:int`]
          GROUP_ZPOW_CONG_EXPONENT) THEN
        ASM_SIMP_TAC[GROUP_ZPOW_2] THEN DISCH_THEN MATCH_MP_TAC THEN
        UNDISCH_TAC `((chi:K->int) f == &1) (mod &l)` THEN
        CONV_TAC INTEGER_RULE;
        ALL_TAC] THEN
      USE_THEN "qd" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:A) IN group_carrier M`))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `M:A group`; `act:K->A->A`; `f:K`; `l:num`]
      GROUP_ACTION_UNIPOTENT_PRIME_ORDER) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `group_carrier(M:A group)`; `act:K->A->A`;
                   `b:K`; `group_pow G (f:K) j`] GROUP_ACTION_POW_EQ) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL] THEN
    MP_TAC(ISPECL [`G:K group`; `group_carrier(M:A group)`; `act:K->A->A`;
                   `group_pow G (f:K) l`; `group_id G:K`]
      GROUP_ACTION_POW_EQ) THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID; GROUP_POW_ID] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  (* So the action of G on M is commutative.                                 *)
  SUBGOAL_THEN
   `!a b x. a IN group_carrier G /\ b IN group_carrier G /\
            x IN group_carrier M
            ==> (act:K->A->A) a (act b x) = act b (act a x)`
   (LABEL_TAC "com")
  THENL
   [MAP_EVERY X_GEN_TAC [`a:K`; `b:K`; `x:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G (a:K) b IN group_carrier G /\
      group_mul G (b:K) a IN group_carrier G /\
      group_inv G (group_mul G (b:K) a) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(act:K->A->A) (group_mul G a b) x` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?c:K. c IN hk /\ group_mul G a b = group_mul G (group_mul G b a) c`
     (X_CHOOSE_THEN `c:K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
    THENL
     [EXISTS_TAC
       `group_mul G (group_inv G (group_mul G b a)) (group_mul G (a:K) b)` THEN
      CONJ_TAC THENL
       [USE_THEN "h6" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
        USE_THEN "cm" (fun th -> MP_TAC(MATCH_MP th
         (CONJ (ASSUME `group_inv G (group_mul G (b:K) a) IN group_carrier G`)
               (ASSUME `group_mul G (a:K) b IN group_carrier G`)))) THEN
        USE_THEN "ci" (fun th -> MP_TAC(MATCH_MP th
         (ASSUME `group_mul G (b:K) a IN group_carrier G`))) THEN
        USE_THEN "cm" (fun th -> MP_TAC(MATCH_MP th
         (CONJ (ASSUME `(a:K) IN group_carrier G`)
               (ASSUME `(b:K) IN group_carrier G`)))) THEN
        USE_THEN "cm" (fun th -> MP_TAC(MATCH_MP th
         (CONJ (ASSUME `(b:K) IN group_carrier G`)
               (ASSUME `(a:K) IN group_carrier G`)))) THEN
        CONV_TAC INTEGER_RULE;
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID;
                     GROUP_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:K) IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "h1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* Every element acts as 1 or as the power chi.                            *)
  SUBGOAL_THEN
   `!a:K. a IN group_carrier G
          ==> (!x:A. x IN group_carrier M ==> act a x = x) \/
              (!x. x IN group_carrier M
                   ==> act a x = group_zpow M x (chi a))`
   (LABEL_TAC "sc")
  THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_THEN "q" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(a:K) IN group_carrier G`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `f:K` (X_CHOOSE_THEN `i:num`
     (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "cf") (CONJUNCTS_THEN2 (LABEL_TAC "ca")
         (CONJUNCTS_THEN2 (LABEL_TAC "af") (LABEL_TAC "qd")))))))) THEN
    MP_TAC(ISPECL [`G:K group`; `M:A group`; `act:K->A->A`; `f:K`;
                   `(chi:K->int) f`]
      GROUP_ACTION_SIMPLE_CENTRAL_QUADRATIC) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [USE_THEN "hom" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`b:K`; `x:A`] THEN STRIP_TAC THEN
        USE_THEN "com" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "fs")) THENL
     [DISJ1_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "af" (fun th -> SUBST1_TAC(MATCH_MP th
        (ASSUME `(x:A) IN group_carrier M`))) THEN
      MP_TAC(ISPECL [`G:K group`; `group_carrier(M:A group)`;
                     `act:K->A->A`; `f:K`; `group_id G:K`]
        GROUP_ACTION_POW_EQ) THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_POW_ID] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      DISJ2_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "af" (fun th -> SUBST1_TAC(MATCH_MP th
        (ASSUME `(x:A) IN group_carrier M`))) THEN
      MP_TAC(ISPECL [`G:K group`; `M:A group`; `act:K->A->A`;
                     `chi:K->int`; `l:num`; `f:K`]
        GROUP_ACTION_CHARACTER_POW) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC GROUP_ZPOW_CONG_EXPONENT THEN EXISTS_TAC `l:num` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "kl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "ca" MP_TAC THEN CONV_TAC INTEGER_RULE]];
    ALL_TAC] THEN
  (* So M has l elements.                                                    *)
  SUBGOAL_THEN `CARD(group_carrier(M:A group)) = l` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_SIMPLE_SCALAR_PRIME_ORDER THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `act:K->A->A`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_THEN "sc" (fun th -> DISJ_CASES_TAC(MATCH_MP th
      (ASSUME `(a:K) IN group_carrier G`)))
    THENL
     [EXISTS_TAC `&1:int` THEN ASM_SIMP_TAC[GROUP_ZPOW_1];
      EXISTS_TAC `(chi:K->int) a` THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* The two kinds of element cannot both occur.                             *)
  ASM_CASES_TAC
   `!a x. a IN group_carrier G /\ x IN group_carrier M
          ==> (act:K->A->A) a x = group_zpow M x (chi a)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:K` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier M ==> (act:K->A->A) b x = x`
   (LABEL_TAC "tb")
  THENL
   [USE_THEN "sc" (fun th -> DISJ_CASES_TAC(MATCH_MP th
      (ASSUME `(b:K) IN group_carrier G`)))
    THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `x:A`] THEN STRIP_TAC THEN
  USE_THEN "sc" (fun th -> DISJ_CASES_THEN2
    (fun t -> ASM_SIMP_TAC[t]) (LABEL_TAC "ha")
    (MATCH_MP th (ASSUME `(a:K) IN group_carrier G`))) THEN
  SUBGOAL_THEN `group_mul G (a:K) b IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  USE_THEN "sc" (fun th -> DISJ_CASES_THEN2
    (LABEL_TAC "tc") (LABEL_TAC "hc")
    (MATCH_MP th (ASSUME `group_mul G (a:K) b IN group_carrier G`)))
  THENL
   [USE_THEN "tc" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:A) IN group_carrier M`))) THEN
    SUBGOAL_THEN `(act:K->A->A) (group_mul G a b) x = act a x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(act:K->A->A) a (act b x)` THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        AP_TERM_TAC THEN USE_THEN "tb" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z:A. z IN group_carrier M /\ (act:K->A->A) a z = y`
   (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
  THENL
   [EXISTS_TAC `(act:K->A->A) (group_inv G a) y` THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
      MATCH_MP_TAC GROUP_ACTION_RINV THEN
      EXISTS_TAC `group_carrier(M:A group)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `~((act:K->A->A) b y = group_zpow M y (chi b))` THEN
  USE_THEN "tb" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `(y:A) IN group_carrier M`)]) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  USE_THEN "hc" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(z:A) IN group_carrier M`))) THEN
  SUBGOAL_THEN `(act:K->A->A) (group_mul G a b) z = y` SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(act:K->A->A) a (act b z)` THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "tb" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(z:A) IN group_carrier M`)]) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `group_zpow M (z:A) ((chi:K->int) a * chi b)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ZPOW_CONG_EXPONENT THEN EXISTS_TAC `l:num` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "kl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[GROUP_ZPOW_MUL] THEN
    USE_THEN "ha" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(z:A) IN group_carrier M`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

(* ========================================================================= *)
(* Chains: the quotient of a stable subgroup by a maximal stable subgroup is *)
(* a simple module, and a filtration is refined to a chain.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A finite subset of an increasing union lies in one of its members.        *)
(* ------------------------------------------------------------------------- *)

let FINITE_SUBSET_INCREASING_UNION = prove
 (`!(fil:num->A->bool) u.
        (!d. fil d SUBSET fil (SUC d)) /\ FINITE u /\
        (!x. x IN u ==> ?d. x IN fil d)
        ==> ?d. u SUBSET fil d`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!d e. (fil:num->A->bool) d SUBSET fil (d + e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; SUBSET_REFL] THEN
    ASM_MESON_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY; FORALL_IN_INSERT;
              INSERT_SUBSET] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `d1:num`)
   (fun th2 -> X_CHOOSE_TAC `d2:num` (MP th th2)))) THEN
  EXISTS_TAC `d1 + d2:num` THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`d1:num`; `d2:num`]) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `(fil:num->A->bool) d2` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The image of a coset of a stable subgroup b under act a is the coset of   *)
(* the image of its representative.                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_IMAGE_RIGHT_COSET = prove
 (`!(G:K group) (M:A group) (act:K->A->A) b a x.
        group_action G (group_carrier M) act /\
        group_homomorphism (M,M) (act a) /\ a IN group_carrier G /\
        b SUBSET group_carrier M /\
        (!a y. a IN group_carrier G /\ y IN b ==> act a y IN b) /\
        x IN group_carrier M
        ==> IMAGE (act a) (right_coset M b x) = right_coset M b (act a x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ga fh ag bs st xm" THEN
  USE_THEN "ga" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  SUBGOAL_THEN `!y:A. y IN b ==> y IN group_carrier M` ASSUME_TAC THENL
   [USE_THEN "bs" MP_TAC THEN REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[RIGHT_COSET_AS_IMAGE; EXTENSION; IN_IMAGE] THEN
  X_GEN_TAC `z:A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
    EXISTS_TAC `(act:K->A->A) a y` THEN ASM_SIMP_TAC[] THEN
    USE_THEN "fh" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]);
    DISCH_THEN(X_CHOOSE_THEN `y:A`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `(act:K->A->A) a (act (group_inv G a) y) = y`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_ACTION_RINV THEN
      EXISTS_TAC `group_carrier(M:A group)` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `group_mul M ((act:K->A->A) (group_inv G a) y) x` THEN
    CONJ_TAC THENL
     [USE_THEN "fh" (fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th; GROUP_INV]);
      EXISTS_TAC `(act:K->A->A) (group_inv G a) y` THEN
      ASM_SIMP_TAC[GROUP_INV]]]);;

(* ------------------------------------------------------------------------- *)
(* The quotient of a stable subgroup u of an abelian group M by a stable     *)
(* subgroup b, with the action of G on the cosets by IMAGE: the coset map of *)
(* M is an epimorphism of u onto the quotient that commutes with the action, *)
(* and G acts on the quotient by automorphisms.                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_ON_QUOTIENT_GROUP = prove
 (`!(G:K group) (M:A group) (act:K->A->A) u b.
        abelian_group M /\ group_action G (group_carrier M) act /\
        (!a. a IN group_carrier G ==> group_homomorphism (M,M) (act a)) /\
        u subgroup_of M /\ b subgroup_of M /\ b SUBSET u /\
        (!a x. a IN group_carrier G /\ x IN u ==> act a x IN u) /\
        (!a x. a IN group_carrier G /\ x IN b ==> act a x IN b)
        ==> abelian_group (quotient_group (subgroup_generated M u) b) /\
            group_id (quotient_group (subgroup_generated M u) b) = b /\
            group_epimorphism
             (subgroup_generated M u,
              quotient_group (subgroup_generated M u) b)
             (right_coset M b) /\
            (!a x. a IN group_carrier G /\ x IN u
                   ==> IMAGE (act a) (right_coset M b x) =
                       right_coset M b (act a x)) /\
            group_action G
             (group_carrier (quotient_group (subgroup_generated M u) b))
             (\a. IMAGE (act a)) /\
            (!a. a IN group_carrier G
                 ==> group_homomorphism
                      (quotient_group (subgroup_generated M u) b,
                       quotient_group (subgroup_generated M u) b)
                      (IMAGE (act a)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab ga hom us bs bu su sb" THEN
  USE_THEN "ga" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  SUBGOAL_THEN `!x:A. x IN u ==> x IN group_carrier M` (LABEL_TAC "um")
  THENL
   [USE_THEN "us" MP_TAC THEN SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:A->bool) SUBSET group_carrier M` (LABEL_TAC "bm") THENL
   [USE_THEN "bs" MP_TAC THEN SIMP_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN group_carrier G /\ x IN u
          ==> IMAGE ((act:K->A->A) a) (right_coset M b x) =
              right_coset M b (act a x)`
   (LABEL_TAC "eq")
  THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_ACTION_IMAGE_RIGHT_COSET THEN
    EXISTS_TAC `G:K group` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `N = subgroup_generated M (u:A->bool)` THEN
  SUBGOAL_THEN `group_carrier (N:A group) = u` (LABEL_TAC "cn") THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul (N:A group) = group_mul M` (LABEL_TAC "nm") THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (N:A group)` (LABEL_TAC "na") THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:A->bool) subgroup_of N` (LABEL_TAC "bn") THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:A->bool) normal_subgroup_of N` (LABEL_TAC "bnn") THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `right_coset (N:A group) b = right_coset M b`
   (LABEL_TAC "rc")
  THENL
   [EXPAND_TAC "N" THEN
    REWRITE_TAC[FUN_EQ_THM; RIGHT_COSET_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `Q = quotient_group (N:A group) b` THEN
  SUBGOAL_THEN `group_epimorphism (N:A group,Q) (right_coset M b)`
   (LABEL_TAC "ep")
  THENL
   [EXPAND_TAC "Q" THEN USE_THEN "rc" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_EPIMORPHISM_RIGHT_COSET THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `group_id (Q:(A->bool)group) = b` (LABEL_TAC "qi") THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC QUOTIENT_GROUP_ID THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (Q:(A->bool)group)` (LABEL_TAC "qa") THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC ABELIAN_QUOTIENT_GROUP THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier (Q:(A->bool)group) <=>
        ?x:A. x IN u /\ c = right_coset M b x`
   (LABEL_TAC "qc")
  THENL
   [USE_THEN "ep" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN u /\ y IN u
            ==> group_mul Q (right_coset M b x) (right_coset M b y) =
                right_coset M b (group_mul M x y)`
   (LABEL_TAC "qm")
  THENL
   [USE_THEN "ep" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nm" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[group_action] THEN
    USE_THEN "qc" (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:K`; `c:A->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      EXISTS_TAC `(act:K->A->A) a x` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `c:A->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[GROUP_ID];
      MAP_EVERY X_GEN_TAC [`a:K`; `d:K`; `c:A->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
      ASM_SIMP_TAC[GROUP_MUL]];
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_homomorphism (M,M) ((act:K->A->A) a)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "qc" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      EXISTS_TAC `(act:K->A->A) a x` THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`c:A->bool`; `e:A->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
       (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      SUBGOAL_THEN `group_mul M (x:A) y IN u` ASSUME_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th])]]);;

(* ------------------------------------------------------------------------- *)
(* If b is maximal among the stable subgroups of u other than u, the         *)
(* quotient is not trivial and has no stable subgroups but 1 and itself.     *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_ON_QUOTIENT_GROUP_SIMPLE = prove
 (`!(G:K group) (M:A group) (act:K->A->A) u b.
        abelian_group M /\ group_action G (group_carrier M) act /\
        (!a. a IN group_carrier G ==> group_homomorphism (M,M) (act a)) /\
        u subgroup_of M /\ b subgroup_of M /\ b SUBSET u /\ ~(b = u) /\
        (!a x. a IN group_carrier G /\ x IN u ==> act a x IN u) /\
        (!a x. a IN group_carrier G /\ x IN b ==> act a x IN b) /\
        (!t. t subgroup_of M /\ b SUBSET t /\ t SUBSET u /\
             (!a x. a IN group_carrier G /\ x IN t ==> act a x IN t)
             ==> t = b \/ t = u)
        ==> ~(group_carrier (quotient_group (subgroup_generated M u) b) =
              {group_id (quotient_group (subgroup_generated M u) b)}) /\
            (!s. s subgroup_of quotient_group (subgroup_generated M u) b /\
                 (!a c. a IN group_carrier G /\ c IN s
                        ==> IMAGE (act a) c IN s)
                 ==> s = {group_id
                           (quotient_group (subgroup_generated M u) b)} \/
                     s = group_carrier
                          (quotient_group (subgroup_generated M u) b))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab ga hom us bs bu nbu su sb mx" THEN
  MP_TAC(ISPECL [`G:K group`; `M:A group`; `act:K->A->A`; `u:A->bool`;
                 `b:A->bool`] GROUP_ACTION_ON_QUOTIENT_GROUP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `N = subgroup_generated M (u:A->bool)` THEN
  ABBREV_TAC `Q = quotient_group (N:A group) b` THEN
  INTRO_TAC "qa qi ep eq qact qhom" THEN
  SUBGOAL_THEN `group_carrier (N:A group) = u` (LABEL_TAC "cn") THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (N:A group) = group_inv M /\ group_mul N = group_mul M`
   (CONJUNCTS_THEN2 (LABEL_TAC "ni") (LABEL_TAC "nm"))
  THENL [EXPAND_TAC "N" THEN REWRITE_TAC[SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN u ==> x IN group_carrier M` (LABEL_TAC "um")
  THENL
   [USE_THEN "us" MP_TAC THEN SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier (Q:(A->bool)group) <=>
        ?x:A. x IN u /\ c = right_coset M b x`
   (LABEL_TAC "qc")
  THENL
   [USE_THEN "ep" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN u ==> (right_coset M b x = b <=> x IN b)`
   (LABEL_TAC "ke")
  THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "qi" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `?x:A. x IN u /\ ~(x IN b)` STRIP_ASSUME_TAC THENL
     [USE_THEN "bu" MP_TAC THEN USE_THEN "nbu" MP_TAC THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `right_coset M b (x:A) IN group_carrier (Q:(A->bool)group)`
    MP_TAC THENL
     [USE_THEN "qc" (fun th -> REWRITE_TAC[th]) THEN EXISTS_TAC `x:A` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "qc" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[IN_SING] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:A->bool) SUBSET group_carrier M` (LABEL_TAC "bm") THENL
   [USE_THEN "bs" MP_TAC THEN SIMP_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN u
          ==> right_coset M b (group_inv M x) =
              group_inv Q (right_coset M b x)`
   (LABEL_TAC "qv")
  THENL
   [USE_THEN "ep" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ni" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN u /\ y IN u
            ==> right_coset M b (group_mul M x y) =
                group_mul Q (right_coset M b x) (right_coset M b y)`
   (LABEL_TAC "qm")
  THENL
   [USE_THEN "ep" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nm" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `s:(A->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ss") (LABEL_TAC "st")) THEN
  SUBGOAL_THEN `(b:A->bool) IN s` (LABEL_TAC "bi") THENL
   [USE_THEN "qi" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN s ==> c IN group_carrier (Q:(A->bool)group)`
   (LABEL_TAC "sq")
  THENL
   [USE_THEN "ss" MP_TAC THEN SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  USE_THEN "mx" (MP_TAC o SPEC
   `{x:A | x IN u /\ right_coset M b x IN (s:(A->bool)->bool)}`) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC IN_SUBGROUP_ID THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_SIMP_TAC[RIGHT_COSET_ID];
        X_GEN_TAC `x:A` THEN STRIP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN
          ASM_REWRITE_TAC[]];
        MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
          ASM_REWRITE_TAC[]]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN u` ASSUME_TAC THENL
       [USE_THEN "bu" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `right_coset M b (x:A) = b` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:K`; `x:A`] THEN STRIP_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "eq" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
       (CONJ (ASSUME `(a:K) IN group_carrier G`)
             (ASSUME `(x:A) IN u`)))]) THEN
      USE_THEN "st" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "cs")) THENL
   [DISJ1_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_SING] THEN X_GEN_TAC `c:A->bool` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "sq" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(c:A->bool) IN s`))) THEN
      USE_THEN "qc" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "cs" (MP_TAC o SPEC `x:A` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISJ2_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET] THEN
      USE_THEN "qc" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `c:A->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      USE_THEN "cs" (MP_TAC o SPEC `x:A` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A stable subgroup w of a finite group u, other than u, lies in a stable   *)
(* subgroup b of u, other than u, with no stable subgroup strictly between   *)
(* b and u (one of the largest cardinality).                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_MAXIMAL_INVARIANT_SUBGROUP = prove
 (`!(G:K group) (M:A group) (act:K->A->A) u w.
        FINITE u /\ w subgroup_of M /\ w SUBSET u /\ ~(w = u) /\
        (!a x. a IN group_carrier G /\ x IN w ==> act a x IN w)
        ==> ?b. b subgroup_of M /\ w SUBSET b /\ b SUBSET u /\ ~(b = u) /\
                (!a x. a IN group_carrier G /\ x IN b ==> act a x IN b) /\
                (!t. t subgroup_of M /\ b SUBSET t /\ t SUBSET u /\
                     (!a x. a IN group_carrier G /\ x IN t
                            ==> act a x IN t)
                     ==> t = b \/ t = u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC
   `\n. ?t:A->bool.
          t subgroup_of M /\ w SUBSET t /\ t SUBSET u /\ ~(t = u) /\
          (!a x. a IN group_carrier G /\ x IN t ==> (act:K->A->A) a x IN t) /\
          CARD t = n` num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`CARD(w:A->bool)`; `w:A->bool`] THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      EXISTS_TAC `CARD(u:A->bool)` THEN X_GEN_TAC `n:num` THEN
      DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
      EXPAND_TAC "n" THEN MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) (LABEL_TAC "mx"))) THEN
  EXISTS_TAC `b:A->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `t:A->bool = u` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  SUBGOAL_THEN `FINITE(t:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `u:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC(ARITH_RULE `m <= n /\ n <= m ==> m = n`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN USE_THEN "mx" MATCH_MP_TAC THEN
      EXISTS_TAC `t:A->bool` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `b:A->bool` THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* THE STEP: u a finite stable subgroup of l-power exponent, b a maximal     *)
(* stable subgroup of u, and every a in G with an f as in the lemma, the     *)
(* quadratic relation holding modulo b: then u / b has l elements and G acts *)
(* on its cosets trivially or through chi.                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_CHARACTER_STEP = prove
 (`!(G:K group) (M:A group) (act:K->A->A) (chi:K->int) l u b.
        prime l /\ abelian_group M /\
        group_action G (group_carrier M) act /\
        (!a. a IN group_carrier G ==> group_homomorphism (M,M) (act a)) /\
        (chi (group_id G) == &1) (mod &l) /\
        (!a d. a IN group_carrier G /\ d IN group_carrier G
               ==> (chi (group_mul G a d) == chi a * chi d) (mod &l)) /\
        FINITE u /\ u subgroup_of M /\ b subgroup_of M /\ b SUBSET u /\
        ~(b = u) /\
        (!x. x IN u ==> ?e. group_pow M x (l EXP e) = group_id M) /\
        (!a x. a IN group_carrier G /\ x IN u ==> act a x IN u) /\
        (!a x. a IN group_carrier G /\ x IN b ==> act a x IN b) /\
        (!t. t subgroup_of M /\ b SUBSET t /\ t SUBSET u /\
             (!a x. a IN group_carrier G /\ x IN t ==> act a x IN t)
             ==> t = b \/ t = u) /\
        (!a. a IN group_carrier G
             ==> ?f i j r.
                   f IN group_carrier G /\
                   (r == chi f) (mod &l) /\
                   (chi f == chi (group_pow G a i)) (mod &l) /\
                   (chi a == chi (group_pow G f j)) (mod &l) /\
                   (!x. x IN u ==> act a x = act (group_pow G f j) x) /\
                   (!x. x IN u
                        ==> group_div M
                             (group_mul M (act f (act f x))
                                          (group_zpow M x r))
                             (group_zpow M (act f x) (&1 + r)) IN b))
        ==> CARD(group_carrier
                  (quotient_group (subgroup_generated M u) b)) = l /\
            ((!a c. a IN group_carrier G /\
                    c IN group_carrier
                          (quotient_group (subgroup_generated M u) b)
                    ==> IMAGE (act a) c = c) \/
             (!a c. a IN group_carrier G /\
                    c IN group_carrier
                          (quotient_group (subgroup_generated M u) b)
                    ==> IMAGE (act a) c =
                        group_zpow
                         (quotient_group (subgroup_generated M u) b)
                         c (chi a)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "pl ab ga hom c1 cm fu us bs bu nbu tor su sb mx q" THEN
  MP_TAC(ISPECL [`G:K group`; `M:A group`; `act:K->A->A`; `u:A->bool`;
                 `b:A->bool`] GROUP_ACTION_ON_QUOTIENT_GROUP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `M:A group`; `act:K->A->A`; `u:A->bool`;
                 `b:A->bool`] GROUP_ACTION_ON_QUOTIENT_GROUP_SIMPLE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `N = subgroup_generated M (u:A->bool)` THEN
  ABBREV_TAC `Q = quotient_group (N:A group) b` THEN
  INTRO_TAC "qn qs" THEN INTRO_TAC "qa qi ep eq qact qhom" THEN
  SUBGOAL_THEN `group_carrier (N:A group) = u` (LABEL_TAC "cn") THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (N:A group) = group_mul M /\ group_pow N = group_pow M /\
    group_zpow N = group_zpow M`
   (CONJUNCTS_THEN2 (LABEL_TAC "nm")
     (CONJUNCTS_THEN2 (LABEL_TAC "np") (LABEL_TAC "nz")))
  THENL
   [EXPAND_TAC "N" THEN
    REWRITE_TAC[SUBGROUP_GENERATED; GROUP_POW_SUBGROUP_GENERATED;
                GROUP_ZPOW_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN u ==> x IN group_carrier M` (LABEL_TAC "um")
  THENL
   [USE_THEN "us" MP_TAC THEN SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:A->bool) SUBSET group_carrier M` (LABEL_TAC "bm") THENL
   [USE_THEN "bs" MP_TAC THEN SIMP_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier (Q:(A->bool)group) <=>
        ?x:A. x IN u /\ c = right_coset M b x`
   (LABEL_TAC "qc")
  THENL
   [USE_THEN "ep" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A. v IN u ==> right_coset M b v IN group_carrier (Q:(A->bool)group)`
   (LABEL_TAC "pq")
  THENL
   [USE_THEN "qc" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `v:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v w:A. v IN u /\ w IN u
            ==> group_mul Q (right_coset M b v) (right_coset M b w) =
                right_coset M b (group_mul M v w)`
   (LABEL_TAC "qm")
  THENL
   [USE_THEN "ep" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nm" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(v:A) n. v IN u
              ==> group_pow Q (right_coset M b v) n =
                  right_coset M b (group_pow M v n)`
   (LABEL_TAC "qp")
  THENL
   [USE_THEN "ep" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "np" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(v:A) n. v IN u
              ==> group_zpow Q (right_coset M b v) n =
                  right_coset M b (group_zpow M v n)`
   (LABEL_TAC "qz")
  THENL
   [USE_THEN "ep" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nz" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v w:A. v IN u /\ w IN u
            ==> (right_coset M b v = right_coset M b w <=>
                 group_div M v w IN b)`
   (LABEL_TAC "ke")
  THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RIGHT_COSET_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier (Q:(A->bool)group))` (LABEL_TAC "fq")
  THENL
   [USE_THEN "ep" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FINITE_IMAGE THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier (Q:(A->bool)group)
        ==> ?e. group_pow Q c (l EXP e) = group_id Q`
   (LABEL_TAC "tq")
  THENL
   [USE_THEN "qc" (fun th -> REWRITE_TAC[th]) THEN X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "tor" (fun th -> X_CHOOSE_TAC `e:num`
      (MATCH_MP th (ASSUME `(x:A) IN u`))) THEN
    EXISTS_TAC `e:num` THEN
    USE_THEN "qp" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:A) IN u`)]) THEN
    ASM_SIMP_TAC[RIGHT_COSET_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier (Q:(A->bool)group)
        ==> group_pow Q c l = group_id Q`
   (LABEL_TAC "klq")
  THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`G:K group`; `Q:(A->bool)group`; `\(a:K). IMAGE ((act:K->A->A) a)`;
      `l:num`] GROUP_ACTION_SIMPLE_PRIME_EXPONENT)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(v:A) m n. v IN u /\ (m == n) (mod &l)
                ==> group_zpow Q (right_coset M b v) m =
                    group_zpow Q (right_coset M b v) n`
   (LABEL_TAC "zc")
  THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_ZPOW_CONG_EXPONENT THEN
    EXISTS_TAC `l:num` THEN REPEAT CONJ_TAC THENL
     [USE_THEN "pq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "klq" MATCH_MP_TAC THEN USE_THEN "pq" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`G:K group`; `Q:(A->bool)group`; `\(a:K). IMAGE ((act:K->A->A) a)`;
    `chi:K->int`; `l:num`] GROUP_ACTION_SIMPLE_QUADRATIC_CHARACTER)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  USE_THEN "q" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(a:K) IN group_carrier G`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:K` (X_CHOOSE_THEN `i:num`
   (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `r:int`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rc")
       (CONJUNCTS_THEN2 (LABEL_TAC "cf") (CONJUNCTS_THEN2 (LABEL_TAC "ca")
         (CONJUNCTS_THEN2 (LABEL_TAC "af") (LABEL_TAC "qd")))))))))) THEN
  MAP_EVERY EXISTS_TAC [`f:K`; `i:num`; `j:num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  USE_THEN "qc" (fun th -> REWRITE_TAC[th]) THEN X_GEN_TAC `c:A->bool` THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  (SUBGOAL_THEN
    `(act:K->A->A) f x IN u /\ act f (act f x) IN u /\
     act a x IN u /\ group_pow G f j IN group_carrier G`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC]) THENL
   [USE_THEN "eq" (fun th -> REWRITE_TAC
     [MATCH_MP th (CONJ (ASSUME `(a:K) IN group_carrier G`)
                        (ASSUME `(x:A) IN u`));
      MATCH_MP th (CONJ (ASSUME `group_pow G (f:K) j IN group_carrier G`)
                        (ASSUME `(x:A) IN u`))]) THEN
    AP_TERM_TAC THEN USE_THEN "af" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((chi:K->int) f == r) (mod &l) /\ (&1 + chi f == &1 + r) (mod &l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "rc" MP_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow M (x:A) r IN u /\
    group_zpow M ((act:K->A->A) f x) (&1 + r) IN u`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul M ((act:K->A->A) f (act f x)) (group_zpow M x r) IN u`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "eq" (fun th -> REWRITE_TAC
   [MATCH_MP th (CONJ (ASSUME `(f:K) IN group_carrier G`)
                      (ASSUME `(x:A) IN u`));
    MATCH_MP th (CONJ (ASSUME `(f:K) IN group_carrier G`)
                      (ASSUME `(act:K->A->A) f x IN u`))]) THEN
  USE_THEN "zc" (fun th -> REWRITE_TAC
   [MATCH_MP th (CONJ (ASSUME `(x:A) IN u`)
                      (ASSUME `((chi:K->int) f == r) (mod &l)`));
    MATCH_MP th (CONJ (ASSUME `(act:K->A->A) f x IN u`)
                      (ASSUME `(&1 + (chi:K->int) f == &1 + r) (mod &l)`))])
  THEN
  USE_THEN "qz" (fun th -> REWRITE_TAC
   [MATCH_MP th (ASSUME `(x:A) IN u`);
    MATCH_MP th (ASSUME `(act:K->A->A) f x IN u`)]) THEN
  USE_THEN "qm" (fun th -> REWRITE_TAC
   [MATCH_MP th (CONJ (ASSUME `(act:K->A->A) f (act f x) IN u`)
                      (ASSUME `group_zpow M (x:A) r IN u`))]) THEN
  USE_THEN "ke" (fun th -> REWRITE_TAC
   [MATCH_MP th (CONJ
     (ASSUME `group_mul M ((act:K->A->A) f (act f x))
                          (group_zpow M x r) IN u`)
     (ASSUME `group_zpow M ((act:K->A->A) f x) (&1 + r) IN u`))]) THEN
  USE_THEN "qd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE CHAIN: a filtration fil 0 = 1, fil 1, ... by stable subgroups such    *)
(* that every a in G has an f as in the lemma with the quadratic relation    *)
(* carrying fil (d + 1) into fil d. Every finite stable subgroup u of        *)
(* l-power exponent inside the union is the end of a chain of stable         *)
(* subgroups from 1 whose steps have l elements and carry the trivial action *)
(* or the action through chi. Induction on the number of elements of u.      *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_CHARACTER_CHAIN = prove
 (`!(G:K group) (M:A group) (act:K->A->A) (chi:K->int) l
    (fil:num->A->bool).
        prime l /\ abelian_group M /\
        group_action G (group_carrier M) act /\
        (!a. a IN group_carrier G ==> group_homomorphism (M,M) (act a)) /\
        (chi (group_id G) == &1) (mod &l) /\
        (!a b. a IN group_carrier G /\ b IN group_carrier G
               ==> (chi (group_mul G a b) == chi a * chi b) (mod &l)) /\
        fil 0 = {group_id M} /\
        (!d. fil d subgroup_of M /\ fil d SUBSET fil (SUC d) /\
             !a x. a IN group_carrier G /\ x IN fil d ==> act a x IN fil d) /\
        (!a. a IN group_carrier G
             ==> ?f i j r.
                   f IN group_carrier G /\
                   (r == chi f) (mod &l) /\
                   (chi f == chi (group_pow G a i)) (mod &l) /\
                   (chi a == chi (group_pow G f j)) (mod &l) /\
                   (!d x. x IN fil d
                          ==> act a x = act (group_pow G f j) x) /\
                   (!d x. x IN fil (SUC d)
                          ==> group_div M
                               (group_mul M (act f (act f x))
                                            (group_zpow M x r))
                               (group_zpow M (act f x) (&1 + r)) IN fil d))
        ==> !u. u subgroup_of M /\ FINITE u /\
                (!x. x IN u ==> ?d. x IN fil d) /\
                (!x. x IN u ==> ?e. group_pow M x (l EXP e) = group_id M) /\
                (!a x. a IN group_carrier G /\ x IN u ==> act a x IN u)
                ==> ?n wc.
                      wc 0 = {group_id M} /\ wc n = u /\
                      (!i. i <= n
                           ==> wc i subgroup_of M /\
                               !a x. a IN group_carrier G /\ x IN wc i
                                     ==> act a x IN wc i) /\
                      (!i. i < n
                           ==> wc i SUBSET wc (SUC i) /\
                               CARD(group_carrier
                                     (quotient_group
                                       (subgroup_generated M (wc (SUC i)))
                                       (wc i))) = l /\
                               ((!a c. a IN group_carrier G /\
                                       c IN group_carrier
                                         (quotient_group
                                           (subgroup_generated M
                                             (wc (SUC i)))
                                           (wc i))
                                       ==> IMAGE (act a) c = c) \/
                                (!a c. a IN group_carrier G /\
                                       c IN group_carrier
                                         (quotient_group
                                           (subgroup_generated M
                                             (wc (SUC i)))
                                           (wc i))
                                       ==> IMAGE (act a) c =
                                           group_zpow
                                            (quotient_group
                                              (subgroup_generated M
                                                (wc (SUC i)))
                                              (wc i))
                                            c (chi a))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "pl ab ga hom c1 cm f0 fl q" THEN
  X_GEN_TAC `u:A->bool` THEN WF_INDUCT_TAC `CARD(u:A->bool)` THEN
  POP_ASSUM(LABEL_TAC "ih") THEN INTRO_TAC "us fu ufil utor ust" THEN
  ASM_CASES_TAC `u = {group_id (M:A group)}` THENL
   [MAP_EVERY EXISTS_TAC [`0`; `\i:num. {group_id (M:A group)}`] THEN
    ASM_REWRITE_TAC[LT; TRIVIAL_SUBGROUP_OF; IN_SING] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hom" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(a:K) IN group_carrier G`))) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `?d:num. (u:A->bool) SUBSET fil d` MP_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET_INCREASING_UNION THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "ud") (LABEL_TAC "dm"))) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `e:num` SUBST_ALL_TAC)
   (SPEC `d:num` num_CASES)
  THENL
   [UNDISCH_TAC `~(u = {group_id (M:A group)})` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    REMOVE_THEN "ud" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`M:A group`; `u:A->bool`] IN_SUBGROUP_ID) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((u:A->bool) SUBSET fil (e:num))` (LABEL_TAC "ne") THENL
   [USE_THEN "dm" MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `M:A group`; `act:K->A->A`; `u:A->bool`;
                 `u INTER (fil:num->A->bool) e`]
    GROUP_ACTION_MAXIMAL_INVARIANT_SUBGROUP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[INTER_SUBSET];
      USE_THEN "ne" MP_TAC THEN SET_TAC[];
      REWRITE_TAC[IN_INTER] THEN REPEAT STRIP_TAC THENL
       [USE_THEN "ust" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "fl" (fun th -> MATCH_MP_TAC
          (CONJUNCT2(CONJUNCT2(SPEC `e:num` th)))) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "bs") (CONJUNCTS_THEN2 (LABEL_TAC "wb")
     (CONJUNCTS_THEN2 (LABEL_TAC "bu") (CONJUNCTS_THEN2 (LABEL_TAC "nbu")
       (CONJUNCTS_THEN2 (LABEL_TAC "sb") (LABEL_TAC "mx"))))))) THEN
  MP_TAC(ISPECL [`G:K group`; `M:A group`; `act:K->A->A`; `chi:K->int`;
                 `l:num`; `u:A->bool`; `b:A->bool`]
    GROUP_ACTION_CHARACTER_STEP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_THEN "q" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(a:K) IN group_carrier G`))) THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC e` THEN
      USE_THEN "ud" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(act:K->A->A) f x IN u /\ act f (act f x) IN u`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT(USE_THEN "ust" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    USE_THEN "wb" MP_TAC THEN REWRITE_TAC[SUBSET; IN_INTER] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN ASM_REWRITE_TAC[]];
      FIRST_ASSUM MATCH_MP_TAC THEN USE_THEN "ud" MP_TAC THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cq") (LABEL_TAC "aq")) THEN
  USE_THEN "ih" (MP_TAC o SPEC `b:A->bool`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[PSUBSET]; ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `u:A->bool` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN USE_THEN "ufil" MATCH_MP_TAC THEN
      USE_THEN "bu" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN USE_THEN "utor" MATCH_MP_TAC THEN
      USE_THEN "bu" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `wc:num->A->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "w0") (CONJUNCTS_THEN2 (LABEL_TAC "wn")
     (CONJUNCTS_THEN2 (LABEL_TAC "wi") (LABEL_TAC "ws")))))) THEN
  MAP_EVERY EXISTS_TAC
   [`SUC n`; `\i. if i <= n then (wc:num->A->bool) i else u`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LE_0] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ARITH_RULE `~(SUC n <= n)`];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [USE_THEN "wi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i < n` THENL
     [SUBGOAL_THEN `i <= n /\ SUC i <= n` (fun th -> REWRITE_TAC[th]) THENL
       [UNDISCH_TAC `i < n` THEN ARITH_TAC; ALL_TAC] THEN
      USE_THEN "ws" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN `i:num = n` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `~(i < n)` THEN UNDISCH_TAC `i < SUC n` THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[LE_REFL; ARITH_RULE `~(SUC n <= n)`] THEN
      USE_THEN "wn" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

the_interface := mg_eisenstein_chain_group_saved_interface;;
type_invention_error := mg_eisenstein_chain_group_saved_tie;;
