(* ========================================================================= *)
(* Kummer classes of cocycles over the tame field on the p-adic side, and    *)
(* the cocycles with a flat tangent lift.                                    *)
(*                                                                           *)
(* The setting is the p-adic side of the flat tangent bound: p a prime, c an *)
(* algebraically closed field, algebraic over Q_p along h, g a               *)
(* nonarchimedean absolute value of c whose unit ball is the integral        *)
(* closure of Z_p, G = Gal(c/Q_p) with its Krull topology. An element t of G *)
(* is in the inertia when g(t x - x) < 1 on the unit ball. For e prime to p  *)
(* and z0 with z0^e = p the tame group is the set of the t in the inertia    *)
(* with t z0 = z0; it is the Galois group of c over the tame field           *)
(* Frac(Ou)(z0), Ou the inertia-fixed integers (PADIC_TAME_GALOIS_GROUP),    *)
(* and it is normal in G (PADIC_TAME_GROUP_CONJUGATE).                       *)
(*                                                                           *)
(* Let M be a module with an action of G on which the tame group acts        *)
(* trivially, z a crossed homomorphism of G in M and chi a character of M (a *)
(* group homomorphism into the units of c). A Kummer element of (z,chi) is a *)
(* nonzero y of c with t y = chi(z t) y for all t of the tame group          *)
(* (padic_tame_kummer_element). When M is killed by p and p - 1 divides e,   *)
(* Hilbert's theorem 90 for c over the tame field gives a Kummer element for *)
(* every continuous z and every chi (PADIC_TAME_KUMMER_ELEMENT_EXISTS): z is *)
(* additive on the tame group, and the p-th roots of unity lie in the tame   *)
(* field. The p-th power of a Kummer element lies in the tame field, two     *)
(* Kummer elements of the same pair differ by a factor in the tame field,    *)
(* products of characters and sums of cocycles go with products of Kummer    *)
(* elements, a scalar on the cocycle moves into the character, and s in G    *)
(* carries the Kummer elements of (z,chi) to those of z and the conjugate    *)
(* character m |-> s(chi(s^-1 m)).                                           *)
(*                                                                           *)
(* The level set of l is the set of the products a b^p with a, b in the tame *)
(* field, b nonzero and g(a - 1) <= g(z0)^l (padic_tame_kummer_level): the   *)
(* units of level l times the p-th powers, a subgroup of the nonzero         *)
(* elements of the tame field for l >= 1. The cocycles of level l are the    *)
(* continuous crossed homomorphisms all of whose Kummer elements have their  *)
(* p-th power in the level set (padic_tame_kummer_cocycles): a submodule of  *)
(* the crossed homomorphisms (SUBMODULE_PADIC_TAME_KUMMER_COCYCLES) that     *)
(* holds the principal ones.                                                 *)
(*                                                                           *)
(* For e = p^2 - 1, V = k^n over a field k of characteristic p and a         *)
(* continuous crossed homomorphism z in Hom(V,V): if the tangent lift of z   *)
(* is the Galois module of a finite flat group scheme over Z_p, then z has   *)
(* level p^2 - 2 (FLAT_TANGENT_LIFT_TAME_KUMMER_COCYCLE). The points of the  *)
(* model are killed by p, and an element t of the tame group that fixes all  *)
(* of them has z t = 0, so it fixes every Kummer element: the Kummer level   *)
(* of the points (FLAT_POINTS_KUMMER_LEVEL) applies to every Kummer element. *)
(* When the tame group acts trivially on V and k is finite,                  *)
(* PADIC_FLAT_TAME_KUMMER_COCYCLES collects what a count of the flat classes *)
(* reads: the submodule of the cocycles of level p^2 - 2, its place between  *)
(* the principal and the continuous crossed homomorphisms, the flat cocycles *)
(* inside it, and the same for the classes in the first cohomology.          *)
(*                                                                           *)
(* The file begins with lemmas of general use: characters of a group in the  *)
(* units of a ring, groups isomorphic to a group killed by n, and the tame   *)
(* group as a Galois group.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 41 theorems of this file are kept.  *)

let flat_unipotent_kummer_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/flattangent.ml";;
type_invention_error := false;;
needs "FLT/padic_tame_level.ml";;
type_invention_error := false;;
needs "FLT/flat_points_ramification.ml";;
type_invention_error := true;;

let flat_unipotent_kummer_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Characters: homomorphisms of a group into the units of a ring; the        *)
(* characters with values in a field with a primitive p-th root of unity     *)
(* separate the points of a finite-dimensional module over a finite field of *)
(* characteristic p; a group isomorphic to a group killed by n is killed by  *)
(* n; p^2 - 1 is prime to p and divisible by p - 1.                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER = prove
 (`!(G:B group) (c:C ring) chi x.
        group_homomorphism(G,unit_group c) chi /\ x IN group_carrier G
        ==> chi x IN ring_carrier c /\ ring_unit c (chi x)`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM] THEN
  MESON_TAC[RING_UNIT_IN_CARRIER]);;

let GROUP_HOMOMORPHISM_UNIT_GROUP_NONZERO = prove
 (`!(G:B group) (c:C ring) chi x.
        field c /\ group_homomorphism(G,unit_group c) chi /\
        x IN group_carrier G
        ==> ~(chi x = ring_0 c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `c:C ring`; `chi:B->C`; `x:B`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
  ASM_SIMP_TAC[FIELD_UNIT]);;

let GROUP_HOMOMORPHISM_UNIT_GROUP_ID = prove
 (`!(G:B group) (c:C ring) chi.
        group_homomorphism(G,unit_group c) chi
        ==> chi(group_id G) = ring_1 c`,
  REWRITE_TAC[group_homomorphism; UNIT_GROUP] THEN SIMP_TAC[]);;

let GROUP_HOMOMORPHISM_UNIT_GROUP_MUL = prove
 (`!(G:B group) (c:C ring) chi x y.
        group_homomorphism(G,unit_group c) chi /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> chi(group_mul G x y) = ring_mul c (chi x) (chi y)`,
  REWRITE_TAC[group_homomorphism; UNIT_GROUP] THEN SIMP_TAC[]);;

let GROUP_HOMOMORPHISM_UNIT_GROUP_POW_EQ_1 = prove
 (`!(G:B group) (c:C ring) chi x n.
        group_homomorphism(G,unit_group c) chi /\ x IN group_carrier G /\
        group_pow G x n = group_id G
        ==> ring_pow c (chi x) n = ring_1 c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `n:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[UNIT_GROUP_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP_ID]);;

let MODULE_CHARACTERS_SEPARATE = prove
 (`!(k:K ring) (M:B group#(K->B->B)) (c:C ring) p x.
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        module k M /\ finitely_generated_module k M /\
        field c /\ (?zt. zt IN ring_carrier c /\ ring_order c zt = p) /\
        x IN group_carrier(FST M) /\
        (!chi. group_homomorphism(FST M,unit_group c) chi
               ==> chi x = ring_1 c)
        ==> x = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`k:K ring`; `G:B group`; `e:K->B->B`; `c:C ring`; `p:num`; `x:B`] THEN
  STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `G:B group`; `e:K->B->B`; `x:B`]
    MODULE_FUNCTIONAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[module_homomorphism; ring_module; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->K` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:K ring`; `c:C ring`; `p:num`; `zt:C`]
    FINITE_FIELD_ADDITIVE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psc:K->C` (CONJUNCTS_THEN2 (LABEL_TAC "val")
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (K ALL_TAC)
     (LABEL_TAC "sep"))))) THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char(k:K ring) = p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `?a. a IN ring_carrier k /\ ~((psc:K->C) a = ring_1 c)`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "sep" (MP_TAC o SPEC `ring_1 k:K`) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID; FIELD_NONTRIVIAL] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\m:B. (psc:K->C)(ring_mul k a (f m))` o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "unit_group"
                               with Failure _ -> false)) (concl th))) THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_MUL] THEN
    DISCH_TAC THEN
    REMOVE_THEN "val" (MP_TAC o SPEC `ring_mul k a ((f:B->K) m)`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW_ZERO; PRIME_IMP_NZ; FIELD_NONTRIVIAL];
    MAP_EVERY X_GEN_TAC [`m:B`; `m':B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_MUL]]);;

let GROUP_ISOMORPHISM_POW_EQ_ID = prove
 (`!(G:A group) (H:B group) f n.
        group_isomorphism(G,H) f /\
        (!y. y IN group_carrier H ==> group_pow H y n = group_id H)
        ==> !x. x IN group_carrier G ==> group_pow G x n = group_id G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_ID] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[]);;

let PRIME_TAME_LEVEL_ARITH = prove
 (`!p. prime p
       ==> ~(p divides (p EXP 2 - 1)) /\ (p - 1) divides (p EXP 2 - 1)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `p EXP 2 - 1`; `1`] DIVIDES_ADD_REVR) THEN
    SUBGOAL_THEN `(p EXP 2 - 1) + 1 = p EXP 2` SUBST1_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `1 <= m ==> (m - 1) + 1 = m`) THEN
      REWRITE_TAC[EXP_2] THEN
      MATCH_MP_TAC(ARITH_RULE `2 * 2 <= m ==> 1 <= m`) THEN
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[DIVIDES_ONE; NOT_IMP] THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_2] THEN NUMBER_TAC;
      ASM_MESON_TAC[PRIME_1]];
    REWRITE_TAC[divides] THEN EXISTS_TAC `p + 1` THEN
    UNDISCH_TAC `2 <= p` THEN SPEC_TAC(`p:num`,`p:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[EXP_2; SUC_SUB1; MULT_CLAUSES] THEN
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas (the tame field on the p-adic side). The tame group, the   *)
(* set of the t in the inertia with t z0 = z0, is the Galois group of c over *)
(* the tame field Frac(Ou)(z0), and it is normal in the Galois group of c    *)
(* over Q_p.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* The variables of the setting (for instantiations), the facts on c that    *)
(* the proofs start from, and the set Ou of the inertia-fixed integers.      *)

let ptk_ctx =
  [`p:num`; `c:C ring`;
   `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`; `z0:C`];;

let PTK_SETTING_TAC =
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 1; 4; 3; 5]);;

let ptk_ou =
 `{x | x IN ring_carrier c /\ g x <= &1 /\
       !t. t IN group_carrier
                 (galois_group(padic_number_field p,(c:C ring)) h) /\
           (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                ==> g(ring_sub c (t y) y) < &1)
           ==> t x = x}`;;

let PADIC_TAME_GALOIS_GROUP = prove
 (`!p (c:C ring) h g e z0 Ou.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x}
        ==> galois_extension(subfield_generated c (z0 INSERT Ou),c) I /\
            (!t. t IN group_carrier
                       (galois_group(subfield_generated c (z0 INSERT Ou),c) I)
                 <=> t IN group_carrier
                           (galois_group(padic_number_field p,c) h) /\
                     (!y. y IN ring_carrier c /\ g y <= &1
                          ==> g(ring_sub c (t y) y) < &1) /\
                     t z0 = z0) /\
            subtopology (krull_topology(padic_number_field p,c) h)
              (group_carrier
                (galois_group(subfield_generated c (z0 INSERT Ou),c) I)) =
            krull_topology(subfield_generated c (z0 INSERT Ou),c) I /\
            group_carrier
              (galois_group(subfield_generated c (z0 INSERT Ou),c) I)
            subgroup_of galois_group(padic_number_field p,c) h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)))) THEN
  PTK_SETTING_TAC THEN
  ABBREV_TAC
   `Mc = ring_carrier(subfield_generated c ((z0:C) INSERT Ou))` THEN
  SUBGOAL_THEN `(Mc:C->bool) subfield_of c` ASSUME_TAC THENL
   [EXPAND_TAC "Mc" THEN ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated c (Mc:C->bool) =
    subfield_generated c ((z0:C) INSERT Ou)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Mc" THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c
        ==> ((!t. t IN group_carrier
                        (galois_group(padic_number_field p,(c:C ring)) h) /\
                  (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  t z0 = z0
                  ==> t x = x) <=>
             x IN Mc)`
  (LABEL_TAC "ff") THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `e:num`; `z0:C`; `Ou:C->bool`; `x:C`]
      PADIC_TAME_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
          (ring_carrier(padic_number_field p)) SUBSET Mc`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:(num->int->bool)#(num->int->bool)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(h:((num->int->bool)#(num->int->bool)->bool)->C) a IN ring_carrier c`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    USE_THEN "ff" (MP_TAC o SPEC
     `(h:((num->int->bool)#(num->int->bool)->bool)->C) a`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    X_GEN_TAC `t:C->C` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `Mc:C->bool`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `t:C->C` THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `t:C->C`; `padic_number_field p`; `c:C ring`;
                   `Mc:C->bool`] IN_GALOIS_GROUP_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC
     `(t:C->C) IN group_carrier(galois_group(padic_number_field p,c) h)` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                       `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                       `g:C->real`; `t:C->C`]
          PADIC_INERTIA_EQ_FIXES_ROOTS_OF_UNITY) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MAP_EVERY X_GEN_TAC [`w:C`; `n:num`] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        USE_THEN "ff" (MP_TAC o SPEC `w:C`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        X_GEN_TAC `u:C->C` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`p:num`; `c:C ring`;
                       `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                       `g:C->real`; `u:C->C`]
          PADIC_INERTIA_EQ_FIXES_ROOTS_OF_UNITY) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> MATCH_MP_TAC th THEN EXISTS_TAC `n:num`) THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "Mc" THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_INSERT]];
      STRIP_TAC THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:C) IN ring_carrier c` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      REMOVE_THEN "ff" (MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `Mc:C->bool`]
      KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `Mc:C->bool`]
      GALOIS_GROUP_INTERMEDIATE_SUBGROUP) THEN
    ASM_REWRITE_TAC[]]);;

let PADIC_TAME_GROUP_SUBGROUP = prove
 (`!p (c:C ring) h g e z0.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p
        ==>
        {t | t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0}
        subgroup_of galois_group(padic_number_field p,c) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`; ptk_ou]
    PADIC_TAME_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> try fst(dest_const t) = "subgroup_of"
                             with Failure _ -> false)) (concl th))) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM]);;

let PADIC_TAME_GROUP_CONJUGATE = prove
 (`!p (c:C ring) h g e z0 s t.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        s IN group_carrier(galois_group(padic_number_field p,c) h) /\
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0
        ==> group_mul (galois_group(padic_number_field p,c) h)
              (group_inv (galois_group(padic_number_field p,c) h) s)
              (group_mul (galois_group(padic_number_field p,c) h) t s) IN
            group_carrier(galois_group(padic_number_field p,c) h) /\
            (!y. y IN ring_carrier c /\ g y <= &1
                 ==> g(ring_sub c
                        (group_mul (galois_group(padic_number_field p,c) h)
                          (group_inv (galois_group(padic_number_field p,c) h)
                             s)
                          (group_mul (galois_group(padic_number_field p,c) h)
                             t s) y) y) < &1) /\
            group_mul (galois_group(padic_number_field p,c) h)
              (group_inv (galois_group(padic_number_field p,c) h) s)
              (group_mul (galois_group(padic_number_field p,c) h) t s) z0 =
            z0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  PTK_SETTING_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 GALOIS_GROUP)] THEN
  SUBGOAL_THEN
   `ring_homomorphism(c:C ring,c) s /\ ring_homomorphism(c,c) (t:C->C) /\
    (!x. inverse (s:C->C) (s x) = x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "shom") (CONJUNCTS_THEN2 (LABEL_TAC "thom")
     ASSUME_TAC)) THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w n. w IN ring_carrier c /\ ~(p divides n) /\
          ring_pow c w n = ring_1 c
          ==> (t:C->C) w = w`
  (LABEL_TAC "troot") THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `t:C->C`]
      PADIC_INERTIA_EQ_FIXES_ROOTS_OF_UNITY) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE; GALOIS_GROUP_COMPOSE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `inverse (s:C->C) o (t:C->C) o (s:C->C)`]
      PADIC_INERTIA_EQ_FIXES_ROOTS_OF_UNITY) THEN
    ASM_SIMP_TAC[GALOIS_GROUP_INVERSE; GALOIS_GROUP_COMPOSE] THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY X_GEN_TAC [`w:C`; `n:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:C->C) ((s:C->C) w) = s w`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    USE_THEN "troot" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "shom" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
                   MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:C->C) ((s:C->C) z0) = s z0`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`] PADIC_TAME_VALUE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `w:C = (s:C->C) z0` THEN
  SUBGOAL_THEN
   `(w:C) IN ring_carrier c /\ ring_pow c w e = ring_pow c z0 e`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    USE_THEN "shom" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `a:C = ring_mul c w (ring_inv c z0)` THEN
  SUBGOAL_THEN
   `(a:C) IN ring_carrier c /\ ring_pow c a e = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `a:C`)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `w:C = ring_mul c a z0` SUBST1_TAC THENL
   [EXPAND_TAC "a" THEN
    MATCH_MP_TAC(prove
     (`!f w z:A. field f /\ w IN ring_carrier f /\ z IN ring_carrier f /\
                 ~(z = ring_0 f)
                 ==> w = ring_mul f (ring_mul f w (ring_inv f z)) z`,
      FIELD_TAC)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:C->C) a = a` ASSUME_TAC THENL
   [USE_THEN "troot" MATCH_MP_TAC THEN EXISTS_TAC `e:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "thom" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]));;

(* ------------------------------------------------------------------------- *)
(* Kummer elements of a cocycle and a character over the tame field.         *)
(* ------------------------------------------------------------------------- *)

let padic_tame_kummer_element = new_definition
 `padic_tame_kummer_element
    (p:num,c:C ring,h:((num->int->bool)#(num->int->bool)->bool)->C,
     g:C->real) (z0:C) (z:(C->C)->B) (chi:B->C) (y:C) <=>
        y IN ring_carrier c /\ ~(y = ring_0 c) /\
        !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
            (!x. x IN ring_carrier c /\ g x <= &1
                 ==> g(ring_sub c (t x) x) < &1) /\
            t z0 = z0
            ==> t y = ring_mul c (chi(z t)) y`;;

let PADIC_TAME_KUMMER_ELEMENT_NONZERO = prove
 (`!p (c:C ring) h g z0 (z:(C->C)->B) chi y.
        padic_tame_kummer_element (p,c,h,g) z0 z chi y
        ==> y IN ring_carrier c /\ ~(y = ring_0 c)`,
  SIMP_TAC[padic_tame_kummer_element]);;

let PADIC_TAME_KUMMER_ELEMENT_APPLY = prove
 (`!p (c:C ring) h g z0 (z:(C->C)->B) chi y t.
        padic_tame_kummer_element (p,c,h,g) z0 z chi y /\
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!x. x IN ring_carrier c /\ g x <= &1
             ==> g(ring_sub c (t x) x) < &1) /\
        t z0 = z0
        ==> t y = ring_mul c (chi(z t)) y`,
  REWRITE_TAC[padic_tame_kummer_element] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let PADIC_TAME_KUMMER_ELEMENT_POW_FIXED = prove
 (`!p (c:C ring) h g z0 (M:B group#(A->B->B)) z chi y t.
        field c /\
        (!x. x IN group_carrier(FST M)
             ==> group_pow (FST M) x p = group_id(FST M)) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z t IN group_carrier(FST M)) /\
        group_homomorphism(FST M,unit_group c) chi /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y /\
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!x. x IN ring_carrier c /\ g x <= &1
             ==> g(ring_sub c (t x) x) < &1) /\
        t z0 = z0
        ==> t(ring_pow c y p) = ring_pow c y p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`; `t:C->C`])
    PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z:(C->C)->B) t`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z:(C->C)->B) t`; `p:num`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_POW_EQ_1) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_LID; RING_POW]);;

let PADIC_TAME_KUMMER_ELEMENT_UNIQUE = prove
 (`!p (c:C ring) h g z0 (M:B group#(A->B->B)) z chi y y' t.
        field c /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z t IN group_carrier(FST M)) /\
        group_homomorphism(FST M,unit_group c) chi /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y' /\
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!x. x IN ring_carrier c /\ g x <= &1
             ==> g(ring_sub c (t x) x) < &1) /\
        t z0 = z0
        ==> t(ring_div c y' y) = ring_div c y' y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`; `t:C->C`])
    PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y':C`; `t:C->C`])
    PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y':C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`] FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC(prove
   (`!f a y y':A.
        field f /\ a IN ring_carrier f /\ y IN ring_carrier f /\
        y' IN ring_carrier f /\ ~(a = ring_0 f) /\ ~(y = ring_0 f)
        ==> ring_div f (ring_mul f a y') (ring_mul f a y) = ring_div f y' y`,
    FIELD_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z:(C->C)->B) t`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z:(C->C)->B) t`] GROUP_HOMOMORPHISM_UNIT_GROUP_NONZERO) THEN
  ASM_SIMP_TAC[]);;

let PADIC_TAME_KUMMER_ELEMENT_MUL = prove
 (`!p (c:C ring) h g z0 (M:B group#(A->B->B)) z chi chi' y y'.
        field c /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z t IN group_carrier(FST M)) /\
        group_homomorphism(FST M,unit_group c) chi /\
        group_homomorphism(FST M,unit_group c) chi' /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi' y'
        ==> padic_tame_kummer_element (p,c,h,g) z0 z
              (\m. ring_mul c (chi m) (chi' m)) (ring_mul c y y')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi':B->C`; `y':C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[padic_tame_kummer_element] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`; `t:C->C`])
    PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi':B->C`; `y':C`; `t:C->C`])
    PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  MATCH_MP_TAC(RING_RULE
   `!r a b y y':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        y IN ring_carrier r /\ y' IN ring_carrier r
        ==> ring_mul r (ring_mul r a y) (ring_mul r b y') =
            ring_mul r (ring_mul r a b) (ring_mul r y y')`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z:(C->C)->B) t`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi':B->C`;
                 `(z:(C->C)->B) t`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
  ASM_SIMP_TAC[]);;

let PADIC_TAME_KUMMER_ELEMENT_ADD = prove
 (`!p (c:C ring) h g z0 (M:B group#(A->B->B)) z z' chi y y'.
        field c /\
        group_homomorphism(FST M,unit_group c) chi /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z t IN group_carrier(FST M) /\
                 z' t IN group_carrier(FST M)) /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y /\
        padic_tame_kummer_element (p,c,h,g) z0 z' chi y'
        ==> padic_tame_kummer_element (p,c,h,g) z0
              (group_mul
                (FST(product_module
                  (group_carrier(galois_group(padic_number_field p,c) h))
                  (\t. M))) z z')
              chi (ring_mul c y y')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z':(C->C)->B`; `chi:B->C`; `y':C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[padic_tame_kummer_element] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`; `t:C->C`])
    PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z':(C->C)->B`; `chi:B->C`; `y':C`; `t:C->C`])
    PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  REWRITE_TAC[product_module; FST; PRODUCT_GROUP] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `(z:(C->C)->B) t IN group_carrier(FST(M:B group#(A->B->B))) /\
    (z':(C->C)->B) t IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z:(C->C)->B) t`; `(z':(C->C)->B) t`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!r a b y y':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        y IN ring_carrier r /\ y' IN ring_carrier r
        ==> ring_mul r (ring_mul r a y) (ring_mul r b y') =
            ring_mul r (ring_mul r a b) (ring_mul r y y')`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z:(C->C)->B) t`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z':(C->C)->B) t`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
  ASM_SIMP_TAC[]);;

let PADIC_TAME_KUMMER_ELEMENT_SMUL = prove
 (`!p (c:C ring) h g z0 (M:B group#(A->B->B)) a z chi y.
        padic_tame_kummer_element (p,c,h,g) z0
          (SND(product_module
                (group_carrier(galois_group(padic_number_field p,c) h))
                (\t. M)) a z) chi y <=>
        padic_tame_kummer_element (p,c,h,g) z0 z (\m. chi(SND M a m)) y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[padic_tame_kummer_element; product_module; SND;
              RESTRICTION] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT
   `(p ==> (q <=> q')) ==> (p /\ a ==> q <=> p /\ a ==> q')`) THEN
  SIMP_TAC[]);;

let PADIC_TAME_KUMMER_ELEMENT_TRIVIAL = prove
 (`!p (c:C ring) h g z0 (M:B group#(A->B->B)) z chi y.
        field c /\
        group_homomorphism(FST M,unit_group c) chi /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!x. x IN ring_carrier c /\ g x <= &1
                  ==> g(ring_sub c (t x) x) < &1) /\
             t z0 = z0
             ==> z t = group_id(FST M))
        ==> (padic_tame_kummer_element (p,c,h,g) z0 z chi y <=>
             y IN ring_carrier c /\ ~(y = ring_0 c) /\
             !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                 (!x. x IN ring_carrier c /\ g x <= &1
                      ==> g(ring_sub c (t x) x) < &1) /\
                 t z0 = z0
                 ==> t y = y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[padic_tame_kummer_element] THEN
  ASM_CASES_TAC `(y:C) IN ring_carrier c` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> q')) ==> (p ==> q <=> p ==> q')`) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP_ID; RING_MUL_LID]);;

let PADIC_TAME_KUMMER_ELEMENT_FIXED = prove
 (`!p (c:C ring) h g z0 (M:B group#(A->B->B)) z chi y t.
        field c /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z t IN group_carrier(FST M)) /\
        group_homomorphism(FST M,unit_group c) chi /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!x. x IN ring_carrier c /\ g x <= &1
                  ==> g(ring_sub c (t x) x) < &1) /\
             t z0 = z0
             ==> t y = y) /\
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!x. x IN ring_carrier c /\ g x <= &1
             ==> g(ring_sub c (t x) x) < &1) /\
        t z0 = z0
        ==> chi(z t) = ring_1 c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
    is_forall(concl th) && free_in `y:C` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`; `t:C->C`])
    PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z:(C->C)->B) t`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(prove
   (`!f a y:A.
        field f /\ a IN ring_carrier f /\ y IN ring_carrier f /\
        ~(y = ring_0 f) /\ ring_mul f a y = y
        ==> a = ring_1 f`,
    FIELD_TAC)) THEN
  EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Existence of Kummer elements (Hilbert's theorem 90 over the tame field)   *)
(* and the action of the Galois group of c over Q_p on them.                 *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISM_TAME_GROUP_ADDITIVE = prove
 (`!p (c:C ring) h g z0 (M:B group#(A->B->B)) act z t u.
        z IN crossed_homomorphisms
               (galois_group(padic_number_field p,c) h) M act /\
        (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0 /\ x IN group_carrier(FST M)
               ==> act t x = x) /\
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0 /\
        u IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (u y) y) < &1) /\
        u z0 = z0
        ==> z(group_mul (galois_group(padic_number_field p,c) h) t u) =
            group_mul (FST M) (z t) (z u)`,
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `u:C->C`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let PADIC_TAME_KUMMER_ELEMENT_EXISTS = prove
 (`!p (c:C ring) h g e z0 (M:B group#(A->B->B)) act z chi.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\ (p - 1) divides e /\
        (!x. x IN group_carrier(FST M)
             ==> group_pow (FST M) x p = group_id(FST M)) /\
        (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0 /\ x IN group_carrier(FST M)
               ==> act t x = x) /\
        z IN continuous_crossed_homomorphisms
               (galois_group(padic_number_field p,c) h)
               (krull_topology(padic_number_field p,c) h) M act /\
        group_homomorphism(FST M,unit_group c) chi
        ==> ?y. padic_tame_kummer_element (p,c,h,g) z0 z chi y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  PTK_SETTING_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`; ptk_ou]
    PADIC_TAME_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
     ABBREV_TAC(mk_eq(`Mf:C ring`,
       rand(rator(rand(rator(lhand(lhand w)))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "iff")
   (CONJUNCTS_THEN2 (LABEL_TAC "top") ASSUME_TAC))) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [continuous_crossed_homomorphisms; IN_ELIM_THM] o check (fun th ->
     can (find_term (fun t -> try fst(dest_const t) =
            "continuous_crossed_homomorphisms" with Failure _ -> false))
         (concl th))) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> (z:(C->C)->B) t IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:(C->C)->B) IN crossed_homomorphisms
        (galois_group(padic_number_field p,c) h)
        (M:B group#(A->B->B)) act` THEN
    SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `Mf:C ring`; `c:C ring`;
                 `\t:C->C. (chi:B->C)((z:(C->C)->B) t)`]
    GALOIS_CONTINUOUS_UNIT_COCYCLE_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "top" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      SUBGOAL_THEN
       `(\t:C->C. (chi:B->C)((z:(C->C)->B) t)) = chi o z`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `discrete_topology(group_carrier(FST(M:B group#(A->B->B))))` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY;
                      TOPSPACE_DISCRETE_TOPOLOGY] THEN
      ASM_SMT_TAC[group_homomorphism];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:C->C`; `u:C->C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (ptk_ctx @
      [`M:B group#(A->B->B)`; `act:(C->C)->B->B`; `z:(C->C)->B`;
       `t:C->C`; `u:C->C`]) CROSSED_HOMOMORPHISM_TAME_GROUP_ADDITIVE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(z:(C->C)->B) t IN group_carrier(FST(M:B group#(A->B->B))) /\
      (z:(C->C)->B) u IN group_carrier(FST M)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP_MUL] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `e:num`; `z0:C`; `t:C->C`;
                   `(chi:B->C)((z:(C->C)->B) u)`]
      PADIC_TAME_PTH_ROOTS_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP_POW_EQ_1 THEN
      EXISTS_TAC `FST(M:B group#(A->B->B))` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:C` THEN ASM_REWRITE_TAC[padic_tame_kummer_element] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
    is_forall(concl th) && free_in `b:C` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(prove
   (`!f w z:A. field f /\ w IN ring_carrier f /\ z IN ring_carrier f /\
               ~(z = ring_0 f)
               ==> w = ring_mul f (ring_mul f w (ring_inv f z)) z`,
    FIELD_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM;
                RING_HOMOMORPHISM_IN_CARRIER]);;

let PADIC_TAME_KUMMER_CHARACTER_GALOIS = prove
 (`!p (c:C ring) h r (M:B group#(A->B->B)) act chi s.
        group_module r (galois_group(padic_number_field p,c) h) M act /\
        s IN group_carrier(galois_group(padic_number_field p,c) h) /\
        group_homomorphism(FST M,unit_group c) chi
        ==> group_homomorphism(FST M,unit_group c)
              (\m. s(chi(act
                     (group_inv (galois_group(padic_number_field p,c) h) s)
                     m)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\m:B. (s:C->C)((chi:B->C)((act:(C->C)->B->B)
              (group_inv (galois_group(padic_number_field p,c) h) s) m))) =
    s o chi o
    act (group_inv (galois_group(padic_number_field p,c) h) s)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `unit_group(c:C ring)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `FST(M:B group#(A->B->B))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module]) THEN
    ASM_SIMP_TAC[GROUP_INV];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]]);;

let PADIC_TAME_KUMMER_ELEMENT_GALOIS = prove
 (`!p (c:C ring) h g e z0 r (M:B group#(A->B->B)) act z chi y s.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        group_module r (galois_group(padic_number_field p,c) h) M act /\
        (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0 /\ x IN group_carrier(FST M)
               ==> act t x = x) /\
        z IN crossed_homomorphisms
               (galois_group(padic_number_field p,c) h) M act /\
        group_homomorphism(FST M,unit_group c) chi /\
        s IN group_carrier(galois_group(padic_number_field p,c) h) /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y
        ==> padic_tame_kummer_element (p,c,h,g) z0 z
              (\m. s(chi(act
                     (group_inv (galois_group(padic_number_field p,c) h) s)
                     m)))
              (s y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `G = galois_group(padic_number_field p,(c:C ring)) h` THEN
  SUBGOAL_THEN
   `ring_homomorphism(c:C ring,c) s /\
    (!x. inverse (s:C->C) (s x) = x) /\ (!x. s(inverse s x) = x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; GALOIS_GROUP_PERMUTES;
                  PERMUTES_INVERSES];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:(C->C)group`; `M:B group#(A->B->B)`;
                 `act:(C->C)->B->B`; `z:(C->C)->B`]
    CROSSED_HOMOMORPHISM_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [crossed_homomorphisms; IN_ELIM_THM] o check (fun th ->
     can (find_term (fun t -> try fst(dest_const t) =
            "crossed_homomorphisms" with Failure _ -> false))
         (concl th))) THEN
  REWRITE_TAC[padic_tame_kummer_element] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(MP_TAC o AP_TERM `inverse (s:C->C)`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `inverse (s:C->C) (ring_0 c) = ring_0 c`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [GSYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:C->C) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`; `s:C->C`; `t:C->C`]
    PADIC_TAME_GROUP_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u:C->C = group_mul G (group_inv G s) (group_mul G t s)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`; `u:C->C`])
    PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:C->C)((s:C->C) y) = s((u:C->C) y)` SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2 GALOIS_GROUP); o_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv G (s:C->C) IN group_carrier G /\
    group_mul G (t:C->C) s IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:(C->C)->B) u = (act:(C->C)->B->B) (group_inv G s) (z t)`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(act:(C->C)->B->B) t ((z:(C->C)->B) s) = z s`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `group_mul (FST(M:B group#(A->B->B))) ((z:(C->C)->B) (group_inv G s))
        ((act:(C->C)->B->B) (group_inv G s) (z s)) = group_id(FST M)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`group_inv G (s:C->C)`; `s:C->C`] o
        check (fun th -> is_forall(concl th) &&
                         free_in `z:(C->C)->B` (concl th) &&
                         length(fst(strip_forall(concl th))) = 2)) THEN
      ASM_SIMP_TAC[GROUP_MUL_LINV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REFL_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
    DISCH_THEN(fun th ->
      W(fun (asl,w) -> let l = lhand w in
        MP_TAC(ISPECL [lhand l; lhand(rand l); rand(rand l)] th))) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(act:(C->C)->B->B) (group_inv G s) ((z:(C->C)->B) t)`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The level sets of the tame field M: U^(l) times the p-th powers of the    *)
(* nonzero elements of M.                                                    *)
(* ------------------------------------------------------------------------- *)

let padic_tame_kummer_level = new_definition
 `padic_tame_kummer_level
    (p:num,c:C ring,h:((num->int->bool)#(num->int->bool)->bool)->C,
     g:C->real) (z0:C) (l:num) =
        {x | ?a b. a IN ring_carrier c /\ b IN ring_carrier c /\
                   ~(b = ring_0 c) /\
                   (!t. t IN group_carrier
                              (galois_group(padic_number_field p,c) h) /\
                        (!x. x IN ring_carrier c /\ g x <= &1
                             ==> g(ring_sub c (t x) x) < &1) /\
                        t z0 = z0
                        ==> t a = a /\ t b = b) /\
                   g(ring_sub c a (ring_1 c)) <= g z0 pow l /\
                   x = ring_mul c a (ring_pow c b p)}`;;

let PADIC_TAME_KUMMER_LEVEL_POW = prove
 (`!p (c:C ring) h g z0 l b.
        field c /\ nonarchimedean_absolute_value c g /\
        z0 IN ring_carrier c /\
        b IN ring_carrier c /\ ~(b = ring_0 c) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!x. x IN ring_carrier c /\ g x <= &1
                  ==> g(ring_sub c (t x) x) < &1) /\
             t z0 = z0
             ==> t b = b)
        ==> ring_pow c b p IN padic_tame_kummer_level (p,c,h,g) z0 l`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[padic_tame_kummer_level; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`ring_1 c:C`; `b:C`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[RING_1] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; RING_HOMOMORPHISM_1];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    SIMP_TAC[RING_SUB_REFL; RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 th]) THEN
    MATCH_MP_TAC REAL_POW_LE THEN
    ASM_MESON_TAC[ABSOLUTE_VALUE_POS];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
    MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC]);;

let PADIC_TAME_KUMMER_LEVEL_MUL = prove
 (`!p (c:C ring) h g z0 l x x'.
        field c /\ nonarchimedean_absolute_value c g /\
        z0 IN ring_carrier c /\ g z0 <= &1 /\
        x IN padic_tame_kummer_level (p,c,h,g) z0 l /\
        x' IN padic_tame_kummer_level (p,c,h,g) z0 l
        ==> ring_mul c x x' IN padic_tame_kummer_level (p,c,h,g) z0 l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[padic_tame_kummer_level; IN_ELIM_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a':C` (X_CHOOSE_THEN `b':C`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fix'")
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b:C`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fix")
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))))) THEN
  REMOVE_THEN "fix" (fun fix -> REMOVE_THEN "fix'" (fun fix' ->
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MAP_EVERY EXISTS_TAC [`ring_mul c a a':C`; `ring_mul c b b':C`] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MP_TAC(SPEC `t:C->C` fix) THEN MP_TAC(SPEC `t:C->C` fix') THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
    ABBREV_TAC `q = (g:C->real) z0 pow l` THEN
    SUBGOAL_THEN `&0 <= q /\ q <= &1` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE; MATCH_MP_TAC REAL_POW_1_LE] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ABSOLUTE_VALUE_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub c (ring_mul c a a') (ring_1 c):C =
      ring_add c (ring_mul c (ring_sub c a (ring_1 c))
                             (ring_sub c a' (ring_1 c)))
                 (ring_add c (ring_sub c a (ring_1 c))
                             (ring_sub c a' (ring_1 c)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r a a':A.
          a IN ring_carrier r /\ a' IN ring_carrier r
          ==> ring_sub r (ring_mul r a a') (ring_1 r) =
              ring_add r (ring_mul r (ring_sub r a (ring_1 r))
                                     (ring_sub r a' (ring_1 r)))
                         (ring_add r (ring_sub r a (ring_1 r))
                                     (ring_sub r a' (ring_1 r)))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY ABBREV_TAC
     [`u:C = ring_sub c a (ring_1 c)`; `v:C = ring_sub c a' (ring_1 c)`] THEN
    SUBGOAL_THEN `(u:C) IN ring_carrier c /\ (v:C) IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN CONJ_TAC THEN
      MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_mul c u v:C`;
                   `ring_add c u v:C`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `u:C`; `v:C`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `u:C`; `v:C`]
      ABSOLUTE_VALUE_MUL) THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `u:C`] ABSOLUTE_VALUE_POS) THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `v:C`] ABSOLUTE_VALUE_POS) THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD] THEN
    DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(g:C->real) u * g v <= q * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a a' b b':A.
        a IN ring_carrier r /\ a' IN ring_carrier r /\
        b IN ring_carrier r /\ b' IN ring_carrier r
        ==> ring_mul r (ring_mul r a b) (ring_mul r a' b') =
            ring_mul r (ring_mul r a a') (ring_mul r b b')`) THEN
    ASM_SIMP_TAC[RING_POW]])));;

(* ------------------------------------------------------------------------- *)
(* The cocycles of level l: a submodule of the crossed homomorphisms between *)
(* the principal and the continuous ones.                                    *)
(* ------------------------------------------------------------------------- *)

let padic_tame_kummer_cocycles = new_definition
 `padic_tame_kummer_cocycles
    (p:num,c:C ring,h:((num->int->bool)#(num->int->bool)->bool)->C,
     g:C->real) (z0:C) (l:num) (M:B group#(A->B->B)) (act:(C->C)->B->B) =
        {z | z IN continuous_crossed_homomorphisms
                    (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h) M act /\
             !chi y. group_homomorphism(FST M,unit_group c) chi /\
                    padic_tame_kummer_element (p,c,h,g) z0 z chi y
                    ==> ring_pow c y p IN
                        padic_tame_kummer_level (p,c,h,g) z0 l}`;;

let PADIC_TAME_KUMMER_COCYCLES_SUBSET = prove
 (`!p (c:C ring) h g z0 l (M:B group#(A->B->B)) act.
        padic_tame_kummer_cocycles (p,c,h,g) z0 l M act SUBSET
        continuous_crossed_homomorphisms
          (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h) M act`,
  SIMP_TAC[padic_tame_kummer_cocycles; SUBSET; IN_ELIM_THM]);;

let PADIC_TAME_KUMMER_COCYCLES_TRIVIAL = prove
 (`!p (c:C ring) h g z0 l (M:B group#(A->B->B)) act z.
        field c /\ nonarchimedean_absolute_value c g /\
        z0 IN ring_carrier c /\
        z IN continuous_crossed_homomorphisms
               (galois_group(padic_number_field p,c) h)
               (krull_topology(padic_number_field p,c) h) M act /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> z t = group_id(FST M))
        ==> z IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M act`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[padic_tame_kummer_cocycles; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`chi:B->C`; `y:C`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @
    [`M:B group#(A->B->B)`; `z:(C->C)->B`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC PADIC_TAME_KUMMER_LEVEL_POW THEN ASM_REWRITE_TAC[]);;

let PADIC_TAME_KUMMER_COCYCLES_PRINCIPAL = prove
 (`!p (c:C ring) h g z0 l r (M:B group#(A->B->B)) act.
        field c /\ nonarchimedean_absolute_value c g /\
        z0 IN ring_carrier c /\
        discrete_group_module r (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h) M act /\
        (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0 /\ x IN group_carrier(FST M)
               ==> act t x = x)
        ==> principal_crossed_homomorphisms
              (galois_group(padic_number_field p,c) h) M act SUBSET
            padic_tame_kummer_cocycles (p,c,h,g) z0 l M act`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `z:(C->C)->B` THEN DISCH_TAC THEN
  MATCH_MP_TAC PADIC_TAME_KUMMER_COCYCLES_TRIVIAL THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
      `krull_topology(padic_number_field p,(c:C ring)) h`;
      `M:B group#(A->B->B)`; `act:(C->C)->B->B`]
      PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV
   [principal_crossed_homomorphisms]) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN `(act:(C->C)->B->B) t m = m` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GROUP_MUL_RINV]]);;

let PADIC_TAME_KUMMER_ELEMENT_SUB = prove
 (`!p (c:C ring) h g z0 (M:B group#(A->B->B)) z z' chi y y'.
        field c /\
        group_homomorphism(FST M,unit_group c) chi /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z t IN group_carrier(FST M) /\
                 z' t IN group_carrier(FST M)) /\
        padic_tame_kummer_element (p,c,h,g) z0
          (group_mul
            (FST(product_module
              (group_carrier(galois_group(padic_number_field p,c) h))
              (\t. M))) z z')
          chi y /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y'
        ==> padic_tame_kummer_element (p,c,h,g) z0 z' chi (ring_div c y y')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @
    [`group_mul
       (FST(product_module
         (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
         (\t:C->C. (M:B group#(A->B->B))))) z z'`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y':C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[padic_tame_kummer_element] THEN
  ASM_SIMP_TAC[RING_DIV] THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_INV; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @
    [`group_mul
       (FST(product_module
         (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
         (\t:C->C. (M:B group#(A->B->B))))) z z'`; `chi:B->C`; `y:C`;
     `t:C->C`])
    PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y':C`; `t:C->C`])
    PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[product_module; FST; PRODUCT_GROUP] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `(z:(C->C)->B) t IN group_carrier(FST(M:B group#(A->B->B))) /\
    (z':(C->C)->B) t IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP_MUL] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`] FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC(prove
   (`!f a b y y':A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        y IN ring_carrier f /\ y' IN ring_carrier f /\
        ~(a = ring_0 f) /\ ~(y' = ring_0 f)
        ==> ring_div f (ring_mul f (ring_mul f a b) y) (ring_mul f a y') =
            ring_mul f b (ring_div f y y')`,
    FIELD_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z:(C->C)->B) t`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z':(C->C)->B) t`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z:(C->C)->B) t`] GROUP_HOMOMORPHISM_UNIT_GROUP_NONZERO) THEN
  ASM_SIMP_TAC[]);;

let SUBMODULE_PADIC_TAME_KUMMER_COCYCLES = prove
 (`!p (c:C ring) h g e z0 l r (M:B group#(A->B->B)) act.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\ (p - 1) divides e /\
        group_module r (galois_group(padic_number_field p,c) h) M act /\
        (!x. x IN group_carrier(FST M)
             ==> group_pow (FST M) x p = group_id(FST M)) /\
        (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0 /\ x IN group_carrier(FST M)
               ==> act t x = x)
        ==> submodule r
              (product_module
                (group_carrier(galois_group(padic_number_field p,c) h))
                (\t. M))
              (padic_tame_kummer_cocycles (p,c,h,g) z0 l M act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  PTK_SETTING_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`] PADIC_TAME_VALUE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP REAL_LT_IMP_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  SUBGOAL_THEN
   `!z t. z IN continuous_crossed_homomorphisms
                 (galois_group(padic_number_field p,(c:C ring)) h)
                 (krull_topology(padic_number_field p,c) h)
                 (M:B group#(A->B->B)) (act:(C->C)->B->B) /\
          t IN group_carrier(galois_group(padic_number_field p,c) h)
          ==> z t IN group_carrier(FST M)`
  (LABEL_TAC "zc") THENL
   [SIMP_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
             IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
    `krull_topology(padic_number_field p,(c:C ring)) h`;
    `M:B group#(A->B->B)`; `act:(C->C)->B->B`]
    SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
     (CONJUNCTS_THEN2 (LABEL_TAC "c3") (LABEL_TAC "c4"))))
   (LABEL_TAC "c5")) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:(C->C)->B` THEN
    REWRITE_TAC[padic_tame_kummer_cocycles; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC PADIC_TAME_KUMMER_COCYCLES_TRIVIAL THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[product_module; FST; PRODUCT_GROUP] THEN
    SIMP_TAC[RESTRICTION];
    X_GEN_TAC `z:(C->C)->B` THEN
    REWRITE_TAC[padic_tame_kummer_cocycles; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lz")) THEN
    CONJ_TAC THENL
     [USE_THEN "c3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`chi:B->C`; `y:C`] THEN STRIP_TAC THEN
    USE_THEN "lz" MATCH_MP_TAC THEN
    EXISTS_TAC `\m:B. ring_inv c ((chi:B->C) m)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\m:B. ring_inv c ((chi:B->C) m)) =
        group_inv (unit_group c) o chi`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; UNIT_GROUP]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `unit_group(c:C ring)` THEN
      ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION;
                      ABELIAN_UNIT_GROUP];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [padic_tame_kummer_element]) THEN
    REWRITE_TAC[padic_tame_kummer_element] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && free_in `y:C` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[product_module; FST; PRODUCT_GROUP] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_ASSUM(MP_TAC o SPEC `(z:(C->C)->B) t` o
      CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "zc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`z:(C->C)->B`; `z':(C->C)->B`] THEN
    REWRITE_TAC[padic_tame_kummer_cocycles; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lz"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lz'"))) THEN
    CONJ_TAC THENL
     [USE_THEN "c4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`chi:B->C`; `y:C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `e:num`; `z0:C`; `M:B group#(A->B->B)`; `act:(C->C)->B->B`;
      `z:(C->C)->B`; `chi:B->C`] PADIC_TAME_KUMMER_ELEMENT_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y1:C`) THEN
    MP_TAC(ISPECL (ptk_ctx @
      [`M:B group#(A->B->B)`; `z:(C->C)->B`; `z':(C->C)->B`; `chi:B->C`;
       `y:C`; `y1:C`]) PADIC_TAME_KUMMER_ELEMENT_SUB) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
      USE_THEN "zc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y1:C`])
      PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
    MP_TAC(ISPECL (ptk_ctx @
      [`group_mul
         (FST(product_module
           (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
           (\t:C->C. (M:B group#(A->B->B))))) z z'`; `chi:B->C`; `y:C`])
      PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow c (y:C) p =
      ring_mul c (ring_pow c y1 p) (ring_pow c (ring_div c y y1) p)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_DIV] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC(prove
       (`!f y z:A. field f /\ y IN ring_carrier f /\ z IN ring_carrier f /\
                   ~(z = ring_0 f)
                   ==> y = ring_mul f z (ring_div f y z)`,
        FIELD_TAC)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC PADIC_TAME_KUMMER_LEVEL_MUL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "lz" MATCH_MP_TAC; USE_THEN "lz'" MATCH_MP_TAC] THEN
    EXISTS_TAC `chi:B->C` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `z:(C->C)->B`] THEN
    REWRITE_TAC[padic_tame_kummer_cocycles; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lz"))) THEN
    CONJ_TAC THENL
     [USE_THEN "c5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[PADIC_TAME_KUMMER_ELEMENT_SMUL] THEN
    MAP_EVERY X_GEN_TAC [`chi:B->C`; `y:C`] THEN STRIP_TAC THEN
    USE_THEN "lz" MATCH_MP_TAC THEN
    EXISTS_TAC `\m:B. (chi:B->C)(SND (M:B group#(A->B->B)) a m)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\m:B. (chi:B->C)(SND (M:B group#(A->B->B)) a m)) = chi o SND M a`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `FST(M:B group#(A->B->B))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[PAIR]]);;

(* ------------------------------------------------------------------------- *)
(* Normalized Kummer elements: a Kummer element times a nonzero element of   *)
(* the tame field is a Kummer element of the same pair; the cocycles of a    *)
(* level decrease with the level sets; every Kummer element of a cocycle of  *)
(* level l has a multiple by the tame field whose p-th power is a unit of    *)
(* level l of the tame field.                                                *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_KUMMER_ELEMENT_SCALE = prove
 (`!p (c:C ring) h g z0 (M:B group#(A->B->B)) z chi y b.
        field c /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z t IN group_carrier(FST M)) /\
        group_homomorphism(FST M,unit_group c) chi /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y /\
        b IN ring_carrier c /\ ~(b = ring_0 c) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!x. x IN ring_carrier c /\ g x <= &1
                  ==> g(ring_sub c (t x) x) < &1) /\
             t z0 = z0
             ==> t b = b)
        ==> padic_tame_kummer_element (p,c,h,g) z0 z chi (ring_mul c y b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "fix"))))))) THEN
  REMOVE_THEN "fix" (fun fix ->
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[padic_tame_kummer_element] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`; `t:C->C`])
    PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
  MP_TAC(SPEC `t:C->C` fix) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `c:C ring`; `chi:B->C`;
                 `(z:(C->C)->B) t`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
  ASM_SIMP_TAC[]));;

let PADIC_TAME_KUMMER_COCYCLES_MONO = prove
 (`!p (c:C ring) h g z0 l l' (M:B group#(A->B->B)) act.
        padic_tame_kummer_level (p,c,h,g) z0 l' SUBSET
        padic_tame_kummer_level (p,c,h,g) z0 l
        ==> padic_tame_kummer_cocycles (p,c,h,g) z0 l' M act SUBSET
            padic_tame_kummer_cocycles (p,c,h,g) z0 l M act`,
  REWRITE_TAC[padic_tame_kummer_cocycles; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let PADIC_TAME_KUMMER_COCYCLES_NORMALIZED = prove
 (`!p (c:C ring) h g z0 l (M:B group#(A->B->B)) act z chi y.
        field c /\
        z IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M act /\
        group_homomorphism(FST M,unit_group c) chi /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y
        ==> ?b. b IN ring_carrier c /\ ~(b = ring_0 c) /\
                (!t. t IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                     (!x. x IN ring_carrier c /\ g x <= &1
                          ==> g(ring_sub c (t x) x) < &1) /\
                     t z0 = z0
                     ==> t b = b) /\
                padic_tame_kummer_element (p,c,h,g) z0 z chi
                  (ring_mul c y b) /\
                (!t. t IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                     (!x. x IN ring_carrier c /\ g x <= &1
                          ==> g(ring_sub c (t x) x) < &1) /\
                     t z0 = z0
                     ==> t(ring_pow c (ring_mul c y b) p) =
                         ring_pow c (ring_mul c y b) p) /\
                g(ring_sub c (ring_pow c (ring_mul c y b) p) (ring_1 c)) <=
                g z0 pow l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[padic_tame_kummer_cocycles; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lz")) STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "lz" (MP_TAC o SPECL [`chi:B->C`; `y:C`]) THEN
  ASM_REWRITE_TAC[padic_tame_kummer_level; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b0:C`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fix")
       STRIP_ASSUME_TAC)))))) THEN
  REMOVE_THEN "fix" (fun fix ->
  MP_TAC(ISPECL (ptk_ctx @ [`z:(C->C)->B`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> (z:(C->C)->B) t IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:(C->C)->B) IN continuous_crossed_homomorphisms
        (galois_group(padic_number_field p,c) h)
        (krull_topology(padic_number_field p,c) h)
        (M:B group#(A->B->B)) act` THEN
    SIMP_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
             IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c (ring_mul c y (ring_inv c b0)) p = a:C`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
    MATCH_MP_TAC(prove
     (`!f a q:A. field f /\ a IN ring_carrier f /\ q IN ring_carrier f /\
                 ~(q = ring_0 f)
                 ==> ring_mul f (ring_mul f a q) (ring_inv f q) = a`,
      FIELD_TAC)) THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!x. x IN ring_carrier c /\ g x <= &1
             ==> g(ring_sub c (t x) x) < &1) /\
        t z0 = z0
        ==> (t:C->C) a = a /\ t(ring_inv c b0) = ring_inv c b0`
  (LABEL_TAC "fx") THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MP_TAC(SPEC `t:C->C` fix) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "fx" (fun fx ->
  EXISTS_TAC `ring_inv c b0:C` THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP fx th]);
    MATCH_MP_TAC PADIC_TAME_KUMMER_ELEMENT_SCALE THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    GEN_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP fx th]);
    GEN_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP fx th])])));;

(* ------------------------------------------------------------------------- *)
(* Flat tangent lifts have Kummer level p^2 - 2.                             *)
(* ------------------------------------------------------------------------- *)

let HOM_MODULE_ACTION_TAME_GROUP_TRIVIAL = prove
 (`!p (c:C ring) h g z0 (k:K ring) (W:B group#(K->B->B)) act t f.
        group_module k (galois_group(padic_number_field p,c) h) W act /\
        (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0 /\ x IN group_carrier(FST W)
               ==> act t x = x) /\
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0 /\
        f IN group_carrier(FST(hom_module k (W,W)))
        ==> hom_module_action (galois_group(padic_number_field p,c) h)
              W act act t f = f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`k:K ring`; `W:B group#(K->B->B)`; `W:B group#(K->B->B)`]
    HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV
    [th])) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(W:B group#(K->B->B)))
        ==> (act:(C->C)->B->B) t x = x /\
            act (group_inv (galois_group(padic_number_field p,c) h) t) x = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(act:(C->C)->B->B) t x = x` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    FIRST_ASSUM(fun th -> MP_TAC(SPECL
     [`group_inv (galois_group(padic_number_field p,(c:C ring)) h) t`;
      `t:C->C`; `x:B`] th)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV];
    ALL_TAC] THEN
  REWRITE_TAC[hom_module_action] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `group_carrier(FST(W:B group#(K->B->B)))` THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(f:B->B) x` o
    check (fun th -> is_forall(concl th) &&
                     length(fst(strip_forall(concl th))) = 1 &&
                     free_in `t:C->C` (concl th) &&
                     can (find_term (fun t -> try fst(dest_const t) =
                        "group_inv" with Failure _ -> false)) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; SIMP_TAC[]]);;

let FLAT_TANGENT_LIFT_TAME_KUMMER_COCYCLE = prove
 (`!p (c:C ring) h g (k:K ring) n act z0 z.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ ring_char k = p /\
        group_module k (galois_group(padic_number_field p,c) h)
          (free_module k {i:num | i < n}) act /\
        z0 IN ring_carrier c /\
        ring_pow c z0 (p EXP 2 - 1) = ring_of_num c p /\
        z IN continuous_crossed_homomorphisms
               (galois_group(padic_number_field p,c) h)
               (krull_topology(padic_number_field p,c) h)
               (hom_module k (free_module k {i:num | i < n},
                              free_module k {i | i < n}))
               (hom_module_action (galois_group(padic_number_field p,c) h)
                  (free_module k {i:num | i < n}) act act) /\
        flat_galois_module (padic_integer_ring p,c)
          (h o padic_integer_inclusion p)
          (FST(free_module (dual_numbers_ring k) {i:num | i < n}))
          (tangent_lift n k act z)
        ==> z IN padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 - 2)
                   (hom_module k (free_module k {i:num | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action (galois_group(padic_number_field p,c) h)
                      (free_module k {i:num | i < n}) act act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  PTK_SETTING_TAC THEN
  ABBREV_TAC `W = free_module (k:K ring) {i:num | i < n}` THEN
  ABBREV_TAC `G = galois_group(padic_number_field p,(c:C ring)) h` THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) = G`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_REWRITE_TAC[] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (k:K ring) (W:(num->K)group#(K->(num->K)->num->K)) /\
    module k (hom_module k (W,W))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "W" THEN REWRITE_TAC[MODULE_FREE_MODULE];
      SIMP_TAC[MODULE_HOM_MODULE]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier G
        ==> (z:(C->C)->(num->K)->num->K) t IN
            group_carrier(FST(hom_module k
              (W:(num->K)group#(K->(num->K)->num->K),W)))`
  (LABEL_TAC "zc") THENL
   [UNDISCH_TAC
     `(z:(C->C)->(num->K)->num->K) IN
      continuous_crossed_homomorphisms G
        (krull_topology(padic_number_field p,(c:C ring)) h)
        (hom_module k (W:(num->K)group#(K->(num->K)->num->K),W))
        (hom_module_action G W act act)` THEN
    SIMP_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
             IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier G
        ==> (z:(C->C)->(num->K)->num->K) t IN
            EXTENSIONAL(group_carrier(FST
              (W:(num->K)group#(K->(num->K)->num->K)))) /\
            module_homomorphism k (W,W) (z t)`
  (LABEL_TAC "zm") THENL
   [MP_TAC(ISPECL [`k:K ring`; `W:(num->K)group#(K->(num->K)->num->K)`;
                   `W:(num->K)group#(K->(num->K)->num->K)`]
      HOM_MODULE_GEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(fun th -> USE_THEN "zc"
     (ACCEPT_TAC o REWRITE_RULE[th; IN_ELIM_THM]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN group_carrier G /\
          x IN group_carrier(FST(W:(num->K)group#(K->(num->K)->num->K)))
          ==> (z:(C->C)->(num->K)->num->K) t x IN group_carrier(FST W)`
  (LABEL_TAC "zv") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `W:(num->K)group#(K->(num->K)->num->K)`;
                   `W:(num->K)group#(K->(num->K)->num->K)`;
                   `(z:(C->C)->(num->K)->num->K) t`]
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(W:(num->K)group#(K->(num->K)->num->K)))
         ==> group_pow (FST W) x p = group_id(FST W)) /\
    (!x. x IN group_carrier(FST(hom_module k
            (W:(num->K)group#(K->(num->K)->num->K),W)))
         ==> group_pow (FST(hom_module k (W,W))) x p =
             group_id(FST(hom_module k (W,W))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "vp") (LABEL_TAC "adp")) THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `p:num`)) THEN
    MATCH_MP_TAC MODULE_GROUP_POW_RING_CHAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `k:K ring`; `n:num`; `act:(C->C)->(num->K)->num->K`;
    `z:(C->C)->(num->K)->num->K`] FLAT_GALOIS_MODULE_TANGENT_LIFT_PROD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[flat_galois_module] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(num->num->int->bool)ring`
   (X_CHOOSE_THEN `hs:(num->int->bool)->num->num->int->bool`
   (X_CHOOSE_THEN
      `d:(num->num->int->bool)->
         ((num->num->int->bool)#(num->num->int->bool)->num->int->bool)->
         bool`
   (X_CHOOSE_THEN `e:(num->num->int->bool)->num->int->bool`
   (X_CHOOSE_THEN `i:(num->num->int->bool)->num->num->int->bool`
   (X_CHOOSE_THEN `f:((num->num->int->bool)->C)->(num->K)#(num->K)`
     STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `s:(num->num->int->bool)ring`; `c:C ring`;
    `hs:(num->int->bool)->num->num->int->bool`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `d:(num->num->int->bool)->
       ((num->num->int->bool)#(num->num->int->bool)->num->int->bool)->bool`;
    `e:(num->num->int->bool)->num->int->bool`;
    `i:(num->num->int->bool)->num->num->int->bool`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  REWRITE_TAC[padic_tame_kummer_cocycles; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`chi:((num->K)->num->K)->C`; `y:C`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptk_ctx @
    [`z:(C->C)->(num->K)->num->K`; `chi:((num->K)->num->K)->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
    `s:(num->num->int->bool)ring`;
    `hs:(num->int->bool)->num->num->int->bool`;
    `d:(num->num->int->bool)->
       ((num->num->int->bool)#(num->num->int->bool)->num->int->bool)->bool`;
    `e:(num->num->int->bool)->num->int->bool`;
    `i:(num->num->int->bool)->num->num->int->bool`;
    `z0:C`; `y:C`] FLAT_POINTS_KUMMER_LEVEL) THEN
  REWRITE_TAC[padic_tame_kummer_level; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "hopf_points"
                               with Failure _ -> false))
          (rand(concl th)))) THEN
    MATCH_MP_TAC(ISPECL
     [`hopf_point_group
        (padic_integer_ring p,(s:(num->num->int->bool)ring),(c:C ring))
        ((hs:(num->int->bool)->num->num->int->bool),
         (h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p)
        ((d:(num->num->int->bool)->
            ((num->num->int->bool)#(num->num->int->bool)->num->int->bool)->
            bool),
         (e:(num->num->int->bool)->num->int->bool),
         (i:(num->num->int->bool)->num->num->int->bool))`;
      `prod_group (FST(W:(num->K)group#(K->(num->K)->num->K))) (FST W)`;
      `f:((num->num->int->bool)->C)->(num->K)#(num->K)`; `p:num`]
     GROUP_ISOMORPHISM_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[PROD_GROUP; FORALL_PAIR_THM; IN_CROSS] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_PROD_GROUP];
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL (ptk_ctx @
     [`hom_module k (W:(num->K)group#(K->(num->K)->num->K),W)`;
      `z:(C->C)->(num->K)->num->K`; `chi:((num->K)->num->K)->C`; `y:C`;
      `t:C->C`]) PADIC_TAME_KUMMER_ELEMENT_POW_FIXED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:(C->C)->(num->K)->num->K) t =
    group_id(FST(hom_module k
      (W:(num->K)group#(K->(num->K)->num->K),W)))`
  ASSUME_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL (ptk_ctx @
      [`z:(C->C)->(num->K)->num->K`; `chi:((num->K)->num->K)->C`; `y:C`;
       `t:C->C`]) PADIC_TAME_KUMMER_ELEMENT_APPLY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP_ID; RING_MUL_LID]] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(W:(num->K)group#(K->(num->K)->num->K)))
        ==> (z:(C->C)->(num->K)->num->K) t x = group_id(FST W)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?q. q IN hopf_points (padic_integer_ring p,
                            (s:(num->num->int->bool)ring),(c:C ring))
                 (hs,(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                     padic_integer_inclusion p) /\
          (f:((num->num->int->bool)->C)->(num->K)#(num->K)) q =
          (x,group_id(FST(W:(num->K)group#(K->(num->K)->num->K))))`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION] o check
       (fun th -> is_eq(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "IMAGE"
                              with Failure _ -> false)) (concl th))) THEN
      DISCH_THEN(MP_TAC o SPEC
       `(x:num->K,
         group_id(FST(W:(num->K)group#(K->(num->K)->num->K))))`) THEN
      ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS; GROUP_ID; IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`t:C->C`; `q:(num->num->int->bool)->C`] o check (fun th ->
       is_forall(concl th) &&
       can (find_term (fun t -> try fst(dest_const t) = "hopf_point_action"
                                with Failure _ -> false)) (concl th) &&
       length(fst(strip_forall(concl th))) = 2)) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) MP_TAC) THEN
    SUBGOAL_THEN
     `(act:(C->C)->(num->K)->num->K) t
        (group_id(FST(W:(num->K)group#(K->(num->K)->num->K)))) =
      group_id(FST W) /\
      group_mul (FST W) (group_id(FST W))
        ((z:(C->C)->(num->K)->num->K) t x) = z t x`
     (fun th -> ASM_REWRITE_TAC[th] THEN DISCH_THEN(ACCEPT_TAC o SYM)) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC GROUP_MUL_LID THEN
      USE_THEN "zv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `group_carrier(FST(W:(num->K)group#(K->(num->K)->num->K)))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `!U:(num->K)group#(K->(num->K)->num->K).
        group_id(FST(hom_module (k:K ring) (U,U))) IN
        EXTENSIONAL (group_carrier(FST U))`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FORALL_PAIR_THM; hom_module; FST; SUBGROUP_GENERATED;
                PRODUCT_GROUP; RESTRICTION_IN_EXTENSIONAL];
    X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `!U:(num->K)group#(K->(num->K)->num->K) x.
        x IN group_carrier(FST U)
        ==> group_id(FST(hom_module (k:K ring) (U,U))) x = group_id(FST U)`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[FORALL_PAIR_THM; hom_module; FST; SUBGROUP_GENERATED;
                PRODUCT_GROUP] THEN
    SIMP_TAC[RESTRICTION]]);;

let PADIC_FLAT_TAME_KUMMER_COCYCLES = prove
 (`!p (c:C ring) h g (k:K ring) n act z0.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (free_module k {i:num | i < n}) act /\
        z0 IN ring_carrier c /\
        ring_pow c z0 (p EXP 2 - 1) = ring_of_num c p /\
        (!t v. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0 /\
               v IN group_carrier(FST(free_module k {i:num | i < n}))
               ==> act t v = v)
        ==> submodule k
              (product_module
                (group_carrier(galois_group(padic_number_field p,c) h))
                (\t. hom_module k (free_module k {i:num | i < n},
                                   free_module k {i | i < n})))
              (padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 - 2)
                 (hom_module k (free_module k {i:num | i < n},
                                free_module k {i | i < n}))
                 (hom_module_action (galois_group(padic_number_field p,c) h)
                    (free_module k {i:num | i < n}) act act)) /\
            principal_crossed_homomorphisms
              (galois_group(padic_number_field p,c) h)
              (hom_module k (free_module k {i:num | i < n},
                             free_module k {i | i < n}))
              (hom_module_action (galois_group(padic_number_field p,c) h)
                 (free_module k {i:num | i < n}) act act) SUBSET
            padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 - 2)
              (hom_module k (free_module k {i:num | i < n},
                             free_module k {i | i < n}))
              (hom_module_action (galois_group(padic_number_field p,c) h)
                 (free_module k {i:num | i < n}) act act) /\
            padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 - 2)
              (hom_module k (free_module k {i:num | i < n},
                             free_module k {i | i < n}))
              (hom_module_action (galois_group(padic_number_field p,c) h)
                 (free_module k {i:num | i < n}) act act) SUBSET
            continuous_crossed_homomorphisms
              (galois_group(padic_number_field p,c) h)
              (krull_topology(padic_number_field p,c) h)
              (hom_module k (free_module k {i:num | i < n},
                             free_module k {i | i < n}))
              (hom_module_action (galois_group(padic_number_field p,c) h)
                 (free_module k {i:num | i < n}) act act) /\
            {z | z IN continuous_crossed_homomorphisms
                        (galois_group(padic_number_field p,c) h)
                        (krull_topology(padic_number_field p,c) h)
                        (hom_module k (free_module k {i:num | i < n},
                                       free_module k {i | i < n}))
                        (hom_module_action
                           (galois_group(padic_number_field p,c) h)
                           (free_module k {i:num | i < n}) act act) /\
                 flat_galois_module (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p)
                   (FST(free_module (dual_numbers_ring k) {i:num | i < n}))
                   (tangent_lift n k act z)} SUBSET
            padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 - 2)
              (hom_module k (free_module k {i:num | i < n},
                             free_module k {i | i < n}))
              (hom_module_action (galois_group(padic_number_field p,c) h)
                 (free_module k {i:num | i < n}) act act) /\
            submodule k
              (group_continuous_cohomology
                 (galois_group(padic_number_field p,c) h)
                 (krull_topology(padic_number_field p,c) h)
                 (hom_module k (free_module k {i:num | i < n},
                                free_module k {i | i < n}))
                 (hom_module_action (galois_group(padic_number_field p,c) h)
                    (free_module k {i:num | i < n}) act act) 1)
              {right_coset
                 (subgroup_generated
                   (FST(group_cochains
                      (galois_group(padic_number_field p,c) h)
                      (hom_module k (free_module k {i:num | i < n},
                                     free_module k {i | i < n})) 1))
                   (group_continuous_cocycles
                      (galois_group(padic_number_field p,c) h)
                      (krull_topology(padic_number_field p,c) h)
                      (hom_module k (free_module k {i:num | i < n},
                                     free_module k {i | i < n}))
                      (hom_module_action
                         (galois_group(padic_number_field p,c) h)
                         (free_module k {i:num | i < n}) act act) 1))
                 (group_continuous_coboundaries
                    (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h)
                    (hom_module k (free_module k {i:num | i < n},
                                   free_module k {i | i < n}))
                    (hom_module_action
                       (galois_group(padic_number_field p,c) h)
                       (free_module k {i:num | i < n}) act act) 1)
                 (RESTRICTION
                    (group_tuples (galois_group(padic_number_field p,c) h) 1)
                    (\t. z(t 0))) | z |
               z IN padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 - 2)
                      (hom_module k (free_module k {i:num | i < n},
                                     free_module k {i | i < n}))
                      (hom_module_action
                         (galois_group(padic_number_field p,c) h)
                         (free_module k {i:num | i < n}) act act)} /\
            {right_coset
               (subgroup_generated
                 (FST(group_cochains
                    (galois_group(padic_number_field p,c) h)
                    (hom_module k (free_module k {i:num | i < n},
                                   free_module k {i | i < n})) 1))
                 (group_continuous_cocycles
                    (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h)
                    (hom_module k (free_module k {i:num | i < n},
                                   free_module k {i | i < n}))
                    (hom_module_action
                       (galois_group(padic_number_field p,c) h)
                       (free_module k {i:num | i < n}) act act) 1))
               (group_continuous_coboundaries
                  (galois_group(padic_number_field p,c) h)
                  (krull_topology(padic_number_field p,c) h)
                  (hom_module k (free_module k {i:num | i < n},
                                 free_module k {i | i < n}))
                  (hom_module_action
                     (galois_group(padic_number_field p,c) h)
                     (free_module k {i:num | i < n}) act act) 1)
               (RESTRICTION
                  (group_tuples (galois_group(padic_number_field p,c) h) 1)
                  (\t. z(t 0))) | z |
             z IN continuous_crossed_homomorphisms
                    (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h)
                    (hom_module k (free_module k {i:num | i < n},
                                   free_module k {i | i < n}))
                    (hom_module_action
                       (galois_group(padic_number_field p,c) h)
                       (free_module k {i:num | i < n}) act act) /\
             flat_galois_module (padic_integer_ring p,c)
               (h o padic_integer_inclusion p)
               (FST(free_module (dual_numbers_ring k) {i:num | i < n}))
               (tangent_lift n k act z)} SUBSET
            {right_coset
               (subgroup_generated
                 (FST(group_cochains
                    (galois_group(padic_number_field p,c) h)
                    (hom_module k (free_module k {i:num | i < n},
                                   free_module k {i | i < n})) 1))
                 (group_continuous_cocycles
                    (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h)
                    (hom_module k (free_module k {i:num | i < n},
                                   free_module k {i | i < n}))
                    (hom_module_action
                       (galois_group(padic_number_field p,c) h)
                       (free_module k {i:num | i < n}) act act) 1))
               (group_continuous_coboundaries
                  (galois_group(padic_number_field p,c) h)
                  (krull_topology(padic_number_field p,c) h)
                  (hom_module k (free_module k {i:num | i < n},
                                 free_module k {i | i < n}))
                  (hom_module_action
                     (galois_group(padic_number_field p,c) h)
                     (free_module k {i:num | i < n}) act act) 1)
               (RESTRICTION
                  (group_tuples (galois_group(padic_number_field p,c) h) 1)
                  (\t. z(t 0))) | z |
             z IN padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 - 2)
                    (hom_module k (free_module k {i:num | i < n},
                                   free_module k {i | i < n}))
                    (hom_module_action
                       (galois_group(padic_number_field p,c) h)
                       (free_module k {i:num | i < n}) act act)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  PTK_SETTING_TAC THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(padic_number_field p,(c:C ring)) h)
                    (krull_topology(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PRIME_TAME_LEVEL_ARITH) THEN
  ABBREV_TAC `W = free_module (k:K ring) {i:num | i < n}` THEN
  ABBREV_TAC `G = galois_group(padic_number_field p,(c:C ring)) h` THEN
  ABBREV_TAC `top = krull_topology(padic_number_field p,(c:C ring)) h` THEN
  SUBGOAL_THEN `topological_group (G:(C->C)group) top` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G"; "top"] THEN
    REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(W:(num->K)group#(K->(num->K)->num->K))))`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC FINITE_FREE_MODULE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `G:(C->C)group`; `top:(C->C)topology`;
    `W:(num->K)group#(K->(num->K)->num->K)`;
    `act:(C->C)->(num->K)->num->K`] DISCRETE_GROUP_MODULE_ADJOINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `ad = hom_module k (W:(num->K)group#(K->(num->K)->num->K),W)` THEN
  ABBREV_TAC
   `Ad = hom_module_action (G:(C->C)group)
           (W:(num->K)group#(K->(num->K)->num->K)) act act` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module] o check (fun th ->
      free_in `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`
              (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_module] o check (fun th ->
      free_in `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`
              (concl th) &&
      not(free_in `top:(C->C)topology` (concl th)))) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(ad:
            ((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K)))
         ==> group_pow (FST ad) x p = group_id(FST ad)) /\
    (!t x. t IN group_carrier(G:(C->C)group) /\
           (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                ==> g(ring_sub c (t y) y) < &1) /\
           t z0 = z0 /\ x IN group_carrier(FST ad)
           ==> (Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K) t x = x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `p:num`)) THEN
      MATCH_MP_TAC MODULE_GROUP_POW_RING_CHAR THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["Ad"; "ad"; "G"] THEN
      MATCH_MP_TAC HOM_MODULE_ACTION_TAME_GROUP_TRIVIAL THEN
      MAP_EVERY EXISTS_TAC [`g:C->real`; `z0:C`; `k:K ring`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `Lz = padic_tame_kummer_cocycles
          (p,(c:C ring),
           (h:((num->int->bool)#(num->int->bool)->bool)->C),(g:C->real))
          z0 (p EXP 2 - 2)
          (ad:((num->K)->num->K)group#
              (K->((num->K)->num->K)->(num->K)->num->K))
          (Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K)` THEN
  SUBGOAL_THEN
   `submodule k
      (product_module (group_carrier(G:(C->C)group))
        (\t:C->C. (ad:((num->K)->num->K)group#
                      (K->((num->K)->num->K)->(num->K)->num->K))))
      (Lz:((C->C)->(num->K)->num->K)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `p EXP 2 - 1`; `z0:C`; `p EXP 2 - 2`; `k:K ring`;
      `ad:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K)`;
      `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`]
      SUBMODULE_PADIC_TAME_KUMMER_COCYCLES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Lz:((C->C)->(num->K)->num->K)->bool) SUBSET
    continuous_crossed_homomorphisms (G:(C->C)group) top
      (ad:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K))
      (Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Lz"; "top"; "G"] THEN
    REWRITE_TAC[PADIC_TAME_KUMMER_COCYCLES_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN continuous_crossed_homomorphisms (G:(C->C)group) top
               (ad:((num->K)->num->K)group#
                   (K->((num->K)->num->K)->(num->K)->num->K))
               (Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K) /\
        flat_galois_module (padic_integer_ring p,c)
          ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p)
          (FST(free_module (dual_numbers_ring k) {i:num | i < n}))
          (tangent_lift n k act z)
        ==> z IN (Lz:((C->C)->(num->K)->num->K)->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(C->C)->(num->K)->num->K` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `k:K ring`; `n:num`; `act:(C->C)->(num->K)->num->K`; `z0:C`;
      `z:(C->C)->(num->K)->num->K`]
      FLAT_TANGENT_LIFT_TAME_KUMMER_COCYCLE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `z0:C`; `p EXP 2 - 2`; `k:K ring`;
      `ad:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K)`;
      `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`]
      PADIC_TAME_KUMMER_COCYCLES_PRINCIPAL) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM];
    MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_1_SUBMODULE THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `z:(C->C)->(num->K)->num->K` THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `z:(C->C)->(num->K)->num->K` THEN ASM_SIMP_TAC[]]);;

the_interface := flat_unipotent_kummer_saved_interface;;
type_invention_error := flat_unipotent_kummer_saved_tie;;
