(* ========================================================================= *)
(* The invariant map of a cyclic extension of number fields of odd degree.   *)
(*                                                                           *)
(* Let l/k be a cyclic extension of number fields of odd degree with group   *)
(* G, C_l the idele class group of l, and a(p) a prime of l chosen above     *)
(* each nonzero prime p of k. IDELE_CLASS_INVARIANT_CYCLIC: there are local  *)
(* fundamental classes u p in H^2 of the completion of l at a(p) over its    *)
(* decomposition group, each described in an algebraic closure of that       *)
(* completion by the carry class of a Frobenius coset and a uniformizer, and *)
(* an isomorphism iv from H^2(G,C_l) to the integers modulo |G| such that    *)
(* for every class x of H^2 of the ideles whose coordinate at a(p) is (u     *)
(* p)^(n p), almost all n p being 0, iv of the image of x is the sum over p  *)
(* of (|G| DIV |D_(a p)|) n p modulo |G|.                                    *)
(*                                                                           *)
(* The proof has three parts. (1)                                            *)
(* IDELE_CLASS_INVARIANT_CYCLIC_OF_LOCAL_SUM_ZERO: the statement holds as    *)
(* soon as the local sum vanishes on the images of the classes of            *)
(* H^2(G,l^x). This is group theory (CYCLIC_INVARIANT_MAP_ABSTRACT): the map *)
(* of H^2 of the ideles onto H^2(G,C_l) is an epimorphism whose kernel is    *)
(* the image of H^2(G,l^x), H^2(G,C_l) has |G| elements, the decomposition   *)
(* groups generate the cyclic group G, and the local sum takes the value |G| *)
(* DIV |D_Q| on the local class at Q. (2)                                    *)
(* IDELE_COHOMOLOGY_UNITS_LOCAL_SUM_ZERO: the local sum vanishes on the      *)
(* global classes if an Artin map art and a generator s of G satisfy local   *)
(* reciprocity for carry classes: when the coordinate at a(p) of the carry   *)
(* class of b in k^x is (u p)^m, then art of the idele (b at p, 1 elsewhere) *)
(* is s^((|G| DIV |D_(a p)|) m); the product formula for art gives the sum   *)
(* 0. IDELE_CLASS_INVARIANT_CYCLIC_OF_ARTIN_MAP combines (1) and (2). (3)    *)
(* IDELE_CARRY_LOCAL_RECIPROCITY: local reciprocity for carry classes holds  *)
(* for every Artin map of l/k. The coordinate of a carry class is the carry  *)
(* class of a power sg of s that generates D_W, at the component             *)
(* (IDELE_COHOMOLOGY_CARRY_COORDINATE); the class u p with the data of the   *)
(* antecedent is the class of H^2(D_W,L_W^x) that corresponds to the         *)
(* fundamental class of the completion L_W over K_p (LOCU_BRIDGE); and when  *)
(* the carry class of sg and b is the m-th power of that class, the Artin    *)
(* element of the idele (b at p, 1 elsewhere) is sg^m                        *)
(* (IDELIC_ARTIN_MAP_LOCAL_CARRY_CLASS, FLT/idelic_artin_local.ml). For      *)
(* on the ideles concentrated at p the Artin map is the Artin map of the     *)
(* completions (IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP, by the uniqueness of the   *)
(* local Artin map of an abelian extension,                                  *)
(* LOCAL_EXTENSION_ARTIN_MAP_UNIQUE, at the completion of the cyclotomic     *)
(* enlargement l(z) of CYCLOTOMIC_ENLARGEMENT_SETUP), and the Artin map of a *)
(* cyclic extension of local fields is given by carry classes                *)
(* (LOCAL_EXTENSION_ARTIN_MAP_CARRY). The lemmas of the proof of (3) in      *)
(* FLT/ideleclass_cyclic.ml, by a Frobenius congruence at the                *)
(* enlargement and a comparison of carry classes in the tower                *)
(* (LOCAL_RECIPROCITY_HYPOTHESES_COMPOSITUM, LOCAL_CARRY_CLASS_EXPONENT and  *)
(* what they read), are kept in the file.                                    *)
(*                                                                           *)
(* The local theory enters as theorems: the existence and the structure of   *)
(* the local fundamental classes (LOCAL_FUNDAMENTAL_CLASS_EXISTS,            *)
(* LOCAL_FUNDAMENTAL_CLASS_STRUCTURE), their description by the fundamental  *)
(* class of the extension of the completions (LOCU_BRIDGE), and the Artin    *)
(* map of an extension of local fields (ANT/local_extension_reciprocity.ml). *)
(*                                                                           *)
(* The theorems are those of FLT/ideleclass_cyclic.ml, with the same         *)
(* proofs but for part (3). That file states its four main theorems with the *)
(* local statements carried as antecedents; here these four have no such     *)
(* antecedents and new names                                                 *)
(* (IDELE_CLASS_INVARIANT_CYCLIC_OF_LOCAL_SUM_ZERO,                          *)
(* IDELE_CLASS_INVARIANT_CYCLIC_OF_ARTIN_MAP, IDELE_CARRY_LOCAL_RECIPROCITY, *)
(* IDELE_CLASS_INVARIANT_CYCLIC); the other theorems are restated under      *)
(* their names.                                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 25 theorems of this file are kept.  *)

let idele_invariant_cyclic_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ideleclass_reciprocity.ml";;
type_invention_error := false;;
needs "FLT/idelic_compositum.ml";;
type_invention_error := false;;
type_invention_error := idele_invariant_cyclic_saved_tie;;

let idele_invariant_cyclic_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* Before the needs line of FLT/idelic_artin_local.ml stand the older files
   that it needs and that no earlier line loads, each behind the priority
   calls and the flag under which it is to be read; behind them the
   priorities and the flag are set back to those of this place. *)
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
needs "ANT/local_reciprocity.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/idelic_artin_local.ml";;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Cyclic groups: invariants of an epimorphism, powers and carry classes.    *)
(* ------------------------------------------------------------------------- *)

let INTEGER_MOD_GROUP_SUBGROUP_INDICES = prove
 (`!G:A group (D:K->A->bool) idx n R.
        cyclic_group G /\ FINITE(group_carrier G) /\
        CARD(group_carrier G) = n /\
        (!i. i IN idx ==> D i subgroup_of G) /\
        subgroup_generated G (UNIONS {D i | i IN idx}) = G /\
        R subgroup_of integer_mod_group n /\
        (!i. i IN idx ==> &(n DIV CARD(D i)) rem &n IN R)
        ==> R = group_carrier(integer_mod_group n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `G:A group` ISOMORPHIC_FINITE_CYCLIC_INTEGER_MOD_GROUP) THEN
  ASM_REWRITE_TAC[isomorphic_group; GSYM GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:A->int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `group_homomorphism(G,integer_mod_group n) (chi:A->int)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\ (chi:A->int) x IN R} subgroup_of G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `integer_mod_group n` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G (UNIONS {(D:K->A->bool) i | i IN idx}))
    SUBSET {x | x IN group_carrier G /\ (chi:A->int) x IN R}`
  MP_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(D:K->A->bool) i subgroup_of G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `(D:K->A->bool) i`] LAGRANGE_THEOREM) THEN
    ASM_REWRITE_TAC[DIVIDES_DIV_MULT] THEN DISCH_TAC THEN
    ABBREV_TAC `d = CARD((D:K->A->bool) i)` THEN
    SUBGOAL_THEN `FINITE((D:K->A->bool) i) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier(G:A group)` THEN
        ASM_SMT_TAC[subgroup_of];
        DISCH_TAC THEN EXPAND_TAC "d" THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
        ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G (x:A) d = group_id G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subgroup_generated G ((D:K->A->bool) i)`; `x:A`]
        GROUP_POW_GROUP_ORDER) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `(chi:A->int) x IN group_carrier(integer_mod_group n)`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
      EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[INTEGER_MOD_GROUP; LE_1; IN_ELIM_THM]] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `(chi:A->int) x` INT_OF_NUM_OF_INT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `m = num_of_int((chi:A->int) x)` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&d * &m) rem &n:int = &0` MP_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
        rand(concl th) = `(chi:A->int) x`)) THEN
      REWRITE_TAC[GSYM GROUP_POW_INTEGER_MOD_GROUP] THEN
      MP_TAC(ISPECL [`G:A group`; `integer_mod_group n`; `chi:A->int`]
        GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
      UNDISCH_TAC `group_homomorphism(G,integer_mod_group n) (chi:A->int)` THEN
      SIMP_TAC[group_homomorphism; INTEGER_MOD_GROUP];
      ALL_TAC] THEN
    REWRITE_TAC[INT_REM_EQ_0; INT_OF_NUM_MUL; GSYM num_divides] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
      [SYM th]) THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
    ASM_SIMP_TAC[DIVIDES_RMUL2_EQ] THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `&(n DIV d) rem &n:int IN R` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[] `!y. (y:int) IN R /\ y = c ==> c IN R`) THEN
    EXISTS_TAC `group_pow (integer_mod_group n) (&(n DIV d) rem &n) t` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_POW_INTEGER_MOD_GROUP] THEN
    UNDISCH_TAC `(chi:A->int) x < &n` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `(chi:A->int) x`)) THEN
    REWRITE_TAC[INT_OF_NUM_LT] THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(&t * &(n DIV d)) rem &n:int` THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_REM_EQ] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `(a':int == a) (mod n) ==> (t * a' == t * a) (mod n)`) THEN
      REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
    REWRITE_TAC[INT_OF_NUM_MUL; INT_REM_EQ_SELF; INT_ABS_NUM; INT_POS;
                INT_OF_NUM_LT] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  UNDISCH_TAC `group_epimorphism(G,integer_mod_group n) (chi:A->int)` THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[]);;

let GROUP_EPIMORPHISM_FACTOR_EXISTS = prove
 (`!A B C (p:X->Y) (f:X->Z).
        group_epimorphism(A,B) p /\ group_homomorphism(A,C) f /\
        (!x. x IN group_carrier A /\ p x = group_id B ==> f x = group_id C)
        ==> ?g. group_homomorphism(B,C) g /\
                !x. x IN group_carrier A ==> g(p x) = f x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_homomorphism(A,B) (p:X->Y)` ASSUME_TAC THENL
   [ASM_MESON_TAC[group_epimorphism]; ALL_TAC] THEN
  EXISTS_TAC `\y:Y. (f:X->Z)(@x. x IN group_carrier A /\ (p:X->Y) x = y)` THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `?x':X. x' IN group_carrier A /\ (p:X->Y) x' = p x`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC `x' = @x':X. x' IN group_carrier A /\ (p:X->Y) x' = p x` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(f:X->Z)(group_div A x' x) = group_id C` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV] THEN
      MP_TAC(ISPECL [`A:X group`; `B:Y group`; `p:X->Y`]
        GROUP_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
      EXISTS_TAC `A:X group` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`A:X group`; `C:Z group`; `f:X->Z`]
      GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC GROUP_DIV_EQ_ID THEN
    CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
    EXISTS_TAC `A:X group` THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`A:X group`; `B:Y group`; `C:Z group`; `p:X->Y`]
      GROUP_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
    EXISTS_TAC `f:X->Z` THEN ASM_REWRITE_TAC[]]);;

let CYCLIC_INVARIANT_MAP_ABSTRACT = prove
 (`!(A:X group) (B:Y group) (G:W group) (p:X->Y) (lam:X->int)
    (D:K->W->bool) idx.
        group_epimorphism(A,B) p /\
        group_homomorphism(A,integer_mod_group(CARD(group_carrier G))) lam /\
        (!x. x IN group_carrier A /\ p x = group_id B ==> lam x = &0) /\
        FINITE(group_carrier B) /\
        CARD(group_carrier B) = CARD(group_carrier G) /\
        cyclic_group G /\ FINITE(group_carrier G) /\
        (!i. i IN idx ==> D i subgroup_of G) /\
        subgroup_generated G (UNIONS {D i | i IN idx}) = G /\
        (!i. i IN idx
             ==> ?x. x IN group_carrier A /\
                     lam x = &(CARD(group_carrier G) DIV CARD(D i)) rem
                             &(CARD(group_carrier G)))
        ==> ?iv. group_isomorphism
                   (B,integer_mod_group(CARD(group_carrier G))) iv /\
                  !x. x IN group_carrier A ==> iv(p x) = lam x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = CARD(group_carrier(G:W group))` THEN
  MP_TAC(ISPECL [`A:X group`; `B:Y group`; `integer_mod_group n`;
                 `p:X->Y`; `lam:X->int`] GROUP_EPIMORPHISM_FACTOR_EXISTS) THEN
  ASM_REWRITE_TAC[INTEGER_MOD_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `iv:Y->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `iv:Y->int` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[GROUP_ID];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_ISOMORPHISM_EQ_EPIMORPHISM_FINITE
    o
    snd) THEN
  ASM_SIMP_TAC[FINITE_INTEGER_MOD_GROUP; ORDER_INTEGER_MOD_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[group_epimorphism] THEN
  MATCH_MP_TAC(ISPECL [`G:W group`; `D:K->W->bool`; `idx:K->bool`]
    INTEGER_MOD_GROUP_SUBGROUP_INDICES) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `B:Y group` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "DIV"))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:X` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(p:X->Y) x` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
    EXISTS_TAC `A:X group` THEN ASM_SMT_TAC[group_epimorphism]]);;

let CYCLIC_SUBGROUP_POWER_GENERATOR = prove
 (`!G (s:K) H.
        FINITE(group_carrier G) /\ s IN group_carrier G /\
        subgroup_generated G {s} = G /\ H subgroup_of G
        ==> ~(CARD H = 0) /\
            (CARD(group_carrier G) DIV CARD H) * CARD H =
              CARD(group_carrier G) /\
            subgroup_generated G
             {group_pow G s (CARD(group_carrier G) DIV CARD H)} =
            subgroup_generated G H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = CARD(group_carrier(G:K group))` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `H:K->bool`; `s:K`]
    SUBGROUP_OF_FINITE_CYCLIC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num`
             (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides (n:num)` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `s:K`; `d:num`] CARD_CYCLIC_POWER_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(n DIV d) * d = n` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n DIV d = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(n DIV d) * d = n` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `n DIV (n DIV d) = d` SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
                  [SYM th]) THEN
    ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Decomposition groups, Frobenius elements and completions in towers.       *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_DECOMPOSITION_GROUP_CARD_ABOVE = prove
 (`!(h:A->B) k l p Q Q'.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        prime_ideal (ring_of_integers l) Q' /\ IMAGE h p SUBSET Q'
        ==> CARD(group_carrier(decomposition_group(k,l) h Q')) =
            CARD(group_carrier(decomposition_group(k,l) h Q))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(extension_degree(k:A ring,l:B ring) h = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_GALOIS_GROUP] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q':B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = CARD {P | prime_ideal (ring_of_integers l) P /\
                            IMAGE (h:A->B) p SUBSET P}` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(extension_degree(k:A ring,l:B ring) h = 0)` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `extension_degree(k:A ring,l:B ring) h`)) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `N * CARD(group_carrier(decomposition_group(k:A ring,l:B ring) h Q')) =
    N * CARD(group_carrier(decomposition_group(k,l) h Q))`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[EQ_MULT_LCANCEL]]);;

let NUMBER_FIELD_ARITHMETIC_FROBENIUS_EXISTS = prove
 (`!(h:A->B) k l P W.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W
        ==> ?ph. ph IN group_carrier(decomposition_group(k,l) h W) /\
                 !x. x IN ring_carrier(ring_of_integers l)
                     ==> ring_sub l (ph x)
                          (ring_pow l x (ideal_norm (ring_of_integers k) P))
                         IN W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    IDEAL_NORM_RESIDUE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC DECOMPOSITION_GROUP_FROBENIUS_EXISTS THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
  MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The invariant map from the vanishing of the local sum on the global       *)
(* classes.                                                                  *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_INVARIANT_CYCLIC_OF_LOCAL_SUM_ZERO = prove
 (`!k:A ring l:B ring h (a:(A->bool)->(B->bool)).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group (galois_group(k,l) (h:A->B)) /\
        ODD(CARD(group_carrier (galois_group(k,l) (h:A->B)))) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
               p SUBSET a p) /\
        (!(c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring) phi u.
           (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                  prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
                    p SUBSET (a p) /\
                  algebraically_closed_field (c p) /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) (a
                                                     p))),
                                    (c p)) (phi p) /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) p)),
                                      (c p)) ((phi p) o
                                              (adic_completion_field_hom
                                               (ring_of_integers k,
                                                ring_of_integers l) h
                                               p (a p))) /\
                  (u p) IN group_carrier(FST(group_cohomology
                                             (decomposition_group(k,l) h (a p))
                                             (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p))),\n x.
                                      group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p)))) x n) (\f y.
                                      adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                      (a p) (a p) y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) p)),(c
                                                   p))
                     ((phi p) o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers l) h p
                                 (a p))))
                    (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier (c p) /\
                                ring_pow (c p) x
                                  ((CARD(ring_carrier(quotient_ring
                                                      (ring_of_integers k) p)))
                                   EXP CARD(group_carrier
                                            (decomposition_group(k,l) h
                                             (a p))) - 1) =
                                ring_1 (c p)
                                ==> g x = ring_pow (c p) x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     p)))) /\
                         t IN p /\
                         ideal_valuation (ring_of_integers k) p
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p)))) (unit_group
                             (c p),\n x. group_zpow (unit_group (c p)) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,l) h (a p)) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers l) (a p)))
                          ==> (phi p)(adic_completion_field_hom
                                   (ring_of_integers l,ring_of_integers l) f
                                     (a p) (a p) y) =
                              g((phi p) y)) (phi p) (u p) =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                           (group_carrier(galois_group((subfield_generated (c
                             p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))
                         (unit_group (c p),\n x. group_zpow (unit_group (c p))
                           x
                          n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) s
                ((phi p)((adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p))
                         (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) p) a}
                (adic_completion_ring_map (ring_of_integers k) p t))))))))
           ==> !y t nn.
                 y IN group_carrier
                       (FST(group_cohomology (galois_group(k,l) (h:A->B))
                            (unit_group (l:B ring),\n x. group_zpow
                             (unit_group l) x n) (\f:B->B y. f y) 2)) /\
                 FINITE t /\ t SUBSET
                   {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                    ~(p = {ring_0 k})} /\
                 (!p. p IN t
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p))
                (group_cohomology_map (galois_group(k,l) (h:A->B))
                 (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                  (unit_group(adele_ring l)) x n) (adele_transport (l:B
                    ring,l))
                 2 (adele_map l) y)) =
                          group_zpow (FST (group_cohomology
                                           (decomposition_group(k,l) (h:A->B)
                                            (a p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) (nn p)) /\
                 (!p. p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                            ~(p = {ring_0 k})} /\ ~(p IN t)
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p))
                (group_cohomology_map (galois_group(k,l) (h:A->B))
                 (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                  (unit_group(adele_ring l)) x n) (adele_transport (l:B
                    ring,l))
                 2 (adele_map l) y)) =
                          group_id(FST (group_cohomology
                                        (decomposition_group(k,l) (h:A->B)
                                         (a p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)))
                 ==> isum t (\p. &(CARD(group_carrier
                                        (galois_group(k,l) (h:A->B))) DIV
                                   CARD(group_carrier
                                        (decomposition_group(k,l) (h:A->B)
                                         (a p)))) * nn p) rem
                     &(CARD(group_carrier (galois_group(k,l) (h:A->B)))) = &0)
        ==> ?(c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring) phi
          u iv.
              (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                   ==> prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\
                  prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
                    p SUBSET (a p) /\
                  algebraically_closed_field (c p) /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) (a
                                                     p))),
                                    (c p)) (phi p) /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) p)),
                                      (c p)) ((phi p) o
                                              (adic_completion_field_hom
                                               (ring_of_integers k,
                                                ring_of_integers l) h
                                               p (a p))) /\
                  (u p) IN group_carrier(FST(group_cohomology
                                             (decomposition_group(k,l) h (a p))
                                             (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p))),\n x.
                                      group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p)))) x n) (\f y.
                                      adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                      (a p) (a p) y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) p)),(c
                                                   p))
                     ((phi p) o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers l) h p
                                 (a p))))
                    (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier (c p) /\
                                ring_pow (c p) x
                                  ((CARD(ring_carrier(quotient_ring
                                                      (ring_of_integers k) p)))
                                   EXP CARD(group_carrier
                                            (decomposition_group(k,l) h
                                             (a p))) - 1) =
                                ring_1 (c p)
                                ==> g x = ring_pow (c p) x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     p)))) /\
                         t IN p /\
                         ideal_valuation (ring_of_integers k) p
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p)))) (unit_group
                             (c p),\n x. group_zpow (unit_group (c p)) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,l) h (a p)) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers l) (a p)))
                          ==> (phi p)(adic_completion_field_hom
                                   (ring_of_integers l,ring_of_integers l) f
                                     (a p) (a p) y) =
                              g((phi p) y)) (phi p) (u p) =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                           (group_carrier(galois_group((subfield_generated (c
                             p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))
                         (unit_group (c p),\n x. group_zpow (unit_group (c p))
                           x
                          n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) s
                ((phi p)((adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p))
                         (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) p) a}
                (adic_completion_ring_map (ring_of_integers k) p t)))))))) /\
              group_isomorphism
               (FST(group_cohomology (galois_group(k,l) (h:A->B))
                    (quotient_module
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring l)) x n)
                     (principal_ideles (l:B ring)))
                    (group_quotient_module_action
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring l)) x n)
                     (principal_ideles (l:B ring))
                     (adele_transport (l:B ring,l))) 2),
                integer_mod_group
                  (CARD(group_carrier (galois_group(k,l) (h:A->B))))) iv /\
              !x t nn.
                 x IN group_carrier(FST(group_cohomology
                                        (galois_group(k,l) (h:A->B))
                                        (unit_group(adele_ring (l:B ring)),\n
                                         x. group_zpow (unit_group(adele_ring
                                                                   l)) x n)
                                        (adele_transport (l:B ring,l)) 2)) /\
                 FINITE t /\ t SUBSET
                   {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                    ~(p = {ring_0 k})} /\
                 (!p. p IN t
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                          group_zpow (FST (group_cohomology
                                           (decomposition_group(k,l) (h:A->B)
                                            (a p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) (nn p)) /\
                 (!p. p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                            ~(p = {ring_0 k})} /\ ~(p IN t)
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                group_id(FST (group_cohomology
                              (decomposition_group(k,l) (h:A->B) (a p))
                              (unit_group (fraction_ring(adic_completion_ring
                                                         (ring_of_integers
                                                          (l:B ring)) (a
                                                            p))),\n
                               x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)))
                 ==> iv(group_cohomology_map (galois_group(k,l) (h:A->B))
                        (quotient_module
                         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                          (unit_group(adele_ring l)) x n)
                         (principal_ideles (l:B ring)))
                        (group_quotient_module_action
                         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                          (unit_group(adele_ring l)) x n)
                         (principal_ideles (l:B ring))
                         (adele_transport (l:B ring,l))) 2
                        (right_coset (unit_group(adele_ring (l:B ring)))
                         (principal_ideles l)) x) =
                     isum t (\p. &(CARD(group_carrier
                                        (galois_group(k,l) (h:A->B))) DIV
                                   CARD(group_carrier
                                        (decomposition_group(k,l) (h:A->B)
                                         (a p)))) * nn p) rem
                     &(CARD(group_carrier (galois_group(k,l) (h:A->B))))`,
  ASSUME_TAC IDELE_COHOMOLOGY_LOCAL_SUM THEN
  LABEL_TAC "gen"
   (INST_TYPE [`:((num->B->bool)#(num->B->bool)->bool)#num`,`:C`]
     LOCAL_FUNDAMENTAL_CLASS_GENERATOR) THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `a:(A->bool)->(B->bool)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier (galois_group(k,l) (h:A->B)))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(group_carrier (galois_group(k,l) (h:A->B))) = 0)`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[GROUP_ID];
    ALL_TAC] THEN
  (* the order of H^2(G, C_l) *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELE_CLASS_GROUP_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
         GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  (* the decomposition groups and the local values *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    DECOMPOSITION_GROUPS_GENERATE_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the cohomology map to the idele classes *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`;
                 `(adele_transport (l:B ring,l))`;
                 `principal_ideles (l:B ring)`]
                   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(group_cohomology (galois_group(k,l) (h:A->B))
          (unit_group(adele_ring (l:B ring)),\n x. group_zpow
           (unit_group(adele_ring l)) x n) (adele_transport (l:B ring,l)) 2),
      FST(group_cohomology (galois_group(k,l) (h:A->B))
          (quotient_module
           (unit_group(adele_ring (l:B ring)),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring)))
          (group_quotient_module_action
           (unit_group(adele_ring (l:B ring)),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring))
           (adele_transport (l:B ring,l))) 2))
     (group_cohomology_map (galois_group(k,l) (h:A->B))
      (quotient_module
       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring)))
      (group_quotient_module_action
       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring))
       (adele_transport (l:B ring,l))) 2
      (right_coset (unit_group(adele_ring (l:B ring))) (principal_ideles l)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                   `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                     (unit_group(adele_ring l)) x n)`;
                   `(adele_transport (l:B ring,l))`;
                   `(quotient_module
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring l)) x n)
                     (principal_ideles (l:B ring)))`;
                   `(group_quotient_module_action
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring l)) x n)
                     (principal_ideles (l:B ring))
                     (adele_transport (l:B ring,l)))`;
                   `(right_coset (unit_group(adele_ring (l:B ring)))
                     (principal_ideles l))`; `2`] GROUP_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      CONJUNCT1) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_epimorphism
     (FST(group_cohomology (galois_group(k,l) (h:A->B))
          (unit_group(adele_ring (l:B ring)),\n x. group_zpow
           (unit_group(adele_ring l)) x n) (adele_transport (l:B ring,l)) 2),
      FST(group_cohomology (galois_group(k,l) (h:A->B))
          (quotient_module
           (unit_group(adele_ring (l:B ring)),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring)))
          (group_quotient_module_action
           (unit_group(adele_ring (l:B ring)),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring))
           (adele_transport (l:B ring,l))) 2))
     (group_cohomology_map (galois_group(k,l) (h:A->B))
      (quotient_module
       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring)))
      (group_quotient_module_action
       (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring))
       (adele_transport (l:B ring,l))) 2
      (right_coset (unit_group(adele_ring (l:B ring))) (principal_ideles l)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_epimorphism] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[group_homomorphism];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN
      X_GEN_TAC `ccl:((num->B->B)-> ((B->complex)->complex)#
                      ((B->bool)->(num->B->bool)#
                       (num->B->bool)->bool)->bool)->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `ccl:((num->B->B)-> ((B->complex)->complex)#
                           ((B->bool)->(num->B->bool)#
                            (num->B->bool)->bool)->bool)->bool`]
        IDELE_CLASS_COHOMOLOGY_2_LIFT_CYCLIC) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "f26" o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "adele_map"))
        (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a:(A->bool)->(B->bool)`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
                      fst(dest_const t) = "integer_mod_group"))
                        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
             `c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring`
   (X_CHOOSE_THEN `ph:(A->bool)-> ((num->B->bool)# (num->B->bool)->bool)->
     ((num->B->bool)#(num->B->bool)->bool)#num`
     (X_CHOOSE_THEN `u:(A->bool)->((num->B->B)-> (num->B->bool)#
                                   (num->B->bool)->bool)->bool`
       (X_CHOOSE_THEN `lam:(((num->B->B)-> ((B->complex)->complex)#
                             ((B->bool)->(num->B->bool)#
                              (num->B->bool)->bool))->bool)->int`
         (CONJUNCTS_THEN2 (LABEL_TAC "loc")
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lamf"))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring`;
    `ph:(A->bool)-> ((num->B->bool)# (num->B->bool)->bool)->
     ((num->B->bool)#(num->B->bool)->bool)#num`;
    `u:(A->bool)->((num->B->B)-> (num->B->bool)#
                   (num->B->bool)->bool)->bool`] THEN
  GEN_REWRITE_TAC I [RIGHT_EXISTS_AND_THM] THEN
  CONJ_TAC THENL [USE_THEN "loc" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
              ~(p = {ring_0 k})}
        ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p) /\
            ~(a p = {ring_0 l}) /\
            u p IN group_carrier(FST (group_cohomology
                                      (decomposition_group(k,l) (h:A->B) (a p))
                                      (unit_group
                                       (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                                       x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) /\
            group_carrier(FST (group_cohomology
                               (decomposition_group(k,l) (h:A->B) (a p))
                               (unit_group (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))),
                                \n x. group_zpow
                                (unit_group (fraction_ring(adic_completion_ring
                                                           (ring_of_integers
                                                            (l:B ring)) (a
                                                              p))))
                                x n) (\f y. adic_completion_field_hom
                                      (ring_of_integers (l:B ring),
                                       ring_of_integers l) f (a p) (a p) y)
                               2)) HAS_SIZE
              CARD(group_carrier (decomposition_group(k,l) (h:A->B) (a p))) /\
            (!y. y IN group_carrier(FST (group_cohomology
                                         (decomposition_group(k,l) (h:A->B)
                                          (a p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2))
                 ==> ?m. m < CARD(group_carrier
                                  (decomposition_group(k,l) (h:A->B) (a p))) /\
                         y = group_pow (FST (group_cohomology
                                             (decomposition_group(k,l) (h:A->B)
                                              (a p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) m) /\
            (!i j. group_zpow
             (FST (group_cohomology (decomposition_group(k,l) (h:A->B) (a p))
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                              (a p))),\n x. group_zpow
                    (unit_group (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) i =
                   group_zpow (FST (group_cohomology
                                    (decomposition_group(k,l) (h:A->B) (a p))
                                    (unit_group
                                     (fraction_ring(adic_completion_ring
                                                    (ring_of_integers
                                                     (l:B ring)) (a p))),\n
                                     x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) j <=>
                   (i == j) (mod &(CARD(group_carrier
                                        (decomposition_group(k,l) (h:A->B)
                                         (a p)))))) /\
            group_homomorphism
             (FST(group_cohomology (galois_group(k,l) (h:A->B))
                  (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)
                  (adele_transport (l:B ring,l)) 2),
              FST (group_cohomology (decomposition_group(k,l) (h:A->B) (a p))
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                              (a p))),\n x. group_zpow
                    (unit_group (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2))
             (\x. (group_compatible_cohomology_map
                   (decomposition_group(k,l) (h:A->B) (a p))
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                              (a p))),\n x. group_zpow
                    (unit_group (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x)) /\
            CARD(group_carrier (decomposition_group(k,l) (h:A->B) (a p)))
              divides CARD(group_carrier (galois_group(k,l) (h:A->B))) /\
            ~(CARD(group_carrier
                   (decomposition_group(k,l) (h:A->B) (a p))) = 0)`
  (LABEL_TAC "cyc") THENL
   [X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "loc" (LABEL_TAC "lp" o C MP
      (CONJ (ASSUME `prime_ideal (ring_of_integers k) (p:A->bool)`)
            (ASSUME `~((p:A->bool) = {ring_0 k})`)) o SPEC `p:A->bool`) THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p) /\
      IMAGE (h:A->B) p SUBSET a p`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `(a:(A->bool)->(B->bool)) p`]
                     NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "gen" (MP_TAC o SPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
      `(a:(A->bool)->(B->bool)) p`;
      `(c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring) p`;
      `(ph:(A->bool)-> ((num->B->bool)# (num->B->bool)->bool)->
     ((num->B->bool)#(num->B->bool)->bool)#num) p`;
      `(u:(A->bool)->((num->B->B)-> (num->B->bool)#
                      (num->B->bool)->bool)->bool) p`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `(a:(A->bool)->(B->bool)) p`; `2`]
                       LOCAL_COORDINATE_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o
                 MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      REWRITE_TAC[ETA_AX];
      CONJ_TAC THENL
       [MATCH_MP_TAC LAGRANGE_THEOREM THEN
        ASM_REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
        SUBGOAL_THEN `FINITE(group_carrier
                             (decomposition_group(k,l) (h:A->B)
                              ((a:(A->bool)->(B->bool)) p)))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
          `group_carrier (galois_group(k,l) (h:A->B))` THEN
          ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[DECOMPOSITION_GROUP; SUBSET; IN_ELIM_THM] THEN
            SIMP_TAC[];
          ASM_SIMP_TAC[CARD_EQ_0] THEN
          REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[GROUP_ID]]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:(A->bool)->(B->bool)`;
                 `2`] IDELES_LOCAL_COORDINATES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
    THEN
  DISCH_THEN(LABEL_TAC "fin" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `?ex. !x p. x IN
    group_carrier(FST(group_cohomology (galois_group(k,l) (h:A->B))
                      (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                       (unit_group(adele_ring l)) x n)
                      (adele_transport (l:B ring,l)) 2)) /\
               p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                     ~(p = {ring_0 k})}
               ==> ex x p < CARD(group_carrier
                                 (decomposition_group(k,l) (h:A->B)
                                  ((a:(A->bool)->(B->bool)) p))) /\
                   (group_compatible_cohomology_map
                    (decomposition_group(k,l) (h:A->B) (a p))
                    (unit_group (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               (a p))),\n x. group_zpow
                     (unit_group (fraction_ring(adic_completion_ring
                                                (ring_of_integers (l:B ring))
                                                (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                   group_pow (FST (group_cohomology
                                   (decomposition_group(k,l) (h:A->B) (a p))
                                   (unit_group
                                    (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (a p))),\n x. group_zpow
                                    (unit_group
                                     (fraction_ring(adic_completion_ring
                                                    (ring_of_integers
                                                     (l:B ring)) (a p)))) x n)
                                   (\f y. adic_completion_field_hom
                                    (ring_of_integers (l:B ring),
                                     ring_of_integers l) f (a p) (a p) y) 2))
                    ((u:(A->bool)->((num->B->B)-> (num->B->bool)#
                                    (num->B->bool)->bool)->bool) p) (ex x p)`
  (X_CHOOSE_THEN `ex:(((num->B->B)-> ((B->complex)->complex)#
                       ((B->bool)->(num->B->bool)#
                        (num->B->bool)->bool))->bool)->(A->bool)->num`
     (LABEL_TAC "ex")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    MAP_EVERY X_GEN_TAC
      [`x:((num->B->B)-> ((B->complex)->complex)#
           ((B->bool)->(num->B->bool)# (num->B->bool)->bool))->bool`;
       `p:A->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "cyc" (STRIP_ASSUME_TAC o C MP
                    (ASSUME `(p:A->bool) IN
                             {p | prime_ideal (ring_of_integers (k:A ring)) p
                               /\
                              ~(p = {ring_0 k})}`) o
                    SPEC `p:A->bool`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism")) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC
               `x:((num->B->B)-> ((B->complex)->complex)#
                   ((B->bool)->(num->B->bool)# (num->B->bool)->bool))->bool` o
               CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the kernel: the reciprocity sum vanishes on H^2(G, l^x) *)
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(group_cohomology (galois_group(k,l) (h:A->B))
                               (unit_group(adele_ring (l:B ring)),\n
                                x. group_zpow (unit_group(adele_ring l)) x n)
                               (adele_transport (l:B ring,l)) 2)) /\
        group_cohomology_map (galois_group(k,l) (h:A->B))
          (quotient_module
           (unit_group(adele_ring (l:B ring)),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring)))
          (group_quotient_module_action
           (unit_group(adele_ring (l:B ring)),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring))
           (adele_transport (l:B ring,l))) 2
          (right_coset (unit_group(adele_ring (l:B ring)))
           (principal_ideles l)) x =
        group_id(FST(group_cohomology (galois_group(k,l) (h:A->B))
                     (quotient_module
                      (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                       (unit_group(adele_ring l)) x n)
                      (principal_ideles (l:B ring)))
                     (group_quotient_module_action
                      (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                       (unit_group(adele_ring l)) x n)
                      (principal_ideles (l:B ring))
                      (adele_transport (l:B ring,l))) 2))
        ==> (lam:(((num->B->B)-> ((B->complex)->complex)#
                   ((B->bool)->(num->B->bool)#
                    (num->B->bool)->bool))->bool)->int) x = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((num->B->B)-> ((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)# (num->B->bool)->bool))->bool`
                    THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `2`;
                   `x:((num->B->B)-> ((B->complex)->complex)#
                       ((B->bool)->(num->B->bool)#
                        (num->B->bool)->bool))->bool`]
      IDELE_COHOMOLOGY_UNITS_EXACT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:((num->B->B)->B)->bool` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC
     `t0 = {p | p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                      ~(p = {ring_0 k})} /\
                ~((group_compatible_cohomology_map
                   (decomposition_group(k,l) (h:A->B)
                    ((a:(A->bool)->(B->bool)) p))
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                              ((a:(A->bool)->(B->bool)) p))),\n
                    x. group_zpow (unit_group
                                   (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  ((a:(A->bool)->(B->bool))
                                                   p)))) x n)
                   (\f y. adic_completion_field_hom
                    (ring_of_integers (l:B ring),ring_of_integers l) f
                    ((a:(A->bool)->(B->bool)) p)
                    ((a:(A->bool)->(B->bool)) p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y
                            ((a:(A->bool)->(B->bool)) p))
                (x:((num->B->B)-> ((B->complex)->complex)#
                    ((B->bool)->(num->B->bool)# (num->B->bool)->bool))->bool))
                      =
                  group_id(FST (group_cohomology
                                (decomposition_group(k,l) (h:A->B) (a p))
                                (unit_group (fraction_ring(adic_completion_ring
                                                           (ring_of_integers
                                                            (l:B ring)) (a
                                                              p))),
                                 \n x. group_zpow
                                 (unit_group
                                   (fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                             (l:B ring))
                                                            (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)))}` THEN
    SUBGOAL_THEN `FINITE(t0:(A->bool)->bool) /\ t0 SUBSET
                  {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                   ~(p = {ring_0 k})}`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "t0" THEN CONJ_TAC THENL
       [USE_THEN "fin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!p. p IN t0
           ==> (group_compatible_cohomology_map
                (decomposition_group(k,l) (h:A->B) ((a:(A->bool)->(B->bool))
                  p))
                (unit_group (fraction_ring(adic_completion_ring
                                           (ring_of_integers (l:B ring))
                                           ((a:(A->bool)->(B->bool)) p))),\n
                 x. group_zpow (unit_group
                                (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               ((a:(A->bool)->(B->bool)) p))))
                                                 x
                 n) (\f y. adic_completion_field_hom
                     (ring_of_integers (l:B ring),ring_of_integers l) f
                     ((a:(A->bool)->(B->bool)) p)
                     ((a:(A->bool)->(B->bool)) p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y
                            ((a:(A->bool)->(B->bool)) p))
                (x:((num->B->B)-> ((B->complex)->complex)#
                    ((B->bool)->(num->B->bool)# (num->B->bool)->bool))->bool))
                      =
               group_zpow (FST (group_cohomology
                                (decomposition_group(k,l) (h:A->B) (a p))
                                (unit_group (fraction_ring(adic_completion_ring
                                                           (ring_of_integers
                                                            (l:B ring)) (a
                                                              p))),
                                 \n x. group_zpow
                                 (unit_group
                                   (fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                             (l:B ring))
                                                            (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2))
                ((u:(A->bool)->((num->B->B)-> (num->B->bool)#
                                (num->B->bool)->bool)->bool) p)
                (&((ex:(((num->B->B)-> ((B->complex)->complex)#
                         ((B->bool)->(num->B->bool)#
                          (num->B->bool)->bool))->bool)->(A->bool)->num) x
                   p))) /\
      (!p. p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                 ~(p = {ring_0 k})} /\ ~(p IN t0)
           ==> (group_compatible_cohomology_map
                (decomposition_group(k,l) (h:A->B) (a p))
                (unit_group (fraction_ring(adic_completion_ring
                                           (ring_of_integers (l:B ring))
                                           (a p))),\n x. group_zpow
                 (unit_group (fraction_ring(adic_completion_ring
                                            (ring_of_integers (l:B ring))
                                            (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                group_id(FST (group_cohomology
                              (decomposition_group(k,l) (h:A->B) (a p))
                              (unit_group (fraction_ring(adic_completion_ring
                                                         (ring_of_integers
                                                          (l:B ring)) (a
                                                            p))),\n
                               x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
        REWRITE_TAC[GROUP_ZPOW_POW] THEN
        USE_THEN "ex" (MP_TAC o SPECL
          [`x:((num->B->B)-> ((B->complex)->complex)#
               ((B->bool)->(num->B->bool)# (num->B->bool)->bool))->bool`;
           `p:A->bool`]) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(p:A->bool) IN t0` THEN EXPAND_TAC "t0" THEN
        SIMP_TAC[IN_ELIM_THM];
        EXPAND_TAC "t0" THEN REWRITE_TAC[IN_ELIM_THM] THEN SMT_TAC[]];
      ALL_TAC] THEN
    USE_THEN "lamf" (MP_TAC o SPECL
     [`x:((num->B->B)-> ((B->complex)->complex)#
          ((B->bool)->(num->B->bool)# (num->B->bool)->bool))->bool`;
      `t0:(A->bool)->bool`;
      `\p. &((ex:(((num->B->B)-> ((B->complex)->complex)#
                   ((B->bool)->(num->B->bool)#
                    (num->B->bool)->bool))->bool)->(A->bool)->num) x
             p):int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "f26" (MP_TAC o SPECL
     [`c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring`;
      `ph:(A->bool)-> ((num->B->bool)# (num->B->bool)->bool)->
     ((num->B->bool)#(num->B->bool)->bool)#num`;
      `u:(A->bool)->((num->B->B)-> (num->B->bool)#
                     (num->B->bool)->bool)->bool`]) THEN
    ANTS_TAC THENL [USE_THEN "loc" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`y:((num->B->B)->B)->bool`; `t0:(A->bool)->bool`;
      `\p. &((ex:(((num->B->B)-> ((B->complex)->complex)#
                   ((B->bool)->(num->B->bool)#
                    (num->B->bool)->bool))->bool)->(A->bool)->num) x
             p):int`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN {P | prime_ideal (ring_of_integers (l:B ring)) P /\
              ~(P = {ring_0 l})}
        ==> group_carrier(decomposition_group(k,l) (h:A->B) Q) subgroup_of
            (galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `!Q. Q IN {P | prime_ideal (ring_of_integers (l:B ring)) P /\
              ~(P = {ring_0 l})}
        ==> ?x. x IN group_carrier(FST(group_cohomology
                                       (galois_group(k,l) (h:A->B))
                                       (unit_group(adele_ring (l:B ring)),\n
                                        x. group_zpow (unit_group(adele_ring
                                          l))
                                        x n) (adele_transport
                                              (l:B ring,l)) 2)) /\
                (lam:(((num->B->B)-> ((B->complex)->complex)#
                       ((B->bool)->(num->B->bool)#
                        (num->B->bool)->bool))->bool)->int) x =
                &(CARD(group_carrier (galois_group(k,l) (h:A->B))) DIV
                  CARD(group_carrier(decomposition_group(k,l) (h:A->B) Q))) rem
                &(CARD(group_carrier (galois_group(k,l) (h:A->B))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
      FINITE_ADELE_BASECHANGE_LOCAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `p = {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN Q}` THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `p:A->bool` (ASSUME
     `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p) /\
              IMAGE (h:A->B) p SUBSET a p`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `(a:(A->bool)->(B->bool)) p`; `Q:B->bool`]
      NUMBER_FIELD_DECOMPOSITION_GROUP_CARD_ABOVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IDELE_COHOMOLOGY_LOCAL_SUM_VALUE THEN
    EXISTS_TAC `u:(A->bool)->((num->B->B)-> (num->B->bool)#
                              (num->B->bool)->bool)->bool` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "cyc" (MP_TAC o REWRITE_RULE[IN_ELIM_THM] o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(group_cohomology (galois_group(k,l) (h:A->B))
         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
          (unit_group(adele_ring l)) x n) (adele_transport (l:B ring,l)) 2)`;
    `FST(group_cohomology (galois_group(k,l) (h:A->B))
         (quotient_module
          (unit_group(adele_ring (l:B ring)),\n x. group_zpow
           (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring)))
         (group_quotient_module_action
          (unit_group(adele_ring (l:B ring)),\n x. group_zpow
           (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring))
          (adele_transport (l:B ring,l))) 2)`; `(galois_group(k,l) (h:A->B))`;
    `group_cohomology_map (galois_group(k,l) (h:A->B))
     (quotient_module
      (unit_group(adele_ring (l:B ring)),\n x. group_zpow
       (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring)))
     (group_quotient_module_action
      (unit_group(adele_ring (l:B ring)),\n x. group_zpow
       (unit_group(adele_ring l)) x n) (principal_ideles (l:B ring))
      (adele_transport (l:B ring,l))) 2
     (right_coset (unit_group(adele_ring (l:B ring))) (principal_ideles l))`;
    `lam:(((num->B->B)-> ((B->complex)->complex)#
           ((B->bool)->(num->B->bool)# (num->B->bool)->bool))->bool)->int`;
    `\Q:B->bool. group_carrier(decomposition_group(k,l) (h:A->B) Q)`;
    `{P | prime_ideal (ring_of_integers (l:B ring)) P /\ ~(P = {ring_0 l})}`]
      CYCLIC_INVARIANT_MAP_ABSTRACT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `iv:(((num->B->B)-> ((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)#
                   (num->B->bool)->bool)->bool)->bool)->int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ivp")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`x:((num->B->B)-> ((B->complex)->complex)#
        ((B->bool)->(num->B->bool)# (num->B->bool)->bool))->bool`;
    `t:(A->bool)->bool`; `nn:(A->bool)->int`] THEN
  STRIP_TAC THEN
  USE_THEN "ivp" (fun th ->
                  REWRITE_TAC[MP (SPEC
                                  `x:((num->B->B)-> ((B->complex)->complex)#
                                      ((B->bool)->(num->B->bool)#
                                       (num->B->bool)->bool))->bool` th)
    (ASSUME `(x:((num->B->B)-> ((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)# (num->B->bool)->bool))->bool) IN
             group_carrier(FST(group_cohomology (galois_group(k,l) (h:A->B))
                               (unit_group(adele_ring (l:B ring)),\n
                                x. group_zpow (unit_group(adele_ring l)) x n)
                               (adele_transport (l:B ring,l)) 2))`)]) THEN
  USE_THEN "lamf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local sum vanishes on the global classes, from local reciprocity for  *)
(* carry classes and the product formula; the reduction to an Artin map.     *)
(* ------------------------------------------------------------------------- *)

let IDELE_COHOMOLOGY_UNITS_LOCAL_SUM_ZERO = prove
 (`!k:A ring l:B ring h (a:(A->bool)->(B->bool))
   (art:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) s
    (c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring) phi u.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
          ODD(CARD(group_carrier (galois_group(k,l) (h:A->B)))) /\
        s IN group_carrier (galois_group(k,l) (h:A->B)) /\ subgroup_generated
          (galois_group(k,l) (h:A->B)) {s} = (galois_group(k,l) (h:A->B)) /\
        group_homomorphism(unit_group(adele_ring k),
                           (galois_group(k,l) (h:A->B))) art /\
        (!x. x IN principal_ideles k ==> art x = group_id
         (galois_group(k,l) (h:A->B))) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S x) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
               p SUBSET a p) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                  prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
                    p SUBSET (a p) /\
                  algebraically_closed_field (c p) /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) (a
                                                     p))),
                                    (c p)) (phi p) /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) p)),
                                      (c p)) ((phi p) o
                                              (adic_completion_field_hom
                                               (ring_of_integers k,
                                                ring_of_integers l) h
                                               p (a p))) /\
                  (u p) IN group_carrier(FST(group_cohomology
                                             (decomposition_group(k,l) h (a p))
                                             (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p))),\n x.
                                      group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p)))) x n) (\f y.
                                      adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                      (a p) (a p) y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) p)),(c
                                                   p))
                     ((phi p) o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers l) h p
                                 (a p))))
                    (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier (c p) /\
                                ring_pow (c p) x
                                  ((CARD(ring_carrier(quotient_ring
                                                      (ring_of_integers k) p)))
                                   EXP CARD(group_carrier
                                            (decomposition_group(k,l) h
                                             (a p))) - 1) =
                                ring_1 (c p)
                                ==> g x = ring_pow (c p) x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     p)))) /\
                         t IN p /\
                         ideal_valuation (ring_of_integers k) p
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p)))) (unit_group
                             (c p),\n x. group_zpow (unit_group (c p)) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,l) h (a p)) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers l) (a p)))
                          ==> (phi p)(adic_completion_field_hom
                                   (ring_of_integers l,ring_of_integers l) f
                                     (a p) (a p) y) =
                              g((phi p) y)) (phi p) (u p) =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                           (group_carrier(galois_group((subfield_generated (c
                             p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))
                         (unit_group (c p),\n x. group_zpow (unit_group (c p))
                           x
                          n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) s
                ((phi p)((adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p))
                         (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) p) a}
                (adic_completion_ring_map (ring_of_integers k) p t)))))))) /\
        (!b p m. b IN ring_carrier k /\ ~(b = ring_0 k) /\ p IN
         {p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})} /\
                 (group_compatible_cohomology_map
                  (decomposition_group(k,l) (h:A->B) (a p))
                  (unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring))
                                             (a p))),\n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                              (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p))
                (group_cohomology_map (galois_group(k,l) (h:A->B))
                 (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                  (unit_group(adele_ring l)) x n) (adele_transport (l:B
                    ring,l))
                 2 (adele_map l) (right_coset
                                  (subgroup_generated
                                   (FST(group_cochains
                                        (galois_group(k,l) (h:A->B))
                                        (unit_group (l:B ring),\n x. group_zpow
                                         (unit_group l) x n) 2))
                   (group_cocycles (galois_group(k,l) (h:A->B))
                    (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                    (\f:B->B y. f y) 2))
                  (group_coboundaries (galois_group(k,l) (h:A->B))
                   (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                   (\f:B->B y. f y) 2)
                  (group_carry_cocycle (galois_group(k,l) (h:A->B))
                   (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                     s
                   ((h:A->B) b))))) =
                 group_zpow (FST (group_cohomology
                                  (decomposition_group(k,l) (h:A->B) (a p))
                                  (unit_group
                                   (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (a p))),\n x. group_zpow
                                   (unit_group
                                    (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) m
                 ==> art (ring_1(infinite_adele_ring k),
              RESTRICTION {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                           ~(p = {ring_0 k})}
               (\Q. if Q = p then SND(adele_map k b) p
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q)))) =
                                                group_zpow (galois_group(k,l)
                                                            (h:A->B)) s
                                                (&(CARD(group_carrier
                                                        (galois_group(k,l)
                                                         (h:A->B))) DIV
                                                   CARD(group_carrier
                                                        (decomposition_group(k,
                                                                             l)
                                                         (h:A->B) (a p)))) *
                                                           m))
        ==> !y t nn.
              y IN group_carrier
                    (FST(group_cohomology (galois_group(k,l) (h:A->B))
                         (unit_group (l:B ring),\n x. group_zpow (unit_group l)
                          x n) (\f:B->B y. f y) 2)) /\
              FINITE t /\ t SUBSET
                {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                 ~(p = {ring_0 k})} /\
              (!p. p IN t
                   ==> (group_compatible_cohomology_map
                        (decomposition_group(k,l) (h:A->B) (a p))
                        (unit_group (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (a p))),\n x. group_zpow
                         (unit_group (fraction_ring(adic_completion_ring
                                                    (ring_of_integers
                                                     (l:B ring)) (a p)))) x n)
                        (\f y. adic_completion_field_hom
                         (ring_of_integers (l:B ring),ring_of_integers l) f
                         (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p))
                (group_cohomology_map (galois_group(k,l) (h:A->B))
                 (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                  (unit_group(adele_ring l)) x n) (adele_transport (l:B
                    ring,l))
                 2 (adele_map l) y)) =
                       group_zpow (FST (group_cohomology
                                        (decomposition_group(k,l) (h:A->B)
                                         (a p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) (nn p)) /\
              (!p. p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                         ~(p = {ring_0 k})} /\ ~(p IN t)
                   ==> (group_compatible_cohomology_map
                        (decomposition_group(k,l) (h:A->B) (a p))
                        (unit_group (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (a p))),\n x. group_zpow
                         (unit_group (fraction_ring(adic_completion_ring
                                                    (ring_of_integers
                                                     (l:B ring)) (a p)))) x n)
                        (\f y. adic_completion_field_hom
                         (ring_of_integers (l:B ring),ring_of_integers l) f
                         (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p))
                (group_cohomology_map (galois_group(k,l) (h:A->B))
                 (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                  (unit_group(adele_ring l)) x n) (adele_transport (l:B
                    ring,l))
                 2 (adele_map l) y)) =
                       group_id(FST (group_cohomology
                                     (decomposition_group(k,l) (h:A->B) (a p))
                                     (unit_group
                                      (fraction_ring(adic_completion_ring
                                                     (ring_of_integers
                                                      (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)))
              ==> isum t (\p. &(CARD(group_carrier (galois_group(k,l)
                (h:A->B)))
                                DIV CARD(group_carrier
                                         (decomposition_group(k,l) (h:A->B)
                                          (a p)))) * nn p) rem
                &(CARD(group_carrier (galois_group(k,l) (h:A->B)))) = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(LABEL_TAC "f27" o check (fun th ->
    can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "group_carry_cocycle"))
                      (concl th))) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier (galois_group(k,l) (h:A->B)))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order (galois_group(k,l) (h:A->B)) s =
                CARD(group_carrier (galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(galois_group(k,l) (h:A->B))`; `s:B->B`]
           SUBGROUP_GENERATED_ELEMENT_ORDER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN REWRITE_TAC[cyclic_group] THEN
    EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`y:((num->B->B)->B)->bool`; `t:(A->bool)->bool`; `nn:(A->bool)->int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ct")
     (LABEL_TAC "co"))))) THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                 `(unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)`;
                 `\f:B->B y:B. f y`; `s:B->B`;
                 `y:((num->B->B)->B)->bool`]
                   GROUP_COHOMOLOGY_2_CYCLIC_CARRY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP]; ALL_TAC]
    THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B` (CONJUNCTS_THEN2 MP_TAC SUBST_ALL_TAC)) THEN
  REWRITE_TAC[group_invariants; IN_ELIM_THM; UNIT_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?b. b IN ring_carrier k /\ ~(b = ring_0 k) /\ (h:A->B) b = m`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_FIXED_FIELD) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `m:B` o MATCH_MP (SET_RULE
     `(s:B->bool) = IMAGE (f:A->B) t ==> !x. x IN s ==> ?y. y IN t /\ f
      y = x`)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_FIXED_FIELD] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_unit l (m:B)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `m:B`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_UNIT_0] THEN ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN t ==> art (ring_1(infinite_adele_ring k),
              RESTRICTION {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                           ~(p = {ring_0 k})}
               (\Q. if Q = p then SND(adele_map k b) p
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q)))) =
                                                group_zpow (galois_group(k,l)
                                                            (h:A->B)) s
                                                (&(CARD(group_carrier
                                                        (galois_group(k,l)
                                                         (h:A->B))) DIV
                                                   CARD(group_carrier
                                                        (decomposition_group(k,
                                                                             l)
                                                         (h:A->B) (a p)))) *
                                                 (nn:(A->bool)->int) p)`
  (LABEL_TAC "st") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "f27" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(t:(A->bool)->bool) SUBSET
                   {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                    ~(p = {ring_0 k})}` THEN
      UNDISCH_TAC `(p:A->bool) IN t` THEN REWRITE_TAC[SUBSET] THEN MESON_TAC[];
      USE_THEN "ct" (fun th -> ACCEPT_TAC(MP (SPEC `p:A->bool` th)
        (ASSUME `(p:A->bool) IN t`)))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
              ~(p = {ring_0 k})} /\ ~(p IN t) ==> art
    (ring_1(infinite_adele_ring k),
              RESTRICTION {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                           ~(p = {ring_0 k})}
               (\Q. if Q = p then SND(adele_map k b) p
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q)))) =
                                                group_id (galois_group(k,
                                                                       l)
                                                          (h:A->B))`
  (LABEL_TAC "so") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
      `group_zpow (galois_group(k,l) (h:A->B)) s
       (&(CARD(group_carrier (galois_group(k,l) (h:A->B))) DIV
          CARD(group_carrier
               (decomposition_group(k,l) (h:A->B)
                ((a:(A->bool)->(B->bool)) (p:A->bool))))) * &0)` THEN
    CONJ_TAC THENL
     [USE_THEN "f27" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ZPOW_0] THEN
      USE_THEN "co" (fun th -> ACCEPT_TAC(MP (SPEC `p:A->bool` th)
        (ASSUME `(p:A->bool) IN
                 {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                  ~(p = {ring_0 k})} /\ ~(p IN t)`)));
      REWRITE_TAC[INT_MUL_RZERO; GROUP_ZPOW_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `art:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
                 `b:A`]
    IDELIC_ARTIN_MAP_PRINCIPAL_LOCAL_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`(galois_group(k,l) (h:A->B))`;
                 `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
                   ~(p = {ring_0 k})}`; `t:(A->bool)->bool`;
                 `\P. (art:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
                  (ring_1(infinite_adele_ring k),
              RESTRICTION {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                           ~(p = {ring_0 k})}
               (\Q. if Q = P then SND(adele_map k b) P
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q))))`]
                                                GROUP_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; USE_THEN "so" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`(galois_group(k,l) (h:A->B))`; `t:(A->bool)->bool`;
                 `\P. (art:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
                  (ring_1(infinite_adele_ring k),
              RESTRICTION {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                           ~(p = {ring_0 k})}
               (\Q. if Q = P then SND(adele_map k b) P
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q))))`;
                 `\p. group_zpow (galois_group(k,l) (h:A->B)) s
                  (&(CARD(group_carrier (galois_group(k,l) (h:A->B))) DIV
                     CARD(group_carrier
                          (decomposition_group(k,l) (h:A->B) (a p)))) *
                   (nn:(A->bool)->int) p)`]
    GROUP_SUM_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN USE_THEN "st" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`(galois_group(k,l) (h:A->B))`; `s:B->B`;
                 `\p. &(CARD(group_carrier (galois_group(k,l) (h:A->B))) DIV
                        CARD(group_carrier
                             (decomposition_group(k,l) (h:A->B) (a p)))) *
                  (nn:(A->bool)->int) p`;
                 `t:(A->bool)->bool`] GROUP_SUM_ZPOW_EXPONENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW_EQ_ID; INT_REM_EQ_0]);;

let IDELE_CLASS_INVARIANT_CYCLIC_OF_ARTIN_MAP = prove
 (`!k:A ring l:B ring h (a:(A->bool)->(B->bool)).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group (galois_group(k,l) (h:A->B)) /\
        ODD(CARD(group_carrier (galois_group(k,l) (h:A->B)))) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
               p SUBSET a p) /\
        (?(art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) s.
           s IN group_carrier (galois_group(k,l) (h:A->B)) /\
             subgroup_generated
             (galois_group(k,l) (h:A->B)) {s} = (galois_group(k,l) (h:A->B)) /\
           group_homomorphism(unit_group(adele_ring k),
                              (galois_group(k,l) (h:A->B))) art /\
           (!x. x IN principal_ideles k ==> art x = group_id
            (galois_group(k,l) (h:A->B))) /\
           (?S m0.
              FINITE S /\
              (!P. P IN S
                   ==> prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})) /\
              (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                     ~(P IN S) /\
                     prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                     ==> group_carrier(inertia_group(k,l) h
                                        (ring_of_integers l) Q) = {I}) /\
              ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
              (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   m0 SUBSET P
                   ==> P IN S) /\
              !x. idele_adjuster k m0 x (ring_1 k)
                  ==> art x = idele_frobenius_outside (k,l) h S x) /\
           !(c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring) phi
             u.
             (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                  ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                    /\
                  prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
                    p SUBSET (a p) /\
                  algebraically_closed_field (c p) /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) (a
                                                     p))),
                                    (c p)) (phi p) /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) p)),
                                      (c p)) ((phi p) o
                                              (adic_completion_field_hom
                                               (ring_of_integers k,
                                                ring_of_integers l) h
                                               p (a p))) /\
                  (u p) IN group_carrier(FST(group_cohomology
                                             (decomposition_group(k,l) h (a p))
                                             (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p))),\n x.
                                      group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p)))) x n) (\f y.
                                      adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                      (a p) (a p) y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) p)),(c
                                                   p))
                     ((phi p) o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers l) h p
                                 (a p))))
                    (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier (c p) /\
                                ring_pow (c p) x
                                  ((CARD(ring_carrier(quotient_ring
                                                      (ring_of_integers k) p)))
                                   EXP CARD(group_carrier
                                            (decomposition_group(k,l) h
                                             (a p))) - 1) =
                                ring_1 (c p)
                                ==> g x = ring_pow (c p) x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     p)))) /\
                         t IN p /\
                         ideal_valuation (ring_of_integers k) p
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p)))) (unit_group
                             (c p),\n x. group_zpow (unit_group (c p)) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,l) h (a p)) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers l) (a p)))
                          ==> (phi p)(adic_completion_field_hom
                                   (ring_of_integers l,ring_of_integers l) f
                                     (a p) (a p) y) =
                              g((phi p) y)) (phi p) (u p) =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                           (group_carrier(galois_group((subfield_generated (c
                             p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))
                         (unit_group (c p),\n x. group_zpow (unit_group (c p))
                           x
                          n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) s
                ((phi p)((adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p))
                         (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) p) a}
                (adic_completion_ring_map (ring_of_integers k) p t))))))))
             ==> !b p m. b IN ring_carrier k /\ ~(b = ring_0 k) /\ p IN
               {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                ~(p = {ring_0 k})} /\
                         (group_compatible_cohomology_map
                          (decomposition_group(k,l) (h:A->B) (a p))
                          (unit_group (fraction_ring(adic_completion_ring
                                                     (ring_of_integers
                                                      (l:B ring)) (a p))),\n
                           x. group_zpow (unit_group
                                          (fraction_ring(adic_completion_ring
                                                         (ring_of_integers
                                                          (l:B ring)) (a p))))
                                                            x
                           n) (\f y. adic_completion_field_hom
                               (ring_of_integers (l:B ring),ring_of_integers l)
                               f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p))
                (group_cohomology_map (galois_group(k,l) (h:A->B))
                 (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                  (unit_group(adele_ring l)) x n) (adele_transport (l:B
                    ring,l))
                 2 (adele_map l) (right_coset
                                  (subgroup_generated
                                   (FST(group_cochains
                                        (galois_group(k,l) (h:A->B))
                                        (unit_group (l:B ring),\n x. group_zpow
                                         (unit_group l) x n) 2))
                   (group_cocycles (galois_group(k,l) (h:A->B))
                    (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                    (\f:B->B y. f y) 2))
                  (group_coboundaries (galois_group(k,l) (h:A->B))
                   (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                   (\f:B->B y. f y) 2)
                  (group_carry_cocycle (galois_group(k,l) (h:A->B))
                   (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                     s
                   ((h:A->B) b))))) =
                         group_zpow (FST (group_cohomology
                                          (decomposition_group(k,l) (h:A->B)
                                           (a p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) m
                         ==> art (ring_1(infinite_adele_ring k),
              RESTRICTION {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                           ~(p = {ring_0 k})}
               (\Q. if Q = p then SND(adele_map k b) p
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q)))) =
                             group_zpow (galois_group(k,l) (h:A->B)) s
                               (&(CARD(group_carrier
                                       (galois_group(k,l) (h:A->B))) DIV
                                  CARD(group_carrier
                                       (decomposition_group(k,l) (h:A->B)
                                        (a p)))) * m))
        ==> ?(c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring) phi
          u iv.
              (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                   ==> prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\
                  prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
                    p SUBSET (a p) /\
                  algebraically_closed_field (c p) /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) (a
                                                     p))),
                                    (c p)) (phi p) /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) p)),
                                      (c p)) ((phi p) o
                                              (adic_completion_field_hom
                                               (ring_of_integers k,
                                                ring_of_integers l) h
                                               p (a p))) /\
                  (u p) IN group_carrier(FST(group_cohomology
                                             (decomposition_group(k,l) h (a p))
                                             (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p))),\n x.
                                      group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p)))) x n) (\f y.
                                      adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                      (a p) (a p) y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) p)),(c
                                                   p))
                     ((phi p) o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers l) h p
                                 (a p))))
                    (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier (c p) /\
                                ring_pow (c p) x
                                  ((CARD(ring_carrier(quotient_ring
                                                      (ring_of_integers k) p)))
                                   EXP CARD(group_carrier
                                            (decomposition_group(k,l) h
                                             (a p))) - 1) =
                                ring_1 (c p)
                                ==> g x = ring_pow (c p) x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     p)))) /\
                         t IN p /\
                         ideal_valuation (ring_of_integers k) p
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p)))) (unit_group
                             (c p),\n x. group_zpow (unit_group (c p)) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,l) h (a p)) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers l) (a p)))
                          ==> (phi p)(adic_completion_field_hom
                                   (ring_of_integers l,ring_of_integers l) f
                                     (a p) (a p) y) =
                              g((phi p) y)) (phi p) (u p) =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                           (group_carrier(galois_group((subfield_generated (c
                             p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))
                         (unit_group (c p),\n x. group_zpow (unit_group (c p))
                           x
                          n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) s
                ((phi p)((adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p))
                         (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) p) a}
                (adic_completion_ring_map (ring_of_integers k) p t)))))))) /\
              group_isomorphism
               (FST(group_cohomology (galois_group(k,l) (h:A->B))
                    (quotient_module
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring l)) x n)
                     (principal_ideles (l:B ring)))
                    (group_quotient_module_action
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring l)) x n)
                     (principal_ideles (l:B ring))
                     (adele_transport (l:B ring,l))) 2),
                integer_mod_group
                  (CARD(group_carrier (galois_group(k,l) (h:A->B))))) iv /\
              !x t nn.
                 x IN group_carrier(FST(group_cohomology
                                        (galois_group(k,l) (h:A->B))
                                        (unit_group(adele_ring (l:B ring)),\n
                                         x. group_zpow (unit_group(adele_ring
                                                                   l)) x n)
                                        (adele_transport (l:B ring,l)) 2)) /\
                 FINITE t /\ t SUBSET
                   {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                    ~(p = {ring_0 k})} /\
                 (!p. p IN t
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                          group_zpow (FST (group_cohomology
                                           (decomposition_group(k,l) (h:A->B)
                                            (a p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) (nn p)) /\
                 (!p. p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                            ~(p = {ring_0 k})} /\ ~(p IN t)
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                group_id(FST (group_cohomology
                              (decomposition_group(k,l) (h:A->B) (a p))
                              (unit_group (fraction_ring(adic_completion_ring
                                                         (ring_of_integers
                                                          (l:B ring)) (a
                                                            p))),\n
                               x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)))
                 ==> iv(group_cohomology_map (galois_group(k,l) (h:A->B))
                        (quotient_module
                         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                          (unit_group(adele_ring l)) x n)
                         (principal_ideles (l:B ring)))
                        (group_quotient_module_action
                         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                          (unit_group(adele_ring l)) x n)
                         (principal_ideles (l:B ring))
                         (adele_transport (l:B ring,l))) 2
                        (right_coset (unit_group(adele_ring (l:B ring)))
                         (principal_ideles l)) x) =
                     isum t (\p. &(CARD(group_carrier
                                        (galois_group(k,l) (h:A->B))) DIV
                                   CARD(group_carrier
                                        (decomposition_group(k,l) (h:A->B)
                                         (a p)))) * nn p) rem
                     &(CARD(group_carrier (galois_group(k,l) (h:A->B))))`,
  ASSUME_TAC IDELE_CLASS_INVARIANT_CYCLIC_OF_LOCAL_SUM_ZERO THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN
                `art:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`
   (X_CHOOSE_THEN `s:B->B` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) o
   check (is_exists o concl)) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "integer_mod_group")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring`;
    `ph:(A->bool)-> ((num->B->bool)# (num->B->bool)->bool)->
     ((num->B->bool)#(num->B->bool)->bool)#num`;
    `u:(A->bool)->((num->B->B)-> (num->B->bool)#
                   (num->B->bool)->bool)->bool`] THEN
  DISCH_TAC THEN MATCH_MP_TAC IDELE_COHOMOLOGY_UNITS_LOCAL_SUM_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`art:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`; `s:B->B`;
    `c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring`;
    `ph:(A->bool)-> ((num->B->bool)# (num->B->bool)->bool)->
     ((num->B->bool)#(num->B->bool)->bool)#num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "group_carry_cocycle"))
                      (concl th))) THEN
  MAP_EVERY EXISTS_TAC
   [`c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring`;
    `ph:(A->bool)-> ((num->B->bool)# (num->B->bool)->bool)->
     ((num->B->bool)#(num->B->bool)->bool)#num`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Local reciprocity for the carry classes: the coordinate of a carry class, *)
(* an unramified cyclotomic enlargement, the exponent comparison.            *)
(* ------------------------------------------------------------------------- *)

let IDELE_COHOMOLOGY_CARRY_COORDINATE = prove
 (`!k l (h:A->B) W s b.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        s IN group_carrier (galois_group(k,l) (h:A->B)) /\ subgroup_generated
          (galois_group(k,l) (h:A->B)) {s} = (galois_group(k,l) (h:A->B)) /\
        prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0 l}) /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> (group_compatible_cohomology_map
             (decomposition_group(k,l) (h:A->B) W)
             (unit_group (fraction_ring(adic_completion_ring
                                        (ring_of_integers (l:B ring)) W)),\n
              x. group_zpow (unit_group
                             (fraction_ring(adic_completion_ring
                                            (ring_of_integers (l:B ring)) W)))
                                              x
              n) (\f y. adic_completion_field_hom
                  (ring_of_integers (l:B ring),ring_of_integers l) f W W y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y W)
                (group_cohomology_map (galois_group(k,l) (h:A->B))
                 (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                  (unit_group(adele_ring l)) x n) (adele_transport (l:B
                    ring,l))
                 2 (adele_map l)
              (right_coset
                (subgroup_generated
                 (FST(group_cochains (galois_group(k,l) (h:A->B))
                      (unit_group (l:B ring),\n x. group_zpow
                       (unit_group l) x n) 2))
                  (group_cocycles (galois_group(k,l) (h:A->B))
                   (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                   (\f:B->B y. f y) 2))
                (group_coboundaries (galois_group(k,l) (h:A->B))
                 (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                 (\f:B->B y. f y) 2)
                (group_carry_cocycle (galois_group(k,l) (h:A->B))
                 (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                 s (h b))))) =
            right_coset
             (subgroup_generated
              (FST(group_cochains (decomposition_group(k,l) (h:A->B) W)
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                                W)),
                    \n x. group_zpow
                    (unit_group (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               W))) x n) 2))
               (group_cocycles (decomposition_group(k,l) (h:A->B) W)
                (unit_group (fraction_ring(adic_completion_ring
                                           (ring_of_integers (l:B ring)) W)),\n
                 x. group_zpow (unit_group
                                (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               W))) x n)
                (\f y. adic_completion_field_hom
                 (ring_of_integers (l:B ring),ring_of_integers l) f W W y) 2))
             (group_coboundaries (decomposition_group(k,l) (h:A->B) W)
              (unit_group (fraction_ring(adic_completion_ring
                                         (ring_of_integers (l:B ring)) W)),\n
               x. group_zpow (unit_group
                              (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring)) W)))
               x n) (\f y. adic_completion_field_hom
                     (ring_of_integers (l:B ring),ring_of_integers
                      l) f W W y) 2)
             (group_carry_cocycle (decomposition_group(k,l) (h:A->B) W)
              (unit_group (fraction_ring(adic_completion_ring
                                         (ring_of_integers (l:B ring)) W)),\n
               x. group_zpow (unit_group
                              (fraction_ring(adic_completion_ring
                                             (ring_of_integers
                                              (l:B ring)) W))) x n)
               (group_pow (galois_group(k,l) (h:A->B)) s
                (CARD(group_carrier (galois_group(k,l) (h:A->B))) DIV
                                   CARD(group_carrier
                                        (decomposition_group(k,l) (h:A->B)
                                          W))))
               (SND (adele_map l (h b)) W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier (galois_group(k,l) (h:A->B)))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(group_carrier (galois_group(k,l) (h:A->B))) = 0)`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GROUP_MODULE_GALOIS_UNIT_GROUP) THEN DISCH_TAC THEN
  MP_TAC(ISPEC `l:B ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism integer_ring
    ((unit_group (l:B ring),\n x. group_zpow (unit_group l) x n),
     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring l)) x n)) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_MODULE_ACTION];
      ASM_SMT_TAC[GROUP_MODULE_ACTION];
      REWRITE_TAC[FST] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring (galois_group(k,l) (h:A->B))
    ((unit_group (l:B ring),\n x. group_zpow (unit_group l) x n),
     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring l)) x n))
     ((\f:B->B y. f y),(adele_transport (l:B ring,l))) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_module_homomorphism; FST; UNIT_GROUP;
                    IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:B->B`; `y:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `g:B->B`] ADELE_BASECHANGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `(g:B->B) IN group_carrier (galois_group(k,l) (h:A->B))`)) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN(MP_TAC o SPEC `y:B` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  (* the invariant unit h b and its carry cocycle *)
  SUBGOAL_THEN
   `(h:A->B) b IN group_invariants (galois_group(k,l) (h:A->B))
    (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
    (\f:B->B y. f y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_invariants; IN_ELIM_THM; FST; UNIT_GROUP] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                 `(unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)`;
                 `(\f:B->B y. f y)`; `s:B->B`;
                 `(h:A->B) b`] GROUP_CARRY_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                 `(unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)`;
                 `(\f:B->B y. f y)`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`;
                 `(adele_transport (l:B ring,l))`; `adele_map (l:B ring)`; `2`]
                   GROUP_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP (CONJUNCT2 th)
    (ASSUME `group_carry_cocycle (galois_group(k,l) (h:A->B))
             (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n) s
             ((h:A->B) b) IN
             group_cocycles (galois_group(k,l) (h:A->B))
               (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
               (\f:B->B y. f y) 2`)]) THEN
  (* the image cocycle is the carry cocycle of adele_map l (h b) *)
  SUBGOAL_THEN
   `group_cochain_map (galois_group(k,l) (h:A->B)) 2 (adele_map (l:B ring))
     (group_carry_cocycle (galois_group(k,l) (h:A->B))
      (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n) s
      ((h:A->B) b)) =
    group_carry_cocycle (galois_group(k,l) (h:A->B))
      (unit_group(adele_ring (l:B ring)),\n x. group_zpow
       (unit_group(adele_ring l)) x n) s (adele_map l (h b))`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_cochain_map; group_carry_cocycle] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `u:num->B->B` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN REWRITE_TAC[FST; UNIT_GROUP] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_map l ((h:A->B) b) IN group_invariants (galois_group(k,l) (h:A->B))
    (unit_group(adele_ring (l:B ring)),\n x. group_zpow
     (unit_group(adele_ring l)) x n) (adele_transport (l:B ring,l))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(h:A->B) b IN group_invariants (galois_group(k,l) (h:A->B))
      (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
      (\f:B->B y. f y)` THEN
    REWRITE_TAC[group_invariants; IN_ELIM_THM; FST] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[module_homomorphism; group_homomorphism; SUBSET; IN_IMAGE;
                    FST];
      X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `group_module_homomorphism integer_ring (galois_group(k,l) (h:A->B))
        ((unit_group (l:B ring),\n x. group_zpow (unit_group l) x n),
         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
          (unit_group(adele_ring l)) x n))
         ((\f:B->B y. f y),(adele_transport (l:B ring,l)))
           (adele_map (l:B ring))` THEN
      REWRITE_TAC[group_module_homomorphism] THEN
      DISCH_THEN(MP_TAC o SPECL [`g:B->B`; `(h:A->B) b`] o CONJUNCT2) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`;
                 `(adele_transport (l:B ring,l))`; `s:B->B`;
                 `adele_map l ((h:A->B) b)`] GROUP_CARRY_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the coordinate map on the class *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`; `2`]
    LOCAL_COORDINATE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `(decomposition_group(k,l) (h:A->B) W)`;
                 `(galois_group(k,l) (h:A->B))`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`;
                 `(adele_transport (l:B ring,l))`;
                 `(unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring)) W)),
                   \n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                                W)))
                   x n)`; `(\f y. adic_completion_field_hom
                            (ring_of_integers (l:B ring),ring_of_integers l) f
                              W
                            W y)`; `\f:B->B. f`;
                 `\y:((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)# (num->B->bool)->bool). SND y W`;
                 `2`] GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP (CONJUNCT2 th)
    (ASSUME `group_carry_cocycle (galois_group(k,l) (h:A->B))
             (unit_group(adele_ring (l:B ring)),\n x. group_zpow
              (unit_group(adele_ring l)) x n) s (adele_map l ((h:A->B) b)) IN
             group_cocycles (galois_group(k,l) (h:A->B))
               (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                (unit_group(adele_ring l)) x n)
               (adele_transport (l:B ring,l)) 2`)]) THEN
  AP_TERM_TAC THEN
  (* D_W is generated by s^t *)
  SUBGOAL_THEN `group_carrier (decomposition_group(k,l) (h:A->B) W) subgroup_of
                (galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC]
     THEN
  MP_TAC(ISPECL [`(galois_group(k,l) (h:A->B))`; `s:B->B`;
                 `group_carrier (decomposition_group(k,l) (h:A->B) W)`]
    CYCLIC_SUBGROUP_POWER_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `subgroup_generated (galois_group(k,l) (h:A->B))
    (group_carrier (decomposition_group(k,l) (h:A->B) W)) =
    (decomposition_group(k,l) (h:A->B) W)`
  ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(galois_group(k,l) (h:A->B))`; `s:B->B`;
                 `CARD(group_carrier (galois_group(k,l) (h:A->B))) DIV
                  CARD(group_carrier (decomposition_group(k,l) (h:A->B) W))`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`;
                 `(unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring)) W)),
                   \n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                                W)))
                   x n)`; `\y:((B->complex)->complex)#
                           ((B->bool)->(num->B->bool)#
                            (num->B->bool)->bool). SND y W`;
                 `adele_map l ((h:A->B) b)`]
                   GROUP_CARRY_COCYCLE_POWER_SUBGROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC
       `(CARD(group_carrier (galois_group(k,l) (h:A->B))) DIV
         CARD(group_carrier (decomposition_group(k,l) (h:A->B) W))) *
        CARD(group_carrier (decomposition_group(k,l) (h:A->B) W)) =
          CARD(group_carrier (galois_group(k,l) (h:A->B)))` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_MESON_TAC[];
      REWRITE_TAC[divides] THEN EXISTS_TAC
        `CARD(group_carrier (decomposition_group(k,l) (h:A->B) W))` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MULT_SYM];
      REWRITE_TAC[FST; UNIT_GROUP; adele_ring; PROD_RING; SND;
                  FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM;
                  RING_OF_INTEGERS] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let IDELE_CARRY_LOCAL_RECIPROCITY = prove
 (`!k:A ring l:B ring h (a:(A->bool)->(B->bool))
   (art:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) s
    (c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring) phi u.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        s IN group_carrier (galois_group(k,l) (h:A->B)) /\ subgroup_generated
          (galois_group(k,l) (h:A->B)) {s} = (galois_group(k,l) (h:A->B)) /\
        group_homomorphism(unit_group(adele_ring k),
                           (galois_group(k,l) (h:A->B))) art /\
        (!x. x IN principal_ideles k ==> art x = group_id
         (galois_group(k,l) (h:A->B))) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S x) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
               p SUBSET a p) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                  prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
                    p SUBSET (a p) /\
                  algebraically_closed_field (c p) /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) (a
                                                     p))),
                                    (c p)) (phi p) /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) p)),
                                      (c p)) ((phi p) o
                                              (adic_completion_field_hom
                                               (ring_of_integers k,
                                                ring_of_integers l) h
                                               p (a p))) /\
                  (u p) IN group_carrier(FST(group_cohomology
                                             (decomposition_group(k,l) h (a p))
                                             (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p))),\n x.
                                      group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p)))) x n) (\f y.
                                      adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                      (a p) (a p) y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) p)),(c
                                                   p))
                     ((phi p) o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers l) h p
                                 (a p))))
                    (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier (c p) /\
                                ring_pow (c p) x
                                  ((CARD(ring_carrier(quotient_ring
                                                      (ring_of_integers k) p)))
                                   EXP CARD(group_carrier
                                            (decomposition_group(k,l) h
                                             (a p))) - 1) =
                                ring_1 (c p)
                                ==> g x = ring_pow (c p) x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     p)))) /\
                         t IN p /\
                         ideal_valuation (ring_of_integers k) p
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p)))) (unit_group
                             (c p),\n x. group_zpow (unit_group (c p)) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,l) h (a p)) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers l) (a p)))
                          ==> (phi p)(adic_completion_field_hom
                                   (ring_of_integers l,ring_of_integers l) f
                                     (a p) (a p) y) =
                              g((phi p) y)) (phi p) (u p) =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                           (group_carrier(galois_group((subfield_generated (c
                             p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))
                         (unit_group (c p),\n x. group_zpow (unit_group (c p))
                           x
                          n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) s
                ((phi p)((adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p))
                         (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) p) a}
                (adic_completion_ring_map (ring_of_integers k) p t))))))))
        ==> !b p m. b IN ring_carrier k /\ ~(b = ring_0 k) /\ p IN
          {p | prime_ideal (ring_of_integers (k:A ring)) p /\
           ~(p = {ring_0 k})} /\
                 (group_compatible_cohomology_map
                  (decomposition_group(k,l) (h:A->B) (a p))
                  (unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring))
                                             (a p))),\n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                              (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p))
                (group_cohomology_map (galois_group(k,l) (h:A->B))
                 (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                  (unit_group(adele_ring l)) x n) (adele_transport (l:B
                    ring,l))
                 2 (adele_map l) (right_coset
                                  (subgroup_generated
                                   (FST(group_cochains
                                        (galois_group(k,l) (h:A->B))
                                        (unit_group (l:B ring),\n x. group_zpow
                                         (unit_group l) x n) 2))
                   (group_cocycles (galois_group(k,l) (h:A->B))
                    (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                    (\f:B->B y. f y) 2))
                  (group_coboundaries (galois_group(k,l) (h:A->B))
                   (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                   (\f:B->B y. f y) 2)
                  (group_carry_cocycle (galois_group(k,l) (h:A->B))
                   (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                     s
                   ((h:A->B) b))))) =
                 group_zpow (FST (group_cohomology
                                  (decomposition_group(k,l) (h:A->B) (a p))
                                  (unit_group
                                   (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (a p))),\n x. group_zpow
                                   (unit_group
                                    (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) m
                 ==> art (ring_1(infinite_adele_ring k),
              RESTRICTION {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                           ~(p = {ring_0 k})}
               (\Q. if Q = p then SND(adele_map k b) p
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q)))) =
                                                group_zpow (galois_group(k,l)
                                                            (h:A->B)) s
                                                (&(CARD(group_carrier
                                                        (galois_group(k,l)
                                                         (h:A->B))) DIV
                                                   CARD(group_carrier
                                                        (decomposition_group(k,
                                                                             l)
                                                         (h:A->B) (a p)))) *
                                                 m)`,
  (* phi is a constant (Euler's function): the bound phi is renamed phl *)
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `a:(A->bool)->(B->bool)`;
    `art:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`; `s:B->B`;
    `c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring`;
    `phl:(A->bool)->((num->B->bool)# (num->B->bool)->bool)->
     ((num->B->bool)#(num->B->bool)->bool)#num`;
    `u:(A->bool)->((num->B->B)-> (num->B->bool)#
                   (num->B->bool)->bool)->bool`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier (galois_group(k,l) (h:A->B)))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `cyclic_group (galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
   [REWRITE_TAC[cyclic_group] THEN EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `p:A->bool`; `m:int`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  (* the local data at W = a p *)
  FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check
              (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "algebraically_closed_field")) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "LOCW")] THEN
  ABBREV_TAC `W = (a:(A->bool)->(B->bool)) p` THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers l) W /\ IMAGE (h:A->B) p SUBSET
    W`
  STRIP_ASSUME_TAC THENL
  [USE_THEN "LOCW" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `W:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the coordinate of the carry class is the local carry class of
     s^(|G|/|D_W|); the abbreviations t and sg below fold it *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`; `s:B->B`;
    `b:A`]
    IDELE_COHOMOLOGY_CARRY_COORDINATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  (* sg = s^t generates D_W *)
  SUBGOAL_THEN `group_carrier (decomposition_group(k,l) (h:A->B) W) subgroup_of
                (galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC]
     THEN
  MP_TAC(ISPECL [`(galois_group(k,l) (h:A->B))`; `s:B->B`;
                 `group_carrier (decomposition_group(k,l) (h:A->B) W)`]
    CYCLIC_SUBGROUP_POWER_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `subgroup_generated (galois_group(k,l) (h:A->B))
    (group_carrier (decomposition_group(k,l) (h:A->B) W)) =
    (decomposition_group(k,l) (h:A->B) W)`
  ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `t = CARD(group_carrier (galois_group(k,l) (h:A->B))) DIV
              CARD(group_carrier (decomposition_group(k,l) (h:A->B) W))` THEN
  ABBREV_TAC `sg = group_pow (galois_group(k,l) (h:A->B)) s t` THEN
  SUBGOAL_THEN
   `sg IN group_carrier (decomposition_group(k,l) (h:A->B) W) /\
    subgroup_generated (decomposition_group(k,l) (h:A->B) W) {sg} =
    (decomposition_group(k,l) (h:A->B) W)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(decomposition_group(k,l) (h:A->B) W) = subgroup_generated
                  (galois_group(k,l) (h:A->B)) {sg}` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; SUBSET_REFL] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[IN_SING; SING_SUBSET] THEN EXPAND_TAC "sg" THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  (* the class u p is the class that corresponds to the fundamental class
     of the completion of l at W over the completion of k at p *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `W:B->bool`;
    `(c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring) p`;
    `(phl:(A->bool)->((num->B->bool)# (num->B->bool)->bool)->
     ((num->B->bool)#(num->B->bool)->bool)#num) p`;
    `(u:(A->bool)->((num->B->B)-> (num->B->bool)#
                    (num->B->bool)->bool)->bool) p`] LOCU_BRIDGE) THEN
  REWRITE_TAC[locu_h2; locu_carry; locu_data; locu_class_eq] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "LOCW" (fun th -> REWRITE_TAC[th]);
    USE_THEN "LOCW" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "adele_map")) (concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "group_carry_cocycle")) (concl th))) THEN
  ASM_REWRITE_TAC[locu_class] THEN DISCH_TAC THEN
  (* the Artin element of the idele b at p from the carry class at W *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `art:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
    `p:A->bool`; `W:B->bool`; `sg:B->B`; `b:A`; `m:int`]
   IDELIC_ARTIN_MAP_LOCAL_CARRY_CLASS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[decomposition_group; GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `s:B->B`;
                 `&t:int`; `m:int`]
    GROUP_ZPOW_MUL) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The invariant map of a cyclic extension of odd degree.                    *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_INVARIANT_CYCLIC = prove
 (`!k:A ring l:B ring h (a:(A->bool)->(B->bool)).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group (galois_group(k,l) (h:A->B)) /\
        ODD(CARD(group_carrier (galois_group(k,l) (h:A->B)))) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers l) (a p) /\ IMAGE h p SUBSET a
               p)
        ==> ?(c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring) phi
          u iv.
              (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                   ==> prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\
                  prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
                    p SUBSET (a p) /\
                  algebraically_closed_field (c p) /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) (a
                                                     p))),
                                    (c p)) (phi p) /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) p)),
                                      (c p)) ((phi p) o
                                              (adic_completion_field_hom
                                               (ring_of_integers k,
                                                ring_of_integers l) h
                                               p (a p))) /\
                  (u p) IN group_carrier(FST(group_cohomology
                                             (decomposition_group(k,l) h (a p))
                                             (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p))),\n x.
                                      group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p)))) x n) (\f y.
                                      adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                      (a p) (a p) y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) p)),(c
                                                   p))
                     ((phi p) o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers l) h p
                                 (a p))))
                    (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier (c p) /\
                                ring_pow (c p) x
                                  ((CARD(ring_carrier(quotient_ring
                                                      (ring_of_integers k) p)))
                                   EXP CARD(group_carrier
                                            (decomposition_group(k,l) h
                                             (a p))) - 1) =
                                ring_1 (c p)
                                ==> g x = ring_pow (c p) x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     p)))) /\
                         t IN p /\
                         ideal_valuation (ring_of_integers k) p
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p)))) (unit_group
                             (c p),\n x. group_zpow (unit_group (c p)) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,l) h (a p)) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers l) (a p)))
                          ==> (phi p)(adic_completion_field_hom
                                   (ring_of_integers l,ring_of_integers l) f
                                     (a p) (a p) y) =
                              g((phi p) y)) (phi p) (u p) =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                           (group_carrier(galois_group((subfield_generated (c
                             p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))
                         (unit_group (c p),\n x. group_zpow (unit_group (c p))
                           x
                          n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) s
                ((phi p)((adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p))
                         (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) p) a}
                (adic_completion_ring_map (ring_of_integers k) p t)))))))) /\
              group_isomorphism
               (FST(group_cohomology (galois_group(k,l) (h:A->B))
                    (quotient_module
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring l)) x n)
                     (principal_ideles (l:B ring)))
                    (group_quotient_module_action
                     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                      (unit_group(adele_ring l)) x n)
                     (principal_ideles (l:B ring))
                     (adele_transport (l:B ring,l))) 2),
                integer_mod_group
                  (CARD(group_carrier (galois_group(k,l) (h:A->B))))) iv /\
              !x t nn.
                 x IN group_carrier(FST(group_cohomology
                                        (galois_group(k,l) (h:A->B))
                                        (unit_group(adele_ring (l:B ring)),\n
                                         x. group_zpow (unit_group(adele_ring
                                                                   l)) x n)
                                        (adele_transport (l:B ring,l)) 2)) /\
                 FINITE t /\ t SUBSET
                   {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                    ~(p = {ring_0 k})} /\
                 (!p. p IN t
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                          group_zpow (FST (group_cohomology
                                           (decomposition_group(k,l) (h:A->B)
                                            (a p)) (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p))),\n
                                      x. group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) (nn p)) /\
                 (!p. p IN {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                            ~(p = {ring_0 k})} /\ ~(p IN t)
                      ==> (group_compatible_cohomology_map
                           (decomposition_group(k,l) (h:A->B) (a p))
                           (unit_group (fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (l:B ring)) (a p))),\n
                            x. group_zpow (unit_group
                                           (fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring)) (a p))))
                            x n) (\f y. adic_completion_field_hom
                                  (ring_of_integers (l:B ring),ring_of_integers
                                   l) f (a p) (a p) y) 2
              (\f:B->B. f) (\y:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#
                             (num->B->bool)->bool). SND y (a p)) x) =
                group_id(FST (group_cohomology
                              (decomposition_group(k,l) (h:A->B) (a p))
                              (unit_group (fraction_ring(adic_completion_ring
                                                         (ring_of_integers
                                                          (l:B ring)) (a
                                                            p))),\n
                               x. group_zpow (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers (l:B ring)) (a p)))) x
                                      n) (\f y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)))
                 ==> iv(group_cohomology_map (galois_group(k,l) (h:A->B))
                        (quotient_module
                         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                          (unit_group(adele_ring l)) x n)
                         (principal_ideles (l:B ring)))
                        (group_quotient_module_action
                         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                          (unit_group(adele_ring l)) x n)
                         (principal_ideles (l:B ring))
                         (adele_transport (l:B ring,l))) 2
                        (right_coset (unit_group(adele_ring (l:B ring)))
                         (principal_ideles l)) x) =
                     isum t (\p. &(CARD(group_carrier
                                        (galois_group(k,l) (h:A->B))) DIV
                                   CARD(group_carrier
                                        (decomposition_group(k,l) (h:A->B)
                                         (a p)))) * nn p) rem
                     &(CARD(group_carrier (galois_group(k,l) (h:A->B))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC IDELE_CLASS_INVARIANT_CYCLIC_OF_ARTIN_MAP THEN
  DISCH_THEN(MP_TAC o SPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                             `a:(A->bool)->(B->bool)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  (* an Artin map and a generator of the cyclic group *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_ARTIN_MAP_CYCLIC_PROPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
             `art:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[cyclic_group] o check (fun th ->
    concl th = `cyclic_group (galois_group(k,l) (h:A->B))`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
    [`art:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`; `s:B->B`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
    [`c:(A->bool)->(((num->B->bool)#(num->B->bool)->bool)#num)ring`;
                       `phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->
     ((num->B->bool)#(num->B->bool)->bool)#num`;
      `u:(A->bool)->((num->B->B)->(num->B->bool)#(num->B->bool)->bool)->bool`]
        THEN
  DISCH_TAC THEN
  (* local reciprocity for the carry classes *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:(A->bool)->(B->bool)`;
                 `art:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
                 `s:B->B`;
                 `c:(A->bool)->(((num->B->bool)#(num->B->bool)->
                   bool)#num)ring`;
                 `phl:(A->bool)->((num->B->bool)#(num->B->bool)->bool)->
     ((num->B->bool)#(num->B->bool)->bool)#num`;
      `u:(A->bool)->((num->B->B)->(num->B->bool)#(num->B->bool)->bool)->bool`]
    IDELE_CARRY_LOCAL_RECIPROCITY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;

the_interface := idele_invariant_cyclic_saved_interface;;
type_invention_error := idele_invariant_cyclic_saved_tie;;
