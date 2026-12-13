(* ========================================================================= *)
(* Tate's reduction lemma for additive functions on finite modular           *)
(* representations, the input to the global Euler characteristic             *)
(* (gseuler.ml). The target is                                               *)
(* ADDITIVE_ON_GROUP_MODULES_EQ_0_CYCLIC_COINDUCED: for a finite group G, a  *)
(* finite field k of characteristic p and an integer function kappa on       *)
(* finite k[G]-modules that is additive on short exact sequences, if kappa   *)
(* vanishes on the modules coinduced from the cyclic subgroups of order      *)
(* prime to p then kappa vanishes. Here kappa is a function on modules with  *)
(* carrier type num->A, A the type of k; every finite module has a copy      *)
(* there.                                                                    *)
(*                                                                           *)
(* The first part has the G-set and permutation-module steps and the         *)
(* framework for kappa. G-sets: integers b_D on the cyclic p'-subgroups with *)
(* the sum over the D containing H equal to 1 (ISUM_SUPERSETS_EQ_1_EXISTS);  *)
(* the count sum_D |D| b_D |(G/D)^g| = |G| for g of order prime to p         *)
(* (ISUM_CYCLIC_SUBGROUPS_FIXED_LEFT_COSETS, from CARD_FIXED_LEFT_COSETS);   *)
(* and finite sets with actions of a cyclic group and equal fixed-point      *)
(* counts are isomorphic (CYCLIC_GROUP_ACTIONS_ISOMORPHIC), one orbit at a   *)
(* time (GROUP_ACTIONS_ISOMORPHIC_ADD_ORBIT: points with equal stabilizers   *)
(* extend an equivariant bijection of the orbit complements).                *)
(*                                                                           *)
(* Permutation modules: for a G-set X and a G-module M, the functions from X *)
(* to M (product_module X (\x. M)) with g acting by f |-> act g o f o a g^-1 *)
(* (GROUP_MODULE_PERMUTATION_MODULE). Equivariant bijections give            *)
(* isomorphisms (GROUP_MODULE_ISOMORPHISM_PERMUTATION_MODULE), an invariant  *)
(* subset gives a short exact sequence (SHORT_EXACT_PERMUTATION_MODULE), the *)
(* module on G/D is the module coinduced from M on D (the projection         *)
(* formula, GROUP_MODULE_ISOMORPHISM_PERMUTATION_COINDUCED) and the module   *)
(* on a point is M (GROUP_MODULE_ISOMORPHISM_PERMUTATION_SING).              *)
(*                                                                           *)
(* The framework: copies at num->A (GROUP_MODULE_ISOMORPHIC_NUM_COPY), short *)
(* exact sequences moved along isomorphisms                                  *)
(* (SHORT_EXACT_MODULE_SEQUENCE_ISOMORPHISMS), equivariant inverses          *)
(* (GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS), and for an additive kappa:     *)
(* additivity through copies (ADDITIVE_ON_GROUP_MODULES_SHORT_EXACT),        *)
(* invariance under isomorphism (ADDITIVE_ON_GROUP_MODULES_ISOMORPHISM), so  *)
(* the final theorem needs no separate hypothesis for it, vanishing on       *)
(* trivial modules (ADDITIVE_ON_GROUP_MODULES_TRIVIAL) and the sum over a    *)
(* finite invariant partition                                                *)
(* (ADDITIVE_ON_GROUP_MODULES_PERMUTATION_UNIONS).                           *)
(*                                                                           *)
(* The second part has the ingredients of the Brauer-type core, which        *)
(* compares two modules whose restrictions to the cyclic subgroups of order  *)
(* prime to p are isomorphic. Traces: the trace of an endomorphism           *)
(* preserving a submodule is the sum of the traces on the submodule and on   *)
(* the quotient (MODULE_TRACE_SUBMODULE_QUOTIENT), so nilpotent              *)
(* endomorphisms have trace 0 (MODULE_TRACE_NILPOTENT), and in               *)
(* characteristic p multiplying by a commuting element u with u^(p^n) = 1    *)
(* does not change the character (GROUP_CHARACTER_COMMUTING_UNIPOTENT,       *)
(* through GROUP_MODULE_UNIPOTENT_FIXED_VECTOR and                           *)
(* GROUP_MODULE_UNIPOTENT_NILPOTENT).                                        *)
(*                                                                           *)
(* Composition factors: finite modules over a field have finite bases        *)
(* (FINITE_MODULE_FINITE_BASIS) and nontrivial ones have irreducible         *)
(* submodules (IRREDUCIBLE_GROUP_SUBMODULE_EXISTS_FINITE), so a finite       *)
(* module has irreducible factors S_j with kappa(V) = sum_j kappa(S_j) for   *)
(* every additive kappa and the character of V the sum of theirs             *)
(* (ADDITIVE_ON_GROUP_MODULES_COMPOSITION), and two modules have common      *)
(* pairwise non-isomorphic factors with multiplicities                       *)
(* (ADDITIVE_ON_GROUP_MODULES_COMPOSITION_PAIR).                             *)
(*                                                                           *)
(* Hom dimensions: when |G| is invertible in k, G-maps lift along            *)
(* surjections (GROUP_MODULE_HOMOMORPHISM_LIFT) and factor through           *)
(* injections (GROUP_MODULE_HOMOMORPHISM_FACTOR), so the dimension of the    *)
(* G-maps from P is additive on short exact sequences                        *)
(* (MODULE_DIMENSION_GROUP_HOMS_SHORT_EXACT). With Schur's lemma it is 0     *)
(* between non-isomorphic irreducibles, invariant under isomorphism and      *)
(* positive on P itself                                                      *)
(* (MODULE_DIMENSION_GROUP_HOMS_IRREDUCIBLE_NONISOMORPHIC, _ISOMORPHIC,      *)
(* _SELF_POS). The G-maps form a module (GROUP_HOMS_GEN, FINITE_GROUP_HOMS,  *)
(* MODULE_HOMOMORPHISM_GROUP_HOMS_COMPOSE,                                   *)
(* GROUP_MODULE_HOMOMORPHISM_RESTRICTION). A ring sum vanishes when the      *)
(* integer weights sum to 0 over each class of an equivalence relation on    *)
(* which the values are constant (ISUM_EQUIVALENCE_CLASSES_RING_SUM_ZERO).   *)
(*                                                                           *)
(* Density: one finite combination sum_g c_g act g is the identity on an     *)
(* irreducible module and 0 on a non-isomorphic one                          *)
(* (GROUP_MODULE_DENSITY_SEPARATE_PAIR); combinations compose                *)
(* (GROUP_SUM_ACTION_COMPOSE); so one combination acts as a given map        *)
(* commuting with the G-endomorphisms on one irreducible and as 0 on         *)
(* finitely many pairwise non-isomorphic others                              *)
(* (GROUP_MODULE_DENSITY_SEPARATE).                                          *)
(*                                                                           *)
(* Characters on cyclic subgroups: if sum_i n_i dim Hom_H(T,S_i) = 0 for     *)
(* every irreducible module T of the cyclic group H generated by g, with |H| *)
(* invertible in k, then sum_i n_i chi_i(g) = 0                              *)
(* (GROUP_CHARACTER_SUM_ZERO_CYCLIC: the factors of each S_i over H, Schur's *)
(* lemma for the dimensions and the class sums).                             *)
(* ========================================================================= *)

needs "Library/isum.ml";;
needs "Library/representations.ml";;
needs "FLT/wedderburn.ml";;

(* ------------------------------------------------------------------------- *)
(* G-sets. The integers b_D, the fixed-point count on G/D for p-regular      *)
(* elements, and isomorphism of finite sets with cyclic group actions from   *)
(* equal fixed-point counts. A quotient that is finite passes to the image   *)
(* of an epimorphism (FINITE_QUOTIENT_GROUP_EPIMORPHIC_IMAGE).               *)
(* ------------------------------------------------------------------------- *)

let ISUM_SUPERSETS_EQ_1_EXISTS = prove
 (`!P:(A->bool)->bool.
        FINITE P
        ==> ?b. !H. H IN P ==> isum {D | D IN P /\ H SUBSET D} b = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `\f:(A->bool)->int. \D. &1 - isum {E | E IN P /\ D PSUBSET E} f`
   (MATCH_MP WF_REC (ISPEC
     `\D:A->bool. CARD {E | E IN P /\ D PSUBSET E}` WF_MEASURE))) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`f:(A->bool)->int`; `g:(A->bool)->int`; `D:A->bool`] THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `E:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[MEASURE] THEN
    MATCH_MP_TAC CARD_PSUBSET THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC I [PSUBSET_ALT] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `Y:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC PSUBSET_TRANS THEN EXISTS_TAC `E:A->bool` THEN
        ASM_REWRITE_TAC[];
        EXISTS_TAC `E:A->bool` THEN ASM_REWRITE_TAC[PSUBSET_IRREFL]];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `P:(A->bool)->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:(A->bool)->int` THEN
    DISCH_TAC THEN X_GEN_TAC `H:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{D | D IN P /\ H SUBSET D} =
      (H:A->bool) INSERT {E | E IN P /\ H PSUBSET E}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `Y:A->bool` THEN
      REWRITE_TAC[IN_INSERT; IN_ELIM_THM; PSUBSET] THEN
      ASM_CASES_TAC `Y:A->bool = H` THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
      REWRITE_TAC[TAUT `(p /\ q <=> p /\ q /\ r) <=> (p /\ q ==> r)`] THEN
      STRIP_TAC THEN UNDISCH_TAC `~(Y:A->bool = H)` THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {E | E IN P /\ (H:A->bool) PSUBSET E}` ASSUME_TAC
    THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `P:(A->bool)->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ISUM_CLAUSES; IN_ELIM_THM; PSUBSET_IRREFL; INT_SUB_ADD]]);;

let ISUM_CYCLIC_SUBGROUPS_FIXED_LEFT_COSETS = prove
 (`!G:A group p P (b:(A->bool)->int) g.
        FINITE(group_carrier G) /\
        P = {D | D subgroup_of G /\ cyclic_group(subgroup_generated G D) /\
                 coprime(CARD D,p)} /\
        (!H. H IN P ==> isum {D | D IN P /\ H SUBSET D} b = &1) /\
        g IN group_carrier G /\ coprime(group_element_order G g,p)
        ==> isum P (\D. &(CARD D) * b D *
                        &(CARD {c | c IN {left_coset G x D | x | x IN
                            group_carrier G} /\
                                    IMAGE (group_mul G g) c = c})) =
            &(CARD(group_carrier G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(P:(A->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{D:A->bool | D SUBSET group_carrier G}` THEN
    ASM_SIMP_TAC[FINITE_POWERSET] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `isum P (\D:A->bool. isum {x | x IN group_carrier G /\
                 group_mul G (group_inv G x) (group_mul G g x) IN D} (\x. b
                     D))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `D:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(D:A->bool) subgroup_of G` ASSUME_TAC THENL
     [UNDISCH_TAC `(D:A->bool) IN P` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {x | x IN group_carrier G /\
                 group_mul G (group_inv G x) (group_mul G (g:A) x) IN D}`
    ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
    ASM_SIMP_TAC[ISUM_CONST] THEN
    MP_TAC(ISPECL [`G:A group`; `D:A->bool`; `g:A`] CARD_FIXED_LEFT_COSETS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC(INT_RING `!a b c d:int. c = d ==> a * b * c = (d * a) * b`)
        THEN
    REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\D:A->bool x:A. group_mul G (group_inv G x) (group_mul G g x) IN D`;
    `\D:A->bool x:A. (b:(A->bool)->int) D`;
    `P:(A->bool)->bool`; `group_carrier G:A->bool`] ISUM_ISUM_RESTRICT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [BETA_RULE th]) THEN
  TRANS_TAC EQ_TRANS `isum (group_carrier G) (\x:A. &1)` THEN CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[ISUM_CONST; INT_MUL_RID]] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[ETA_AX] THEN
  ABBREV_TAC `y = group_mul G (group_inv G x) (group_mul G g (x:A))` THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G
      /\ group_element_order G y = group_element_order G g`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      MP_TAC(ISPECL [`G:A group`; `group_inv G x:A`; `g:A`]
        GROUP_ELEMENT_ORDER_CONJUGATION) THEN
      ASM_SIMP_TAC[GROUP_INV; group_conjugation; GROUP_INV_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{D | D IN P /\ (y:A) IN D} =
    {D | D IN P /\ group_carrier(subgroup_generated G {y}) SUBSET D}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `D:A->bool` THEN
    ASM_CASES_TAC `(D:A->bool) IN P` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(D:A->bool) subgroup_of G` ASSUME_TAC THENL
     [UNDISCH_TAC `(D:A->bool) IN P` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    EQ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM SET_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED;
      SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED;
              CYCLIC_GROUP_GENERATED] THEN
  MP_TAC(ISPECL [`G:A group`; `y:A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier G:A->bool` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let CYCLIC_GROUP_SUBGROUP_GENERATOR = prove
 (`!C D:A->bool.
        cyclic_group C /\ D subgroup_of C
        ==> ?d. d IN D /\ group_carrier(subgroup_generated C {d}) = D`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`C:A group`; `D:A->bool`] SUBGROUP_OF_CYCLIC_GROUP) THEN
  ASM_REWRITE_TAC[CYCLIC_GROUP_ALT] THEN
  DISCH_THEN(X_CHOOSE_TAC `d0:A`) THEN
  ASM_CASES_TAC `(d0:A) IN D` THENL
   [EXISTS_TAC `d0:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `group_carrier:(A)group->A->bool`) THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; SING_SUBSET;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    SUBGOAL_THEN `D = {group_id C:A}` SUBST1_TAC THENL
     [SUBGOAL_THEN `trivial_group(subgroup_generated C (D:A->bool))` MP_TAC
      THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        ONCE_REWRITE_TAC[SUBGROUP_GENERATED_RESTRICT] THEN
        MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM SET_TAC[];
        REWRITE_TAC[trivial_group] THEN
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        REWRITE_TAC[SUBGROUP_GENERATED]];
      EXISTS_TAC `group_id C:A` THEN REWRITE_TAC[IN_SING] THEN
      MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      REWRITE_TAC[TRIVIAL_SUBGROUP_OF]]]);;

let FINITE_QUOTIENT_GROUP_EPIMORPHIC_IMAGE = prove
 (`!G G' (f:A->B) n n'.
        group_epimorphism(G,G') f /\
        n normal_subgroup_of G /\ n' normal_subgroup_of G' /\
        IMAGE f n SUBSET n' /\ FINITE(group_carrier(quotient_group G n))
        ==> FINITE(group_carrier(quotient_group G' n'))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `quotient_group (G':B group) n'`; `n:A->bool`;
                 `right_coset (G':B group) n' o (f:A->B)`]
    QUOTIENT_GROUP_UNIVERSAL_EPIMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_EPIMORPHISM_COMPOSE THEN EXISTS_TAC `G':B group` THEN
      ASM_SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET];
      REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[normal_subgroup_of; subgroup_of; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
      MATCH_MP_TAC(MESON[RIGHT_COSET_EQ_SUBGROUP]
       `(h:B->bool) subgroup_of H /\ y IN group_carrier H /\ y IN h
        ==> right_coset H h y = h`) THEN
      CONJ_TAC THENL [ASM_MESON_TAC[normal_subgroup_of]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[group_epimorphism; group_homomorphism; SUBSET;
                      IN_IMAGE];
        ASM SET_TAC[]]];
    DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [group_epimorphism]) THEN
    REWRITE_TAC[group_image] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[]]);;

let CYCLIC_GROUP_ACTION_FIXED_GENERATOR = prove
 (`!C s (a:A->X->X) D d x.
        group_action C s a /\ d IN group_carrier C /\
        group_carrier(subgroup_generated C {d}) = D /\ x IN s
        ==> ((!e. e IN D ==> a e x = x) <=> a d x = x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `group_carrier(subgroup_generated C {d:A}) = D` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN ASM SET_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`C:A group`; `s:X->bool`; `a:A->X->X`; `x:X`]
      SUBGROUP_OF_GROUP_STABILIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(D:A->bool) SUBSET group_stabilizer C (a:A->X->X) x` MP_TAC
    THENL
     [UNDISCH_TAC `group_carrier(subgroup_generated C {d:A}) = D` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; group_stabilizer; IN_ELIM_THM];
      REWRITE_TAC[SUBSET; group_stabilizer; IN_ELIM_THM] THEN MESON_TAC[]]]);;

let ABELIAN_GROUP_ORBIT_STABILIZER = prove
 (`!G s (a:A->X->X) x y.
        abelian_group G /\ group_action G s a /\ group_orbit G s a x y
        ==> group_stabilizer G a y = group_stabilizer G a x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `s:X->bool`; `a:A->X->X`; `x:X`; `y:X`]
    GROUP_ORBIT_CONJUGATE_STABILIZERS) THEN
  ASM_REWRITE_TAC[group_conjugate] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
  X_GEN_TAC `h:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC ABELIAN_GROUP_CONJUGATION THEN ASM_REWRITE_TAC[] THEN
  ASM SET_TAC[]);;

let GROUP_ACTIONS_ISOMORPHIC_ADD_ORBIT = prove
 (`!G (X:B->bool) (a:A->B->B) (Y:C->bool) (b:A->C->C) x0 y0 f.
        group_action G X a /\ group_action G Y b /\ x0 IN X /\ y0 IN Y /\
        group_stabilizer G b y0 = group_stabilizer G a x0 /\
        BIJ f (X DIFF group_orbit G X a x0) (Y DIFF group_orbit G Y b y0) /\
        (!g x. g IN group_carrier G /\ x IN X DIFF group_orbit G X a x0
               ==> f(a g x) = b g (f x))
        ==> ?h. BIJ h X Y /\
                !g x. g IN group_carrier G /\ x IN X ==> h(a g x) = b g (h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `D = group_stabilizer G (a:A->B->B) x0` THEN
  ABBREV_TAC `O1 = group_orbit G (X:B->bool) (a:A->B->B) x0` THEN
  ABBREV_TAC `O2 = group_orbit G (Y:C->bool) (b:A->C->C) y0` THEN
  SUBGOAL_THEN `O1 SUBSET (X:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O1" THEN REWRITE_TAC[GROUP_ORBIT_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN O1 <=> z IN X /\ ?c. c IN group_carrier G
       /\ (a:A->B->B) c x0 = z) /\
    (!z. z IN O2 <=> z IN Y /\ ?c. c IN group_carrier G
        /\ (b:A->C->C) c y0 = z)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["O1"; "O2"] THEN REWRITE_TAC[IN_GROUP_ORBIT] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c c'. c IN group_carrier G /\ c' IN group_carrier G
            ==> ((a:A->B->B) c x0 = a c' x0 <=>
                 group_mul G (group_inv G c) c' IN D)) /\
    (!c c'. c IN group_carrier G /\ c' IN group_carrier G
            ==> ((b:A->C->C) c y0 = b c' y0 <=>
                 group_mul G (group_inv G c) c' IN D))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `X:B->bool`; `a:A->B->B`; `c:A`; `c':A`;
                     `x0:B`] GROUP_ACTION_EQ);
      MP_TAC(ISPECL [`G:A group`; `Y:C->bool`; `b:A->C->C`; `c:A`; `c':A`;
                     `y0:C`] GROUP_ACTION_EQ)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN group_carrier G ==> (a:A->B->B) c x0 IN O1) /\
    (!c. c IN group_carrier G ==> (b:A->C->C) c y0 IN O2) /\
    (!y. y IN O2 ==> ?c. c IN group_carrier G /\ (b:A->C->C) c y0 = y) /\
    (?gc:B->A. !z. z IN O1 ==> gc z IN group_carrier G
        /\ (a:A->B->B) (gc z) x0 = z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REWRITE_TAC[ASSUME `!z. z IN O1 <=> z IN X /\ (?c. c IN group_carrier G
        /\ (a:A->B->B) c x0 = z)`;
                ASSUME `!z. z IN O2 <=> z IN Y /\ (?c. c IN group_carrier G
                    /\ (b:A->C->C) c y0 = z)`] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
           [group_action] o
          check (fun th -> concl th = `group_action G X (a:A->B->B)`)) THEN
        ASM_REWRITE_TAC[];
        EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
           [group_action] o
          check (fun th -> concl th = `group_action G Y (b:A->C->C)`)) THEN
        ASM_REWRITE_TAC[];
        EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]];
      MESON_TAC[];
      MESON_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `!z. z IN O1 <=> z IN X /\ (?c. c IN group_carrier G
      /\ (a:A->B->B) c x0 = z)` THEN
  UNDISCH_TAC `!z. z IN O2 <=> z IN Y /\ (?c. c IN group_carrier G
      /\ (b:A->C->C) c y0 = z)` THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `!c z. c IN group_carrier G /\ z IN X ==> ((a:A->B->B) c z IN O1
       <=> z IN O1)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM(ASSUME `group_orbit G X (a:A->B->B) x0 = O1`);
        IN_GROUP_ORBIT] THEN
    SUBGOAL_THEN `(a:A->B->B) c z IN X` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_action] o
        check (fun th -> concl th = `group_action G X (a:A->B->B)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `h:A` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `group_mul G (group_inv G c) (h:A)`;
      EXISTS_TAC `group_mul G c (h:A)`] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
      GSYM(MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_ACTION_MUL)
                    (ASSUME `group_action G X (a:A->B->B)`));
      MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_ACTION_LINV)
               (ASSUME `group_action G X (a:A->B->B)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN X /\ ~(z IN O1) ==> (f:B->C) z IN Y /\ ~(f z IN O2)) /\
    (!z w. z IN X /\ ~(z IN O1) /\ w IN X /\ ~(w IN O1) /\ (f:B->C) z = f w
           ==> z = w) /\
    (!y. y IN Y /\ ~(y IN O2) ==> ?z. z IN X /\ ~(z IN O1) /\ (f:B->C) z = y)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `BIJ (f:B->C) (X DIFF O1) (Y DIFF O2)` THEN
    REWRITE_TAC[BIJ; INJ; SURJ; IN_DIFF] THEN SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\z:B. if z IN O1 then (b:A->C->C) ((gc:B->A) z) y0 else (f:B->C)
      z` THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ r /\ s ==> ((p /\ q) /\ (p /\ r)) /\ s`) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN COND_CASES_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_action] o
      check (fun th -> concl th = `group_action G Y (b:A->C->C)`)) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN
  ASM_CASES_TAC `(z:B) IN O1` THEN ASM_CASES_TAC `(w:B) IN O1` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MP_TAC(SPEC `z:B` (ASSUME
     `!z. z IN O1 ==> (gc:B->A) z IN group_carrier G
         /\ (a:A->B->B) (gc z) x0 = z`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPEC `w:B` (ASSUME
     `!z. z IN O1 ==> (gc:B->A) z IN group_carrier G
         /\ (a:A->B->B) (gc z) x0 = z`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`(gc:B->A) z`; `(gc:B->A) w`] (ASSUME
     `!c c'. c IN group_carrier G /\ c' IN group_carrier G
             ==> ((a:A->B->B) c x0 = a c' x0 <=>
                  group_mul G (group_inv G c) c' IN D)`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`(gc:B->A) z`; `(gc:B->A) w`] (ASSUME
     `!c c'. c IN group_carrier G /\ c' IN group_carrier G
             ==> ((b:A->C->C) c y0 = b c' y0 <=>
                  group_mul G (group_inv G c) c' IN D)`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MP_TAC(SPEC `z:B` (ASSUME
     `!z. z IN O1 ==> (gc:B->A) z IN group_carrier G
         /\ (a:A->B->B) (gc z) x0 = z`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPEC `(gc:B->A) z` (ASSUME
     `!c. c IN group_carrier G ==> (b:A->C->C) c y0 IN O2`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `w:B` (ASSUME
     `!z. z IN X /\ ~(z IN O1) ==> (f:B->C) z IN Y /\ ~(f z IN O2)`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MP_TAC(SPEC `w:B` (ASSUME
     `!z. z IN O1 ==> (gc:B->A) z IN group_carrier G
         /\ (a:A->B->B) (gc z) x0 = z`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPEC `(gc:B->A) w` (ASSUME
     `!c. c IN group_carrier G ==> (b:A->C->C) c y0 IN O2`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `z:B` (ASSUME
     `!z. z IN X /\ ~(z IN O1) ==> (f:B->C) z IN Y /\ ~(f z IN O2)`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MATCH_MP_TAC(ASSUME
     `!z w. z IN X /\ ~(z IN O1) /\ w IN X /\ ~(w IN O1) /\ (f:B->C) z = f w
            ==> z = w`) THEN
    ASM_REWRITE_TAC[]];
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN ASM_CASES_TAC `(y:C) IN O2` THENL
   [MP_TAC(SPEC `y:C` (ASSUME
     `!y. y IN O2 ==> ?c. c IN group_carrier G /\ (b:A->C->C) c y0 = y`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(a:A->B->B) c x0` THEN
    MP_TAC(SPEC `c:A` (ASSUME
     `!c. c IN group_carrier G ==> (a:A->B->B) c x0 IN O1`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPEC `(a:A->B->B) c x0` (ASSUME
     `!z. z IN O1 ==> (gc:B->A) z IN group_carrier G
         /\ (a:A->B->B) (gc z) x0 = z`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
        check (fun th -> concl th = `O1 SUBSET (X:B->bool)`)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> concl th = `(b:A->C->C) c y0 = y`)) THEN
      MP_TAC(SPECL [`(gc:B->A)((a:A->B->B) c x0)`; `c:A`] (ASSUME
       `!c c'. c IN group_carrier G /\ c' IN group_carrier G
               ==> ((a:A->B->B) c x0 = a c' x0 <=>
                    group_mul G (group_inv G c) c' IN D)`)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`(gc:B->A)((a:A->B->B) c x0)`; `c:A`] (ASSUME
       `!c c'. c IN group_carrier G /\ c' IN group_carrier G
               ==> ((b:A->C->C) c y0 = b c' y0 <=>
                    group_mul G (group_inv G c) c' IN D)`)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    MP_TAC(SPEC `y:C` (ASSUME
     `!y. y IN Y /\ ~(y IN O2) ==> ?z. z IN X /\ ~(z IN O1)
         /\ (f:B->C) z = y`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:A`; `x:B`] (ASSUME
   `!c z. c IN group_carrier G /\ z IN X ==> ((a:A->B->B) c z IN O1
       <=> z IN O1)`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [MP_TAC(SPEC `x:B` (ASSUME
     `!z. z IN O1 ==> (gc:B->A) z IN group_carrier G
         /\ (a:A->B->B) (gc z) x0 = z`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPEC `(a:A->B->B) c x` (ASSUME
     `!z. z IN O1 ==> (gc:B->A) z IN group_carrier G
         /\ (a:A->B->B) (gc z) x0 = z`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `Y:C->bool`; `b:A->C->C`; `c:A`;
        `(gc:B->A) x`; `y0:C`]
      GROUP_ACTION_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `X:B->bool`; `a:A->B->B`; `c:A`;
        `(gc:B->A) x`; `x0:B`]
      GROUP_ACTION_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN `group_mul G c ((gc:B->A) x) IN group_carrier G` ASSUME_TAC
        THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    MP_TAC(SPECL [`(gc:B->A)((a:A->B->B) c x)`;
        `group_mul G c ((gc:B->A) x)`] (ASSUME
     `!c c'. c IN group_carrier G /\ c' IN group_carrier G
             ==> ((a:A->B->B) c x0 = a c' x0 <=>
                  group_mul G (group_inv G c) c' IN D)`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`(gc:B->A)((a:A->B->B) c x)`;
        `group_mul G c ((gc:B->A) x)`] (ASSUME
     `!c c'. c IN group_carrier G /\ c' IN group_carrier G
             ==> ((b:A->C->C) c y0 = b c' y0 <=>
                  group_mul G (group_inv G c) c' IN D)`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MATCH_MP_TAC(ASSUME
     `!c x. c IN group_carrier G /\ x IN X DIFF O1
            ==> (f:B->C) ((a:A->B->B) c x) = (b:A->C->C) c (f x)`) THEN
    ASM_REWRITE_TAC[IN_DIFF]]]);;

let CYCLIC_GROUP_ACTIONS_ISOMORPHIC = prove
 (`!C (X:B->bool) (a:A->B->B) (Y:D->bool) (b:A->D->D).
        cyclic_group C /\ FINITE(group_carrier C) /\
        group_action C X a /\ group_action C Y b /\ FINITE X /\ FINITE Y /\
        (!c. c IN group_carrier C
             ==> CARD {x | x IN X /\ a c x = x} = CARD {y | y IN Y
                 /\ b c y = y})
        ==> ?f. BIJ f X Y /\
                !c x. c IN group_carrier C /\ x IN X ==> f(a c x) = b c (f x)`,
  GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q /\ r ==> s <=> p /\ q ==> r ==> s`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(C:A group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (X:B->bool) (a:A->B->B) (Y:D->bool) (b:A->D->D).
        CARD X = n /\
        group_action C X a /\ group_action C Y b /\ FINITE X /\ FINITE Y /\
        (!c. c IN group_carrier C
             ==> CARD {x | x IN X /\ a c x = x} = CARD {y | y IN Y
                 /\ b c y = y})
        ==> ?f. BIJ f X Y /\
                !c x. c IN group_carrier C /\ x IN X ==> f(a c x) = b c (f x)`
  (fun th -> REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`CARD(X:B->bool)`; `X:B->bool`; `a:A->B->B`; `Y:D->bool`;
                  `b:A->D->D`] th) THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `X:B->bool = {}` THENL
   [SUBGOAL_THEN `Y:D->bool = {}` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `group_id C:A`) THEN
      REWRITE_TAC[GROUP_ID] THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; EMPTY_GSPEC] THEN
      SUBGOAL_THEN `{y | y IN Y /\ (b:A->D->D) (group_id C) y = y} = Y`
      SUBST1_TAC THENL
       [UNDISCH_TAC `group_action C (Y:D->bool) (b:A->D->D)` THEN
        REWRITE_TAC[group_action] THEN SET_TAC[];
        ASM_SIMP_TAC[CARD_CLAUSES; GSYM CARD_EQ_0] THEN MESON_TAC[]];
      ASM_REWRITE_TAC[BIJ; INJ; SURJ; NOT_IN_EMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x0:B. x0 IN X /\
           !z. z IN X
               ==> CARD(group_stabilizer C (a:A->B->B) z) <=
                   CARD(group_stabilizer C a x0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(fst(EQ_IMP_RULE(ISPEC
      `\m. ?z:B. z IN X /\ CARD(group_stabilizer C (a:A->B->B) z) = m`
      num_MAX))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `~(X:B->bool = {})` THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[];
        EXISTS_TAC `CARD(group_carrier C:A->bool)` THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC CARD_SUBSET THEN
        ASM_REWRITE_TAC[GROUP_STABILIZER_SUBSET_CARRIER]];
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!E. E subgroup_of C
        ==> CARD {x | x IN X /\ !e. e IN E ==> (a:A->B->B) e x = x} =
            CARD {y | y IN Y /\ !e. e IN E ==> (b:A->D->D) e y = y}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`C:A group`; `E:A->bool`] CYCLIC_GROUP_SUBGROUP_GENERATOR)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(d:A) IN group_carrier C` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`C:A group`; `X:B->bool`; `a:A->B->B`; `E:A->bool`; `d:A`]
      CYCLIC_GROUP_ACTION_FIXED_GENERATOR) THEN
    MP_TAC(ISPECL [`C:A group`; `Y:D->bool`; `b:A->D->D`; `E:A->bool`; `d:A`]
      CYCLIC_GROUP_ACTION_FIXED_GENERATOR) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN X /\ !e. e IN E ==> (a:A->B->B) e x = x} =
      {x | x IN X /\ a d x = x} /\
      {y | y IN Y /\ !e. e IN E ==> (b:A->D->D) e y = y} =
      {y | y IN Y /\ b d y = y}`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      GEN_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `D = group_stabilizer C (a:A->B->B) x0` THEN
  SUBGOAL_THEN
   `(!z. z IN X ==> group_stabilizer C (a:A->B->B) z subgroup_of C) /\
    (!z. z IN Y ==> group_stabilizer C (b:A->D->D) z subgroup_of C)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!E. E subgroup_of C /\
        (?y. y IN Y /\ !e. e IN E ==> (b:A->D->D) e y = y)
        ==> ?x. x IN X /\ !e. e IN E ==> (a:A->B->B) e x = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `E:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `y:D`)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `E:A->bool` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "CARD")) (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "subgroup_of")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `~({x | x IN X /\ !e. e IN E ==> (a:A->B->B) e x = x} = {})`
    MP_TAC THENL
     [ASM_SIMP_TAC[GSYM CARD_EQ_0; FINITE_RESTRICT] THEN
      ASM_SIMP_TAC[CARD_EQ_0; FINITE_RESTRICT] THEN ASM SET_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!E. E subgroup_of C /\
        (?x. x IN X /\ !e. e IN E ==> (a:A->B->B) e x = x)
        ==> ?y. y IN Y /\ !e. e IN E ==> (b:A->D->D) e y = y`
  ASSUME_TAC THENL
   [X_GEN_TAC `E:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `x:B`)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `E:A->bool` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "CARD")) (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "subgroup_of")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `~({y | y IN Y /\ !e. e IN E ==> (b:A->D->D) e y = y} = {})`
    MP_TAC THENL
     [ASM_SIMP_TAC[GSYM CARD_EQ_0; FINITE_RESTRICT] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[CARD_EQ_0; FINITE_RESTRICT] THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:A->bool) subgroup_of C /\ D SUBSET group_carrier C`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN
    REWRITE_TAC[GROUP_STABILIZER_SUBSET_CARRIER] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?y0:D. y0 IN Y
      /\ group_stabilizer C (b:A->D->D) y0 = (D:A->bool)`
  STRIP_ASSUME_TAC THENL
 [(FIRST_X_ASSUM(MP_TAC o SPEC `D:A->bool`) THEN ANTS_TAC) THENL
  [ASM_REWRITE_TAC[] THEN EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "D" THEN REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN
  SIMP_TAC[];
   DISCH_THEN(X_CHOOSE_THEN `y:D` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:D` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE `(D:A->bool) SUBSET E /\ ~(D PSUBSET E) ==> E = D`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; group_stabilizer; IN_ELIM_THM] THEN
    X_GEN_TAC `e:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(e:A) IN D` THEN
      UNDISCH_TAC `(D:A->bool) SUBSET group_carrier C` THEN SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `group_stabilizer C (b:A->D->D) y` o check
    (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `X:B->bool`)) (rand(snd(dest_forall(concl
          th)))))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN EXISTS_TAC `y:D` THEN
    ASM_REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x1:B` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x1:B` o check (fun th ->
    is_forall(concl th) && can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "<=")) (concl th))) THEN
  ASM_REWRITE_TAC[NOT_LE] THEN
  TRANS_TAC LTE_TRANS `CARD(group_stabilizer C (b:A->D->D) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier C:A->bool` THEN
    ASM_REWRITE_TAC[GROUP_STABILIZER_SUBSET_CARRIER];
    MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `e:A` THEN DISCH_TAC THEN
      REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(e:A) IN group_stabilizer C (b:A->D->D) y` THEN
        MP_TAC(ISPECL [`C:A group`; `b:A->D->D`; `y:D`]
          GROUP_STABILIZER_SUBSET_CARRIER) THEN SET_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier C:A->bool` THEN
      ASM_REWRITE_TAC[GROUP_STABILIZER_SUBSET_CARRIER]]]];
  ALL_TAC] THEN
  ABBREV_TAC `O1 = {z | group_orbit C (X:B->bool) (a:A->B->B) x0 z}` THEN
  ABBREV_TAC `O2 = {z | group_orbit C (Y:D->bool) (b:A->D->D) y0 z}` THEN
  SUBGOAL_THEN
   `!z. z IN O1 ==> z IN X /\ group_stabilizer C (a:A->B->B) z = D`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN EXPAND_TAC "O1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[group_orbit];
      UNDISCH_TAC `group_stabilizer C (a:A->B->B) x0 = D` THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC ABELIAN_GROUP_ORBIT_STABILIZER THEN
      MAP_EVERY EXISTS_TAC [`X:B->bool`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN O2 ==> z IN Y /\ group_stabilizer C (b:A->D->D) z = D`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:D` THEN EXPAND_TAC "O2" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[group_orbit];
      UNDISCH_TAC `group_stabilizer C (b:A->D->D) y0 = D` THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC ABELIAN_GROUP_ORBIT_STABILIZER THEN
      MAP_EVERY EXISTS_TAC [`Y:D->bool`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN O1 <=> z IN X /\ ?c. c IN group_carrier C
       /\ (a:A->B->B) c x0 = z) /\
    (!z. z IN O2 <=> z IN Y /\ ?c. c IN group_carrier C
        /\ (b:A->D->D) c y0 = z)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["O1"; "O2"] THEN
    REWRITE_TAC[IN_ELIM_THM; group_orbit] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_action C (X DIFF O1) (a:A->B->B)` ASSUME_TAC THENL
 [MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN EXISTS_TAC `X:B->bool` THEN
    ASM_REWRITE_TAC[SUBSET_DIFF; IN_DIFF] THEN
    MAP_EVERY X_GEN_TAC [`g:A`; `z:B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_action]; ALL_TAC] THEN
    DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A`
      STRIP_ASSUME_TAC) o
    check (fun th -> is_conj(concl th) &&
      can (find_term (fun t -> t = `(a:A->B->B) g z`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `group_mul C (group_inv C g) (c:A)` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  MP_TAC(ISPECL [`C:A group`; `X:B->bool`; `a:A->B->B`; `group_inv C g:A`;
                 `c:A`; `x0:B`] GROUP_ACTION_MUL) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`C:A group`; `X:B->bool`; `a:A->B->B`; `g:A`; `z:B`]
    GROUP_ACTION_LINV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `(a:A->B->B) (group_inv C g) (a c x0)` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_ACTION_MUL THEN
    EXISTS_TAC `X:B->bool` THEN ASM_SIMP_TAC[GROUP_INV];
    ASM_REWRITE_TAC[]];
  ALL_TAC] THEN
  SUBGOAL_THEN `group_action C (Y DIFF O2) (b:A->D->D)` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN EXISTS_TAC `Y:D->bool` THEN
    ASM_REWRITE_TAC[SUBSET_DIFF; IN_DIFF] THEN
    MAP_EVERY X_GEN_TAC [`g:A`; `z:D`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_action]; ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A`
        STRIP_ASSUME_TAC) o
      check (fun th -> is_conj(concl th) &&
        can (find_term (fun t -> t = `(b:A->D->D) g z`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `group_mul C (group_inv C g) (c:A)` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    TRANS_TAC EQ_TRANS `(b:A->D->D) (group_inv C g) (b c y0)` THEN CONJ_TAC
        THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_ACTION_MUL THEN
      EXISTS_TAC `Y:D->bool` THEN ASM_SIMP_TAC[GROUP_INV];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`C:A group`; `Y:D->bool`; `b:A->D->D`; `g:A`; `z:D`]
        GROUP_ACTION_LINV) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(O1:B->bool) SUBSET X /\ (O2:D->bool) SUBSET Y` STRIP_ASSUME_TAC
  THENL [ASM_SIMP_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(O1:B->bool) /\ FINITE(O2:D->bool) /\ FINITE(D:A->bool)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THENL
     [EXISTS_TAC `X:B->bool`; EXISTS_TAC `Y:D->bool`;
      EXISTS_TAC `group_carrier C:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_orbit C (X:B->bool) (a:A->B->B) x0 = O1 /\
                group_orbit C (Y:D->bool) (b:A->D->D) y0 = O2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["O1"; "O2"] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(D:A->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `group_id C:A` THEN
    UNDISCH_TAC `(D:A->bool) subgroup_of C` THEN SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(O1:B->bool) = CARD(O2:D->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`C:A group`; `X:B->bool`; `a:A->B->B`; `x0:B`]
      ORBIT_STABILIZER_MUL) THEN
    MP_TAC(ISPECL [`C:A group`; `Y:D->bool`; `b:A->D->D`; `y0:D`]
      ORBIT_STABILIZER_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(CARD(D:A->bool) = 0)` THEN
    SPEC_TAC(`CARD(D:A->bool)`,`d:num`) THEN
    SPEC_TAC(`CARD(group_carrier C:A->bool)`,`n0:num`) THEN
    SPEC_TAC(`CARD(O1:B->bool)`,`u:num`) THEN
    SPEC_TAC(`CARD(O2:D->bool)`,`v:num`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    MP_TAC(SPECL [`u:num`; `v:num`; `d:num`] EQ_MULT_RCANCEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier C
        ==> CARD {x | x IN X /\ (a:A->B->B) c x = x} =
            CARD {x | x IN X DIFF O1 /\ a c x = x} +
            (if c IN D then CARD(O1:B->bool) else 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN X /\ (a:A->B->B) c x = x} =
      {x | x IN X DIFF O1 /\ a c x = x} UNION
      (if c IN D then O1 else {})`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_UNION; IN_DIFF] THEN
      ASM_CASES_TAC `(x:B) IN O1` THEN ASM_REWRITE_TAC[] THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
          is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
          can (find_term (fun t -> t = `D:A->bool`)) (concl th) &&
          can (find_term (fun t -> t = `O1:B->bool`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
        UNDISCH_TAC `group_stabilizer C (a:A->B->B) x = D` THEN
        REWRITE_TAC[EXTENSION; group_stabilizer; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[];
        COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_IN_EMPTY]];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {x | x IN X DIFF O1 /\ (a:A->B->B) c x = x}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_SIMP_TAC[FINITE_DIFF]; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[UNION_EMPTY; ADD_CLAUSES] THEN
    MATCH_MP_TAC CARD_UNION THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_DIFF; NOT_IN_EMPTY] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier C
        ==> CARD {x | x IN Y /\ (b:A->D->D) c x = x} =
            CARD {x | x IN Y DIFF O2 /\ b c x = x} +
            (if c IN D then CARD(O2:D->bool) else 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN Y /\ (b:A->D->D) c x = x} =
      {x | x IN Y DIFF O2 /\ b c x = x} UNION
      (if c IN D then O2 else {})`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:D` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_UNION; IN_DIFF] THEN
      ASM_CASES_TAC `(x:D) IN O2` THEN ASM_REWRITE_TAC[] THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `x:D` o check (fun th ->
          is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
          can (find_term (fun t -> t = `D:A->bool`)) (concl th) &&
          can (find_term (fun t -> t = `O2:D->bool`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
        UNDISCH_TAC `group_stabilizer C (b:A->D->D) x = D` THEN
        REWRITE_TAC[EXTENSION; group_stabilizer; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[];
        COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_IN_EMPTY]];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {x | x IN Y DIFF O2 /\ (b:A->D->D) c x = x}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_SIMP_TAC[FINITE_DIFF]; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[UNION_EMPTY; ADD_CLAUSES] THEN
    MATCH_MP_TAC CARD_UNION THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_DIFF; NOT_IN_EMPTY] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_stabilizer C (a:A->B->B) x0 = D` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `x0:B` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `O1:B->bool`)) (concl th) &&
      can (find_term (fun t -> t = `D:A->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x0:B) IN O1 /\ (y0:D) IN O2` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN EXISTS_TAC `group_id C:A` THEN
    REWRITE_TAC[GROUP_ID] THEN ASM_SMT_TAC[group_action];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `CARD(X DIFF O1:B->bool)` o check (fun th ->
    is_forall(concl th) && can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "<")) (concl th))) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      is_var(rhs(concl th)) && fst(dest_var(rhs(concl th))) = "n")) THEN
    MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`X DIFF O1:B->bool`; `a:A->B->B`; `Y DIFF O2:D->bool`; `b:A->D->D`]) THEN
  ASM_SIMP_TAC[FINITE_DIFF] THEN ANTS_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `c:A` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "CARD")) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "subgroup_of")) (concl th))))) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `f1:B->D` STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC GROUP_ACTIONS_ISOMORPHIC_ADD_ORBIT THEN
  MAP_EVERY EXISTS_TAC [`x0:B`; `y0:D`; `f1:B->D`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Copies at num->A and short exact sequences moved along isomorphisms.      *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_ISOMORPHIC_NUM_COPY = prove
 (`!k G (M:B group#(A->B->B)) (act:K->B->B).
        field k /\ group_module k G M act /\ FINITE(group_carrier(FST M))
        ==> ?(N:(num->A)group#(A->(num->A)->(num->A))) act' f.
              group_module k G N act' /\ FINITE(group_carrier(FST N)) /\
              group_module_homomorphism k G (M,N) (act,act') f /\
              module_isomorphism k (M,N) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`]
    FINITE_MODULE_ISOMORPHIC_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` MP_TAC) THEN
  SUBST1_TAC(SYM(ISPEC `M:B group#(A->B->B)` PAIR)) THEN
  SUBST1_TAC(SYM(ISPEC `free_module (k:A ring) {i:num | i < d}` PAIR)) THEN
  REWRITE_TAC[isomorphic_module; PAIR] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:B->num->A`) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`;
                 `free_module (k:A ring) {i:num | i < d}`; `f:B->num->A`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':(num->A)->B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> aconv (concl th)
     `module_isomorphism k (M:B group#(A->B->B),free_module k {i:num | i < d})
        (f:B->num->A)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> aconv (concl th)
     `module_isomorphism k (free_module k {i:num | i < d},M:B group#(A->B->B))
        (f':(num->A)->B)`)) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M:B group#(A->B->B)))
         ==> (f:B->num->A) x IN
             group_carrier(FST(free_module (k:A ring) {i:num | i < d}))) /\
    (!y. y IN group_carrier(FST(free_module (k:A ring) {i:num | i < d}))
         ==> (f':(num->A)->B) y IN group_carrier(FST(M:B group#(A->B->B))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`free_module (k:A ring) {i:num | i < d}`;
    `\g:K y. (f:B->num->A)((act:K->B->B) g ((f':(num->A)->B) y))`;
    `f:B->num->A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_module; MODULE_FREE_MODULE; group_action] THEN
    ASM_SIMP_TAC[GROUP_ID] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\y. (f:B->num->A)((act:K->B->B) g ((f':(num->A)->B) y))) =
      f o act g o f'`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
           EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[]) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I
        [group_module] o
      check (fun th -> concl th = `group_module k G (M:B group#(A->B->B))
          (act:K->B->B)`)) THEN
    ASM_SIMP_TAC[];
    UNDISCH_TAC `module_isomorphism k
      (M:B group#(A->B->B),free_module k {i:num | i < d}) (f:B->num->A)` THEN
    REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    ASM_SIMP_TAC[group_module_homomorphism]]);;

(* ------------------------------------------------------------------------- *)
(* Additive functions. kappa is integer-valued on G-modules with carrier     *)
(* type num->A and additive on short exact sequences with finite middle      *)
(* term; the hypothesis is written out in each statement.                    *)
(* ------------------------------------------------------------------------- *)

let ADDITIVE_ON_GROUP_MODULES_SHORT_EXACT = prove
 (`!k (G:K group)
    (kappa:(num->A)group#(A->(num->A)->(num->A))->(K->(num->A)->(num->A))->int)
    (M1:B group#(A->B->B)) act1 (M2:C group#(A->C->C)) act2
    (M3:D group#(A->D->D)) act3 u v N1 a1 N2 a2 N3 a3 f1 f2 f3.
        (!M1 act1 M2 act2 M3 act3 u v.
           group_module k G M1 act1 /\ group_module k G M2 act2 /\
           group_module k G M3 act3 /\ FINITE(group_carrier(FST M2)) /\
           group_module_homomorphism k G (M1,M2) (act1,act2) u /\
           group_module_homomorphism k G (M2,M3) (act2,act3) v /\
           short_exact_module_sequence k (M1,M2,M3) (u,v)
           ==> kappa M2 act2 = kappa M1 act1 + kappa M3 act3) /\
        group_module k G M1 act1 /\ group_module k G M2 act2 /\
        group_module k G M3 act3 /\ FINITE(group_carrier(FST M2)) /\
        group_module_homomorphism k G (M1,M2) (act1,act2) u /\
        group_module_homomorphism k G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence k (M1,M2,M3) (u,v) /\
        group_module k G N1 a1 /\ group_module k G N2 a2 /\
        group_module k G N3 a3 /\
        group_module_homomorphism k G (M1,N1) (act1,a1) f1 /\
        module_isomorphism k (M1,N1) f1 /\
        group_module_homomorphism k G (M2,N2) (act2,a2) f2 /\
        module_isomorphism k (M2,N2) f2 /\
        group_module_homomorphism k G (M3,N3) (act3,a3) f3 /\
        module_isomorphism k (M3,N3) f3
        ==> kappa N2 a2 = kappa N1 a1 + kappa N3 a3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `N1:(num->A)group#(A->(num->A)->(num->A))`;
                 `act1:K->B->B`; `a1:K->(num->A)->(num->A)`; `f1:B->num->A`]
    GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:(num->A)->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `N2:(num->A)group#(A->(num->A)->(num->A))`;
                 `act2:K->C->C`; `a2:K->(num->A)->(num->A)`; `f2:C->num->A`]
    GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g2:(num->A)->C` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    length(fst(strip_forall(concl th))) = 8)) THEN
  MAP_EVERY EXISTS_TAC
   [`(f2:C->num->A) o (u:B->C) o (g1:(num->A)->B)`;
    `(f3:D->num->A) o (v:C->D) o (g2:(num->A)->C)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `module_isomorphism k
      (M2:C group#(A->C->C),N2:(num->A)group#(A->(num->A)->(num->A)))
      (f2:C->num->A)` THEN
    REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `M2:C group#(A->C->C)` THEN EXISTS_TAC `act2:K->C->C` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `M1:B group#(A->B->B)` THEN EXISTS_TAC `act1:K->B->B` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `M3:D group#(A->D->D)` THEN EXISTS_TAC `act3:K->D->D` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `M2:C group#(A->C->C)` THEN EXISTS_TAC `act2:K->C->C` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SHORT_EXACT_MODULE_SEQUENCE_ISOMORPHISMS THEN
    MAP_EVERY EXISTS_TAC [`M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
                          `M3:D group#(A->D->D)`] THEN
    ASM_REWRITE_TAC[]]);;

let ADDITIVE_ON_GROUP_MODULES_ISOMORPHISM = prove
 (`!k (G:K group)
    (kappa:(num->A)group#(A->(num->A)->(num->A))->(K->(num->A)->(num->A))->int).
        (!M1 act1 M2 act2 M3 act3 u v.
           group_module k G M1 act1 /\ group_module k G M2 act2 /\
           group_module k G M3 act3 /\ FINITE(group_carrier(FST M2)) /\
           group_module_homomorphism k G (M1,M2) (act1,act2) u /\
           group_module_homomorphism k G (M2,M3) (act2,act3) v /\
           short_exact_module_sequence k (M1,M2,M3) (u,v)
           ==> kappa M2 act2 = kappa M1 act1 + kappa M3 act3)
        ==> !M act N act' f.
              group_module k G M act /\ group_module k G N act' /\
              FINITE(group_carrier(FST M)) /\
              group_module_homomorphism k G (M,N) (act,act') f /\
              module_isomorphism k (M,N) f
              ==> kappa N act' = kappa M act`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`V:(num->A)group`; `e:A->(num->A)->(num->A)`; `act:K->(num->A)->(num->A)`;
    `W:(num->A)group`; `e':A->(num->A)->(num->A)`;
    `act':K->(num->A)->(num->A)`; `f:(num->A)->(num->A)`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION o check (fun th -> concl th =
      `group_module k (G:K group) (V:(num->A)group,e:A->(num->A)->(num->A))
         (act:K->(num->A)->(num->A))`)) THEN
  ABBREV_TAC `Z = (subgroup_generated (V:(num->A)group) {group_id V},
                   (e:A->(num->A)->(num->A)))` THEN
  SUBGOAL_THEN
   `group_module k (G:K group) (Z:(num->A)group#(A->(num->A)->(num->A)))
      (act:K->(num->A)->(num->A)) /\
    group_carrier(FST Z) = {group_id V} /\
    group_id(FST Z) = group_id V`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN REWRITE_TAC[FST; CONJUNCT2 SUBGROUP_GENERATED] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; TRIVIAL_SUBGROUP_OF] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                   `(V:(num->A)group,(e:A->(num->A)->(num->A)))`;
                   `act:K->(num->A)->(num->A)`; `{group_id(V:(num->A)group)}`]
      GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[group_submodule; IN_SING] THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (Z:(num->A)group#(A->(num->A)->(num->A)),
       (V:(num->A)group,(e:A->(num->A)->(num->A))))
      (\x. x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(kappa:(num->A)group#(A->(num->A)->(num->A))->(K->(num->A)->(num->A))->int)
      Z act = &0`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`Z:(num->A)group#(A->(num->A)->(num->A))`;
      `act:K->(num->A)->(num->A)`;
      `Z:(num->A)group#(A->(num->A)->(num->A))`;
      `act:K->(num->A)->(num->A)`;
      `Z:(num->A)group#(A->(num->A)->(num->A))`;
      `act:K->(num->A)->(num->A)`; `\x:num->A. x`; `\x:num->A. x`]) THEN
    ANTS_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
    ASM_REWRITE_TAC[FINITE_SING; GROUP_MODULE_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_MONOMORPHISM_GEN;
                MODULE_EPIMORPHISM_GEN; MODULE_EXACTNESS_GEN;
                MODULE_HOMOMORPHISM_ID; group_image; group_kernel] THEN
    ASM_REWRITE_TAC[IMAGE_ID] THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`Z:(num->A)group#(A->(num->A)->(num->A))`; `act:K->(num->A)->(num->A)`;
    `(V:(num->A)group,(e:A->(num->A)->(num->A)))`;
    `act:K->(num->A)->(num->A)`;
    `(W:(num->A)group,(e':A->(num->A)->(num->A)))`;
    `act':K->(num->A)->(num->A)`; `\x:num->A. x`;
    `f:(num->A)->(num->A)`]) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[] THEN INT_ARITH_TAC] THEN
  ASM_REWRITE_TAC[FST] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[group_module_homomorphism] THEN EXPAND_TAC "Z" THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_MONOMORPHISM_GEN;
              MODULE_EPIMORPHISM_GEN; MODULE_EXACTNESS_GEN; group_image;
              group_kernel] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o
    check (fun th -> can (find_term ((=) `f:(num->A)->(num->A)`)) (concl th) &&
                     can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "module_isomorphism")) (concl th)))
                           THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; FST] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism] o check (fun th ->
      concl th = `group_homomorphism (V:(num->A)group,W:(num->A)group)
                    (f:(num->A)->(num->A))`)) THEN
  ASM_REWRITE_TAC[IMAGE_ID] THEN
  REWRITE_TAC[EXTENSION; IN_SING; IN_ELIM_THM] THEN
  ASM_SMT_TAC[GROUP_ID]);;

let ADDITIVE_ON_GROUP_MODULES_TRIVIAL = prove
 (`!k (G:K group)
    (kappa:(num->A)group#(A->(num->A)->(num->A))->(K->(num->A)->(num->A))->int)
    M act.
        (!M1 act1 M2 act2 M3 act3 u v.
           group_module k G M1 act1 /\ group_module k G M2 act2 /\
           group_module k G M3 act3 /\ FINITE(group_carrier(FST M2)) /\
           group_module_homomorphism k G (M1,M2) (act1,act2) u /\
           group_module_homomorphism k G (M2,M3) (act2,act3) v /\
           short_exact_module_sequence k (M1,M2,M3) (u,v)
           ==> kappa M2 act2 = kappa M1 act1 + kappa M3 act3) /\
        group_module k G M act /\ trivial_group(FST M)
        ==> kappa M act = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`M:(num->A)group#(A->(num->A)->(num->A))`; `act:K->(num->A)->(num->A)`;
    `M:(num->A)group#(A->(num->A)->(num->A))`; `act:K->(num->A)->(num->A)`;
    `M:(num->A)group#(A->(num->A)->(num->A))`; `act:K->(num->A)->(num->A)`;
    `\x:num->A. x`; `\x:num->A. x`]) THEN
  ANTS_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [trivial_group]) THEN
  ASM_REWRITE_TAC[FINITE_SING; GROUP_MODULE_HOMOMORPHISM_ID] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  ASM_REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_MONOMORPHISM_GEN;
                  MODULE_EPIMORPHISM_GEN; MODULE_EXACTNESS_GEN;
                  MODULE_HOMOMORPHISM_ID; group_image; group_kernel;
                  IMAGE_ID] THEN
  SET_TAC[]);;

let ADDITIVE_ON_GROUP_MODULES_PERMUTATION_UNIONS = prove
 (`!k (G:K group)
    (kappa:(num->A)group#(A->(num->A)->(num->A))->(K->(num->A)->(num->A))->int)
    (M:(num->A)group#(A->(num->A)->(num->A))) act (a:K->B->B)
    (J:I->bool) (P:I->B->bool).
        field k /\
        (!M1 act1 M2 act2 M3 act3 u v.
           group_module k G M1 act1 /\ group_module k G M2 act2 /\
           group_module k G M3 act3 /\ FINITE(group_carrier(FST M2)) /\
           group_module_homomorphism k G (M1,M2) (act1,act2) u /\
           group_module_homomorphism k G (M2,M3) (act2,act3) v /\
           short_exact_module_sequence k (M1,M2,M3) (u,v)
           ==> kappa M2 act2 = kappa M1 act1 + kappa M3 act3) /\
        group_module k G M act /\ FINITE(group_carrier(FST M)) /\
        FINITE J /\
        group_action G (UNIONS(IMAGE P J)) a /\ FINITE(UNIONS(IMAGE P J)) /\
        (!j g x. j IN J /\ g IN group_carrier G /\ x IN P j ==> a g x IN P j) /\
        (!i j. i IN J /\ j IN J /\ ~(i = j) ==> DISJOINT (P i) (P j))
        ==> !V actV W actW.
              group_module k G V actV /\
              (?f. group_module_homomorphism k G
                    (product_module (UNIONS(IMAGE P J)) (\x. M),V)
                    ((\g f. RESTRICTION (UNIONS(IMAGE P J))
                              (\x. act g (f(a (group_inv G g) x)))),actV) f /\
                   module_isomorphism k
                    (product_module (UNIONS(IMAGE P J)) (\x. M),V) f) /\
              (!j. j IN J
                   ==> group_module k G (W j) (actW j) /\
                       ?f. group_module_homomorphism k G
                            (product_module (P j) (\x. M),W j)
                            ((\g f. RESTRICTION (P j)
                                      (\x. act g (f(a (group_inv G g) x)))),
                             actW j) f /\
                           module_isomorphism k
                            (product_module (P j) (\x. M),W j) f)
              ==> kappa V actV = isum J (\j. kappa (W j) (actW j))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p /\ q /\ r /\ s /\ t /\ u ==> v <=>
                          p /\ q /\ r /\ s ==> t ==> u ==> v`] THEN
  STRIP_TAC THEN SPEC_TAC(`J:I->bool`,`J:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [(REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; ISUM_CLAUSES; NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ADDITIVE_ON_GROUP_MODULES_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `G:K group`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`FST(product_module {} (\x:B.
      (M:(num->A)group#(A->(num->A)->(num->A)))))`;
                 `FST(V:(num->A)group#(A->(num->A)->(num->A)))`]
    ISOMORPHIC_GROUP_TRIVIALITY) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[isomorphic_group] THEN EXISTS_TAC `f:(B->num->A)->(num->A)` THEN
    UNDISCH_TAC `module_isomorphism k
      (product_module {} (\x:B. (M:(num->A)group#(A->(num->A)->(num->A)))),
       V:(num->A)group#(A->(num->A)->(num->A))) (f:(B->num->A)->(num->A))` THEN
    SIMP_TAC[MODULE_ISOMORPHISM_GEN];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[product_module; FST; TRIVIAL_PRODUCT_GROUP; NOT_IN_EMPTY]]);
    MAP_EVERY X_GEN_TAC [`j0:I`; `J:I->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IMAGE_CLAUSES; UNIONS_INSERT] THEN
  ABBREV_TAC `U = UNIONS(IMAGE (P:I->B->bool) J)` THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC
   [`V:(num->A)group#(A->(num->A)->(num->A))`; `actV:K->(num->A)->(num->A)`;
    `W:I->(num->A)group#(A->(num->A)->(num->A))`;
    `actW:I->K->(num->A)->(num->A)`] THEN
  STRIP_TAC THEN
    SUBGOAL_THEN
   `(!j g x. j IN J /\ g IN group_carrier G /\ x IN (P:I->B->bool) j
             ==> (a:K->B->B) g x IN P j) /\
    (!i j. i IN J /\ j IN J /\ ~(i = j)
           ==> DISJOINT ((P:I->B->bool) i) (P j)) /\
    (!g x. g IN group_carrier G /\ x IN (P:I->B->bool) j0
           ==> (a:K->B->B) g x IN P j0) /\
    DISJOINT ((P:I->B->bool) j0) U`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `!j g x. j IN j0 INSERT J /\ g IN group_carrier G /\
                           x IN (P:I->B->bool) j ==> (a:K->B->B) g x IN P j`)
                               THEN
    MP_TAC(ASSUME `!i j. i IN j0 INSERT J /\ j IN j0 INSERT J /\ ~(i = j)
                         ==> DISJOINT ((P:I->B->bool) i) (P j)`) THEN
    MP_TAC(ASSUME `~((j0:I) IN J)`) THEN
    EXPAND_TAC "U" THEN
    REWRITE_TAC[IN_INSERT; DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY;
                IN_UNIONS; IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g x. g IN group_carrier G /\ x IN U ==> (a:K->B->B) g x IN U) /\
    FINITE U /\ FINITE ((P:I->B->bool) j0) /\
    (P j0 UNION U) DIFF P j0 = U`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ASSUME `!j g x. j IN J /\ g IN group_carrier G /\
                             x IN (P:I->B->bool) j
                                 ==> (a:K->B->B) g x IN P j`) THEN
      EXPAND_TAC "U" THEN REWRITE_TAC[IN_UNIONS; IN_IMAGE] THEN MESON_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `(P:I->B->bool) j0 UNION U` THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `(P:I->B->bool) j0 UNION U` THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[];
      MP_TAC(ASSUME `DISJOINT ((P:I->B->bool) j0) U`) THEN SET_TAC[]];
    ALL_TAC] THEN
    SUBGOAL_THEN `group_action G U (a:K->B->B) /\
                group_action G ((P:I->B->bool) j0) (a:K->B->B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN
    EXISTS_TAC `(P:I->B->bool) j0 UNION U` THEN ASM_REWRITE_TAC[] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`;
    `product_module U (\x:B. (M:(num->A)group#(A->(num->A)->(num->A))))`;
    `\g f. RESTRICTION U (\x:B. (act:K->(num->A)->(num->A)) g
                                  (f((a:K->B->B) (group_inv G g) x)))`]
   GROUP_MODULE_ISOMORPHIC_NUM_COPY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_PERMUTATION_MODULE] THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
    ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT; FINITE_RESTRICT];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`V':(num->A)group#(A->(num->A)->(num->A))`;
      `actV':K->(num->A)->(num->A)`; `f':(B->num->A)->(num->A)`] THEN
    STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "isum"))
        (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`V':(num->A)group#(A->(num->A)->(num->A))`;
    `actV':K->(num->A)->(num->A)`;
    `W:I->(num->A)group#(A->(num->A)->(num->A))`;
    `actW:I->K->(num->A)->(num->A)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `f':(B->num->A)->(num->A)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `j:I` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `actW:I->K->(num->A)->(num->A)`)) (concl th))) THEN
      ASM_REWRITE_TAC[IN_INSERT]];
    DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `j0:I` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `actW:I->K->(num->A)->(num->A)`)) (concl th))) THEN
  REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `fj0:(B->num->A)->(num->A)` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `(P:I->B->bool) j0 UNION U`;
                 `a:K->B->B`; `M:(num->A)group#(A->(num->A)->(num->A))`;
                 `act:K->(num->A)->(num->A)`; `(P:I->B->bool) j0`]
    SHORT_EXACT_PERMUTATION_MODULE) THEN
  ASM_REWRITE_TAC[SUBSET_UNION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`;
    `kappa:(num->A)group#(A->(num->A)->(num->A))->(K->(num->A)->(num->A))->int`;
    `product_module ((P:I->B->bool) j0)
      (\x:B. (M:(num->A)group#(A->(num->A)->(num->A))))`;
    `\g f. RESTRICTION ((P:I->B->bool) j0)
             (\x:B. (act:K->(num->A)->(num->A)) g
                      (f((a:K->B->B) (group_inv G g) x)))`;
    `product_module ((P:I->B->bool) j0 UNION U)
      (\x:B. (M:(num->A)group#(A->(num->A)->(num->A))))`;
    `\g f. RESTRICTION ((P:I->B->bool) j0 UNION U)
             (\x:B. (act:K->(num->A)->(num->A)) g
                      (f((a:K->B->B) (group_inv G g) x)))`;
    `product_module U (\x:B. (M:(num->A)group#(A->(num->A)->(num->A))))`;
    `\g f. RESTRICTION U (\x:B. (act:K->(num->A)->(num->A)) g
                                  (f((a:K->B->B) (group_inv G g) x)))`;
    `\f. RESTRICTION ((P:I->B->bool) j0 UNION U)
           (\x:B. if x IN P j0 then f x
                  else group_id(FST(M:(num->A)group#(A->(num->A)->(num->A)))))`;
    `\f:B->num->A. RESTRICTION U f`;
    `(W:I->(num->A)group#(A->(num->A)->(num->A))) j0`;
    `(actW:I->K->(num->A)->(num->A)) j0`;
    `V:(num->A)group#(A->(num->A)->(num->A))`; `actV:K->(num->A)->(num->A)`;
    `V':(num->A)group#(A->(num->A)->(num->A))`;
    `actV':K->(num->A)->(num->A)`;
    `fj0:(B->num->A)->(num->A)`; `f:(B->num->A)->(num->A)`;
    `f':(B->num->A)->(num->A)`]
   ADDITIVE_ON_GROUP_MODULES_SHORT_EXACT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_PERMUTATION_MODULE] THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
    ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT; FINITE_RESTRICT] THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ISUM_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* Traces. The trace on a submodule and on the quotient, nilpotent           *)
(* endomorphisms, and characters at commuting unipotent multiples in         *)
(* characteristic p.                                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Trace of an endomorphism preserving a submodule: the sum of the traces on *)
(* the submodule and on the quotient.                                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_SUBMODULE_QUOTIENT = prove
 (`!k (M:B group#(A->B->B)) s (f:B->B).
        field k /\ module k M /\ FINITE(group_carrier(FST M)) /\
        submodule k M s /\ module_homomorphism k (M,M) f /\
        (!x. x IN s ==> f x IN s)
        ==> module_trace k M f =
            ring_add k (module_trace k (subgroup_generated (FST M) s,SND M) f)
                       (module_trace k (quotient_module M s)
                         (\X. right_coset (FST M) s (f (@x. x IN X))))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`V:B group`; `e:A->B->B`; `s:B->bool`; `f:B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sclos") o
    GEN_REWRITE_RULE I [submodule] o
    check (fun th -> concl th = `submodule k (V:B group,e:A->B->B) s`)) THEN
  SUBGOAL_THEN `(s:B->bool) normal_subgroup_of V` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`; `s:B->bool`]
    MODULE_SUBMODULE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(V:B group,e:A->B->B)`; `s:B->bool`]
    MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[quotient_module] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`; `s:B->bool`]
    MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[quotient_module; module_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`; `s:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`V:B group`; `s:B->bool`] ABELIAN_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[quotient_module] THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated V (s:B->bool)`; `e:A->B->B`]
    MODULE_BASIS_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `bs:B->bool`) THEN
  MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`; `s:B->bool`;
                 `bs:B->bool`] MODULE_BASIS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`; `bs:B->bool`]
    MODULE_INDEPENDENT_EXTENDS_TO_BASIS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `bt = (b:B->bool) DIFF bs` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET o check (fun th ->
    concl th = `module_basis (k:A ring) (V:B group,e:A->B->B) b`)) THEN
  SUBGOAL_THEN
   `FINITE(b:B->bool) /\ FINITE(bs:B->bool) /\ FINITE(bt:B->bool) /\
    module_span k (V:B group,e:A->B->B) b = group_carrier V /\
    DISJOINT bs bt /\ bt SUBSET group_carrier V /\ bt SUBSET b /\
    bs SUBSET group_carrier V`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis (k:A ring) (V:B group,e:A->B->B) b` THEN
    REWRITE_TAC[module_basis] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier(V:B group)` THEN ASM_REWRITE_TAC[]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (right_coset V s) (bt:B->bool) SUBSET
    group_carrier(quotient_group V s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE; ETA_AX] THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span k (quotient_group V s,
                   (\a c. group_setmul V s (IMAGE ((e:A->B->B) a) c)))
      (IMAGE (right_coset V s) (bt:B->bool)) =
    group_carrier(quotient_group V s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE; ETA_AX] THEN
    MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`; `s:B->bool`;
                   `b:B->bool`] MODULE_SPAN_QUOTIENT_MODULE) THEN
    ASM_REWRITE_TAC[quotient_module] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN
    X_GEN_TAC `Y:B->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) o
      CONJUNCT2) THEN
    SUBGOAL_THEN `(y:B) IN group_carrier V` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(y:B) IN bt` THENL
     [MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `right_coset V s (y:B) = group_id(quotient_group V s)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP_ID; RIGHT_COSET_EQ_SUBGROUP] THEN
      ASM SET_TAC[];
      MATCH_MP_TAC MODULE_SPAN_0 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_basis k (quotient_group V s,
                    (\a c. group_setmul V s (IMAGE ((e:A->B->B) a) c)))
      (IMAGE (right_coset V s) (bt:B->bool)) /\
    (!y z. y IN bt /\ z IN bt /\ right_coset V s y = right_coset V s z
           ==> y = z)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(V:B group,e:A->B->B)`; `s:B->bool`]
      MODULE_DIMENSION_QUOTIENT) THEN
    ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE; FST; SND;
                 quotient_module] THEN
    MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`; `b:B->bool`]
      MODULE_DIMENSION_EQ_CARD) THEN
    MP_TAC(ISPECL [`k:A ring`; `subgroup_generated V (s:B->bool)`;
                   `e:A->B->B`; `bs:B->bool`] MODULE_DIMENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(fun th -> ASSUME_TAC(last(CONJUNCTS th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `quotient_group V (s:B->bool)`;
                   `\a c. group_setmul V s (IMAGE ((e:A->B->B) a) c)`;
                   `IMAGE (right_coset V s) (bt:B->bool)`]
      MODULE_SPANNING_CONTAINS_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cq:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `FINITE(IMAGE (right_coset V s) (bt:B->bool))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(cq:(B->bool)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (right_coset V s) (bt:B->bool)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `quotient_group V (s:B->bool)`;
                   `\a c. group_setmul V s (IMAGE ((e:A->B->B) a) c)`;
                   `cq:(B->bool)->bool`] MODULE_DIMENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `CARD(b:B->bool) = CARD(bs:B->bool) + CARD(bt:B->bool)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `b:B->bool = bs UNION bt` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC CARD_UNION THEN ASM_REWRITE_TAC[GSYM DISJOINT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `CARD(cq:(B->bool)->bool) <= CARD(IMAGE (right_coset V s) (bt:B->bool)) /\
      CARD(IMAGE (right_coset V s) (bt:B->bool)) <= CARD bt`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_SUBSET; CARD_IMAGE_LE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `CARD(cq:(B->bool)->bool) = CARD(IMAGE (right_coset V s) (bt:B->bool)) /\
      CARD(IMAGE (right_coset V s) (bt:B->bool)) = CARD(bt:B->bool)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `cq = IMAGE (right_coset V s) (bt:B->bool)`
       (fun th -> ASM_REWRITE_TAC[SYM th]) THEN
      MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`right_coset V (s:B->bool)`; `bt:B->bool`]
        CARD_IMAGE_EQ_INJ) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
      ((subgroup_generated V s,e),(subgroup_generated V s,(e:A->B->B)))
      (f:B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(V:B group,e:A->B->B)`;
                   `(V:B group,e:A->B->B)`; `s:B->bool`; `f:B->B`]
      MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(subgroup_generated (V:B group) s,(e:A->B->B))`;
                   `(V:B group,e:A->B->B)`; `s:B->bool`; `f:B->B`]
      MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated V (s:B->bool)`; `e:A->B->B`;
                 `f:B->B`; `bs:B->bool`] MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP MODULE_BASIS_SUBSET o
        check (fun th -> concl th =
          `module_basis k (subgroup_generated V (s:B->bool),e:A->B->B) bs`));
      UNDISCH_TAC
       `module_basis k (subgroup_generated V (s:B->bool),e:A->B->B) bs` THEN
      SIMP_TAC[module_basis]];
    DISCH_THEN(X_CHOOSE_THEN `c:B->B->A`
      (CONJUNCTS_THEN2 (LABEL_TAC "ccoef") (LABEL_TAC "cmat")))] THEN
  SUBGOAL_THEN
   `module_trace k (subgroup_generated V s,e:A->B->B) f =
    ring_sum k bs (\y. (c:B->B->A) y y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_BASIS THEN ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`]
    MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A`
    (CONJUNCTS_THEN2 (LABEL_TAC "acoef") (LABEL_TAC "amat"))) THEN
  SUBGOAL_THEN
   `module_trace k (V:B group,e:A->B->B) f = ring_sum k b (\y. (a:B->B->A) y y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_BASIS THEN ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN bs ==> (a:B->B->A) y y = c y y` (LABEL_TAC "diag")
  THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN b` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(V:B group,e:A->B->B)`; `b:B->bool`;
                   `(a:B->B->A) y`;
                   `\z:B. if z IN bs then (c:B->B->A) y z else ring_0 k`]
      MODULE_BASIS_COORDINATES_UNIQUE) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `z:B` THEN DISCH_TAC THEN CONJ_TAC THENL
         [USE_THEN "acoef" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
          USE_THEN "ccoef" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(f:B->B) y` THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "amat" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "cmat" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(y:B) IN bs`)]) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_SUBGROUP_GENERATED o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        USE_THEN "sclos" MATCH_MP_TAC THEN CONJ_TAC THENL
         [USE_THEN "ccoef" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ASM SET_TAC[]];
        DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `group_sum V bs
          (\z:B. (e:A->B->B)
             (if z IN bs then (c:B->B->A) y z else ring_0 k) z)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `z:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(z:B) IN group_carrier V` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        MODULE_ASM_SIMP_TAC[];
        MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`; `s:B->bool`;
                 `quotient_group V (s:B->bool)`;
                 `\a c. group_setmul V s (IMAGE ((e:A->B->B) a) c)`;
                 `\x:B. right_coset V s ((f:B->B) x)`]
    QUOTIENT_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[quotient_module] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `(V:B group,e:A->B->B)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(x:B) IN group_carrier V /\ (f:B->B) x IN s /\
        f x IN group_carrier V`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_ID; RIGHT_COSET_EQ_SUBGROUP]];
    DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->(B->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gq")))] THEN
  SUBGOAL_THEN
   `module_trace k
     (quotient_group V s,
      (\a c. group_setmul V s (IMAGE ((e:A->B->B) a) c)))
     (\X. right_coset V s ((f:B->B) (@x. x IN X))) =
    module_trace k
     (quotient_group V s,(\a c. group_setmul V s (IMAGE (e a) c))) g`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE; ETA_AX; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ABBREV_TAC `w = @w:B. w IN right_coset V s x` THEN
    SUBGOAL_THEN `(w:B) IN right_coset V s x` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:B` THEN
      ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:B) IN group_carrier V` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`V:B group`; `s:B->bool`; `x:B`] RIGHT_COSET) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `right_coset V s (w:B) = right_coset V s x` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RIGHT_COSET_EQ; group_div] THEN
      UNDISCH_TAC `(w:B) IN right_coset V s x` THEN
      ASM_SIMP_TAC[IN_RIGHT_COSET];
      ALL_TAC] THEN
    REMOVE_THEN "gq" (fun th -> ASM_SIMP_TAC[GSYM th]);
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `rep:(B->bool)->B` o
    GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE] o
    check (fun th -> is_forall(concl th) &&
      can (term_match [] `!y z. y IN bt /\ z IN bt /\
                                right_coset V s y = right_coset V s z
                                ==> y = (z:B)`) (concl th))) THEN
  SUBGOAL_THEN
   `module_trace k
     (quotient_group V s,
      (\a c. group_setmul V s (IMAGE ((e:A->B->B) a) c))) g =
    ring_sum k bt (\y. (a:B->B->A) y y)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k (IMAGE (right_coset V s) (bt:B->bool))
        (\Y. (a:B->B->A) (rep Y) (rep Y))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`k:A ring`; `right_coset V (s:B->bool)`;
                     `\Y. (a:B->B->A) ((rep:(B->bool)->B) Y) (rep Y)`;
                     `bt:B->bool`]
        RING_SUM_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[o_THM]] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `(quotient_group V s,
        (\a c. group_setmul V s (IMAGE ((e:A->B->B) a) c)))`;
      `g:(B->bool)->(B->bool)`; `IMAGE (right_coset V s) (bt:B->bool)`;
      `\Y Z. (a:B->B->A) ((rep:(B->bool)->B) Y) (rep Z)`]
      MODULE_TRACE_BASIS) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN USE_THEN "acoef" MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN b /\ y IN group_carrier V` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "gq" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "amat" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`;
                   `quotient_group V (s:B->bool)`;
                   `\a c. group_setmul V s (IMAGE ((e:A->B->B) a) c)`;
                   `right_coset V (s:B->bool)`; `b:B->bool`;
                   `(a:B->B->A) y`] MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      USE_THEN "acoef" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum (quotient_group V s) bt
        (\z:B. group_setmul V s
                 (IMAGE ((e:A->B->B) ((a:B->B->A) y z)) (right_coset V s z)))`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:B` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(z:B) IN bs /\ z IN group_carrier V` STRIP_ASSUME_TAC
      THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(a:B->B->A) y z IN ring_carrier k` ASSUME_TAC THENL
       [USE_THEN "acoef" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
      MODULE_ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN
      USE_THEN "sclos" MATCH_MP_TAC THEN ASM SET_TAC[];
      MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[o_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `b:B->bool = bs UNION bt` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_UNION] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN USE_THEN "diag" (fun th -> SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* A nilpotent endomorphism of a finite vector space has trace zero.         *)
(* Compare ALGEBRA_TRACE_NILPOTENT (Library/ring_det.ml), the algebra_trace  *)
(* version.                                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_NILPOTENT = prove
 (`!k (M:B group#(A->B->B)) (f:B->B) n.
        field k /\ module k M /\ FINITE(group_carrier(FST M)) /\
        module_homomorphism k (M,M) f /\
        (!x. x IN group_carrier(FST M) ==> ITER n f x = group_id(FST M))
        ==> module_trace k M f = ring_0 k`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  X_GEN_TAC `V:B group` THEN
  WF_INDUCT_TAC `CARD(group_carrier(V:B group))` THEN
  FIRST_X_ASSUM(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC [`e:A->B->B`; `f:B->B`; `n:num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!x. x IN group_carrier V ==> (f:B->B) x IN group_carrier V`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `!x. x IN group_carrier V ==> (f:B->B) x = group_id V` THENL
   [TRANS_TAC EQ_TRANS
     `module_trace k (V:B group,e:A->B->B) (\x. group_id V)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN ASM_REWRITE_TAC[FST]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`]
      MODULE_BASIS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:B->bool`) THEN
    MP_TAC(ISPECL [`k:A ring`; `(V:B group,e:A->B->B)`; `b:B->bool`]
      MODULE_TRACE_ZERO) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(V:B group)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_BASIS_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `e:A->B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `w = IMAGE (f:B->B) (group_carrier V)` THEN
  SUBGOAL_THEN `submodule k (V:B group,e:A->B->B) w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(V:B group,e:A->B->B)` THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  SUBGOAL_THEN `FINITE(w:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(w:B->bool) < CARD(group_carrier(V:B group))`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[LT_LE] THEN
    ASM_SIMP_TAC[CARD_IMAGE_LE; CARD_IMAGE_EQ_INJ] THEN
    DISCH_THEN(LABEL_TAC "finj") THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!m x y. x IN group_carrier V /\ y IN group_carrier V /\
              ITER m (f:B->B) x = ITER m f y ==> x = y`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[ITER_ALT] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "finj" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x:B = group_id V` (fun th -> ASM_REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `n:num`) THEN
    ASM_SIMP_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(V:B group,e:A->B->B)`; `w:B->bool`; `f:B->B`]
    MODULE_TRACE_SUBMODULE_QUOTIENT) THEN
  ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [EXPAND_TAC "w" THEN ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `module_trace k (subgroup_generated V w,e:A->B->B) f = ring_0 k`
  SUBST1_TAC THENL
   [REMOVE_THEN "ih" (MP_TAC o SPEC `subgroup_generated V (w:B->bool)`) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE; SUBGROUP_GENERATED] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(V:B group,e:A->B->B)`;
                     `(V:B group,e:A->B->B)`; `w:B->bool`; `f:B->B`]
        MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `(subgroup_generated (V:B group) w,
                                   (e:A->B->B))`;
                     `(V:B group,e:A->B->B)`; `w:B->bool`; `f:B->B`]
        MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      EXPAND_TAC "w" THEN ASM SET_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_trace k (quotient_module (V,e:A->B->B) w)
      (\X. right_coset V w ((f:B->B) (@x. x IN X))) = ring_0 k`
  SUBST1_TAC THENL
   [REWRITE_TAC[quotient_module] THEN
    MP_TAC(ISPECL [`k:A ring`; `(V:B group,e:A->B->B)`; `w:B->bool`]
      MODULE_QUOTIENT_MODULE) THEN
    ASM_REWRITE_TAC[quotient_module] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:B->bool) normal_subgroup_of V` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `module_trace k
       (quotient_group V w,
        (\a c. group_setmul V w (IMAGE ((e:A->B->B) a) c)))
       (\X. group_id(quotient_group V w))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE; ETA_AX; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ABBREV_TAC `y = @y:B. y IN right_coset V w x` THEN
      SUBGOAL_THEN `(y:B) IN right_coset V w x` ASSUME_TAC THENL
       [EXPAND_TAC "y" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:B` THEN
        ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
        ALL_TAC] THEN
      SUBGOAL_THEN `(y:B) IN group_carrier V` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`V:B group`; `w:B->bool`; `x:B`] RIGHT_COSET) THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(f:B->B) y IN w /\ f y IN group_carrier V`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "w" THEN ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `quotient_group V (w:B->bool)`;
                   `\a c. group_setmul V w (IMAGE ((e:A->B->B) a) c)`]
      MODULE_BASIS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `bq:(B->bool)->bool`) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `(quotient_group V (w:B->bool),
        (\a c. group_setmul V w (IMAGE ((e:A->B->B) a) c)))`;
      `bq:(B->bool)->bool`] MODULE_TRACE_ZERO) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(quotient_group V (w:B->bool))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE; ETA_AX; FINITE_IMAGE];
      MATCH_MP_TAC MODULE_BASIS_SUBSET THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `\a c. group_setmul V w (IMAGE ((e:A->B->B) a) c)`] THEN
      ASM_REWRITE_TAC[]];
    SIMP_TAC[RING_ADD_LZERO; RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* In characteristic p, an element u with u^(p^n) = 1 fixes a nonzero vector *)
(* of any nonzero u-stable subgroup of a finite module (PGROUP_ACTION_       *)
(* FIXPOINTS for the cyclic group generated by u). Helper for                *)
(* GROUP_CHARACTER_COMMUTING_UNIPOTENT.                                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_UNIPOTENT_FIXED_VECTOR = prove
 (`!k G (M:B group#(A->B->B)) (act:K->B->B) p u n w.
        prime p /\ ring_char k = p /\ group_module k G M act /\
        FINITE(group_carrier(FST M)) /\ u IN group_carrier G /\
        group_pow G u (p EXP n) = group_id G /\
        w subgroup_of FST M /\ (!x. x IN w ==> act u x IN w) /\
        ~(w = {group_id(FST M)})
        ==> ?x. x IN w /\ ~(x = group_id(FST M)) /\ act u x = x`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `p:num`; `u:K`; `n:num`; `w:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `FINITE(w:B->bool) /\ (group_id V:B) IN w` STRIP_ASSUME_TAC
  THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(V:B group)` THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of] o check
       (fun th -> concl th = `(w:B->bool) subgroup_of V`)) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?i. group_element_order G (u:K) = p EXP i`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `u:K`; `p EXP n`] GROUP_POW_EQ_ID) THEN
    ASM_SIMP_TAC[DIVIDES_PRIMEPOW] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated G {u:K}))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER; EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `pgroup {p} (subgroup_generated G {u:K})` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_PGROUP_SING; CARD_CYCLIC_SUBGROUP_ORDER] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m x. x IN w ==> (act:K->B->B) (group_pow G u m) x IN w`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[group_pow; GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `group_action (subgroup_generated G {u:K}) w (act:K->B->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN
    EXISTS_TAC `group_carrier(V:B group)` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_module]) THEN
      SIMP_TAC[FST];
      ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_EXPLICIT; IMP_CONJ;
                   RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p divides CARD(w:B->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `?x:B. x IN w /\ ~(x = group_id V)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN group_carrier V` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_element_order V (x:B) = p` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME] THEN
      SUBGOAL_THEN `ring_of_num k p:A = ring_0 k` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
      FIRST_ASSUM((fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_OF_NUM_SMUL th);
                     MATCH_MP MODULE_0_SMUL th]) o
        check (fun th -> concl th = `module k (V:B group,e:A->B->B)`));
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated V (w:B->bool)`; `x:B`]
      GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G {u:K}`; `w:B->bool`; `act:K->B->B`;
                 `p:num`] PGROUP_ACTION_FIXPOINTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fx = {x:B | x IN w /\
                !h. h IN group_carrier(subgroup_generated G {u:K})
                    ==> (act:K->B->B) h x = x}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(fx:B->bool) /\ (group_id V:B) IN fx`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fx" THEN ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
    X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:K) IN group_carrier G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:K group`; `{u:K}`]
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN ASM SET_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= CARD(fx:B->bool)` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `p:num` THEN ASM_SIMP_TAC[PRIME_GE_2] THEN
    MP_TAC(SPECL [`p:num`; `CARD(fx:B->bool)`] DIVIDES_LE) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `p divides CARD(w:B->bool)` THEN
      UNDISCH_TAC `(CARD(fx:B->bool) == CARD(w:B->bool)) (mod p)` THEN
      CONV_TAC NUMBER_RULE;
      DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC MP_TAC) THEN
      ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN fx /\ ~(x = group_id V)` STRIP_ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `fx SUBSET {group_id V:B}` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`fx:B->bool`; `{group_id V:B}`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `x:B` THEN UNDISCH_TAC `(x:B) IN fx` THEN EXPAND_TAC "fx" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In characteristic p, with u^(p^n) = 1, an endomorphism commuting with u   *)
(* and killing the vectors fixed by u is nilpotent. Helper for               *)
(* GROUP_CHARACTER_COMMUTING_UNIPOTENT.                                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_UNIPOTENT_NILPOTENT = prove
 (`!k G (M:B group#(A->B->B)) (act:K->B->B) p u n (f:B->B).
        prime p /\ ring_char k = p /\ group_module k G M act /\
        FINITE(group_carrier(FST M)) /\ u IN group_carrier G /\
        group_pow G u (p EXP n) = group_id G /\
        module_homomorphism k (M,M) f /\
        (!x. x IN group_carrier(FST M) ==> f(act u x) = act u (f x)) /\
        (!x. x IN group_carrier(FST M) /\ act u x = x
             ==> f x = group_id(FST M))
        ==> ?m. !x. x IN group_carrier(FST M)
                    ==> ITER m f x = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `p:num`; `u:K`; `n:num`; `f:B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!c w. CARD w = c /\ w subgroup_of V /\
          (!x. x IN w ==> (f:B->B) x IN w) /\
          (!x. x IN w ==> (act:K->B->B) u x IN w)
          ==> ?m. !x. x IN w ==> ITER m f x = group_id V`
  (fun th -> MATCH_MP_TAC th THEN
             EXISTS_TAC `CARD(group_carrier(V:B group))` THEN
             REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN ASM_SIMP_TAC[] THEN
             ASM SET_TAC[]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `c:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `w = {group_id V:B}` THENL
   [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[ITER; IN_SING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `act:K->B->B`; `p:num`; `u:K`; `n:num`; `w:B->bool`]
    GROUP_MODULE_UNIPOTENT_FIXED_VECTOR) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `(y:B) IN group_carrier V /\ (group_id V:B) IN w /\ FINITE(w:B->bool)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of] o check
       (fun th -> concl th = `(w:B->bool) subgroup_of V`)) THEN
      SIMP_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(V:B group)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->B) y = group_id V` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE (f:B->B) w) < c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[LT_LE] THEN
    ASM_SIMP_TAC[CARD_IMAGE_LE; CARD_IMAGE_EQ_INJ] THEN
    DISCH_THEN(MP_TAC o SPECL [`y:B`; `group_id V:B`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `CARD(IMAGE (f:B->B) w)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `IMAGE (f:B->B) w`) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `V:B group` THEN ASM_REWRITE_TAC[];
      ASM SET_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN group_carrier V` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(act:K->B->B) u ((f:B->B) x) = f(act u x)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `m:num` (LABEL_TAC "m")) THEN
    EXISTS_TAC `SUC m` THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[ITER_ALT] THEN USE_THEN "m" MATCH_MP_TAC THEN
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In characteristic p, multiplying by a commuting element u with u^(p^n) =  *)
(* 1 does not change the character.                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_CHARACTER_COMMUTING_UNIPOTENT = prove
 (`!k G (M:B group#(A->B->B)) (act:K->B->B) p g u n.
        field k /\ prime p /\ ring_char k = p /\ group_module k G M act /\
        FINITE(group_carrier(FST M)) /\
        g IN group_carrier G /\ u IN group_carrier G /\
        group_mul G u g = group_mul G g u /\
        group_pow G u (p EXP n) = group_id G
        ==> group_character k G M act (group_mul G u g) =
            group_character k G M act g`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; group_character] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `p:num`; `g:K`; `u:K`; `n:num`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "comp")
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier G
        ==> module_homomorphism k ((V,e),(V:B group,e:A->B->B))
              ((act:K->B->B) h)`
  (LABEL_TAC "ahom") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_module] o check
     (fun th -> concl th =
        `group_module k G (V:B group,e:A->B->B) (act:K->B->B)`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier V
        ==> (act:K->B->B) g (act u x) = act u (act g x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "comp" (MP_TAC o SPECL [`g:K`; `u:K`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "comp" (MP_TAC o SPECL [`u:K`; `g:K`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k ((V,e),(V:B group,e:A->B->B))
     (\x:B. (act:K->B->B) g
              (group_mul V (act u x) (e (ring_neg k (ring_1 k)) x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `(V:B group,e:A->B->B)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; RING_NEG; RING_1; ETA_AX];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `E = \x:B. (act:K->B->B) g
                (group_mul V (act u x)
                   ((e:A->B->B) (ring_neg k (ring_1 k)) x))` THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier V
         ==> (act:K->B->B) (group_mul G u g) x =
             group_mul V ((E:B->B) x) (act g x)) /\
    (!x. x IN group_carrier V ==> E (act u x) = act u (E x)) /\
    (!x. x IN group_carrier V /\ act u x = x ==> E x = group_id V)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!x. (E:B->B) x =
          (act:K->B->B) g
            (group_mul V (act u x) ((e:A->B->B) (ring_neg k (ring_1 k)) x))`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "E" THEN REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MODULE_ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RINV;
                        GROUP_MUL_RID; GROUP_INV; RING_NEG; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `act:K->B->B`; `p:num`; `u:K`; `n:num`; `E:B->B`]
    GROUP_MODULE_UNIPOTENT_NILPOTENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FST; SND]; DISCH_THEN(X_CHOOSE_TAC `m:num`)] THEN
  MP_TAC(ISPECL [`k:A ring`; `(V:B group,e:A->B->B)`; `E:B->B`; `m:num`]
    MODULE_TRACE_NILPOTENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FST]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`]
    MODULE_BASIS_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `b:B->bool`)] THEN
  SUBGOAL_THEN `FINITE(b:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(V:B group)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_BASIS_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `e:A->B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `module_trace k (V:B group,e:A->B->B)
      (\x. group_mul V ((E:B->B) x) ((act:K->B->B) g x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(V:B group,e:A->B->B)`; `E:B->B`;
                 `(act:K->B->B) g`; `b:B->bool`] MODULE_TRACE_ADD) THEN
  ASM_SIMP_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_ADD_LZERO THEN MATCH_MP_TAC MODULE_TRACE THEN
  EXISTS_TAC `b:B->bool` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Composition factors. Finite bases, irreducible submodules of finite       *)
(* modules, and composition factors with multiplicities for additive         *)
(* functions and characters.                                                 *)
(* ------------------------------------------------------------------------- *)

let ADDITIVE_ON_GROUP_MODULES_COMPOSITION = prove
 (`!k (G:K group) (V:(num->A)group#(A->(num->A)->(num->A))) actV.
        field k /\ group_module k G V actV /\ FINITE(group_carrier(FST V))
        ==> ?n (S:num->(num->A)group#(A->(num->A)->(num->A))) actS.
              (!j. j < n
                   ==> irreducible_group_module k G (S j) (actS j) /\
                       FINITE(group_carrier(FST(S j)))) /\
              (!kappa. (!M1 act1 M2 act2 M3 act3 u v.
                         group_module k G M1 act1 /\
                         group_module k G M2 act2 /\
                         group_module k G M3 act3 /\
                         FINITE(group_carrier(FST M2)) /\
                         group_module_homomorphism k G (M1,M2) (act1,act2) u /\
                         group_module_homomorphism k G (M2,M3) (act2,act3) v /\
                         short_exact_module_sequence k (M1,M2,M3) (u,v)
                         ==> kappa M2 act2:int =
                             kappa M1 act1 + kappa M3 act3)
                       ==> kappa V actV =
                           isum {j | j < n} (\j. kappa (S j) (actS j))) /\
              (!g. g IN group_carrier G
                   ==> group_character k G V actV g =
                       ring_sum k {j | j < n}
                        (\j. group_character k G (S j) (actS j) g))`,
  GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN
   `!c (V:(num->A)group#(A->(num->A)->(num->A))) actV.
        CARD(group_carrier(FST V)) = c /\
        field k /\ group_module k (G:K group) V actV /\
        FINITE(group_carrier(FST V))
        ==> ?n (S:num->(num->A)group#(A->(num->A)->(num->A))) actS.
              (!j. j < n
                   ==> irreducible_group_module k G (S j) (actS j) /\
                       FINITE(group_carrier(FST(S j)))) /\
              (!kappa. (!M1 act1 M2 act2 M3 act3 u v.
                         group_module k G M1 act1 /\
                         group_module k G M2 act2 /\
                         group_module k G M3 act3 /\
                         FINITE(group_carrier(FST M2)) /\
                         group_module_homomorphism k G (M1,M2) (act1,act2) u /\
                         group_module_homomorphism k G (M2,M3) (act2,act3) v /\
                         short_exact_module_sequence k (M1,M2,M3) (u,v)
                         ==> kappa M2 act2:int =
                             kappa M1 act1 + kappa M3 act3)
                       ==> kappa V actV =
                           isum {j | j < n} (\j. kappa (S j) (actS j))) /\
              (!g. g IN group_carrier G
                   ==> group_character k G V actV g =
                       ring_sum k {j | j < n}
                        (\j. group_character k G (S j) (actS j) g))`
  (fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN
             EXISTS_TAC `CARD(group_carrier(FST(V:(num->A)group#
                                  (A->(num->A)->(num->A)))))` THEN
             ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `c:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`V:(num->A)group#(A->(num->A)->(num->A))`; `actV:K->(num->A)->(num->A)`]
       THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `trivial_group(FST(V:(num->A)group#(A->(num->A)->(num->A))))`
      THENL
   [MAP_EVERY EXISTS_TAC
     [`0`; `\j:num. (V:(num->A)group#(A->(num->A)->(num->A)))`;
      `\j:num. (actV:K->(num->A)->(num->A))`] THEN
    REWRITE_TAC[LT; EMPTY_GSPEC; ISUM_CLAUSES; RING_SUM_CLAUSES] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ADDITIVE_ON_GROUP_MODULES_TRIVIAL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `G:K group`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN REWRITE_TAC[group_character] THEN
    SUBGOAL_THEN `module k (V:(num->A)group#(A->(num->A)->(num->A)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `V:(num->A)group#(A->(num->A)->(num->A))`]
      FINITE_MODULE_FINITE_BASIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:(num->A)->bool` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS
     `module_trace k (V:(num->A)group#(A->(num->A)->(num->A)))
        (\x. group_id(FST V))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN X_GEN_TAC `x:num->A` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(actV:K->(num->A)->(num->A)) g x IN
        group_carrier(FST(V:(num->A)group#(A->(num->A)->(num->A))))`
      MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN
        REWRITE_TAC[group_action] THEN ASM_SMT_TAC[];
        UNDISCH_TAC `trivial_group(FST(V:(num->A)group#
                                         (A->(num->A)->(num->A))))` THEN
        REWRITE_TAC[trivial_group] THEN SET_TAC[]];
      MATCH_MP_TAC MODULE_TRACE_ZERO THEN
      EXISTS_TAC `b:(num->A)->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                 `V:(num->A)group#(A->(num->A)->(num->A))`;
                 `actV:K->(num->A)->(num->A)`]
    IRREDUCIBLE_GROUP_SUBMODULE_EXISTS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(num->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                 `V:(num->A)group#(A->(num->A)->(num->A))`;
                 `actV:K->(num->A)->(num->A)`; `t:(num->A)->bool`]
    GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `?x. x IN t /\
        ~(x = group_id(FST(V:(num->A)group#(A->(num->A)->(num->A)))))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `irreducible_group_module k (G:K group)
      (subgroup_generated (FST(V:(num->A)group#(A->(num->A)->(num->A)))) t,
       SND V) (actV:K->(num->A)->(num->A))` THEN
    REWRITE_TAC[irreducible_group_module; trivial_group; FST] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    UNDISCH_TAC `(t:(num->A)->bool) subgroup_of
                 FST(V:(num->A)group#(A->(num->A)->(num->A)))` THEN
    REWRITE_TAC[subgroup_of] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(quotient_module
      (V:(num->A)group#(A->(num->A)->(num->A))) t))) /\
    CARD(group_carrier(FST(quotient_module V t))) * CARD t = c /\
    FINITE(t:(num->A)->bool) /\ 2 <= CARD t`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `FINITE(t:(num->A)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `group_carrier(FST(V:(num->A)group#(A->(num->A)->(num->A))))` THEN
      ASM_SMT_TAC[subgroup_of];
      ASM_REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
      ASM_SIMP_TAC[FINITE_IMAGE; SET_RULE `{x:A | x IN s} = s`];
      EXPAND_TAC "c" THEN MATCH_MP_TAC LAGRANGE_THEOREM_RIGHT THEN
      ASM_REWRITE_TAC[];
      TRANS_TAC LE_TRANS
       `CARD{group_id(FST(V:(num->A)group#(A->(num->A)->(num->A)))),
             x:num->A}` THEN
      CONJ_TAC THENL
       [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC;
        MATCH_MP_TAC CARD_SUBSET THEN
        ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
        ASM_SMT_TAC[subgroup_of]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                 `quotient_module (V:(num->A)group#(A->(num->A)->(num->A))) t`;
                 `group_quotient_module_action
                    (V:(num->A)group#(A->(num->A)->(num->A))) t
                    (actV:K->(num->A)->(num->A))`]
    GROUP_MODULE_ISOMORPHIC_NUM_COPY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V':(num->A)group#(A->(num->A)->(num->A))`
   (X_CHOOSE_THEN `actV':K->(num->A)->(num->A)`
   (X_CHOOSE_THEN `f:((num->A)->bool)->(num->A)` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `CARD(group_carrier(FST(V':(num->A)group#(A->(num->A)->(num->A))))) =
    CARD(group_carrier(FST(quotient_module
      (V:(num->A)group#(A->(num->A)->(num->A))) t)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `module_isomorphism k
      (quotient_module (V:(num->A)group#(A->(num->A)->(num->A))) t,
       V':(num->A)group#(A->(num->A)->(num->A)))
      (f:((num->A)->bool)->(num->A))` THEN
    REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `CARD(group_carrier(FST(V':(num->A)group#(A->(num->A)->(num->A)))))` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term ((=) `c:num`)) (concl th))) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) =
      `CARD(group_carrier(FST(V':(num->A)group#(A->(num->A)->(num->A)))))`))
          THEN
    MATCH_MP_TAC(ARITH_RULE `~(q = 0) /\ q * 2 <= c ==> q < c`) THEN
    CONJ_TAC THENL
     [SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY; ASSUME
       `FINITE(group_carrier(FST(quotient_module
          (V:(num->A)group#(A->(num->A)->(num->A))) t)))`];
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) && rand(concl th) = `c:num` &&
                         is_comb(lhs(concl th)) &&
                         is_comb(rator(lhs(concl th))))) THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`V':(num->A)group#(A->(num->A)->(num->A))`;
    `actV':K->(num->A)->(num->A)`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `S:num->(num->A)group#(A->(num->A)->(num->A))`
   (X_CHOOSE_THEN `actS:num->K->(num->A)->(num->A)` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`SUC n`;
    `\j. if j < n then (S:num->(num->A)group#(A->(num->A)->(num->A))) j
         else (subgroup_generated
                (FST(V:(num->A)group#(A->(num->A)->(num->A)))) t,SND V)`;
    `\j. if j < n then (actS:num->K->(num->A)->(num->A)) j
         else (actV:K->(num->A)->(num->A))`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN REWRITE_TAC[LT] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[LT_REFL; FST] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_character k (G:K group)
        (V:(num->A)group#(A->(num->A)->(num->A))) actV g =
      ring_add k
       (group_character k G (subgroup_generated (FST V) t,SND V) actV g)
       (group_character k G (quotient_module V t)
          (group_quotient_module_action V t actV) g)`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_character] THEN
      SUBGOAL_THEN
       `group_quotient_module_action
          (V:(num->A)group#(A->(num->A)->(num->A))) t
          (actV:K->(num->A)->(num->A)) g =
        (\X. right_coset (FST V) t (actV g (@x. x IN X)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; group_quotient_module_action]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `V:(num->A)group#(A->(num->A)->(num->A))`;
                     `t:(num->A)->bool`; `(actV:K->(num->A)->(num->A)) g`]
        MODULE_TRACE_SUBMODULE_QUOTIENT) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ASSUME `group_submodule k (G:K group)
        (V:(num->A)group#(A->(num->A)->(num->A))) actV t`) THEN
      MP_TAC(ASSUME `group_module k (G:K group)
        (V:(num->A)group#(A->(num->A)->(num->A))) actV`) THEN
      REWRITE_TAC[group_submodule; group_module] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_character k (G:K group)
        (quotient_module (V:(num->A)group#(A->(num->A)->(num->A))) t)
        (group_quotient_module_action V t actV) g =
      group_character k G (V':(num->A)group#(A->(num->A)->(num->A))) actV' g`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_CHARACTER_ISOMORPHISM THEN
      MP_TAC(ISPECL [`k:A ring`;
        `quotient_module (V:(num->A)group#(A->(num->A)->(num->A))) t`]
        FINITE_MODULE_FINITE_BASIS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[group_module]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:((num->A)->bool)->bool`
        STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`f:((num->A)->bool)->(num->A)`;
                            `b:((num->A)->bool)->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(g:K) IN group_carrier G`)]) o
      check (fun th -> is_forall(concl th) &&
               can (find_term ((=) `actV':K->(num->A)->(num->A)`))
                   (concl th) &&
               can (find_term (fun t -> is_const t &&
                      fst(dest_const t) = "group_character")) (concl th))) THEN
    SUBGOAL_THEN `{j:num | j < SUC n} = n INSERT {j | j < n}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    SUBGOAL_THEN
     `group_character k (G:K group)
       (subgroup_generated (FST(V:(num->A)group#(A->(num->A)->(num->A)))) t,
        SND V) actV g IN ring_carrier k`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC GROUP_CHARACTER_IN_CARRIER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; FST] THEN
      ASM_SMT_TAC[group_module];
      ALL_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM]] THEN
  X_GEN_TAC
   `kappa:(num->A)group#(A->(num->A)->(num->A))->(K->(num->A)->(num->A))->int`
       THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`;
    `kappa:(num->A)group#(A->(num->A)->(num->A))->(K->(num->A)->(num->A))->int`;
    `(subgroup_generated
       (FST(V:(num->A)group#(A->(num->A)->(num->A)))) t,SND V)`;
    `actV:K->(num->A)->(num->A)`;
    `V:(num->A)group#(A->(num->A)->(num->A))`; `actV:K->(num->A)->(num->A)`;
    `quotient_module (V:(num->A)group#(A->(num->A)->(num->A))) t`;
    `group_quotient_module_action
       (V:(num->A)group#(A->(num->A)->(num->A))) t
       (actV:K->(num->A)->(num->A))`;
    `\x:num->A. x`;
    `right_coset (FST(V:(num->A)group#(A->(num->A)->(num->A)))) t`;
    `(subgroup_generated
       (FST(V:(num->A)group#(A->(num->A)->(num->A)))) t,SND V)`;
    `actV:K->(num->A)->(num->A)`;
    `V:(num->A)group#(A->(num->A)->(num->A))`; `actV:K->(num->A)->(num->A)`;
    `V':(num->A)group#(A->(num->A)->(num->A))`;
    `actV':K->(num->A)->(num->A)`;
    `\x:num->A. x`; `\x:num->A. x`; `f:((num->A)->bool)->(num->A)`]
   ADDITIVE_ON_GROUP_MODULES_SHORT_EXACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID; MODULE_ISOMORPHISM_ID];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `kappa:(num->A)group#(A->(num->A)->(num->A))->(K->(num->A)->(num->A))->int` o
   check (fun th -> is_forall(concl th) &&
     fst(dest_var(fst(dest_forall(concl th)))) = "kappa")) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `{j:num | j < SUC n} = n INSERT {j | j < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  REWRITE_TAC[INT_ADD_SYM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[IN_ELIM_THM]);;

let ADDITIVE_ON_GROUP_MODULES_COMPOSITION_PAIR = prove
 (`!k (G:K group) (A1:(num->A)group#(A->(num->A)->(num->A))) act1 A2 act2.
     field k /\ group_module k G A1 act1 /\ FINITE(group_carrier(FST A1)) /\
     group_module k G A2 act2 /\ FINITE(group_carrier(FST A2))
     ==> ?R (S:num->(num->A)group#(A->(num->A)->(num->A))) actS a b.
           FINITE R /\
           (!i. i IN R
                ==> irreducible_group_module k G (S i) (actS i) /\
                    FINITE(group_carrier(FST(S i)))) /\
           (!i j. i IN R /\ j IN R /\ ~(i = j)
                  ==> ~(?f. group_module_homomorphism k G (S i,S j)
                              (actS i,actS j) f /\
                            module_isomorphism k (S i,S j) f)) /\
           (!kappa. (!M1 act1 M2 act2 M3 act3 u v.
                      group_module k G M1 act1 /\ group_module k G M2 act2 /\
                      group_module k G M3 act3 /\
                      FINITE(group_carrier(FST M2)) /\
                      group_module_homomorphism k G (M1,M2) (act1,act2) u /\
                      group_module_homomorphism k G (M2,M3) (act2,act3) v /\
                      short_exact_module_sequence k (M1,M2,M3) (u,v)
                      ==> kappa M2 act2:int = kappa M1 act1 + kappa M3 act3)
                    ==> kappa A1 act1 =
                        isum R (\i. &(a i) * kappa (S i) (actS i)) /\
                        kappa A2 act2 =
                        isum R (\i. &(b i) * kappa (S i) (actS i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                 `A1:(num->A)group#(A->(num->A)->(num->A))`;
                 `act1:K->(num->A)->(num->A)`]
    ADDITIVE_ON_GROUP_MODULES_COMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `T1:num->(num->A)group#(A->(num->A)->(num->A))`
   (X_CHOOSE_THEN `aT1:num->K->(num->A)->(num->A)` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                 `A2:(num->A)group#(A->(num->A)->(num->A))`;
                 `act2:K->(num->A)->(num->A)`]
    ADDITIVE_ON_GROUP_MODULES_COMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `T2:num->(num->A)group#(A->(num->A)->(num->A))`
   (X_CHOOSE_THEN `aT2:num->K->(num->A)->(num->A)` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC
   `E = \j. if j < n then (T1:num->(num->A)group#(A->(num->A)->(num->A))) j
            else T2(j - n)` THEN
  ABBREV_TAC
   `aE = \j. if j < n then (aT1:num->K->(num->A)->(num->A)) j
             else aT2(j - n)` THEN
  SUBGOAL_THEN
   `!j. j < n + m
        ==> irreducible_group_module k (G:K group)
              ((E:num->(num->A)group#(A->(num->A)->(num->A))) j)
              ((aE:num->K->(num->A)->(num->A)) j) /\
            FINITE(group_carrier(FST(E j))) /\
            group_module k G (E j) (aE j)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(p /\ q) /\ (p ==> r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[irreducible_group_module]] THEN
    MAP_EVERY EXPAND_TAC ["E"; "aE"] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `eqv = \i j. ?f. group_module_homomorphism k (G:K group)
                     ((E:num->(num->A)group#(A->(num->A)->(num->A))) i,E j)
                     ((aE:num->K->(num->A)->(num->A)) i,aE j) f /\
                   module_isomorphism k (E i,E j) f` THEN
  SUBGOAL_THEN
   `(!j. j < n + m ==> eqv j (j:num)) /\
    (!i j. i < n + m /\ j < n + m /\ eqv i j ==> eqv j i) /\
    (!i j l. i < n + m /\ j < n + m /\ l < n + m /\ eqv i j /\ eqv j l
             ==> eqv i l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "eqv" THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXISTS_TAC `\x:num->A. x` THEN
      REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID; MODULE_ISOMORPHISM_ID];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `G:K group`;
        `(E:num->(num->A)group#(A->(num->A)->(num->A))) i`;
        `(E:num->(num->A)group#(A->(num->A)->(num->A))) j`;
        `(aE:num->K->(num->A)->(num->A)) i`;
        `(aE:num->K->(num->A)->(num->A)) j`; `f:(num->A)->(num->A)`]
       GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `l:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
          (X_CHOOSE_TAC `f1:(num->A)->(num->A)`)
          (X_CHOOSE_TAC `f2:(num->A)->(num->A)`))))) THEN
      EXISTS_TAC `(f2:(num->A)->(num->A)) o (f1:(num->A)->(num->A))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
        MAP_EVERY EXISTS_TAC
         [`(E:num->(num->A)group#(A->(num->A)->(num->A))) j`;
          `(aE:num->K->(num->A)->(num->A)) j`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(E:num->(num->A)group#(A->(num->A)->(num->A))) j` THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rep. !j. j < n + m
              ==> (eqv:num->num->bool) (rep j) j /\ !i. i < rep j ==> ~eqv i j`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `\i. (eqv:num->num->bool) i j` num_WOP) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXISTS_TAC `j:num` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < n + m ==> (rep:num->num) j <= j /\ rep j < n + m`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `r:num <= j /\ j < n ==> r <= j /\ r < n`) THEN
    ASM_REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPEC `j:num` (ASSUME
     `!j. j < n + m
          ==> (eqv:num->num->bool) ((rep:num->num) j) j /\
              !i. i < rep j ==> ~eqv i j`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n + m /\ j < n + m /\ (eqv:num->num->bool) i j
          ==> (rep:num->num) i = rep j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MP_TAC(SPEC `i:num` (ASSUME
     `!j. j < n + m
          ==> (eqv:num->num->bool) ((rep:num->num) j) j /\
              !i. i < rep j ==> ~eqv i j`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `(rep:num->num) j`))
        THEN
    MP_TAC(SPEC `j:num` (ASSUME
     `!j. j < n + m
          ==> (eqv:num->num->bool) ((rep:num->num) j) j /\
              !i. i < rep j ==> ~eqv i j`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `(rep:num->num) i`))
        THEN
    SUBGOAL_THEN
     `(eqv:num->num->bool) ((rep:num->num) i) j /\ eqv (rep j) i`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC(ASSUME
       `!i j l. i < n + m /\ j < n + m /\ l < n + m /\
                (eqv:num->num->bool) i j /\ eqv j l ==> eqv i l`) THENL
       [EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[];
        EXISTS_TAC `j:num` THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC(ASSUME
         `!i j. i < n + m /\ j < n + m /\ (eqv:num->num->bool) i j
                ==> eqv j i`) THEN
        ASM_REWRITE_TAC[]];
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < n + m ==> (rep:num->num)(rep j) = rep j` ASSUME_TAC
      THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ASSUME
     `!i j. i < n + m /\ j < n + m /\ (eqv:num->num->bool) i j
            ==> (rep:num->num) i = rep j`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (rep:num->num) {j | j < n + m}` THEN
  MAP_EVERY EXISTS_TAC
   [`E:num->(num->A)group#(A->(num->A)->(num->A))`;
    `aE:num->K->(num->A)->(num->A)`;
    `\i. CARD {j | j < n /\ (rep:num->num) j = i}`;
    `\i. CARD {j | j < m /\ (rep:num->num) (j + n) = i}`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN X_GEN_TAC `l:num` THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(eqv:num->num->bool) ((rep:num->num) j) (rep l)` MP_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((rep:num->num) j = rep l)` THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(rep:num->num) j`; `(rep:num->num) l`] (ASSUME
       `!i j. i < n + m /\ j < n + m /\ (eqv:num->num->bool) i j
              ==> (rep:num->num) i = rep j`)) THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "eqv" THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC
   `kappa:(num->A)group#(A->(num->A)->(num->A)) -> (K->(num->A)->(num->A)) ->
       int` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. j < n + m
        ==> (kappa:(num->A)group#(A->(num->A)->(num->A)) ->
            (K->(num->A)->(num->A)) -> int)
                  ((E:num->(num->A)group#(A->(num->A)->(num->A))) j)
                  ((aE:num->K->(num->A)->(num->A)) j) =
            kappa (E ((rep:num->num) j)) (aE (rep j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(CONJUNCT1(MP (SPEC `j:num` (ASSUME
     `!j. j < n + m
          ==> (eqv:num->num->bool) ((rep:num->num) j) j /\
              !i. i < rep j ==> ~eqv i j`)) (ASSUME `(j:num) < n + m`))) THEN
    EXPAND_TAC "eqv" THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:(num->A)->(num->A)` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`;
      `kappa:(num->A)group#(A->(num->A)->(num->A)) -> (K->(num->A)->(num->A))
          -> int`]
      ADDITIVE_ON_GROUP_MODULES_ISOMORPHISM) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `f:(num->A)->(num->A)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `kappa:(num->A)group#(A->(num->A)->(num->A)) -> (K->(num->A)->(num->A))
         -> int` o
     check (fun th -> is_forall(concl th) &&
       can (find_term ((=) `A1:(num->A)group#(A->(num->A)->(num->A))`))
           (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `isum {j | j < n}
        (\j. kappa ((E:num->(num->A)group#(A->(num->A)->(num->A)))
                       ((rep:num->num) j))
                   ((aE:num->K->(num->A)->(num->A)) (rep j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `(kappa:(num->A)group#(A->(num->A)->(num->A)) ->
           (K->(num->A)->(num->A)) -> int)
          ((E:num->(num->A)group#(A->(num->A)->(num->A))) j)
          ((aE:num->K->(num->A)->(num->A)) j)` THEN
      CONJ_TAC THENL
       [MAP_EVERY EXPAND_TAC ["E"; "aE"] THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`rep:num->num`;
      `\j. (kappa:(num->A)group#(A->(num->A)->(num->A)) ->
          (K->(num->A)->(num->A)) -> int)
              ((E:num->(num->A)group#(A->(num->A)->(num->A)))
                    ((rep:num->num) j))
                 ((aE:num->K->(num->A)->(num->A)) (rep j))`;
      `{j:num | j < n}`; `IMAGE (rep:num->num) {j | j < n + m}`] ISUM_GROUP)
          THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[ARITH_RULE `j:num < n ==> j < n + m`];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    TRANS_TAC EQ_TRANS
     `isum {j | j < n /\ (rep:num->num) j = i}
        (\j. kappa ((E:num->(num->A)group#(A->(num->A)->(num->A))) i)
                   ((aE:num->K->(num->A)->(num->A)) i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      MATCH_MP_TAC ISUM_CONST THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{j:num | j < n}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `kappa:(num->A)group#(A->(num->A)->(num->A)) -> (K->(num->A)->(num->A)) ->
       int` o
   check (fun th -> is_forall(concl th) &&
     can (find_term ((=) `A2:(num->A)group#(A->(num->A)->(num->A))`))
         (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `isum {j | j < m}
      (\j. (kappa:(num->A)group#(A->(num->A)->(num->A)) ->
          (K->(num->A)->(num->A)) -> int)
             ((E:num->(num->A)group#(A->(num->A)->(num->A)))
                 ((rep:num->num) (j + n)))
             ((aE:num->K->(num->A)->(num->A)) (rep (j + n))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `(kappa:(num->A)group#(A->(num->A)->(num->A)) -> (K->(num->A)->(num->A))
         -> int)
        ((E:num->(num->A)group#(A->(num->A)->(num->A))) (j + n))
        ((aE:num->K->(num->A)->(num->A)) (j + n))` THEN
    CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["E"; "aE"] THEN
      REWRITE_TAC[ARITH_RULE `~((j:num) + n < n)`; ADD_SUB];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\j. (rep:num->num) (j + n)`;
    `\j. (kappa:(num->A)group#(A->(num->A)->(num->A)) ->
        (K->(num->A)->(num->A)) -> int)
           ((E:num->(num->A)group#(A->(num->A)->(num->A)))
               ((rep:num->num) (j + n)))
           ((aE:num->K->(num->A)->(num->A)) (rep (j + n)))`;
    `{j:num | j < m}`; `IMAGE (rep:num->num) {j | j < n + m}`] ISUM_GROUP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC
        THEN
    EXISTS_TAC `j + n:num` THEN ASM_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  TRANS_TAC EQ_TRANS
   `isum {j | j < m /\ (rep:num->num) (j + n) = i}
      (\j. (kappa:(num->A)group#(A->(num->A)->(num->A)) ->
          (K->(num->A)->(num->A)) -> int)
             ((E:num->(num->A)group#(A->(num->A)->(num->A))) i)
             ((aE:num->K->(num->A)->(num->A)) i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
    MATCH_MP_TAC ISUM_CONST THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{j:num | j < m}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Hom dimensions. G-maps lift and factor when |G| is invertible in k;       *)
(* dimensions of spaces of G-maps; class sums.                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMS_GEN = prove
 (`!r G (P:C group#(A->C->C)) (actP:K->C->C) (M:B group#(A->B->B)) actM.
        group_module r G P actP /\ group_module r G M actM
        ==> module r
             (subgroup_generated (FST(hom_module r (P,M)))
               (group_invariants G (hom_module r (P,M))
                  (hom_module_action G P actP actM)),
              SND(hom_module r (P,M))) /\
            group_carrier
             (subgroup_generated (FST(hom_module r (P,M)))
               (group_invariants G (hom_module r (P,M))
                  (hom_module_action G P actP actM))) =
            {f | f IN EXTENSIONAL (group_carrier(FST P)) /\
                 group_module_homomorphism r G (P,M) (actP,actM) f} /\
            group_id
             (subgroup_generated (FST(hom_module r (P,M)))
               (group_invariants G (hom_module r (P,M))
                  (hom_module_action G P actP actM))) =
            RESTRICTION (group_carrier(FST P)) (\x. group_id(FST M)) /\
            (!f g. group_mul
                    (subgroup_generated (FST(hom_module r (P,M)))
                      (group_invariants G (hom_module r (P,M))
                         (hom_module_action G P actP actM))) f g =
                   RESTRICTION (group_carrier(FST P))
                     (\x. group_mul (FST M) (f x) (g x))) /\
            (!a f. SND(hom_module r (P,M)) a f =
                   RESTRICTION (group_carrier(FST P)) (\x. SND M a (f x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `M:B group#(A->B->B)`; `actP:K->C->C`; `actM:K->B->B`]
    GROUP_MODULE_HOM_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_GROUP_INVARIANTS) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:C group#(A->C->C)`; `M:B group#(A->B->B)`]
    HOM_MODULE_GEN) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[GROUP_MODULE_ACTION]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_invariants (G:K group) (hom_module r (P,M))
      (hom_module_action G P (actP:K->C->C) (actM:K->B->B)) subgroup_of
    FST(hom_module (r:A ring) (P:C group#(A->C->C),M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBMODULE_GEN]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `f:C->B` THEN
    MATCH_MP_TAC GROUP_INVARIANTS_HOM_MODULE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBGROUP_GENERATED; HOM_MODULE_ID];
    ASM_REWRITE_TAC[SUBGROUP_GENERATED];
    ASM_REWRITE_TAC[]]);;

let FINITE_GROUP_HOMS = prove
 (`!r G (P:C group#(A->C->C)) (actP:K->C->C) (M:B group#(A->B->B)) actM.
        group_module r G P actP /\ group_module r G M actM /\
        FINITE(group_carrier(FST P)) /\ FINITE(group_carrier(FST M))
        ==> FINITE(group_carrier
                    (subgroup_generated (FST(hom_module r (P,M)))
                      (group_invariants G (hom_module r (P,M))
                         (hom_module_action G P actP actM)))) /\
            finitely_generated_module r
             (subgroup_generated (FST(hom_module r (P,M)))
               (group_invariants G (hom_module r (P,M))
                  (hom_module_action G P actP actM)),
              SND(hom_module r (P,M)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `M:B group#(A->B->B)`; `actM:K->B->B`]
    GROUP_HOMS_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    REWRITE_TAC[FST] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `group_carrier(FST(hom_module r (P:C group#(A->C->C),
                                    M:B group#(A->B->B))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_HOM_MODULE THEN ASM_SMT_TAC[GROUP_MODULE_ACTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:C group#(A->C->C)`; `M:B group#(A->B->B)`]
    HOM_MODULE_GEN) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[GROUP_MODULE_ACTION]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; group_module_homomorphism] THEN
  MESON_TAC[]);;

let MODULE_HOMOMORPHISM_GROUP_HOMS_COMPOSE = prove
 (`!r G (P:C group#(A->C->C)) (actP:K->C->C) (M:B group#(A->B->B)) actM
    (N:D group#(A->D->D)) actN u.
        group_module r G P actP /\ group_module r G M actM /\
        group_module r G N actN /\
        group_module_homomorphism r G (M,N) (actM,actN) u
        ==> module_homomorphism r
             ((subgroup_generated (FST(hom_module r (P,M)))
                (group_invariants G (hom_module r (P,M))
                   (hom_module_action G P actP actM)),
               SND(hom_module r (P,M))),
              (subgroup_generated (FST(hom_module r (P,N)))
                (group_invariants G (hom_module r (P,N))
                   (hom_module_action G P actP actN)),
               SND(hom_module r (P,N))))
             (\h. RESTRICTION (group_carrier(FST P)) (u o h))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `M:B group#(A->B->B)`; `actM:K->B->B`]
    GROUP_HOMS_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `N:D group#(A->D->D)`; `actN:K->D->D`]
    GROUP_HOMS_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                 GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] o
    check (fun th -> concl th =
     `group_module_homomorphism r G (M:B group#(A->B->B),N:D group#(A->D->D))
        (actM:K->B->B,actN:K->D->D) (u:B->D)`)) THEN
  SUBGOAL_THEN
   `!h x. group_module_homomorphism (r:A ring) (G:K group) (P,M)
            (actP:K->C->C,actM:K->B->B) h /\
          x IN group_carrier(FST(P:C group#(A->C->C)))
          ==> (h:C->B) x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [SMT_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REWRITE_TAC[RESTRICTION_COMPOSE_RIGHT; RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `h:C->B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_RESTRICTION] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`M:B group#(A->B->B)`; `actM:K->B->B`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`h1:C->B`; `h2:C->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
    X_GEN_TAC `z:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; o_THM];
    MAP_EVERY X_GEN_TAC [`a:A`; `h:C->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
    X_GEN_TAC `z:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; o_THM]]);;

let MODULE_DIMENSION_GROUP_HOMS_SHORT_EXACT = prove
 (`!k G (P:C group#(A->C->C)) (actP:K->C->C)
    (M1:B group#(A->B->B)) act1 (M2:D group#(A->D->D)) act2
    (M3:E group#(A->E->E)) act3 u v.
        field k /\ FINITE(group_carrier G) /\
        ~(ring_of_num k (CARD(group_carrier G)) = ring_0 k) /\
        group_module k G P actP /\ FINITE(group_carrier(FST P)) /\
        group_module k G M1 act1 /\ group_module k G M2 act2 /\
        group_module k G M3 act3 /\ FINITE(group_carrier(FST M2)) /\
        group_module_homomorphism k G (M1,M2) (act1,act2) u /\
        group_module_homomorphism k G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence k (M1,M2,M3) (u,v)
        ==> module_dimension k
             (subgroup_generated (FST(hom_module k (P,M2)))
               (group_invariants G (hom_module k (P,M2))
                  (hom_module_action G P actP act2)),
              SND(hom_module k (P,M2))) =
            module_dimension k
             (subgroup_generated (FST(hom_module k (P,M1)))
               (group_invariants G (hom_module k (P,M1))
                  (hom_module_action G P actP act1)),
              SND(hom_module k (P,M1))) +
            module_dimension k
             (subgroup_generated (FST(hom_module k (P,M3)))
               (group_invariants G (hom_module k (P,M3))
                  (hom_module_action G P actP act3)),
              SND(hom_module k (P,M3)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_EXACTNESS_GEN;
                 MODULE_EPIMORPHISM_GEN] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "short_exact_module_sequence")) (concl th))) THEN
  SUBGOAL_THEN
   `!z. z IN IMAGE (u:B->D) (group_carrier(FST(M1:B group#(A->B->B)))) <=>
        z IN group_carrier(FST(M2:D group#(A->D->D))) /\
        (v:D->E) z = group_id(FST(M3:E group#(A->E->E)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_image")) (concl th))) THEN
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(M1:B group#(A->B->B)))
        ==> (v:D->E)((u:B->D) y) = group_id(FST(M3:E group#(A->E->E)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h x. group_module_homomorphism (k:A ring) (G:K group) (P,M1)
            (actP:K->C->C,act1:K->B->B) h /\
           x IN group_carrier(FST(P:C group#(A->C->C)))
           ==> (h:C->B) x IN group_carrier(FST(M1:B group#(A->B->B)))) /\
    (!h x. group_module_homomorphism k G (P,M2)
            (actP:K->C->C,act2:K->D->D) h /\
           x IN group_carrier(FST(P:C group#(A->C->C)))
           ==> (h:C->D) x IN group_carrier(FST(M2:D group#(A->D->D)))) /\
    (!h x. group_module_homomorphism k G (P,M3)
            (actP:K->C->C,act3:K->E->E) h /\
           x IN group_carrier(FST(P:C group#(A->C->C)))
           ==> (h:C->E) x IN group_carrier(FST(M3:E group#(A->E->E))))`
  STRIP_ASSUME_TAC THENL
   [SMT_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `M1:B group#(A->B->B)`; `act1:K->B->B`]
    GROUP_HOMS_GEN) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `M2:D group#(A->D->D)`; `act2:K->D->D`]
    GROUP_HOMS_GEN) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `M3:E group#(A->E->E)`; `act3:K->E->E`]
    GROUP_HOMS_GEN) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `M2:D group#(A->D->D)`; `act2:K->D->D`]
    FINITE_GROUP_HOMS) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:D group#(A->D->D)`; `act2:K->D->D`; `u:B->D`]
    MODULE_HOMOMORPHISM_GROUP_HOMS_COMPOSE) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `M2:D group#(A->D->D)`; `act2:K->D->D`;
                 `M3:E group#(A->E->E)`; `act3:K->E->E`; `v:D->E`]
    MODULE_HOMOMORPHISM_GROUP_HOMS_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  W(fun (_,w) ->
    let l,r = dest_eq w in
    MP_TAC(ISPECL [`k:A ring`; rand(lhand r); rand l; rand(rand r);
      `\h:C->B. RESTRICTION (group_carrier(FST(P:C group#(A->C->C))))
                  ((u:B->D) o h)`;
      `\h:C->D. RESTRICTION (group_carrier(FST(P:C group#(A->C->C))))
                  ((v:D->E) o h)`]
     SHORT_EXACT_MODULE_SEQUENCE_DIMENSION)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_MONOMORPHISM_GEN;
                  MODULE_EXACTNESS_GEN; MODULE_EPIMORPHISM_GEN] THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`h1:C->B`; `h2:C->B`] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(P:C group#(A->C->C)))` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN]) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `h:C->D` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `h1:C->B`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_COMPOSE_RIGHT] THEN
      ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_RESTRICTION] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
        MAP_EVERY EXISTS_TAC [`M1:B group#(A->B->B)`; `act1:K->B->B`] THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN ASM_SIMP_TAC[]];
      STRIP_TAC] THEN
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[RESTRICTION_EXTENSION; o_THM] o
      check (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhand(concl th))))) =
             "RESTRICTION"
         with Failure _ -> false))) THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                   `actP:K->C->C`; `M1:B group#(A->B->B)`; `act1:K->B->B`;
                   `M2:D group#(A->D->D)`; `act2:K->D->D`; `u:B->D`;
                   `h:C->D`] GROUP_MODULE_HOMOMORPHISM_FACTOR) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `f:C->B` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier(FST(P:C group#(A->C->C)))) (f:C->B)` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_COMPOSE_RIGHT;
                 GROUP_MODULE_HOMOMORPHISM_RESTRICTION] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(P:C group#(A->C->C)))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `h:C->E` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `h2:C->D`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL;
                   GROUP_MODULE_HOMOMORPHISM_RESTRICTION] THEN
      MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
      MAP_EVERY EXISTS_TAC [`M2:D group#(A->D->D)`; `act2:K->D->D`] THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                   `actP:K->C->C`; `M2:D group#(A->D->D)`; `act2:K->D->D`;
                   `M3:E group#(A->E->E)`; `act3:K->E->E`; `v:D->E`;
                   `h:C->E`] GROUP_MODULE_HOMOMORPHISM_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:C->D` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier(FST(P:C group#(A->C->C)))) (f:C->D)` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_COMPOSE_RIGHT;
                 GROUP_MODULE_HOMOMORPHISM_RESTRICTION] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(P:C group#(A->C->C)))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM]]);;

let MODULE_DIMENSION_GROUP_HOMS_IRREDUCIBLE_NONISOMORPHIC = prove
 (`!k G (P:C group#(A->C->C)) (actP:K->C->C) (Q:B group#(A->B->B)) actQ.
        field k /\
        irreducible_group_module k G P actP /\
        irreducible_group_module k G Q actQ /\
        ~(?f. group_module_homomorphism k G (P,Q) (actP,actQ) f /\
              module_isomorphism k (P,Q) f)
        ==> module_dimension k
             (subgroup_generated (FST(hom_module k (P,Q)))
               (group_invariants G (hom_module k (P,Q))
                  (hom_module_action G P actP actQ)),
              SND(hom_module k (P,Q))) = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `Q:B group#(A->B->B)`; `actQ:K->B->B`]
    GROUP_HOMS_GEN) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[irreducible_group_module]; STRIP_TAC] THEN
  W(fun (_,w) ->
    MP_TAC(ISPECL [`k:A ring`; rand(lhand w)] MODULE_DIMENSION_TRIVIAL)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `f:C->B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `Q:B group#(A->B->B)`; `actP:K->C->C`; `actQ:K->B->B`;
                 `f:C->B`] SCHUR_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(P:C group#(A->C->C)))` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    ASM_SMT_TAC[]]);;

let MODULE_DIMENSION_GROUP_HOMS_ISOMORPHIC = prove
 (`!k G (P:C group#(A->C->C)) (actP:K->C->C) (Q:B group#(A->B->B)) actQ
    (Q':D group#(A->D->D)) actQ' w.
        field k /\
        group_module k G P actP /\ FINITE(group_carrier(FST P)) /\
        group_module k G Q actQ /\ FINITE(group_carrier(FST Q)) /\
        group_module k G Q' actQ' /\
        group_module_homomorphism k G (Q,Q') (actQ,actQ') w /\
        module_isomorphism k (Q,Q') w
        ==> module_dimension k
             (subgroup_generated (FST(hom_module k (P,Q)))
               (group_invariants G (hom_module k (P,Q))
                  (hom_module_action G P actP actQ)),
              SND(hom_module k (P,Q))) =
            module_dimension k
             (subgroup_generated (FST(hom_module k (P,Q')))
               (group_invariants G (hom_module k (P,Q'))
                  (hom_module_action G P actP actQ')),
              SND(hom_module k (P,Q')))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Q:B group#(A->B->B)`; `Q':D group#(A->D->D)`;
                 `w:B->D`] MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[GROUP_MODULE_ACTION]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':D->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier(FST(Q:B group#(A->B->B)))
         ==> (w:B->D) y IN group_carrier(FST(Q':D group#(A->D->D)))) /\
    (!y. y IN group_carrier(FST(Q':D group#(A->D->D)))
         ==> (w':D->B) y IN group_carrier(FST(Q:B group#(A->B->B))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism (k:A ring) (G:K group)
      (Q':D group#(A->D->D),Q:B group#(A->B->B))
      (actQ':K->D->D,actQ:K->B->B) (w':D->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_ISOMORPHISM_GEN]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `y:D`] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> concl th =
        `group_module k G (Q:B group#(A->B->B)) (actQ:K->B->B)`)) THEN
    TRANS_TAC EQ_TRANS
     `(w':D->B)((w:B->D)((actQ:K->B->B) g (w' y)))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`g:K`; `(w':D->B) y`] o
        CONJUNCT2 o GEN_REWRITE_RULE I [group_module_homomorphism] o
        check (fun th -> concl th =
         `group_module_homomorphism k G
            (Q:B group#(A->B->B),Q':D group#(A->D->D))
            (actQ:K->B->B,actQ':K->D->D) (w:B->D)`)) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h x. group_module_homomorphism (k:A ring) (G:K group) (P,Q)
            (actP:K->C->C,actQ:K->B->B) h /\
           x IN group_carrier(FST(P:C group#(A->C->C)))
           ==> (h:C->B) x IN group_carrier(FST(Q:B group#(A->B->B)))) /\
    (!h x. group_module_homomorphism k G (P,Q')
            (actP:K->C->C,actQ':K->D->D) h /\
           x IN group_carrier(FST(P:C group#(A->C->C)))
           ==> (h:C->D) x IN group_carrier(FST(Q':D group#(A->D->D))))`
  STRIP_ASSUME_TAC THENL
   [SMT_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `Q:B group#(A->B->B)`; `actQ:K->B->B`]
    GROUP_HOMS_GEN) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `Q':D group#(A->D->D)`; `actQ':K->D->D`]
    GROUP_HOMS_GEN) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `Q:B group#(A->B->B)`; `actQ:K->B->B`]
    FINITE_GROUP_HOMS) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `Q:B group#(A->B->B)`; `actQ:K->B->B`;
                 `Q':D group#(A->D->D)`; `actQ':K->D->D`; `w:B->D`]
    MODULE_HOMOMORPHISM_GROUP_HOMS_COMPOSE) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `Q':D group#(A->D->D)`; `actQ':K->D->D`;
                 `Q:B group#(A->B->B)`; `actQ:K->B->B`; `w':D->B`]
    MODULE_HOMOMORPHISM_GROUP_HOMS_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  W(fun (_,w) ->
    let l,r = dest_eq w in
    MP_TAC(ISPECL [`k:A ring`; rand l; rand r] MODULE_DIMENSION_ISOMORPHIC) THEN
    MP_TAC(ISPECL [`k:A ring`; rand l; rand r;
      `\h:C->B. RESTRICTION (group_carrier(FST(P:C group#(A->C->C))))
                  ((w:B->D) o h)`;
      `\h:C->D. RESTRICTION (group_carrier(FST(P:C group#(A->C->C))))
                  ((w':D->B) o h)`]
     MODULE_ISOMORPHISM_FROM_INVERSES_GEN)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_COMPOSE_RIGHT] THEN
    CONJ_TAC THENL [X_GEN_TAC `h:C->B`; X_GEN_TAC `h:C->D`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(P:C group#(A->C->C)))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `z:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; o_THM];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[isomorphic_module] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[]; SIMP_TAC[]]);;

let MODULE_DIMENSION_GROUP_HOMS_SELF_POS = prove
 (`!k G (P:C group#(A->C->C)) (actP:K->C->C).
        field k /\ group_module k G P actP /\ ~trivial_group(FST P) /\
        FINITE(group_carrier(FST P))
        ==> 1 <= module_dimension k
                  (subgroup_generated (FST(hom_module k (P,P)))
                    (group_invariants G (hom_module k (P,P))
                       (hom_module_action G P actP actP)),
                   SND(hom_module k (P,P)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `P:C group#(A->C->C)`; `actP:K->C->C`]
    GROUP_HOMS_GEN) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `P:C group#(A->C->C)`;
                 `actP:K->C->C`; `P:C group#(A->C->C)`; `actP:K->C->C`]
    FINITE_GROUP_HOMS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  W(fun (_,w) ->
    let h = rand(rand w) in
    let h0 = `RESTRICTION (group_carrier(FST(P:C group#(A->C->C))))
                          (\x:C. x)` in
    let n = list_mk_icomb "module_span"
              [`k:A ring`; h; mk_setenum([h0],type_of h0)] in
    MP_TAC(ISPECL [`k:A ring`; h; n] MODULE_DIMENSION_QUOTIENT) THEN
    MP_TAC(ISPECL [`k:A ring`; lhand h; rand h; h0]
      MODULE_DIMENSION_SPAN_SING)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_RESTRICTION;
                 GROUP_MODULE_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    UNDISCH_TAC `~trivial_group(FST(P:C group#(A->C->C)))` THEN
    REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let ISUM_EQUIVALENCE_CLASSES_RING_SUM_ZERO = prove
 (`!(R:D ring) (s:X->bool) (r:X->X->bool) (w:X->int) (c:X->D).
        FINITE s /\
        (!x. x IN s ==> r x x) /\
        (!x y. x IN s /\ y IN s /\ r x y ==> r y x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s /\ r x y /\ r y z ==> r x z) /\
        (!x. x IN s ==> c x IN ring_carrier R) /\
        (!x y. x IN s /\ y IN s /\ r x y ==> c x = c y) /\
        (!x. x IN s ==> isum {y | y IN s /\ r x y} w = &0)
        ==> ring_sum R s (\x. ring_mul R (ring_of_int R (w x)) (c x)) =
            ring_0 R`,
  GEN_TAC THEN GEN_TAC THEN WF_INDUCT_TAC `CARD(s:X->bool)` THEN
  MAP_EVERY X_GEN_TAC [`r:X->X->bool`; `w:X->int`; `c:X->D`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `s:X->bool = {}` THEN ASM_REWRITE_TAC[RING_SUM_CLAUSES] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:X` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN `(r:X->X->bool) a a` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {y:X | y IN s /\ (r:X->X->bool) a y} /\
                FINITE {y:X | y IN s /\ ~(r:X->X->bool) a y}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:D ring`; `\x:X. ring_mul R (ring_of_int R ((w:X->int) x)) ((c:X->D) x)`;
    `{y:X | y IN s /\ (r:X->X->bool) a y}`;
    `{y:X | y IN s /\ ~(r:X->X->bool) a y}`]
   RING_SUM_UNION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{y:X | y IN s /\ (r:X->X->bool) a y} UNION {y | y IN s /\ ~r a y} = s`
  SUBST1_TAC THENL [SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sum R {y:X | y IN s /\ (r:X->X->bool) a y}
      (\x. ring_mul R (ring_of_int R ((w:X->int) x)) ((c:X->D) x)) =
    ring_0 R /\
    ring_sum R {y:X | y IN s /\ ~(r:X->X->bool) a y}
      (\x. ring_mul R (ring_of_int R ((w:X->int) x)) ((c:X->D) x)) =
    ring_0 R`
  (fun th -> REWRITE_TAC[th] THEN SIMP_TAC[RING_ADD_LZERO; RING_0]) THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum R {y:X | y IN s /\ (r:X->X->bool) a y}
        (\x. ring_mul R (ring_of_int R ((w:X->int) x)) ((c:X->D) a))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `y:X` THEN STRIP_TAC THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:X->D) a IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:D ring`; `\x:X. ring_of_int (R:D ring) ((w:X->int) x)`;
                   `(c:X->D) a`; `{y:X | y IN s /\ (r:X->X->bool) a y}`]
      RING_SUM_RMUL) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`R:D ring`; `{y:X | y IN s /\ (r:X->X->bool) a y}`;
                   `w:X->int`]
      RING_OF_INT_ISUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `isum {y:X | y IN s /\ (r:X->X->bool) a y} w = &0`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (fun t -> is_const t && fst(dest_const t) = "isum"))
            (concl th))) THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[RING_OF_INT_0; RING_MUL_LZERO;
               ASSUME `(c:X->D) a IN ring_carrier R`]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `{y:X | y IN s /\ ~(r:X->X->bool) a y}` o
    check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "CARD"))
          (concl th))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[PSUBSET; SUBSET; EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`r:X->X->bool`; `w:X->int`; `c:X->D`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:X` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{y:X | (y IN s /\ ~(r:X->X->bool) a y) /\ r x y} = {y | y IN s /\ r x y}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "isum"))
          (concl th))) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Density. One finite combination of the act g separating an irreducible    *)
(* from finitely many non-isomorphic others.                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUM_ACTION_COMPOSE = prove
 (`!r G (s1:K->bool) (c1:K->A) s2 c2.
        FINITE s1 /\ s1 SUBSET group_carrier G /\
        (!g. g IN s1 ==> c1 g IN ring_carrier r) /\
        FINITE s2 /\ s2 SUBSET group_carrier G /\
        (!g. g IN s2 ==> c2 g IN ring_carrier r)
        ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                  (!g. g IN s ==> c g IN ring_carrier r) /\
                  !(V:B group) e (act:K->B->B) x.
                     group_module r G (V,e) act /\ x IN group_carrier V
                     ==> group_sum V s (\g. e (c g) (act g x)) =
                         group_sum V s1
                          (\g. e (c1 g)
                                 (act g (group_sum V s2
                                          (\h. e (c2 h) (act h x)))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `d = \g u:K. if group_mul G (group_inv G g) u IN s2
                then (c2:K->A) (group_mul G (group_inv G g) u)
                else ring_0 r` THEN
  SUBGOAL_THEN `!g u:K. (d:K->K->A) g u IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REPEAT GEN_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:K. g IN s1 ==> g IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!h:K. h IN s2 ==> h IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `s = IMAGE (\z:K#K. group_mul G (FST z) (SND z)) (s1 CROSS s2)` THEN
  SUBGOAL_THEN `FINITE(s:K->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_SIMP_TAC[FINITE_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u:K. u IN s ==> u IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h:K. g IN s1 /\ h IN s2 ==> group_mul G g h IN s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY EXISTS_TAC [`g:K`; `h:K`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`s:K->bool`;
    `\u:K. ring_sum r s1 (\g. ring_mul r ((c1:K->A) g) ((d:K->K->A) g u))`] THEN
  ASM_REWRITE_TAC[RING_SUM; SUBSET] THEN
  MAP_EVERY X_GEN_TAC [`V:B group`; `e:A->B->B`; `act:K->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_0_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_MUL) THEN
  SUBGOAL_THEN
   `!(f:B->B) t (y:K->B).
        group_homomorphism (V,V) f /\ FINITE t /\
        (!i. i IN t ==> y i IN group_carrier V)
        ==> f(group_sum V t y) = group_sum V t (\i. f(y i))`
  (LABEL_TAC "hsum") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`V:B group`; `V:B group`; `f:B->B`; `t:K->bool`;
                   `y:K->B`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r ==> group_homomorphism (V,V) ((e:A->B->B) a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> group_homomorphism (V,V) ((act:K->B->B) g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN s1
        ==> (e:A->B->B) ((c1:K->A) g)
              ((act:K->B->B) g
                 (group_sum V s2 (\h. e ((c2:K->A) h) (act h x)))) =
            group_sum V s2
             (\h. e (ring_mul r (c1 g) (c2 h)) (act (group_mul G g h) x))`
  (LABEL_TAC "rhsg") THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(e:A->B->B) ((c1:K->A) g)
        (group_sum V s2
          (\h. (act:K->B->B) g (e ((c2:K->A) h) (act h x))))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN
      USE_THEN "hsum" (MP_TAC o SPECL
       [`(act:K->B->B) g`; `s2:K->bool`;
        `\h. (e:A->B->B) ((c2:K->A) h) ((act:K->B->B) h x)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(e:A->B->B) ((c1:K->A) g)
        (group_sum V s2
          (\h. e ((c2:K->A) h) ((act:K->B->B) (group_mul G g h) x)))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      X_GEN_TAC `h:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum V s2
       (\h. (e:A->B->B) ((c1:K->A) g)
              (e ((c2:K->A) h) ((act:K->B->B) (group_mul G g h) x)))` THEN
    CONJ_TAC THENL
     [USE_THEN "hsum" (MP_TAC o SPECL
       [`(e:A->B->B) ((c1:K->A) g)`; `s2:K->bool`;
        `\h. (e:A->B->B) ((c2:K->A) h)
               ((act:K->B->B) (group_mul G g h) x)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `h:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL];
      MATCH_MP_TAC GROUP_SUM_EQ THEN
      X_GEN_TAC `h:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module r (V:B group,e:A->B->B)`)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN s1
        ==> group_sum V s
             (\u. (e:A->B->B) (ring_mul r ((c1:K->A) g) ((d:K->K->A) g u))
                    ((act:K->B->B) u x)) =
            group_sum V s2
             (\h. e (ring_mul r (c1 g) ((c2:K->A) h))
                    (act (group_mul G g h) x))`
  (LABEL_TAC "lhsg") THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum V (IMAGE (group_mul G g) s2)
       (\u. (e:A->B->B) (ring_mul r ((c1:K->A) g) ((d:K->K->A) g u))
              ((act:K->B->B) u x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `u:K` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(d:K->K->A) g u = ring_0 r` SUBST1_TAC THENL
       [EXPAND_TAC "d" THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        UNDISCH_TAC `~((u:K) IN IMAGE (group_mul G g) s2)` THEN
        MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
        REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `group_mul G (group_inv G g) (u:K)` THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(u:K) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V:B group`; `group_mul G (g:K)`;
      `\u. (e:A->B->B) (ring_mul r ((c1:K->A) g) ((d:K->K->A) g u))
             ((act:K->B->B) u x)`; `s2:K->bool`] GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && is_comb(lhand(concl th)))) THEN
      ASM_SIMP_TAC[GROUP_MUL_LCANCEL];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `h:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(d:K->K->A) g (group_mul G g h) = (c2:K->A) h`
    SUBST1_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID];
      REFL_TAC];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum V s
     (\u. group_sum V s1
           (\g. (e:A->B->B) (ring_mul r ((c1:K->A) g) ((d:K->K->A) g u))
                  ((act:K->B->B) u x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `u:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `s1:K->bool`;
      `\g. ring_mul r ((c1:K->A) g) ((d:K->K->A) g u)`;
      `(act:K->B->B) u x`] MODULE_RING_SUM_SMUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum V s1
     (\g. group_sum V s
           (\u. (e:A->B->B) (ring_mul r ((c1:K->A) g) ((d:K->K->A) g u))
                  ((act:K->B->B) u x)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`V:B group`; `s:K->bool`; `s1:K->bool`;
      `\u g. (e:A->B->B) (ring_mul r ((c1:K->A) g) ((d:K->K->A) g u))
               ((act:K->B->B) u x)`] ABELIAN_GROUP_SUM_SWAP) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "lhsg" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(g:K) IN s1`)]) THEN
  USE_THEN "rhsg" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(g:K) IN s1`)]));;

let GROUP_MODULE_DENSITY_SEPARATE_PAIR = prove
 (`!k G (V:B group) (e:A->B->B) (act:K->B->B) (W:C group) e' (act':K->C->C).
        irreducible_group_module k G (V,e) act /\ FINITE(group_carrier V) /\
        irreducible_group_module k G (W,e') act' /\ FINITE(group_carrier W) /\
        ~(?h. group_module_homomorphism k G ((V,e),(W,e')) (act,act') h /\
              module_isomorphism k ((V,e),(W,e')) h)
        ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                  (!g. g IN s ==> c g IN ring_carrier k) /\
                  (!x. x IN group_carrier V
                       ==> group_sum V s (\g. e (c g) (act g x)) = x) /\
                  (!y. y IN group_carrier W
                       ==> group_sum W s (\g. e' (c g) (act' g y)) =
                           group_id W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module (k:A ring) (G:K group) (V:B group,e:A->B->B) (act:K->B->B) /\
    group_module k G (W:C group,e':A->C->C) (act':K->C->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[irreducible_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module k (V:B group,e:A->B->B) /\ module k (W:C group,e':A->C->C)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. group_module_homomorphism (k:A ring) (G:K group)
         ((W:C group,e':A->C->C),(V:B group,e:A->B->B))
         (act':K->C->C,act:K->B->B) h
        ==> ~module_isomorphism k ((W,e'),(V,e)) h`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:C->B` THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `(W:C group,e':A->C->C)`;
                   `(V:B group,e:A->B->B)`; `act':K->C->C`; `act:K->B->B`;
                   `h:C->B`] GROUP_MODULE_ISOMORPHISM_INVERSE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complemented_group_module (k:A ring) (G:K group)
     (prod_module (V:B group,e:A->B->B) (W:C group,e':A->C->C))
     (\g z. (act:K->B->B) g (FST z),(act':K->C->C) g (SND z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPLEMENTED_GROUP_MODULE_PROD_MODULE THEN
    ASM_SIMP_TAC[IRREDUCIBLE_IMP_COMPLEMENTED_GROUP_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `V:B group`; `e:A->B->B`;
                 `W:C group`; `e':A->C->C`; `act:K->B->B`; `act':K->C->C`]
    GROUP_MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `(W:C group,e':A->C->C)`; `act:K->B->B`; `act':K->C->C`]
    GROUP_MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (prod_module (V:B group,e:A->B->B) (W:C group,e':A->C->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_SIMP_TAC[MODULE_PROD_MODULE] THEN
    ASM_REWRITE_TAC[prod_module; PROD_GROUP] THEN
    MATCH_MP_TAC FINITE_CROSS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prod_module (V:B group,e:A->B->B) (W:C group,e':A->C->C) =
    prod_group V W,(\a (x,y). e a x,e' a y)`
  SUBST_ALL_TAC THENL [REWRITE_TAC[prod_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `prod_group (V:B group) (W:C group)`;
                 `\a (x,y). (e:A->B->B) a x,(e':A->C->C) a y`;
                 `\g z. (act:K->B->B) g (FST z),(act':K->C->C) g (SND z)`;
                 `\z:B#C. FST z,group_id(W:C group)`] GROUP_MODULE_DENSITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\z:B#C. FST z,group_id(W:C group)) = (\x. x,group_id W) o FST`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(V:B group,e:A->B->B)` THEN
      CONJ_TAC THEN FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_module_homomorphism]);
      ALL_TAC] THEN
    X_GEN_TAC `h:B#C->B#C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier V
          ==> SND((h:B#C->B#C)(x,group_id W)) = group_id W`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_module_homomorphism (k:A ring) (G:K group)
         ((V:B group,e:A->B->B),(W:C group,e':A->C->C))
         (act:K->B->B,act':K->C->C)
         (SND o (h:B#C->B#C) o (\x:B. x,group_id(W:C group)))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
        MAP_EVERY EXISTS_TAC
         [`(prod_group (V:B group) (W:C group),
            (\a (x,y). (e:A->B->B) a x,(e':A->C->C) a y))`;
          `\g z. (act:K->B->B) g (FST z),(act':K->C->C) g (SND z)`] THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
        MAP_EVERY EXISTS_TAC
         [`(prod_group (V:B group) (W:C group),
            (\a (x,y). (e:A->B->B) a x,(e':A->C->C) a y))`;
          `\g z. (act:K->B->B) g (FST z),(act':K->C->C) g (SND z)`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
        `(W:C group,e':A->C->C)`; `act:K->B->B`; `act':K->C->C`;
        `SND o (h:B#C->B#C) o (\x:B. x,group_id(W:C group))`]
       SCHUR_LEMMA) THEN
      ASM_REWRITE_TAC[FST; o_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier W
          ==> FST((h:B#C->B#C)(group_id V,y)) = group_id V`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_module_homomorphism (k:A ring) (G:K group)
         ((W:C group,e':A->C->C),(V:B group,e:A->B->B))
         (act':K->C->C,act:K->B->B)
         (FST o (h:B#C->B#C) o (\y:C. group_id(V:B group),y))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
        MAP_EVERY EXISTS_TAC
         [`(prod_group (V:B group) (W:C group),
            (\a (x,y). (e:A->B->B) a x,(e':A->C->C) a y))`;
          `\g z. (act:K->B->B) g (FST z),(act':K->C->C) g (SND z)`] THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
        MAP_EVERY EXISTS_TAC
         [`(prod_group (V:B group) (W:C group),
            (\a (x,y). (e:A->B->B) a x,(e':A->C->C) a y))`;
          `\g z. (act:K->B->B) g (FST z),(act':K->C->C) g (SND z)`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `G:K group`; `(W:C group,e':A->C->C)`;
        `(V:B group,e:A->B->B)`; `act':K->C->C`; `act:K->B->B`;
        `FST o (h:B#C->B#C) o (\y:C. group_id(V:B group),y)`]
       SCHUR_LEMMA) THEN
      ASM_REWRITE_TAC[FST; o_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism (prod_group V W,prod_group V W) (h:B#C->B#C)`
    MP_TAC THENL
     [UNDISCH_TAC
       `group_module_homomorphism k G
         ((prod_group (V:B group) (W:C group),
           (\a (x,y). (e:A->B->B) a x,(e':A->C->C) a y)),
          (prod_group V W,(\a (x,y). e a x,e' a y)))
         ((\g z. (act:K->B->B) g (FST z),(act':K->C->C) g (SND z)),
          (\g z. act g (FST z),act' g (SND z))) (h:B#C->B#C)` THEN
      SIMP_TAC[group_module_homomorphism; module_homomorphism];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hP") (LABEL_TAC "hmul")) THEN
    SUBGOAL_THEN
     `!z:B#C. z IN group_carrier(prod_group V W) <=>
              FST z IN group_carrier V /\ SND z IN group_carrier W`
    (LABEL_TAC "cross") THENL
     [REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b:B#C. group_mul (prod_group V W) a b =
                group_mul V (FST a) (FST b),group_mul W (SND a) (SND b)`
    (LABEL_TAC "pm") THENL
     [REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:C`] THEN
    USE_THEN "cross" (fun th -> REWRITE_TAC[th; FST; SND]) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:B,y:C) =
      group_mul (prod_group V W) (x,group_id W) (group_id V,y)`
    SUBST1_TAC THENL
     [USE_THEN "pm" (fun th -> REWRITE_TAC[th; FST; SND]) THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:B#C->B#C)
       (group_mul (prod_group V W) (x,group_id W) (group_id V,y)) =
      group_mul (prod_group V W) (h(x,group_id W)) (h(group_id V,y))`
    SUBST1_TAC THENL
     [USE_THEN "hmul" MATCH_MP_TAC THEN
      USE_THEN "cross" (fun th -> REWRITE_TAC[th; FST; SND]) THEN
      ASM_SIMP_TAC[GROUP_ID];
      ALL_TAC] THEN
    USE_THEN "pm" (fun th -> REWRITE_TAC[th; FST]) THEN
    SUBGOAL_THEN `FST((h:B#C->B#C)(x,group_id W)) IN group_carrier V`
    ASSUME_TAC THENL
     [USE_THEN "hP" (MP_TAC o SPEC `(x:B,group_id(W:C group))`) THEN
      USE_THEN "cross" (fun th -> REWRITE_TAC[th; FST; SND]) THEN
      ASM_SIMP_TAC[GROUP_ID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
    CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:K->bool`; `c:K->A`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`s:K->bool`; `c:K->A`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(MATCH_MP GROUP_MODULE_ACTION (ASSUME
   `group_module (k:A ring) (G:K group) (V:B group,e:A->B->B)
                 (act:K->B->B)`)) THEN
  MP_TAC(MATCH_MP GROUP_MODULE_ACTION (ASSUME
   `group_module (k:A ring) (G:K group) (W:C group,e':A->C->C)
                 (act':K->C->C)`)) THEN
  REWRITE_TAC[FST; SND] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
    concl th = `module (k:A ring) (V:B group,e:A->B->B)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
    concl th = `module (k:A ring) (W:C group,e':A->C->C)`)) THEN
  SUBGOAL_THEN `abelian_group(V:B group) /\ abelian_group(W:C group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!g:K. g IN s ==> g IN group_carrier G` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `(x:B,group_id(W:C group))`) THEN
    REWRITE_TAC[PROD_GROUP; IN_CROSS; FST; SND] THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    DISCH_THEN(MP_TAC o AP_TERM `FST:B#C->B`) THEN REWRITE_TAC[FST] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`prod_group (V:B group) (W:C group)`; `V:B group`; `FST:B#C->B`;
      `s:K->bool`;
      `\g. (e:A->B->B) ((c:K->A) g) ((act:K->B->B) g x),
           (e':A->C->C) (c g) ((act':K->C->C) g (group_id W))`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_FST; ABELIAN_PROD_GROUP; o_DEF; FST] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; PROD_GROUP; IN_CROSS; GROUP_ID];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `(group_id(V:B group),y:C)`) THEN
    REWRITE_TAC[PROD_GROUP; IN_CROSS; FST; SND] THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    DISCH_THEN(MP_TAC o AP_TERM `SND:B#C->C`) THEN REWRITE_TAC[SND] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`prod_group (V:B group) (W:C group)`; `W:C group`; `SND:B#C->C`;
      `s:K->bool`;
      `\g. (e:A->B->B) ((c:K->A) g) ((act:K->B->B) g (group_id V)),
           (e':A->C->C) (c g) ((act':K->C->C) g y)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_SND; ABELIAN_PROD_GROUP; o_DEF; SND] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; PROD_GROUP; IN_CROSS; GROUP_ID];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]]);;

let GROUP_MODULE_DENSITY_SEPARATE = prove
 (`!k G (S:I->B group#(A->B->B)) (actS:I->K->B->B) R i0 f.
        FINITE R /\ i0 IN R /\
        (!i. i IN R ==> irreducible_group_module k G (S i) (actS i) /\
                        FINITE(group_carrier(FST(S i)))) /\
        (!i j. i IN R /\ j IN R /\ ~(i = j)
               ==> ~(?h. group_module_homomorphism k G (S i,S j)
                                                   (actS i,actS j) h /\
                         module_isomorphism k (S i,S j) h)) /\
        module_homomorphism k (S i0,S i0) f /\
        (!h. group_module_homomorphism k G (S i0,S i0) (actS i0,actS i0) h
             ==> !x. x IN group_carrier(FST(S i0)) ==> f(h x) = h(f x))
        ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                  (!g. g IN s ==> c g IN ring_carrier k) /\
                  (!x. x IN group_carrier(FST(S i0))
                       ==> group_sum (FST(S i0)) s
                             (\g. SND(S i0) (c g) (actS i0 g x)) = f x) /\
                  (!i x. i IN R /\ ~(i = i0) /\ x IN group_carrier(FST(S i))
                         ==> group_sum (FST(S i)) s
                               (\g. SND(S i) (c g) (actS i g x)) =
                             group_id(FST(S i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN R
        ==> group_module k G ((S:I->B group#(A->B->B)) i)
                         ((actS:I->K->B->B) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[irreducible_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> t SUBSET (R DELETE (i0:I))
            ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                      (!g:K. g IN s ==> c g IN ring_carrier k) /\
                      (!x. x IN group_carrier
                                 (FST((S:I->B group#(A->B->B)) i0))
                           ==> group_sum (FST(S i0)) s
                                 (\g. SND(S i0) (c g)
                                        ((actS:I->K->B->B) i0 g x)) =
                               (f:B->B) x) /\
                      (!i x. i IN t /\ x IN group_carrier(FST(S i))
                             ==> group_sum (FST(S i)) s
                                   (\g. SND(S i) (c g) (actS i g x)) =
                                 group_id(FST(S i)))`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_THEN(K ALL_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                     `FST((S:I->B group#(A->B->B)) i0)`;
                     `SND((S:I->B group#(A->B->B)) i0)`;
                     `(actS:I->K->B->B) i0`; `f:B->B`]
        GROUP_MODULE_DENSITY) THEN
      REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC IRREDUCIBLE_IMP_COMPLEMENTED_GROUP_MODULE THEN
          ASM_SIMP_TAC[];
          MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
          ASM_SMT_TAC[group_module];
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]];
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:K->bool` THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:K->A` THEN
        STRIP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`j:I`; `t:I->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[INSERT_SUBSET; IN_DELETE] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`s1:K->bool`; `c1:K->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((i0:I) = j)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`i0:I`; `j:I`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                   `FST((S:I->B group#(A->B->B)) i0)`;
                   `SND((S:I->B group#(A->B->B)) i0)`;
                   `(actS:I->K->B->B) i0`;
                   `FST((S:I->B group#(A->B->B)) j)`;
                   `SND((S:I->B group#(A->B->B)) j)`;
                   `(actS:I->K->B->B) j`]
      GROUP_MODULE_DENSITY_SEPARATE_PAIR) THEN
    REWRITE_TAC[PAIR] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`s2:K->bool`; `c2:K->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `s1:K->bool`; `c1:K->A`;
                   `s2:K->bool`; `c2:K->A`] GROUP_SUM_ACTION_COMPOSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:K->bool`; `c:K->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp")))) THEN
    MAP_EVERY EXISTS_TAC [`s:K->bool`; `c:K->A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "comp" (MP_TAC o SPECL
       [`FST((S:I->B group#(A->B->B)) i0)`;
        `SND((S:I->B group#(A->B->B)) i0)`;
        `(actS:I->K->B->B) i0`; `x:B`]) THEN
      REWRITE_TAC[PAIR] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[GROUP_SUM];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT] THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
     [USE_THEN "comp" (MP_TAC o SPECL
       [`FST((S:I->B group#(A->B->B)) j)`;
        `SND((S:I->B group#(A->B->B)) j)`;
        `(actS:I->K->B->B) j`; `y:B`]) THEN
      REWRITE_TAC[PAIR] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `group_module k G ((S:I->B group#(A->B->B)) j) ((actS:I->K->B->B) j)`
      (STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `FST((S:I->B group#(A->B->B)) j)`;
                     `SND((S:I->B group#(A->B->B)) j)`] MODULE_SMUL_ID) THEN
      REWRITE_TAC[PAIR] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `(i:I) IN R` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET; IN_DELETE]; ALL_TAC] THEN
      USE_THEN "comp" (MP_TAC o SPECL
       [`FST((S:I->B group#(A->B->B)) i)`;
        `SND((S:I->B group#(A->B->B)) i)`;
        `(actS:I->K->B->B) i`; `y:B`]) THEN
      REWRITE_TAC[PAIR] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[GROUP_SUM]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `R DELETE (i0:I)`) THEN
  ASM_SIMP_TAC[FINITE_DELETE; SUBSET_REFL] THEN
  REWRITE_TAC[IN_DELETE; GSYM CONJ_ASSOC] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Characters on cyclic subgroups. A signed character sum vanishes at g when *)
(* the corresponding sums of Hom dimensions over the cyclic subgroup         *)
(* generated by g vanish.                                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_CHARACTER_SUM_ZERO_CYCLIC = prove
 (`!k (G:K group) (S:I->(num->A)group#(A->(num->A)->(num->A))) actS R
    (n:I->int) g.
        field k /\ FINITE(group_carrier G) /\ g IN group_carrier G /\
        ~(ring_of_num k (CARD(group_carrier(subgroup_generated G {g}))) =
          ring_0 k) /\
        FINITE R /\
        (!i. i IN R
             ==> group_module k G (S i) (actS i) /\
                 FINITE(group_carrier(FST(S i)))) /\
        (!(Tm:(num->A)group#(A->(num->A)->(num->A))) actT.
            irreducible_group_module k (subgroup_generated G {g}) Tm actT /\
            FINITE(group_carrier(FST Tm))
            ==> isum R
                 (\i. n i *
                      &(module_dimension k
                         (subgroup_generated (FST(hom_module k (Tm,S i)))
                           (group_invariants (subgroup_generated G {g})
                              (hom_module k (Tm,S i))
                              (hom_module_action (subgroup_generated G {g})
                                 Tm actT (actS i))),
                          SND(hom_module k (Tm,S i))))) = &0)
        ==> ring_sum k R
             (\i. ring_mul k (ring_of_int k (n i))
                    (group_character k G (S i) (actS i) g)) =
            ring_0 k`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `H = subgroup_generated (G:K group) {g:K}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(H:K group)) /\ (g:K) IN group_carrier H`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(G:K group)` THEN
      ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN R
        ==> group_module k (H:K group)
             ((S:I->(num->A)group#(A->(num->A)->(num->A))) i) (actS i)`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m (Sb:I->num->(num->A)group#(A->(num->A)->(num->A))) actSb.
      !i. i IN R
          ==> (!j. j < m i
                   ==> irreducible_group_module k (H:K group) (Sb i j)
                         (actSb i j) /\
                       FINITE(group_carrier(FST(Sb i j)))) /\
              (!kappa. (!M1 act1 M2 act2 M3 act3 u v.
                         group_module k H M1 act1 /\
                         group_module k H M2 act2 /\
                         group_module k H M3 act3 /\
                         FINITE(group_carrier(FST M2)) /\
                         group_module_homomorphism k H (M1,M2) (act1,act2) u /\
                         group_module_homomorphism k H (M2,M3) (act2,act3) v /\
                         short_exact_module_sequence k (M1,M2,M3) (u,v)
                         ==> kappa M2 act2:int =
                             kappa M1 act1 + kappa M3 act3)
                       ==> kappa ((S:I->(num->A)group#(A->(num->A)->(num->A)))
                           i)
                             (actS i) =
                           isum {j | j < m i}
                            (\j. kappa (Sb i j) (actSb i j))) /\
              (!h. h IN group_carrier H
                   ==> group_character k H (S i) (actS i) h =
                       ring_sum k {j | j < m i}
                        (\j. group_character k H (Sb i j) (actSb i j) h))`
  (X_CHOOSE_THEN `m:I->num`
    (X_CHOOSE_THEN `Sb:I->num->(num->A)group#(A->(num->A)->(num->A))`
      (X_CHOOSE_THEN `actSb:I->num->K->(num->A)->(num->A)`
        (LABEL_TAC "c1")))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MATCH_MP_TAC ADDITIVE_ON_GROUP_MODULES_COMPOSITION THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN R /\ j < (m:I->num) i
          ==> group_module k (H:K group)
                ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A))) i j)
                (actSb i j) /\
              irreducible_group_module k H (Sb i j) (actSb i j) /\
              FINITE(group_carrier(FST(Sb i j)))`
  (LABEL_TAC "sbf") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "c1" (MP_TAC o C MATCH_MP (ASSUME `(i:I) IN R`)) THEN
    DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `j < (m:I->num) i`) o
               CONJUNCT1) THEN
    MESON_TAC[irreducible_group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN R /\ j < (m:I->num) i
          ==> group_character k (H:K group)
                ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A))) i j)
                (actSb i j) g IN ring_carrier k`
  (LABEL_TAC "sbchi") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "sbf" (MP_TAC o C MATCH_MP (ASSUME
      `(i:I) IN R /\ j < (m:I->num) i`)) THEN
    STRIP_TAC THEN
    MATCH_MP_TAC GROUP_CHARACTER_IN_CARRIER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_SMT_TAC[group_module];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k R
     (\i. ring_sum k {j | j < (m:I->num) i}
           (\j. ring_mul k (ring_of_int k ((n:I->int) i))
                 (group_character k (H:K group)
                   ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A))) i j)
                   (actSb i j) g)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "c1" (MP_TAC o C MATCH_MP (ASSUME `(i:I) IN R`)) THEN
    DISCH_THEN(MP_TAC o SPEC `g:K` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_character k (H:K group)
        ((S:I->(num->A)group#(A->(num->A)->(num->A))) i) (actS i) g =
      group_character k G (S i) (actS i) g`
    SUBST1_TAC THENL [REWRITE_TAC[group_character]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN
    REWRITE_TAC[RING_OF_INT; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN USE_THEN "sbchi" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `R:I->bool`; `\i:I. {j:num | j < (m:I->num) i}`;
    `\(i:I) (j:num). ring_mul k (ring_of_int k ((n:I->int) i))
        (group_character k (H:K group)
          ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A))) i j)
          (actSb i j) (g:K))`]
   RING_SUM_SUM_PRODUCT)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
    REWRITE_TAC[RING_OF_INT] THEN USE_THEN "sbchi" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC `P = {i,j | i IN R /\ j IN {j:num | j < (m:I->num) i}}` THEN
  SUBGOAL_THEN `!x:I#num. x IN P <=> FST x IN R /\ SND x < (m:I->num)(FST x)`
  (LABEL_TAC "inP") THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(P:I#num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[LAMBDA_PAIR] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`k:A ring`; `P:I#num->bool`;
    `\(x:I#num) (y:I#num).
       ?f. group_module_homomorphism k (H:K group)
             ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
                (FST x) (SND x),
              Sb (FST y) (SND y))
             (actSb (FST x) (SND x),actSb (FST y) (SND y)) f /\
           module_isomorphism k (Sb (FST x) (SND x),Sb (FST y) (SND y)) f`;
    `\x:I#num. (n:I->int) (FST x)`;
    `\x:I#num. group_character k (H:K group)
        ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
           (FST x) (SND x))
        (actSb (FST x) (SND x)) (g:K)`]
   ISUM_EQUIVALENCE_CLASSES_RING_SUM_ZERO)) THEN
  USE_THEN "inP" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `x:I#num` THEN STRIP_TAC THEN
    EXISTS_TAC `\y:num->A. y` THEN
    REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID; MODULE_ISOMORPHISM_ID];
    MAP_EVERY X_GEN_TAC [`x:I#num`; `y:I#num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (X_CHOOSE_THEN `f:(num->A)->(num->A)` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `H:K group`;
      `(Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
         (FST(x:I#num)) (SND x)`;
      `(Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
         (FST(y:I#num)) (SND y)`;
      `(actSb:I->num->K->(num->A)->(num->A)) (FST(x:I#num)) (SND x)`;
      `(actSb:I->num->K->(num->A)->(num->A)) (FST(y:I#num)) (SND y)`;
      `f:(num->A)->(num->A)`] GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:I#num`; `y:I#num`; `z:I#num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
         (CONJUNCTS_THEN2 (X_CHOOSE_THEN `f:(num->A)->(num->A)`
                            STRIP_ASSUME_TAC)
                          (X_CHOOSE_THEN `f':(num->A)->(num->A)`
                            STRIP_ASSUME_TAC))))) THEN
    EXISTS_TAC `(f':(num->A)->(num->A)) o (f:(num->A)->(num->A))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
      MAP_EVERY EXISTS_TAC
       [`(Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
           (FST(y:I#num)) (SND y)`;
        `(actSb:I->num->K->(num->A)->(num->A)) (FST(y:I#num)) (SND y)`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `(Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
          (FST(y:I#num)) (SND y)` THEN
      ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN USE_THEN "sbchi" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:I#num`; `y:I#num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (X_CHOOSE_THEN `f:(num->A)->(num->A)` STRIP_ASSUME_TAC))) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_CHARACTER_ISOMORPHISM THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
         (FST(x:I#num)) (SND x)`] FINITE_MODULE_FINITE_BASIS) THEN
    ANTS_TAC THENL
     [USE_THEN "sbf" (MP_TAC o SPECL [`FST(x:I#num)`; `SND(x:I#num)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[group_module] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:(num->A)->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`f:(num->A)->(num->A)`; `b:(num->A)->bool`] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:I#num` THEN STRIP_TAC THEN
      USE_THEN "sbf" (MP_TAC o SPECL [`FST(x:I#num)`; `SND(x:I#num)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ABBREV_TAC
       `hd = \(X:(num->A)group#(A->(num->A)->(num->A)))
              (actX:K->(num->A)->(num->A)).
               module_dimension k
                (subgroup_generated
                  (FST(hom_module k
                      ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
                                       (FST(x:I#num)) (SND x),X)))
                  (group_invariants (H:K group)
                    (hom_module k (Sb (FST x) (SND x),X))
                    (hom_module_action H (Sb (FST x) (SND x))
                      (actSb (FST x) (SND x)) actX)),
                 SND(hom_module k (Sb (FST x) (SND x),X)))` THEN
      SUBGOAL_THEN
       `isum R (\i. (n:I->int) i *
                    &((hd:(num->A)group#(A->(num->A)->(num->A)) ->
                        (K->(num->A)->(num->A)) -> num)
                            ((S:I->(num->A)group#(A->(num->A)->(num->A))) i)
                         (actS i):num)) = &0`
      ASSUME_TAC THENL
       [EXPAND_TAC "hd" THEN REWRITE_TAC[] THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "hom_module_action")) (concl th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!M1 act1 M2 act2 M3 act3 u v.
          group_module k (H:K group) M1 act1 /\ group_module k H M2 act2 /\
          group_module k H M3 act3 /\ FINITE(group_carrier(FST M2)) /\
          group_module_homomorphism k H (M1,M2) (act1,act2) u /\
          group_module_homomorphism k H (M2,M3) (act2,act3) v /\
          short_exact_module_sequence k (M1,M2,M3) (u,v)
          ==> &((hd:(num->A)group#(A->(num->A)->(num->A)) ->
              (K->(num->A)->(num->A)) -> num) M2 act2):int = &(hd M1 act1) +
                  &(hd M3 act3)`
      (LABEL_TAC "psi") THENL
       [EXPAND_TAC "hd" THEN REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC MODULE_DIMENSION_GROUP_HOMS_SHORT_EXACT THEN
        MAP_EVERY EXISTS_TAC
         [`u:(num->A)->(num->A)`; `v:(num->A)->(num->A)`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!i. FINITE {j | j < (m:I->num) i /\
                ?f. group_module_homomorphism k (H:K group)
                      ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
                         (FST(x:I#num)) (SND x),
                       Sb i j)
                      (actSb (FST x) (SND x),actSb i j) f /\
                    module_isomorphism k (Sb (FST x) (SND x),Sb i j) f}`
      (LABEL_TAC "fin") THENL
       [GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{j:num | j < (m:I->num) i}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!i. i IN R
            ==> &((hd:(num->A)group#(A->(num->A)->(num->A)) ->
                (K->(num->A)->(num->A)) -> num)
                    ((S:I->(num->A)group#(A->(num->A)->(num->A))) i)
                     (actS i)):int =
                &(hd ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
                    (FST(x:I#num)) (SND x))
                     (actSb (FST x) (SND x))) *
                &(CARD {j | j < (m:I->num) i /\
                            ?f. group_module_homomorphism k (H:K group)
                                  (Sb (FST(x:I#num)) (SND x),
                                   Sb i j)
                                  (actSb (FST x) (SND x),actSb i j) f /\
                                module_isomorphism k (Sb (FST x) (SND x),Sb i
                                    j) f})`
      (LABEL_TAC "hdS") THENL
       [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
        USE_THEN "c1" (MP_TAC o C MATCH_MP (ASSUME `(i:I) IN R`)) THEN
        DISCH_THEN(MP_TAC o SPEC
          `\(X:(num->A)group#(A->(num->A)->(num->A)))
            (actX:K->(num->A)->(num->A)).
                &((hd:(num->A)group#(A->(num->A)->(num->A)) ->
                    (K->(num->A)->(num->A)) -> num) X actX):int` o
          CONJUNCT1 o CONJUNCT2) THEN
        REWRITE_TAC[] THEN
        ANTS_TAC THENL [USE_THEN "psi" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
        SUBGOAL_THEN
         `!j. j < (m:I->num) i
              ==> &((hd:(num->A)group#(A->(num->A)->(num->A)) ->
                  (K->(num->A)->(num->A)) -> num)
                      ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A))) i j)
                       (actSb i j)):int =
                  if
                    ?f. group_module_homomorphism k (H:K group)
                          (Sb (FST(x:I#num)) (SND x),
                           Sb i j)
                          (actSb (FST x) (SND x),actSb i j) f /\
                        module_isomorphism k (Sb (FST x) (SND x),Sb i j) f
                  then &(hd (Sb (FST x) (SND x)) (actSb (FST x) (SND x)))
                  else &0`
        ASSUME_TAC THENL
         [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
          USE_THEN "sbf" (MP_TAC o SPECL [`i:I`; `j:num`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
          COND_CASES_TAC THENL
           [FIRST_X_ASSUM(X_CHOOSE_THEN `w:(num->A)->(num->A)`
               STRIP_ASSUME_TAC) THEN
            EXPAND_TAC "hd" THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
            CONV_TAC SYM_CONV THEN
            MATCH_MP_TAC MODULE_DIMENSION_GROUP_HOMS_ISOMORPHIC THEN
            EXISTS_TAC `w:(num->A)->(num->A)` THEN ASM_REWRITE_TAC[];
            EXPAND_TAC "hd" THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
            MATCH_MP_TAC MODULE_DIMENSION_GROUP_HOMS_IRREDUCIBLE_NONISOMORPHIC
                THEN
            ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
         `isum {j | j < (m:I->num) i}
            (\j. if
                 ?f. group_module_homomorphism k (H:K group)
                       ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
                          (FST(x:I#num)) (SND x),
                        Sb i j)
                       (actSb (FST x) (SND x),actSb i j) f /\
                     module_isomorphism k (Sb (FST x) (SND x),Sb i j) f
                 then &((hd:(num->A)group#(A->(num->A)->(num->A)) ->
                     (K->(num->A)->(num->A)) -> num) (Sb (FST x) (SND x))
                         (actSb (FST x) (SND x)))
                 else &0)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
        REWRITE_TAC[GSYM ISUM_RESTRICT_SET] THEN
        SIMP_TAC[ISUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG_LT] THEN
        REWRITE_TAC[IN_ELIM_THM; INT_MUL_SYM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `{y | (FST y IN R /\ SND y < (m:I->num)(FST y)) /\
             ?f. group_module_homomorphism k (H:K group)
                   ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
                      (FST(x:I#num)) (SND x),
                    Sb (FST y) (SND y))
                   (actSb (FST x) (SND x),actSb (FST y) (SND y)) f /\
                 module_isomorphism k (Sb (FST x) (SND x),Sb (FST y) (SND y))
                     f} =
        {i,j | i IN R /\
               j IN {j | j < m i /\
                        ?f. group_module_homomorphism k (H:K group)
                              (Sb (FST(x:I#num)) (SND x),
                               Sb i j)
                              (actSb (FST x) (SND x),actSb i j) f /\
                            module_isomorphism k (Sb (FST x) (SND x),Sb i j)
                                f}}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM;
                    FST; SND] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`R:I->bool`;
        `\i:I. {j | j < (m:I->num) i /\
                    ?f. group_module_homomorphism k (H:K group)
                          ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
                             (FST(x:I#num)) (SND x),
                           Sb i j)
                          (actSb (FST x) (SND x),actSb i j) f /\
                        module_isomorphism k (Sb (FST x) (SND x),Sb i j) f}`;
        `\(i:I) (j:num). (n:I->int) i`] ISUM_ISUM_PRODUCT) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN USE_THEN "fin" ACCEPT_TAC;
          ALL_TAC] THEN
      REWRITE_TAC[LAMBDA_PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "fin" (fun th -> SIMP_TAC[ISUM_CONST; th]) THEN
      SUBGOAL_THEN
       `~(&((hd:(num->A)group#(A->(num->A)->(num->A)) ->
           (K->(num->A)->(num->A)) -> num)
               ((Sb:I->num->(num->A)group#(A->(num->A)->(num->A)))
                   (FST(x:I#num)) (SND x))
               (actSb (FST x) (SND x))) = (&0:int))`
      ASSUME_TAC THENL
       [REWRITE_TAC[INT_OF_NUM_EQ] THEN
        MATCH_MP_TAC(ARITH_RULE `1 <= d ==> ~(d = 0)`) THEN
        EXPAND_TAC "hd" THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC MODULE_DIMENSION_GROUP_HOMS_SELF_POS THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[irreducible_group_module];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP (MESON[INT_ENTIRE]
       `!d:int. ~(d = &0) ==> !y. d * y = &0 ==> y = &0`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM ISUM_LMUL] THEN
      FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) && rand(concl th) = `&0:int` &&
                         can (find_term ((=) `actS:I->K->(num->A)->(num->A)`))
                             (concl th))) THEN
      MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "hdS" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(i:I) IN
          R`)]) THEN
      REWRITE_TAC[INT_MUL_AC]]);;

(* ========================================================================= *)
(* The third part has the Brauer-type core and the assembly. Wedderburn's    *)
(* little theorem enters in one place: GROUP_MODULE_ENDOMORPHISMS_COMMUTE    *)
(* applies WEDDERBURN_LITTLE of FLT/wedderburn.ml (finite division rings     *)
(* are commutative) to the G-endomorphisms of a finite irreducible module,   *)
(* so they commute. End_G(V) is then a finite field over k                   *)
(* (GROUP_MODULE_ENDOMORPHISM_FIELD, with SCHUR_LEMMA_INVERSE and            *)
(* GROUP_MODULE_HOMOMORPHISM_OPERATIONS) whose trace to k is onto, and a     *)
(* projection onto a line over it gives a k-linear map commuting with the    *)
(* G-endomorphisms with nonzero trace (GROUP_MODULE_COMMUTANT_TRACE_NONZERO, *)
(* through MODULE_TRACE_LINE_PROJECTION). With the density lemmas, the       *)
(* characters of pairwise non-isomorphic finite irreducibles are linearly    *)
(* independent over k (GROUP_CHARACTER_LINEARLY_INDEPENDENT_FINITE_FIELD).   *)
(*                                                                           *)
(* The descent: if sum_i n_i dim Hom_<g>(T,S_i) = 0 for every element g of   *)
(* order prime to p and every irreducible module T of <g>, then all n_i = 0  *)
(* (IRREDUCIBLE_GROUP_MODULES_HOMS_DIMENSION_INDEPENDENT): splitting each    *)
(* element into commuting p-power and p-regular parts                        *)
(* (GROUP_ELEMENT_ORDER_PRIMEPOW_DECOMP),                                    *)
(* GROUP_CHARACTER_COMMUTING_UNIPOTENT and GROUP_CHARACTER_SUM_ZERO_CYCLIC   *)
(* make sum_i n_i chi_i vanish, independence gives p | n_i, and induction on *)
(* sum_i |n_i| finishes. Hence modules that are isomorphic over every cyclic *)
(* subgroup generated by an element of order prime to p have the same kappa  *)
(* (ADDITIVE_ON_GROUP_MODULES_EQ_CYCLIC_ISOMORPHIC).                         *)
(*                                                                           *)
(* Assembly: the G-sets XA (|G| fixed points and -c_D copies of G/D where    *)
(* c_D = |D| b_D < 0) and XB (c_D copies of G/D where c_D > 0) have the same *)
(* number of points fixed by each element of order prime to p                *)
(* (GROUP_ACTION_COSET_PIECES, CARD_FIXED_COSET_PIECES, NSUM_SIGNED_COPIES), *)
(* so they are isomorphic over each such cyclic subgroup, and so are the     *)
(* modules Map(XA,M) and Map(XB,M); the core gives kappa(Map(XA,M)) =        *)
(* kappa(Map(XB,M)), the pieces give |G| kappa(M) on the left and 0 on the   *)
(* right (GROUP_MODULE_ISOMORPHISM_COINDUCED_COSET_PIECE), so kappa(M) = 0   *)
(* (TATE_REDUCTION_ASSEMBLY, with the core as an antecedent, and the main    *)
(* theorem ADDITIVE_ON_GROUP_MODULES_EQ_0_CYCLIC_COINDUCED).                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Wedderburn's little theorem in one lemma: the G-endomorphisms of a finite *)
(* irreducible module commute. End_G(V) as a finite field over k and an      *)
(* endomorphism commuting with End_G(V) with nonzero trace.                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A G-map between irreducible representations that is not zero has a        *)
(* two-sided inverse that is a G-map.                                        *)
(* ------------------------------------------------------------------------- *)
let SCHUR_LEMMA_INVERSE = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' h.
        irreducible_group_module r G M act /\
        irreducible_group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') h /\
        ~(!x. x IN group_carrier(FST M) ==> h x = group_id(FST N))
        ==> ?h'. group_module_homomorphism r G (N,M) (act',act) h' /\
                 (!x. x IN group_carrier(FST M) ==> h'(h x) = x) /\
                 (!y. y IN group_carrier(FST N) ==> h(h' y) = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`;
                 `h:B->C`] SCHUR_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_module r G (M:B group#(A->B->B)) (act:K->B->B) /\
    group_module r G (N:C group#(A->C->C)) (act':K->C->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[irreducible_group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `h:B->C`] MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h':C->B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  MAP_EVERY X_GEN_TAC [`g:K`; `y:C`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
                 `h':C->B`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module_homomorphism] o
    check (fun th -> concl th =
      `group_module_homomorphism r G (M:B group#(A->B->B),N:C group#(A->C->C))
                                 (act:K->B->B,act':K->C->C) h`)) THEN
  SUBGOAL_THEN `(act':K->C->C) g y = h((act:K->B->B) g ((h':C->B) y))`
  SUBST1_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The single use of Wedderburn's little theorem in tatereduction: its       *)
(* statement (finite division rings are commutative) is the antecedent, at   *)
(* D:(B->B)->bool; it is applied to the G-endomorphisms of a finite          *)
(* irreducible V.                                                            *)
(* ------------------------------------------------------------------------- *)
let GROUP_MODULE_ENDOMORPHISMS_COMMUTE = prove
 (`!r G (V:B group) (e:A->B->B) (act:K->B->B) f g.
     irreducible_group_module r G (V,e) act /\
     FINITE(group_carrier V) /\
     group_module_homomorphism r G ((V,e),(V,e)) (act,act) f /\
     group_module_homomorphism r G ((V,e),(V,e)) (act,act) g
     ==> !x. x IN group_carrier V ==> f(g x) = g(f x)`,
  MP_TAC(INST_TYPE [`:B->B`,`:A`]
    (REWRITE_RULE[divring] WEDDERBURN_LITTLE)) THEN
  let eqtac =
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(V:B group)` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; GROUP_MUL_ASSOC; GROUP_MUL_LID] in
  DISCH_THEN(fun wedd ->
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `f:B->B`; `g:B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `group_module r G (V:B group,e:A->B->B) (act:K->B->B)`
  ASSUME_TAC THENL [ASM_MESON_TAC[irreducible_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(V:B group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module; MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `(V:B group,e:A->B->B)`; `act:K->B->B`; `act:K->B->B`]
    GROUP_MODULE_HOMOMORPHISM_OPERATIONS) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h h'. group_module_homomorphism (r:A ring) (G:K group)
             ((V:B group,e:A->B->B),(V,e)) (act:K->B->B,act) h /\
           group_module_homomorphism r G ((V,e),(V,e)) (act,act) h'
           ==> group_module_homomorphism r G ((V,e),(V,e)) (act,act)
                 (\x:B. h (h' x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM o_DEF] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(V:B group,e:A->B->B)` THEN EXISTS_TAC `act:K->B->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h x. group_module_homomorphism (r:A ring) (G:K group)
             ((V:B group,e:A->B->B),(V,e)) (act:K->B->B,act) h /\
           x IN group_carrier V ==> (h:B->B) x IN group_carrier V) /\
    (!h x y. group_module_homomorphism r G ((V,e),(V,e)) (act,act) h /\
             x IN group_carrier V /\ y IN group_carrier V
             ==> (h:B->B)(group_mul V x y) = group_mul V (h x) (h y))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; module_homomorphism;
                group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`{h:B->B | h IN EXTENSIONAL (group_carrier V) /\
               group_module_homomorphism (r:A ring) (G:K group)
                ((V:B group,e:A->B->B),(V,e)) (act:K->B->B,act) h}`;
    `\(h:B->B) (h':B->B). RESTRICTION (group_carrier(V:B group))
                   (\x. group_mul V (h x) (h' x))`;
    `\(h:B->B) (h':B->B). RESTRICTION (group_carrier(V:B group))
                   (\x. h (h' x))`;
    `RESTRICTION (group_carrier(V:B group)) (\x:B. group_id V)`;
    `RESTRICTION (group_carrier(V:B group)) (\x:B. x)`] wedd) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID];
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      UNDISCH_TAC `irreducible_group_module (r:A ring) (G:K group)
                     (V:B group,e:A->B->B) (act:K->B->B)` THEN
      REWRITE_TAC[irreducible_group_module; FST; trivial_group] THEN
      MP_TAC(ISPEC `V:B group` GROUP_ID) THEN SET_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL];
      eqtac THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      ASM_SIMP_TAC[];
      eqtac;
      eqtac;
      X_GEN_TAC `h:B->B` THEN STRIP_TAC THEN
      EXISTS_TAC
       `RESTRICTION (group_carrier V) (\x:B. group_inv V (h x))` THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED; GROUP_MUL_RINV];
      eqtac;
      eqtac;
      eqtac;
      eqtac;
      eqtac;
      X_GEN_TAC `h:B->B` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                     `(V:B group,e:A->B->B)`; `act:K->B->B`; `act:K->B->B`;
                     `h:B->B`] SCHUR_LEMMA_INVERSE) THEN
      ASM_REWRITE_TAC[FST] THEN ANTS_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~((h:B->B) = RESTRICTION (group_carrier V)
                                   (\x. group_id V))` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
        EXISTS_TAC `group_carrier(V:B group)` THEN
        ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_DEFINED];
        DISCH_THEN(X_CHOOSE_THEN `h':B->B` STRIP_ASSUME_TAC)] THEN
      EXISTS_TAC `RESTRICTION (group_carrier V) (h':B->B)` THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{h:B->B | (!x. x IN group_carrier V ==> h x IN group_carrier V) /\
                  (!x. ~(x IN group_carrier V) ==> h x = ARB)}` THEN
      ASM_SIMP_TAC[FINITE_FUNSPACE] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_EXTENSIONAL] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPECL
     [`RESTRICTION (group_carrier(V:B group)) (f:B->B)`;
      `RESTRICTION (group_carrier(V:B group)) (g:B->B)`]) THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `x:B` THEN DISCH_TAC THEN
                         MP_TAC(AP_THM th `x:B`)) THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED]]));;

(* ------------------------------------------------------------------------- *)
(* When the G-endomorphisms of an irreducible V commute, the extensional     *)
(* ones form a field under the pointwise sum and composition.                *)
(* ------------------------------------------------------------------------- *)
let GROUP_MODULE_ENDOMORPHISM_FIELD = prove
 (`!r G (V:B group) (e:A->B->B) (act:K->B->B).
        irreducible_group_module r G (V,e) act /\
        (!f g. group_module_homomorphism r G ((V,e),(V,e)) (act,act) f /\
               group_module_homomorphism r G ((V,e),(V,e)) (act,act) g
               ==> !x. x IN group_carrier V ==> f(g x) = g(f x))
        ==> ?D:(B->B)ring.
              field D /\
              ring_carrier D =
                {h | h IN EXTENSIONAL (group_carrier V) /\
                     group_module_homomorphism r G ((V,e),(V,e)) (act,act)
                                               h} /\
              ring_0 D = RESTRICTION (group_carrier V) (\x. group_id V) /\
              ring_1 D = RESTRICTION (group_carrier V) (\x. x) /\
              ring_neg D =
                (\h. RESTRICTION (group_carrier V) (\x. group_inv V (h x))) /\
              ring_add D =
                (\h h'. RESTRICTION (group_carrier V)
                          (\x. group_mul V (h x) (h' x))) /\
              ring_mul D =
                (\h h'. RESTRICTION (group_carrier V) (\x. h (h' x)))`,
  let eqtac =
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(V:B group)` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; GROUP_MUL_ASSOC; GROUP_MUL_LID;
                 GROUP_MUL_LINV] in
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comm")) THEN
  SUBGOAL_THEN `group_module r G (V:B group,e:A->B->B) (act:K->B->B)`
  ASSUME_TAC THENL [ASM_MESON_TAC[irreducible_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(V:B group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module; MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `(V:B group,e:A->B->B)`; `act:K->B->B`; `act:K->B->B`]
    GROUP_MODULE_HOMOMORPHISM_OPERATIONS) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h h'. group_module_homomorphism (r:A ring) (G:K group)
             ((V:B group,e:A->B->B),(V,e)) (act:K->B->B,act) h /\
           group_module_homomorphism r G ((V,e),(V,e)) (act,act) h'
           ==> group_module_homomorphism r G ((V,e),(V,e)) (act,act)
                 (\x:B. h (h' x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM o_DEF] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(V:B group,e:A->B->B)` THEN EXISTS_TAC `act:K->B->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h x. group_module_homomorphism (r:A ring) (G:K group)
             ((V:B group,e:A->B->B),(V,e)) (act:K->B->B,act) h /\
           x IN group_carrier V ==> (h:B->B) x IN group_carrier V) /\
    (!h x y. group_module_homomorphism r G ((V,e),(V,e)) (act,act) h /\
             x IN group_carrier V /\ y IN group_carrier V
             ==> (h:B->B)(group_mul V x y) = group_mul V (h x) (h y))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; module_homomorphism;
                group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring({h:B->B | h IN EXTENSIONAL (group_carrier V) /\
                   group_module_homomorphism (r:A ring) (G:K group)
                    ((V:B group,e:A->B->B),(V,e)) (act:K->B->B,act) h},
         RESTRICTION (group_carrier V) (\x:B. group_id V),
         RESTRICTION (group_carrier V) (\x:B. x),
         (\h:B->B. RESTRICTION (group_carrier V) (\x. group_inv V (h x))),
         (\(h:B->B) (h':B->B). RESTRICTION (group_carrier V)
                   (\x. group_mul V (h x) (h' x))),
         (\(h:B->B) (h':B->B). RESTRICTION (group_carrier V)
                   (\x:B. h (h' x))))` THEN
  MATCH_MP_TAC(TAUT `(q ==> p) /\ q ==> p /\ q`) THEN CONJ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[field] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      UNDISCH_TAC `irreducible_group_module (r:A ring) (G:K group)
                     (V:B group,e:A->B->B) (act:K->B->B)` THEN
      REWRITE_TAC[irreducible_group_module; FST; trivial_group] THEN
      MP_TAC(ISPEC `V:B group` GROUP_ID) THEN SET_TAC[];
      X_GEN_TAC `h:B->B` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                     `(V:B group,e:A->B->B)`; `act:K->B->B`; `act:K->B->B`;
                     `h:B->B`] SCHUR_LEMMA_INVERSE) THEN
      ASM_REWRITE_TAC[FST] THEN ANTS_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~((h:B->B) = RESTRICTION (group_carrier V)
                                   (\x. group_id V))` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
        EXISTS_TAC `group_carrier(V:B group)` THEN
        ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_DEFINED];
        DISCH_THEN(X_CHOOSE_THEN `h':B->B` STRIP_ASSUME_TAC)] THEN
      EXISTS_TAC `RESTRICTION (group_carrier V) (h':B->B)` THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED]];
    GEN_REWRITE_TAC (DEPTH_BINOP_CONV `/\` o LAND_CONV o ONCE_DEPTH_CONV)
     [ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul] THEN
    PURE_REWRITE_TAC[GSYM PAIR_EQ; BETA_THM; PAIR] THEN
    PURE_REWRITE_TAC[GSYM(CONJUNCT2 ring_tybij)] THEN
    REWRITE_TAC[FST; SND; IN_ELIM_THM] THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL];
      eqtac THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      ASM_SIMP_TAC[];
      eqtac;
      eqtac;
      eqtac;
      eqtac THEN USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      eqtac;
      eqtac;
      eqtac]]);;

(* ------------------------------------------------------------------------- *)
(* V is a module over a field k and, by evaluation, over a ring D of         *)
(* functions on V containing k through hk (a free extension with basis gb).  *)
(* If pr is D-linear with values in the line D w, fixes w, and no nonzero    *)
(* element of D kills w, then x |-> d(pr x) is k-linear with trace the       *)
(* algebra trace of d.                                                       *)
(* ------------------------------------------------------------------------- *)
let MODULE_TRACE_LINE_PROJECTION = prove
 (`!(k:A ring) (D:(B->B)ring) (V:B group) (e:A->B->B) hk n gb w pr d.
        field k /\ module k (V,e) /\ FINITE(group_carrier V) /\
        ring_homomorphism(k,D) hk /\ free_basis (k,D) hk n gb /\
        module D (V,(\h x. h x)) /\
        (!a x. a IN ring_carrier k /\ x IN group_carrier V
               ==> hk a x = e a x) /\
        w IN group_carrier V /\
        (!h. h IN ring_carrier D /\ h w = group_id V ==> h = ring_0 D) /\
        module_homomorphism D ((V,(\h x. h x)),(V,(\h x. h x))) pr /\
        pr w = w /\
        (!x. x IN group_carrier V
             ==> ?h. h IN ring_carrier D /\ pr x = h w) /\
        d IN ring_carrier D
        ==> module_homomorphism k ((V,e),(V,e)) (\x. d (pr x)) /\
            module_trace k (V,e) (\x. d (pr x)) = algebra_trace (k,D) hk d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP o
    check (fun th -> concl th = `module (k:A ring) (V:B group,e:A->B->B)`)) THEN
  MAP_EVERY (fun th -> ASSUME_TAC(BETA_RULE(MATCH_MP th
    (ASSUME `module (D:(B->B)ring) (V:B group,(\h x:B. h x))`))))
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL;
    MODULE_1_SMUL; MODULE_0_SMUL; MODULE_SUB_SMUL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier V ==> (pr:B->B) x IN group_carrier V) /\
    (!x y. x IN group_carrier V /\ y IN group_carrier V
           ==> pr(group_mul V x y) = group_mul V (pr x) (pr y)) /\
    (!h x. h IN ring_carrier D /\ x IN group_carrier V
           ==> pr(h x) = h (pr x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism (D:(B->B)ring) ((V,(\h x:B. h x)),(V,(\h x. h x)))
                          (pr:B->B)` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h h'. h IN ring_carrier D /\ h' IN ring_carrier D /\
           (h:B->B) w = h' w ==> h = h'`
  (LABEL_TAC "uniq") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_sub D (h:B->B) h' = ring_0 D` MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th = `!h. h IN ring_carrier D /\ (h:B->B) w = group_id V
                        ==> h = ring_0 D`)) THEN
      ASM_SIMP_TAC[RING_SUB; GROUP_DIV_REFL];
      ASM_SIMP_TAC[RING_SUB_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. FINITE s
        ==> !q:num->B->B. (!i. i IN s ==> q i IN ring_carrier D)
                          ==> ring_sum D s q w = group_sum V s (\i. q i w)`
  (LABEL_TAC "eval") THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_CLAUSES; GROUP_SUM_CLAUSES_EXISTS];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `s:num->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `q:num->B->B` THEN REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_SUM] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
      rand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN ring_carrier D
        ==> (h:B->B) w =
            group_sum V {i | i < n}
             (\i. (e:A->B->B)
                    (basis_coordinates (k:A ring,D:(B->B)ring) (hk:A->B->B)
                                       n gb h i)
                    ((gb:num->B->B) i w))`
  (LABEL_TAC "ev") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`hk:A->B->B`; `k:A ring`; `D:(B->B)ring`; `n:num`;
                   `gb:num->B->B`; `h:B->B`] BASIS_COORDINATES_EXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [GSYM th]) THEN
    USE_THEN "eval" (MP_TAC o SPEC `{i:num | i < n}`) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    DISCH_THEN(MP_TAC o SPEC
     `\i. ring_mul D
           (hk(basis_coordinates (k:A ring,D:(B->B)ring) (hk:A->B->B)
                                 n gb (h:B->B) i))
           ((gb:num->B->B) i)`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ (gb:num->B->B) i w = gb j w ==> i = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(gb:num->B->B) i = gb j` MP_TAC THENL
     [USE_THEN "uniq" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `\x:B->B. basis_coordinates (k:A ring,D:(B->B)ring) (hk:A->B->B)
                                 n gb x i`) THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_BASIS] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ABBREV_TAC `bL = IMAGE (\i. (gb:num->B->B) i w) {i | i < n}` THEN
  SUBGOAL_THEN `FINITE(bL:B->bool) /\ bL SUBSET group_carrier V`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "bL" THEN SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_independent k (V:B group,e:A->B->B) bL` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[module_independent] THEN
    MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`hk:A->B->B`; `k:A ring`; `D:(B->B)ring`; `n:num`;
                   `gb:num->B->B`;
                   `\i. if (gb:num->B->B) i w IN t then (c:B->A)(gb i w)
                        else ring_0 k`] FREE_BASIS_INDEPENDENT) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      concl th = `!h. h IN ring_carrier D /\ (h:B->B) w = group_id V
                      ==> h = ring_0 D`)) THEN
    CONJ_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    USE_THEN "eval" (fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand)
          (MATCH_MP th (SPEC `n:num` FINITE_NUMSEG_LT)) o lhand o snd)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_0];
        ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    BETA_TAC THEN
  TRANS_TAC EQ_TRANS `group_sum V (t:B->bool) (\x. (e:A->B->B) (c x) x)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  TRANS_TAC EQ_TRANS
   `group_sum V {i | i IN {i:num | i < n} /\ (gb:num->B->B) i w IN t}
     (\i. (e:A->B->B) ((c:B->A)(gb i w)) (gb i w))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_SUM_RESTRICT_SET] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(gb:num->B->B) i w IN group_carrier V /\
                  gb i IN ring_carrier D` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(c:B->A)((gb:num->B->B) i w) IN ring_carrier k`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_0] THEN
      MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
        (ASSUME `module (k:A ring) (V:B group,e:A->B->B)`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `t = IMAGE (\i. (gb:num->B->B) i w)
              {i | i IN {i:num | i < n} /\ gb i w IN t}`
  (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THENL
   [UNDISCH_TAC `(t:B->bool) SUBSET bL` THEN EXPAND_TAC "bL" THEN
    SET_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?i. i < n /\ (gb:num->B->B) i w = x` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:B->bool) SUBSET bL` THEN EXPAND_TAC "bL" THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`; `bL:B->bool`]
    MODULE_INDEPENDENT_EXTENDS_TO_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(b:B->bool) /\ (!y. y IN b ==> y IN group_carrier V)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    ASM_SMT_TAC[FINITE_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier (k:A ring) /\ x IN group_carrier (V:B group)
          ==> (pr:B->B) ((e:A->B->B) a x) = e a (pr x) /\
              (d:B->B) (e a x) = e a (d x)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(hk:A->B->B) a IN ring_carrier D` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) a x = (hk:A->B->B) a x` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_mul D (d:B->B) ((hk:A->B->B) a) x` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`D:(B->B)ring`; `d:B->B`; `(hk:A->B->B) a`]
      RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k ((V:B group,e:A->B->B),(V,e))
                        (\x. (d:B->B) (pr x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC
   `cf = \y:B. @h:B->B. h IN ring_carrier (D:(B->B)ring) /\
                       (pr:B->B) y = h w` THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier (V:B group)
        ==> (cf:B->B->B) y IN ring_carrier (D:(B->B)ring) /\
            (pr:B->B) y = cf y w`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN EXPAND_TAC "cf" THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `ix = \z:B. @i. i < n /\ (gb:num->B->B) i w = z` THEN
  SUBGOAL_THEN `!i. i < n ==> (ix:B->num) ((gb:num->B->B) i w) = i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "ix" THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n ==> (cf:B->B->B) ((gb:num->B->B) j (w:B)) = gb j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "uniq" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(gb:num->B->B) j w IN group_carrier (V:B group) /\
                  gb j IN ring_carrier (D:(B->B)ring)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(gb:num->B->B) j w` o check (fun th ->
      can (term_match [] `!y:B. y IN group_carrier (V:B group)
               ==> (cf:B->B->B) y IN ring_carrier (D:(B->B)ring) /\
                   (pr:B->B) y = cf y w`)
        (concl th))) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(V:B group,e:A->B->B)`; `\x:B. (d:B->B) (pr x)`;
    `b:B->bool`;
    `\y z:B. if z IN bL
             then basis_coordinates (k:A ring,D:(B->B)ring) (hk:A->B->B) n gb
                    (ring_mul D (d:B->B) ((cf:B->B->B) y)) ((ix:B->num) z)
             else ring_0 k`] MODULE_TRACE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN BETA_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
    MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN group_carrier V` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul D (d:B->B) ((cf:B->B->B) y) IN ring_carrier D`
  ASSUME_TAC THENL [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_mul D (d:B->B) ((cf:B->B->B) y) w` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "ev" (fun th -> GEN_REWRITE_TAC LAND_CONV [MATCH_MP th
    (ASSUME `ring_mul D (d:B->B) ((cf:B->B->B) y) IN ring_carrier D`)]) THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`V:B group`; `b:B->bool`; `bL:B->bool`;
    `\z:B. (e:A->B->B)
       (if z IN bL
        then basis_coordinates (k:A ring,D:(B->B)ring) (hk:A->B->B) n gb
               (ring_mul D (d:B->B) ((cf:B->B->B) y)) ((ix:B->num) z)
        else ring_0 k) z`] GROUP_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
      (ASSUME `module (k:A ring) (V:B group,e:A->B->B)`)) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum V bL (\z:B. (e:A->B->B)
      (basis_coordinates (k:A ring,D:(B->B)ring) (hk:A->B->B) n gb
         (ring_mul D (d:B->B) ((cf:B->B->B) y)) ((ix:B->num) z)) z)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "bL" THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `\y:B. if y IN bL
           then basis_coordinates (k:A ring,D:(B->B)ring) (hk:A->B->B) n gb
                  (ring_mul D (d:B->B) ((cf:B->B->B) y)) ((ix:B->num) y)
           else ring_0 k`; `bL:B->bool`; `b:B->bool`] RING_SUM_SUPERSET) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k bL (\y:B.
      basis_coordinates (k:A ring,D:(B->B)ring) (hk:A->B->B) n gb
        (ring_mul D (d:B->B) ((cf:B->B->B) y)) ((ix:B->num) y))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "bL" THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  MP_TAC(ISPECL [`hk:A->B->B`; `k:A ring`; `D:(B->B)ring`; `n:num`;
                 `gb:num->B->B`; `d:B->B`] ALGEBRA_TRACE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[mul_matrix]]);;

(* ------------------------------------------------------------------------- *)
(* For V irreducible and finite over a field k there is a k-linear f that    *)
(* commutes with every G-endomorphism of V and has nonzero trace. End_G(V)   *)
(* is a finite field D over k (Wedderburn, through                           *)
(* GROUP_MODULE_ENDOMORPHISMS_COMMUTE), its trace to k is onto (finite       *)
(* fields are perfect), and f is d o pr for pr a D-linear projection onto    *)
(* the line D w and d of trace 1.                                            *)
(* ------------------------------------------------------------------------- *)
let GROUP_MODULE_COMMUTANT_TRACE_NONZERO = prove
 (`!k G (V:B group) (e:A->B->B) (act:K->B->B).
     field k /\ irreducible_group_module k G (V,e) act /\
     FINITE(group_carrier V)
     ==> ?f. module_homomorphism k ((V,e),(V,e)) f /\
             (!h. group_module_homomorphism k G ((V,e),(V,e)) (act,act) h
                  ==> !x. x IN group_carrier V ==> f(h x) = h(f x)) /\
             ~(module_trace k (V,e) f = ring_0 k)`,
  ASSUME_TAC GROUP_MODULE_ENDOMORPHISMS_COMMUTE THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "comm") THEN
  SUBGOAL_THEN `group_module k G (V:B group,e:A->B->B) (act:K->B->B)`
  ASSUME_TAC THENL [ASM_MESON_TAC[irreducible_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `module k (V:B group,e:A->B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(V:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `(V:B group,e:A->B->B)`; `act:K->B->B`; `act:K->B->B`]
    GROUP_MODULE_HOMOMORPHISM_OPERATIONS) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!h x. group_module_homomorphism (k:A ring) (G:K group)
             ((V:B group,e:A->B->B),(V,e)) (act:K->B->B,act) h /\
           x IN group_carrier V ==> (h:B->B) x IN group_carrier V) /\
    (!h x y. group_module_homomorphism k G ((V,e),(V,e)) (act,act) h /\
             x IN group_carrier V /\ y IN group_carrier V
             ==> (h:B->B)(group_mul V x y) = group_mul V (h x) (h y))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; module_homomorphism;
                group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`]
   GROUP_MODULE_ENDOMORPHISM_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(B->B)ring` MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun dops ->
    SUBGOAL_THEN
     `!h. h IN ring_carrier D
          ==> h IN EXTENSIONAL (group_carrier V) /\
              group_module_homomorphism (k:A ring) (G:K group)
                ((V:B group,e:A->B->B),(V,e)) (act:K->B->B,act) (h:B->B)`
    (LABEL_TAC "dch") THENL [SIMP_TAC[dops; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!h. h IN EXTENSIONAL (group_carrier V) /\
          group_module_homomorphism (k:A ring) (G:K group)
            ((V:B group,e:A->B->B),(V,e)) (act:K->B->B,act) (h:B->B)
          ==> h IN ring_carrier D`
    (LABEL_TAC "dci") THENL [SIMP_TAC[dops; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!h h' x. x IN group_carrier V
                ==> ring_add D h h' x = group_mul V ((h:B->B) x) (h' x)) /\
      (!h h' x. x IN group_carrier V ==> ring_mul D h h' x = h (h' x)) /\
      (!x. x IN group_carrier V ==> ring_0 D x = group_id V) /\
      (!x. x IN group_carrier V ==> ring_1 D x = x) /\
      (!h x. x IN group_carrier V ==> ring_neg D h x = group_inv V (h x))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[dops] THEN SIMP_TAC[RESTRICTION]; ALL_TAC])) THEN
  SUBGOAL_THEN
   `!h h'. h IN ring_carrier D /\ h' IN ring_carrier D /\
           (!x. x IN group_carrier V ==> (h:B->B) x = h' x) ==> h = h'`
  (LABEL_TAC "dext") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(V:B group)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `hk = \a:A. RESTRICTION (group_carrier V) ((e:A->B->B) a)` THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier k /\ x IN group_carrier V
          ==> (hk:A->B->B) a x = (e:A->B->B) a x`
  ASSUME_TAC THENL [EXPAND_TAC "hk" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k ==> (hk:A->B->B) a IN ring_carrier D`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "dci" MATCH_MP_TAC THEN
    EXPAND_TAC "hk" THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_module_homomorphism; FST] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,D) (hk:A->B->B)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    USE_THEN "dext" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
    REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[RING_0; RING_1; RING_NEG;
                                              RING_ADD; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_carrier(D:(B->B)ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{h:B->B | (!x. x IN group_carrier V ==> h x IN group_carrier V) /\
                (!x. ~(x IN group_carrier V) ==> h x = ARB)}` THEN
    ASM_SIMP_TAC[FINITE_FUNSPACE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `h:B->B` THEN
    DISCH_TAC THEN USE_THEN "dch" (MP_TAC o SPEC `h:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_EXTENSIONAL] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k,D) (hk:A->B->B)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN
    MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_carrier(k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `D:(B->B)ring`; `hk:A->B->B`]
      FINITE_RING_MONOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `field_extension(k,D) (hk:A->B->B)`)) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension(k,D) (hk:A->B->B)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[finite_extension] THEN
    EXISTS_TAC `ring_carrier(D:(B->B)ring)` THEN
    ASM_REWRITE_TAC[SUBSET_REFL; GSYM SUBSET_ANTISYM_EQ;
                    RING_SPAN_SUBSET] THEN
    MATCH_MP_TAC RING_SPAN_SUPERSET THEN REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`hk:A->B->B`; `k:A ring`; `D:(B->B)ring`]
    ALGEBRA_TRACE_SURJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
    ASM_SIMP_TAC[FINITE_FIELD_IMP_PERFECT; FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 k:A` o
    REWRITE_RULE[EXTENSION; IN_IMAGE]) THEN
  REWRITE_TAC[RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->B` (STRIP_ASSUME_TAC o GSYM)) THEN
  MP_TAC(ISPECL [`hk:A->B->B`; `k:A ring`; `D:(B->B)ring`]
    FINITE_EXTENSION_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `gb:num->B->B`) THEN
  SUBGOAL_THEN `module D (V:B group,(\h x:B. h x))` ASSUME_TAC THENL
   [REWRITE_TAC[module_def] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?w:B. w IN group_carrier V /\ ~(w = group_id V)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `irreducible_group_module (k:A ring) (G:K group)
                   (V:B group,e:A->B->B) (act:K->B->B)` THEN
    REWRITE_TAC[irreducible_group_module; FST; trivial_group] THEN
    MP_TAC(ISPEC `V:B group` GROUP_ID) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!h. h IN ring_carrier D ==> (h:B->B) (group_id V) = group_id V`
  ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(MATCH_MP MODULE_SMUL_ID
     (ASSUME `module D (V:B group,(\h x:B. h x))`))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN ring_carrier D /\ (h:B->B) w = group_id V ==> h = ring_0 D`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:B->B` THEN STRIP_TAC THEN
    ASM_CASES_TAC `h = ring_0 (D:(B->B)ring)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `h:B->B` o CONJUNCT2 o
      GEN_REWRITE_RULE I [field] o check (fun th ->
        concl th = `field(D:(B->B)ring)`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_mul D (y:B->B) h = ring_1 D` MP_TAC THENL
     [MP_TAC(ISPECL [`D:(B->B)ring`; `y:B->B`; `h:B->B`] RING_MUL_SYM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o C AP_THM `w:B`)] THEN
    SUBGOAL_THEN `(y:B->B) (group_id V) = group_id V` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP
     (ASSUME `!h h' x. x IN group_carrier (V:B group)
                       ==> ring_mul (D:(B->B)ring) h h' x = h (h' x)`)
     (ASSUME `(w:B) IN group_carrier V`)] THEN
    REWRITE_TAC[MATCH_MP
     (ASSUME `!x. x IN group_carrier (V:B group)
                  ==> ring_1 (D:(B->B)ring) x = x`)
     (ASSUME `(w:B) IN group_carrier V`)] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(w:B = group_id V)` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h x. h IN ring_carrier D /\ x IN group_carrier V
          ==> (h:B->B) x IN group_carrier V`
  ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(MATCH_MP MODULE_SMUL
     (ASSUME `module D (V:B group,(\h x:B. h x))`))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_independent D (V:B group,(\h x:B. h x)) {w}`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_independent] THEN ASM_REWRITE_TAC[SING_SUBSET] THEN
    MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->B->B`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `t = {w:B}` SUBST_ALL_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) = w` SUBST_ALL_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:B->B->B) w IN ring_carrier D` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SING]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      concl th = `!h. h IN ring_carrier D /\ (h:B->B) w = group_id V
                      ==> h = ring_0 D`)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `group_sum (V:B group) {w:B} f = group_id V`)
          (concl th))) THEN
    REWRITE_TAC[GROUP_SUM_SING] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`D:(B->B)ring`; `V:B group`; `\h x:B. (h:B->B) x`; `{w:B}`]
    MODULE_INDEPENDENT_EXTENDS_TO_BASIS) THEN
  ASM_REWRITE_TAC[SING_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `bD:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(bD:B->bool) /\ bD SUBSET group_carrier V`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`D:(B->B)ring`; `V:B group`; `\h x:B. (h:B->B) x`;
                 `V:B group`; `\h x:B. (h:B->B) x`; `bD:B->bool`;
                 `\y:B. if y = w then w else group_id V`]
    MODULE_BASIS_HOMOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[GROUP_ID];
    DISCH_THEN(X_CHOOSE_THEN `pr:B->B` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(pr:B->B) w = w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier V ==> (pr:B->B) x IN group_carrier V) /\
    (!h x. h IN ring_carrier D /\ x IN group_carrier V
           ==> pr(h x) = h (pr x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism (D:(B->B)ring) ((V,(\h x:B. h x)),(V,(\h x. h x)))
                          (pr:B->B)` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (V:B group)
        ==> ?h:B->B. h IN ring_carrier (D:(B->B)ring) /\
                     (pr:B->B) x = h (w:B)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`D:(B->B)ring`; `(V:B group,(\h x:B. (h:B->B) x))`;
                   `bD:B->bool`; `x:B`] MODULE_BASIS_COORDINATES) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->B->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(c:B->B->B) w` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `x:B`)) THEN
    MP_TAC(ISPECL [`D:(B->B)ring`; `V:B group`; `\h x:B. (h:B->B) x`;
                   `V:B group`; `\h x:B. (h:B->B) x`; `pr:B->B`;
                   `bD:B->bool`; `c:B->B->B`]
      MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; BETA_TAC THEN DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`V:B group`; `bD:B->bool`; `{w:B}`;
                   `\y:B. (c:B->B->B) y ((pr:B->B) y)`] GROUP_SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN X_GEN_TAC `y:B` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(pr:B->B) y = group_id V` SUBST1_TAC THENL
       [UNDISCH_TAC `~(y:B = w)` THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
          can (term_match [] `!y:B. y IN bD ==> (pr:B->B) y = t y`)
              (concl th))) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (term_match []
           `!h. h IN ring_carrier (D:(B->B)ring)
                ==> h (group_id (V:B group)) = group_id V`) (concl th))) THEN
        REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GROUP_SUM_SING] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c:B->B->B) w w IN group_carrier V` (fun th ->
      REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match []
       `!h x. h IN ring_carrier (D:(B->B)ring) /\ x IN group_carrier V
              ==> (h:B->B) x IN group_carrier V`) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `D:(B->B)ring`; `V:B group`; `e:A->B->B`;
                 `hk:A->B->B`; `extension_degree(k,D) (hk:A->B->B)`;
                 `gb:num->B->B`; `w:B`; `pr:B->B`; `d:B->B`]
    MODULE_TRACE_LINE_PROJECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC `\x:B. (d:B->B) (pr x)` THEN ASM_REWRITE_TAC[] THEN
  BETA_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP FIELD_NONTRIVIAL o check
      (fun th -> concl th = `field(k:A ring)`))] THEN
  X_GEN_TAC `h:B->B` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `RESTRICTION (group_carrier (V:B group)) (h:B->B) IN
                ring_carrier (D:(B->B)ring)`
  ASSUME_TAC THENL
   [USE_THEN "dci" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(pr:B->B) (h x) = h (pr x)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`RESTRICTION (group_carrier (V:B group)) (h:B->B)`; `x:B`] o
     check (fun th ->
       can (term_match []
        `!h x. h IN ring_carrier (D:(B->B)ring) /\
               x IN group_carrier (V:B group)
               ==> (pr:B->B)(h x) = h (pr x)`) (concl th))) THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED];
    ALL_TAC] THEN
  USE_THEN "comm" (MP_TAC o SPECL [`d:B->B`; `h:B->B`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "dch" (MP_TAC o SPEC `d:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Linear independence of characters over a finite field, the descent, and   *)
(* the Brauer-type core.                                                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_CHARACTER_LINEARLY_INDEPENDENT_FINITE_FIELD = prove
 (`!k G (S:I->B group#(A->B->B)) (actS:I->K->B->B) R c.
     field k /\ FINITE R /\
     (!i. i IN R ==> irreducible_group_module k G (S i) (actS i) /\
                     FINITE(group_carrier(FST(S i)))) /\
     (!i j. i IN R /\ j IN R /\ ~(i = j)
            ==> ~(?h. group_module_homomorphism k G (S i,S j)
                                                (actS i,actS j) h /\
                      module_isomorphism k (S i,S j) h)) /\
     (!i. i IN R ==> c i IN ring_carrier k) /\
     (!g. g IN group_carrier G
          ==> ring_sum k R
               (\i. ring_mul k (c i)
                      (group_character k G (S i) (actS i) g)) =
              ring_0 k)
     ==> !i. i IN R ==> c i = ring_0 k`,
  ASSUME_TAC GROUP_MODULE_COMMUTANT_TRACE_NONZERO THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k:A ring`; `G:K group`; `FST((S:I->B group#(A->B->B)) i)`;
    `SND((S:I->B group#(A->B->B)) i)`; `(actS:I->K->B->B) i`]) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j. j IN R
        ==> group_module k (G:K group) ((S:I->B group#(A->B->B)) j) (actS j) /\
            module k (S j) /\
            finitely_generated_module k (S j) /\
            ?b. FINITE b /\ module_basis k (S j) b`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_module k (G:K group) ((S:I->B group#(A->B->B)) j) (actS j)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[irreducible_group_module]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `module k ((S:I->B group#(A->B->B)) j)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_MODULE_FINITE_BASIS THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `S:I->B group#(A->B->B)`;
                 `actS:I->K->B->B`; `R:I->bool`; `i:I`; `f:B->B`]
    GROUP_MODULE_DENSITY_SEPARATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:K->bool` (X_CHOOSE_THEN `d:K->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!g:K. g IN s ==> g IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j g. j IN R /\ g IN group_carrier G
          ==> group_character k (G:K group) ((S:I->B group#(A->B->B)) j)
                (actS j) g IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_CHARACTER_IN_CARRIER THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN R
        ==> ring_sum k s
             (\g. ring_mul k (d g)
                   (group_character k (G:K group) ((S:I->B group#(A->B->B)) j)
                      (actS j) g)) =
            if j = i then module_trace k (S i) f else ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(j:I) IN R`) o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "finitely_generated_module")) (concl th))) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `G:K group`; `FST((S:I->B group#(A->B->B)) j)`;
      `SND((S:I->B group#(A->B->B)) j)`; `(actS:I->K->B->B) j`;
      `b:B->bool`; `s:K->bool`; `d:K->A`]
     GROUP_CHARACTER_LINEAR_COMBINATION) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC MODULE_TRACE_EQ THEN
      ASM_SIMP_TAC[];
      TRANS_TAC EQ_TRANS
       `module_trace k ((S:I->B group#(A->B->B)) j)
          (\x. group_id(FST(S j)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_TRACE_EQ THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC MODULE_TRACE_ZERO THEN EXISTS_TAC `b:B->bool` THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k s
     (\g. ring_mul k (d g)
           (ring_sum k R
             (\j. ring_mul k (c j)
                   (group_character k (G:K group) ((S:I->B group#(A->B->B)) j)
                      (actS j) g)))) =
    ring_0 k`
  MP_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k s
     (\g. ring_mul k (d g)
           (ring_sum k R
             (\j. ring_mul k (c j)
                   (group_character k (G:K group) ((S:I->B group#(A->B->B)) j)
                      (actS j) g)))) =
    ring_sum k R
     (\j. ring_mul k (c j)
           (ring_sum k s
             (\g. ring_mul k (d g)
                   (group_character k G (S j) (actS j) g))))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `FINITE(s:K->bool)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k s
       (\g. ring_sum k R
             (\j. ring_mul k (c j)
                   (ring_mul k (d g)
                     (group_character k (G:K group) ((S:I->B group#(A->B->B)) j)
                        (actS j) g))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `\j:I. ring_mul k ((c:I->A) j)
                 (group_character k (G:K group)
                    ((S:I->B group#(A->B->B)) j) (actS j) (g:K))`;
        `(d:K->A) g`; `R:I->bool`] RING_SUM_LMUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:I` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` RING_MUL_AC) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[] THEN
    REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k R
     (\j. ring_mul k (c j)
           (ring_sum k s
             (\g. ring_mul k (d g)
                   (group_character k (G:K group) ((S:I->B group#(A->B->B)) j)
                      (actS j) g)))) =
    ring_sum k R
     (\j. if j = i then ring_mul k (c i) (module_trace k (S i) f)
          else ring_0 k)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA] THEN
  SUBGOAL_THEN
   `module_trace k ((S:I->B group#(A->B->B)) i) f IN ring_carrier k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0]);;

let IRREDUCIBLE_GROUP_MODULES_HOMS_DIMENSION_INDEPENDENT = prove
 (`!k (G:K group) (S:I->(num->A)group#(A->(num->A)->(num->A))) actS R
     (n:I->int).
     field k /\ FINITE(ring_carrier k) /\ FINITE(group_carrier G) /\
     FINITE R /\
     (!i. i IN R
          ==> irreducible_group_module k G (S i) (actS i) /\
              FINITE(group_carrier(FST(S i)))) /\
     (!i j. i IN R /\ j IN R /\ ~(i = j)
            ==> ~(?f. group_module_homomorphism k G (S i,S j)
                                                (actS i,actS j) f /\
                      module_isomorphism k (S i,S j) f)) /\
     (!g (Tm:(num->A)group#(A->(num->A)->(num->A))) actT.
         g IN group_carrier G /\
         coprime(group_element_order G g,ring_char k) /\
         irreducible_group_module k (subgroup_generated G {g}) Tm actT /\
         FINITE(group_carrier(FST Tm))
         ==> isum R
              (\i. n i *
                   &(module_dimension k
                      (subgroup_generated (FST(hom_module k (Tm,S i)))
                        (group_invariants (subgroup_generated G {g})
                           (hom_module k (Tm,S i))
                           (hom_module_action (subgroup_generated G {g})
                              Tm actT (actS i))),
                       SND(hom_module k (Tm,S i))))) = &0)
     ==> !i. i IN R ==> n i = &0`,
  (
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  SPEC_TAC(`n:I->int`,`n:I->int`) THEN
  SUBGOAL_THEN `prime(ring_char(k:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_CHAR_FINITE];
    ALL_TAC] THEN
  MATCH_MP_TAC(prove
   (`!f:(I->int)->int P.
        (!n. &0 <= f n) /\ (!N n. f n <= &N ==> P n) ==> !n. P n`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `num_of_int((f:(I->int)->int) n)` THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_REFL])) THEN
  EXISTS_TAC `\n:I->int. isum R (\i:I. abs(n i))` THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `n:I->int` THEN REPEAT DISCH_TAC THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\i:I. abs((n:I->int) i)`; `R:I->bool`] ISUM_POS_EQ_0) THEN
    REWRITE_TAC[INT_ABS_POS] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM INT_LE_ANTISYM] THEN
      MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[INT_ABS_POS];
      DISCH_THEN(MP_TAC o SPEC `i:I`) THEN ASM_REWRITE_TAC[INT_ABS_ZERO]];
    ALL_TAC] THEN
  X_GEN_TAC `n:I->int` THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_sum k R
             (\i. ring_mul k (ring_of_int k ((n:I->int) i))
                   (group_character k (G:K group)
                       ((S:I->(num->A)group#(A->(num->A)->(num->A))) i)
                      (actS i) g)) = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `g:K`; `ring_char(k:A ring)`]
      GROUP_ELEMENT_ORDER_PRIMEPOW_DECOMP) THEN
    ASM_SIMP_TAC[FINITE_GROUP_ELEMENT_ORDER_NONZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:K` (X_CHOOSE_THEN `y:K` MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `e:num`) ASSUME_TAC))))) THEN
    SUBGOAL_THEN
     `!i. i IN R
          ==> group_character k (G:K group)
              ((S:I->(num->A)group#(A->(num->A)->(num->A))) i)
                (actS i) g =
              group_character k G (S i) (actS i) y`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM th]) o check (fun th -> is_eq(concl th) &&
          rand(concl th) = `g:K` &&
          lhand(concl th) = `group_mul (G:K group) x y`)) THEN
      MATCH_MP_TAC GROUP_CHARACTER_COMMUTING_UNIPOTENT THEN
      MAP_EVERY EXISTS_TAC [`ring_char(k:A ring)`; `e:num`] THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[irreducible_group_module]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_char(k:A ring) EXP e = group_element_order (G:K group) x`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_POW_ELEMENT_ORDER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k R
       (\i. ring_mul k (ring_of_int k ((n:I->int) i))
             (group_character k (G:K group)
                 ((S:I->(num->A)group#(A->(num->A)->(num->A))) i)
                (actS i) y))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_CHARACTER_SUM_ZERO_CYCLIC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:K group`; `y:K`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier(G:K group)` THEN
        ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      UNDISCH_TAC `coprime(ring_char(k:A ring),group_element_order G (y:K))`
          THEN
      UNDISCH_TAC `prime(ring_char(k:A ring))` THEN
      SPEC_TAC(`group_element_order (G:K group) (y:K)`,`d:num`) THEN
      SPEC_TAC(`ring_char(k:A ring)`,`p:num`) THEN
      MESON_TAC[PRIME_1; NUMBER_RULE
        `!p d:num. coprime(p,d) /\ p divides d ==> p = 1`];
      ASM_SMT_TAC[irreducible_group_module];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN R ==> ring_of_int (k:A ring) ((n:I->int) i) = ring_0 k`
  (LABEL_TAC "ri0") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `G:K group`; `(S:I->(num->A)group#(A->(num->A)->(num->A)))`;
      `actS:I->K->(num->A)->(num->A)`; `R:I->bool`;
      `\i:I. ring_of_int (k:A ring) ((n:I->int) i)`]
     GROUP_CHARACTER_LINEARLY_INDEPENDENT_FINITE_FIELD) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n':I->int. !i. i IN R ==> (n:I->int) i = &(ring_char(k:A ring)) * n' i`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM int_divides; GSYM RING_OF_INT_EQ_0] THEN
    USE_THEN "ri0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n':I->int` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `N:num`)) (concl th))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(INT_ARITH
     `!s t:int. &0 <= s /\ &2 * s <= t /\ t <= &N + &1 ==> s <= &N`) THEN
    EXISTS_TAC `isum R (\i:I. abs((n:I->int) i))` THEN
    ASM_REWRITE_TAC[INT_OF_NUM_SUC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[INT_ABS_POS];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_LE THEN
    ASM_SIMP_TAC[INT_ABS_MUL; INT_ABS_NUM] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MATCH_MP_TAC INT_LE_RMUL THEN REWRITE_TAC[INT_ABS_POS; INT_OF_NUM_LE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`g:K`; `Tm:(num->A)group#(A->(num->A)->(num->A))`;
      `actT:K->(num->A)->(num->A)`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`g:K`; `Tm:(num->A)group#(A->(num->A)->(num->A))`;
      `actT:K->(num->A)->(num->A)`] o check (fun th ->
       is_forall(concl th) && can (find_term ((=) `n:I->int`)) (concl th) &&
       can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "hom_module_action")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[INT_ENTIRE]
     `!p s t:int. ~(p = &0) /\ s = p * t ==> s = &0 ==> t = &0`) THEN
    EXISTS_TAC `&(ring_char(k:A ring)):int` THEN
    REWRITE_TAC[INT_OF_NUM_EQ] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
    REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[INT_MUL_AC];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[INT_MUL_RZERO]));;

let ADDITIVE_ON_GROUP_MODULES_EQ_CYCLIC_ISOMORPHIC = prove
 (`!k (G:K group).
     field k /\ FINITE(ring_carrier k) /\ FINITE(group_carrier G)
     ==> !(V1:(num->A)group#(A->(num->A)->(num->A))) actV1 V2 actV2.
           group_module k G V1 actV1 /\ FINITE(group_carrier(FST V1)) /\
           group_module k G V2 actV2 /\ FINITE(group_carrier(FST V2)) /\
           (!g. g IN group_carrier G /\
                coprime(group_element_order G g,ring_char k)
                ==> ?f. group_module_homomorphism k
                          (subgroup_generated G {g})
                          (V1,V2) (actV1,actV2) f /\
                        module_isomorphism k (V1,V2) f)
           ==> !kappa. (!M1 act1 M2 act2 M3 act3 u v.
                          group_module k G M1 act1 /\
                          group_module k G M2 act2 /\
                          group_module k G M3 act3 /\
                          FINITE(group_carrier(FST M2)) /\
                          group_module_homomorphism k G (M1,M2)
                            (act1,act2) u /\
                          group_module_homomorphism k G (M2,M3)
                            (act2,act3) v /\
                          short_exact_module_sequence k (M1,M2,M3) (u,v)
                          ==> kappa M2 act2:int =
                              kappa M1 act1 + kappa M3 act3)
                       ==> kappa V1 actV1 = kappa V2 actV2`,
  (
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC
   `kappa:(num->A)group#(A->(num->A)->(num->A)) -> (K->(num->A)->(num->A)) ->
       int` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!g (P:(num->A)group#(A->(num->A)->(num->A)))
       (Q:(num->A)group#(A->(num->A)->(num->A)))
     actP actQ (f:(num->A)->(num->A)).
        group_module_homomorphism k (G:K group) (P,Q) (actP,actQ) f
        ==> group_module_homomorphism k (subgroup_generated G {g:K}) (P,Q)
              (actP,actQ) f`
  (LABEL_TAC "res") THENL
   [REWRITE_TAC[group_module_homomorphism] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                 `V1:(num->A)group#(A->(num->A)->(num->A))`;
                     `actV1:K->(num->A)->(num->A)`;
                 `V2:(num->A)group#(A->(num->A)->(num->A))`;
                     `actV2:K->(num->A)->(num->A)`]
    ADDITIVE_ON_GROUP_MODULES_COMPOSITION_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num->bool`
   (X_CHOOSE_THEN `S:num->(num->A)group#(A->(num->A)->(num->A))`
   (X_CHOOSE_THEN `actS:num->K->(num->A)->(num->A)`
   (X_CHOOSE_THEN `a:num->num` (X_CHOOSE_THEN `b:num->num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cp"))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `S:num->(num->A)group#(A->(num->A)->(num->A))`;
    `actS:num->K->(num->A)->(num->A)`; `R:num->bool`;
    `\i:num. &((a:num->num) i) - &((b:num->num) i):int`]
   IRREDUCIBLE_GROUP_MODULES_HOMS_DIMENSION_INDEPENDENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC
     [`g:K`; `Tm:(num->A)group#(A->(num->A)->(num->A))`;
         `actT:K->(num->A)->(num->A)`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `FINITE(group_carrier(subgroup_generated (G:K group) {g:K})) /\
      ~(ring_of_num (k:A ring) (CARD(group_carrier(subgroup_generated G {g}))) =
        ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier(G:K group)` THEN
        ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
        DISCH_TAC] THEN
      MP_TAC(ISPECL [`G:K group`; `g:K`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      SUBGOAL_THEN `prime(ring_char(k:A ring))` MP_TAC THENL
       [MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_CHAR_FINITE];
        ALL_TAC] THEN
      UNDISCH_TAC `coprime(group_element_order G (g:K),ring_char(k:A ring))`
          THEN
      SPEC_TAC(`group_element_order (G:K group) (g:K)`,`d:num`) THEN
      SPEC_TAC(`ring_char(k:A ring)`,`p:num`) THEN
      MESON_TAC[PRIME_1; NUMBER_RULE
        `!p d:num. coprime(d,p) /\ p divides d ==> p = 1`];
      ALL_TAC] THEN
    USE_THEN "cp" (MP_TAC o SPEC
     `\(X:(num->A)group#(A->(num->A)->(num->A))) (actX:K->(num->A)->(num->A)).
        &(module_dimension k
           (subgroup_generated (FST(hom_module k
               ((Tm:(num->A)group#(A->(num->A)->(num->A))),X)))
             (group_invariants (subgroup_generated (G:K group) {g:K})
                (hom_module k (Tm,X))
                (hom_module_action (subgroup_generated G {g})
                   Tm (actT:K->(num->A)->(num->A)) actX)),
            SND(hom_module k (Tm,X)))):int`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MODULE_DIMENSION_GROUP_HOMS_SHORT_EXACT THEN
      MAP_EVERY EXISTS_TAC
       [`u:(num->A)->(num->A)`; `v:(num->A)->(num->A)`] THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
      UNDISCH_TAC
       `irreducible_group_module k (subgroup_generated (G:K group) {g:K})
         (Tm:(num->A)group#(A->(num->A)->(num->A))) actT` THEN
      SIMP_TAC[irreducible_group_module];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM)) THEN
    REWRITE_TAC[INT_SUB_RDISTRIB] THEN
    SIMP_TAC[ISUM_SUB; ASSUME `FINITE(R:num->bool)`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_SUB_0; INT_OF_NUM_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_element_order")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(num->A)->(num->A)` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC MODULE_DIMENSION_GROUP_HOMS_ISOMORPHIC THEN
    EXISTS_TAC `w:(num->A)->(num->A)` THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
    UNDISCH_TAC
     `irreducible_group_module k (subgroup_generated (G:K group) {g:K})
       (Tm:(num->A)group#(A->(num->A)->(num->A))) actT` THEN
    SIMP_TAC[irreducible_group_module];
    ALL_TAC] THEN
  DISCH_TAC THEN
  USE_THEN "cp" (MP_TAC o SPEC
    `kappa:(num->A)group#(A->(num->A)->(num->A)) -> (K->(num->A)->(num->A)) ->
        int`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `a:num->num`)) (concl th))) THEN
  ASM_REWRITE_TAC[INT_SUB_0] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC));;

(* ------------------------------------------------------------------------- *)
(* Assembly. The G-sets XA and XB, their modules, and Tate's reduction       *)
(* lemma.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* GROUP_ACTION_LEFT_COSET_MULTIPLICATION (disjoint copies of coset spaces). *)
let GROUP_ACTION_COSET_PIECES = prove
 (`!G (J:I->bool) (dsub:I->K->bool).
        (!j. j IN J ==> dsub j SUBSET group_carrier G)
        ==> group_action G
             (UNIONS(IMAGE (\j. IMAGE (\c. j,c)
                      {left_coset G x (dsub j) | x | x IN group_carrier G}) J))
             (\g z. FST z,IMAGE (group_mul G g) (SND z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> group_action G
             {left_coset G x ((dsub:I->K->bool) j) | x | x IN group_carrier G}
             (IMAGE o group_mul G)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_ACTION_LEFT_COSET_MULTIPLICATION]; ALL_TAC] THEN
  REWRITE_TAC[group_action; o_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_UNIONS] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[FST; SND; PAIR_EQ] THEN REPEAT CONJ_TAC THEN
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE; PAIR_EQ] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* points of a disjoint union of coset spaces).                              *)
let CARD_FIXED_COSET_PIECES = prove
 (`!G (J:I->bool) (dsub:I->K->bool) g.
        FINITE(group_carrier G) /\ FINITE J
        ==> CARD {z | z IN UNIONS(IMAGE (\j. IMAGE (\c. j,c)
                          {left_coset G x (dsub j) | x | x IN group_carrier G})
                          J) /\
                      (FST z,IMAGE (group_mul G g) (SND z)) = z} =
            nsum J (\j. CARD {c | c IN {left_coset G x (dsub j) | x |
                                         x IN group_carrier G} /\
                                  IMAGE (group_mul G g) c = c})`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `S = \j. {c | c IN {left_coset G x ((dsub:I->K->bool) j) | x |
                       x IN group_carrier G} /\
                 IMAGE (group_mul G g) c = c}` THEN
  SUBGOAL_THEN `!j:I. FINITE((S:I->(K->bool)->bool) j)` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "S" THEN BETA_TAC THEN
    MATCH_MP_TAC FINITE_RESTRICT THEN
    ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SET_RULE `{x:A | x IN s} = s`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN UNIONS(IMAGE (\j. IMAGE (\c. j,c)
              {left_coset G x ((dsub:I->K->bool) j) | x | x IN group_carrier G})
              J) /\
         (FST z,IMAGE (group_mul G g) (SND z)) = z} =
    {j,c | j IN J /\ c IN (S:I->(K->bool)->bool) j}`
  SUBST1_TAC THENL
   [EXPAND_TAC "S" THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_UNIONS;
                EXISTS_IN_IMAGE; IN_IMAGE; PAIR_EQ; FST; SND] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {j,c | j IN J /\ c IN (S:I->(K->bool)->bool) j}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\(x:I) (y:K->bool). (x,y)`; `J:I->bool`;
                   `S:I->(K->bool)->bool`] FINITE_PRODUCT_DEPENDENT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
  TRANS_TAC EQ_TRANS
   `nsum {j,c | j IN J /\ c IN (S:I->(K->bool)->bool) j}
         (\(j:I,c:K->bool). 1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`J:I->bool`; `S:I->(K->bool)->bool`;
                 `\(j:I) (c:K->bool). 1`] NSUM_NSUM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `j:I` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM CARD_EQ_NSUM] THEN EXPAND_TAC "S" THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* GROUP_MODULE_ISOMORPHISM_PERMUTATION_COINDUCED (a tagged copy of G/D).    *)
let GROUP_MODULE_ISOMORPHISM_COINDUCED_COSET_PIECE = prove
 (`!r G D (M:C group#(A->C->C)) (act:K->C->C) (j:I).
        D subgroup_of G /\ group_module r G M act
        ==> ?f. group_module_homomorphism r G
                 (group_coinduced G D M act,
                  product_module
                   (IMAGE (\c. j,c)
                     {left_coset G x D | x | x IN group_carrier G})
                   (\x. M))
                 (group_coinduced_action G,
                  (\g f. RESTRICTION
                          (IMAGE (\c. j,c)
                            {left_coset G x D | x | x IN group_carrier G})
                          (\x. act g (f(FST x,
                                        IMAGE (group_mul G (group_inv G g))
                                              (SND x)))))) f /\
                module_isomorphism r
                 (group_coinduced G D M act,
                  product_module
                   (IMAGE (\c. j,c)
                     {left_coset G x D | x | x IN group_carrier G})
                   (\x. M)) f`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Y = {left_coset G x (D:K->bool) | x | x IN group_carrier G}` THEN
  SUBGOAL_THEN `group_action G (Y:(K->bool)->bool) (IMAGE o group_mul G)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN MATCH_MP_TAC GROUP_ACTION_LEFT_COSET_MULTIPLICATION THEN
    ASM_MESON_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action G (IMAGE (\c. (j:I),c) (Y:(K->bool)->bool))
      (\g z. FST z,IMAGE (group_mul G g) (SND z))`
  ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`G:K group`; `{j:I}`; `\j:I. (D:K->bool)`]
      GROUP_ACTION_COSET_PIECES)) THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES; UNIONS_1; IN_SING] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[subgroup_of]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `D:K->bool`; `M:C group#(A->C->C)`;
                 `act:K->C->C`]
    GROUP_MODULE_ISOMORPHISM_PERMUTATION_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `e = \f. RESTRICTION (group_carrier G)
              (\x. (act:K->C->C) x (f(left_coset G (group_inv G x) D)))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `product_module (Y:(K->bool)->bool) (\c. M:C group#(A->C->C))`;
                 `group_coinduced (G:K group) (D:K->bool)
                    (M:C group#(A->C->C)) (act:K->C->C)`;
                 `\g f. RESTRICTION (Y:(K->bool)->bool)
                          (\c. (act:K->C->C) g
                                 (f((IMAGE o group_mul G) (group_inv G g) c)))`;
                 `group_coinduced_action G:K->(K->C)->(K->C)`;
                 `e:((K->bool)->C)->(K->C)`]
    GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_PERMUTATION_MODULE THEN
      ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]];
    DISCH_THEN(X_CHOOSE_THEN `e':(K->C)->((K->bool)->C)` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `IMAGE (\c. (j:I),c) (Y:(K->bool)->bool)`;
                 `\g (z:I#(K->bool)). FST z,IMAGE (group_mul G g) (SND z)`;
                 `Y:(K->bool)->bool`; `IMAGE o group_mul (G:K group)`;
                 `M:C group#(A->C->C)`; `act:K->C->C`;
                 `SND:I#(K->bool)->(K->bool)`]
    GROUP_MODULE_ISOMORPHISM_PERMUTATION_MODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN
    REWRITE_TAC[BIJ; INJ; SURJ; FORALL_IN_IMAGE; EXISTS_IN_IMAGE; IMP_CONJ;
                RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[FST; SND; PAIR_EQ] THEN MESON_TAC[];
    REWRITE_TAC[] THEN STRIP_TAC] THEN
  EXISTS_TAC
   `(\f. RESTRICTION (IMAGE (\c. (j:I),c) (Y:(K->bool)->bool))
           (f o SND)) o (e':(K->C)->((K->bool)->C))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `product_module (Y:(K->bool)->bool) (\c. M:C group#(A->C->C))` THEN
    EXISTS_TAC
     `\g f. RESTRICTION (Y:(K->bool)->bool)
              (\c. (act:K->C->C) g
                     (f((IMAGE o group_mul G) (group_inv G g) c)))` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `product_module (Y:(K->bool)->bool) (\c. M:C group#(A->C->C))` THEN
    ASM_REWRITE_TAC[]]);;

let NSUM_SIGNED_COPIES = prove
 (`!(P:X->bool) (wgt:X->int) (u:X) N.
        FINITE P
        ==> FINITE({(0,u,i) | i | i < N} UNION
                   {(1,D,i) | D,i | D IN P /\ wgt D < &0 /\
                                    i < num_of_int(--(wgt D))}) /\
            FINITE {(1,D,i) | D,i | D IN P /\ &0 < wgt D /\
                                    i < num_of_int(wgt D)} /\
            !ff:X->num.
              ff u = 1 /\ isum P (\D. wgt D * &(ff D)) = &N
              ==> nsum ({(0,u,i) | i | i < N} UNION
                        {(1,D,i) | D,i | D IN P /\ wgt D < &0 /\
                                         i < num_of_int(--(wgt D))})
                       (\j:num#X#num. ff(FST(SND j))) =
                  nsum {(1,D,i) | D,i | D IN P /\ &0 < wgt D /\
                                        i < num_of_int(wgt D)}
                       (\j:num#X#num. ff(FST(SND j)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!(Q:X->bool) (mm:X->num).
      {(1,D,i) | D,i | D IN P /\ Q D /\ i < mm D} =
      IMAGE (\(D,i). (1,D,i)) {D,i | D IN {D | D IN P /\ Q D} /\
                                    i IN {i:num | i < mm D}}`
  (LABEL_TAC "img") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(Q:X->bool) (mm:X->num).
      FINITE {(1,D,i) | D,i | D IN P /\ Q D /\ i < mm D}`
  (LABEL_TAC "fin") THENL
   [REPEAT GEN_TAC THEN USE_THEN "img" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC FINITE_IMAGE THEN
    MP_TAC(ISPECL [`\(x:X) (y:num). (x,y)`; `{D:X | D IN P /\ Q D}`;
                   `\D:X. {i:num | i < mm D}`] FINITE_PRODUCT_DEPENDENT) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; FINITE_RESTRICT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{(0,u,i) | i | i < N} = IMAGE (\i. (0,u:X,i)) {i:num | i < N}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_UNION] THEN
  USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  X_GEN_TAC `ff:X->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(Q:X->bool) (mm:X->num).
      nsum {(1,D,i) | D,i | D IN P /\ Q D /\ i < mm D}
           (\j:num#X#num. ff(FST(SND j))) =
      nsum {D | D IN P /\ Q D} (\D. mm D * ff D)`
  (LABEL_TAC "piece") THENL
   [REPEAT GEN_TAC THEN USE_THEN "img" (fun th -> REWRITE_TAC[th]) THEN
    W(MP_TAC o PART_MATCH (lhs o rand) NSUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `nsum {D,i | D IN {D | D IN P /\ Q D} /\ i IN {i:num | i < mm D}}
           (\(D:X,i:num). (ff:X->num) D)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; o_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{D:X | D IN P /\ Q D}`; `\D:X. {i:num | i < mm D}`;
                   `\(D:X) (i:num). (ff:X->num) D`] NSUM_NSUM_PRODUCT) THEN
    SIMP_TAC[FINITE_NUMSEG_LT; FINITE_RESTRICT; ASSUME `FINITE(P:X->bool)`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[NSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC(SET_RULE
     `!P s t:num#X#num->bool.
        (!x. x IN s ==> P x) /\ (!x. x IN t ==> ~P x) ==> DISJOINT s t`) THEN
    EXISTS_TAC `\x:num#X#num. FST x = 0` THEN
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_GSPEC; FST] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "piece" (fun th -> REWRITE_TAC[th]) THEN
  W(MP_TAC o PART_MATCH (lhs o rand) NSUM_IMAGE o lhand o lhand o snd) THEN
  ANTS_TAC THENL [REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_DEF] THEN
  SIMP_TAC[NSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  SUBGOAL_THEN
   `!s (g:X->num). FINITE s ==> &(nsum s g):int = isum s (\x. &(g x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`s:X->bool`,`s:X->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[NSUM_CLAUSES; ISUM_CLAUSES; GSYM INT_OF_NUM_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  SUBGOAL_THEN
   `isum {D | D IN P /\ wgt D < &0}
         (\x:X. &(num_of_int(--(wgt x)) * ff x)) =
    --(isum {D | D IN P /\ wgt D < &0} (\D. wgt D * &(ff D))) /\
    isum {D | D IN P /\ &0 < wgt D}
         (\x:X. &(num_of_int(wgt x) * ff x)) =
    isum {D | D IN P /\ &0 < wgt D} (\D. wgt D * &(ff D))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[GSYM ISUM_NEG; FINITE_RESTRICT] THEN CONJ_TAC THEN
    MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `x:int < &0 ==> &0 <= --x`;
                 INT_LT_IMP_LE] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum P (\D:X. wgt D * &(ff D)) =
    isum {D | D IN P /\ &0 < wgt D} (\D. wgt D * &(ff D)) +
    isum {D | D IN P /\ wgt D < &0} (\D. wgt D * &(ff D))`
  MP_TAC THENL
   [SIMP_TAC[ISUM_RESTRICT_SET; GSYM ISUM_ADD; ASSUME `FINITE(P:X->bool)`] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `D:X` THEN DISCH_TAC THEN
    ASM_CASES_TAC `&0 < (wgt:X->int) D` THEN
    ASM_CASES_TAC `(wgt:X->int) D < &0` THEN
    ASM_REWRITE_TAC[INT_ADD_LID; INT_ADD_RID] THENL
     [ASM_SMT_TAC[INT_LT_ANTISYM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(wgt:X->int) D = &0` SUBST1_TAC THENL
     [ASM_SMT_TAC[INT_ARITH `~(&0 < x) /\ ~(x < &0) ==> x:int = &0`];
      REWRITE_TAC[INT_MUL_LZERO]];
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM INT_ADD_ASSOC; INT_ADD_RINV; INT_ADD_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The Brauer-type core is the first antecedent.                             *)
(* ------------------------------------------------------------------------- *)
let TATE_REDUCTION_ASSEMBLY = prove
 (`!k (G:K group).
        field k /\ FINITE(ring_carrier k) /\ FINITE(group_carrier G) /\
        (!(V1:(num->A)group#(A->(num->A)->(num->A))) actV1 V2 actV2.
           group_module k G V1 actV1 /\ FINITE(group_carrier(FST V1)) /\
           group_module k G V2 actV2 /\ FINITE(group_carrier(FST V2)) /\
           (!g. g IN group_carrier G /\
                coprime(group_element_order G g,ring_char k)
                ==> ?f. group_module_homomorphism k (subgroup_generated G {g})
                          (V1,V2) (actV1,actV2) f /\
                        module_isomorphism k (V1,V2) f)
           ==> !kappa. (!M1 act1 M2 act2 M3 act3 u v.
                          group_module k G M1 act1 /\
                          group_module k G M2 act2 /\
                          group_module k G M3 act3 /\
                          FINITE(group_carrier(FST M2)) /\
                          group_module_homomorphism k G (M1,M2) (act1,act2) u /\
                          group_module_homomorphism k G (M2,M3) (act2,act3) v /\
                          short_exact_module_sequence k (M1,M2,M3) (u,v)
                          ==> kappa M2 act2:int =
                              kappa M1 act1 + kappa M3 act3)
                       ==> kappa V1 actV1 = kappa V2 actV2)
        ==> !kappa:(num->A)group#(A->(num->A)->(num->A))->
                   (K->(num->A)->(num->A))->int.
              (!M1 act1 M2 act2 M3 act3 u v.
                 group_module k G M1 act1 /\ group_module k G M2 act2 /\
                 group_module k G M3 act3 /\ FINITE(group_carrier(FST M2)) /\
                 group_module_homomorphism k G (M1,M2) (act1,act2) u /\
                 group_module_homomorphism k G (M2,M3) (act2,act3) v /\
                 short_exact_module_sequence k (M1,M2,M3) (u,v)
                 ==> kappa M2 act2 = kappa M1 act1 + kappa M3 act3) /\
              (!D (M:(num->A)group#(A->(num->A)->(num->A))) act
                  (X:(num->A)group#(A->(num->A)->(num->A))) actX f.
                 D subgroup_of G /\ cyclic_group(subgroup_generated G D) /\
                 coprime(CARD D,ring_char k) /\
                 group_module k G M act /\ FINITE(group_carrier(FST M)) /\
                 group_module k G X actX /\
                 group_module_homomorphism k G
                  (group_coinduced G D M act,X)
                  (group_coinduced_action G,actX) f /\
                 module_isomorphism k (group_coinduced G D M act,X) f
                 ==> kappa X actX = &0)
              ==> !M act. group_module k G M act /\
                          FINITE(group_carrier(FST M))
                          ==> kappa M act = &0`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "core")))) THEN
  X_GEN_TAC `kappa:(num->A)group#(A->(num->A)->(num->A))->
                   (K->(num->A)->(num->A))->int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "coind")) THEN
  MAP_EVERY X_GEN_TAC [`M:(num->A)group#(A->(num->A)->(num->A))`;
                       `act:K->(num->A)->(num->A)`] THEN
  STRIP_TAC) THEN
  (ABBREV_TAC `P = {D | D subgroup_of (G:K group) /\
                      cyclic_group(subgroup_generated G D) /\
                      coprime(CARD D,ring_char(k:A ring))}` THEN
  SUBGOAL_THEN `FINITE(P:(K->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{D:K->bool | D SUBSET group_carrier G}` THEN
    ASM_SIMP_TAC[FINITE_POWERSET] THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPEC `P:(K->bool)->bool` ISUM_SUPERSETS_EQ_1_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:(K->bool)->int`) THEN
  ABBREV_TAC `wgt = \D:K->bool. &(CARD D) * (b:(K->bool)->int) D`) THEN
  (SUBGOAL_THEN
   `!g. g IN group_carrier G /\
        coprime(group_element_order G g,ring_char(k:A ring))
        ==> isum P (\D. (wgt:(K->bool)->int) D *
                        &(CARD {c | c IN {left_coset G x D | x |
                                          x IN group_carrier G} /\
                                    IMAGE (group_mul G g) c = c})) =
            &(CARD(group_carrier(G:K group)))`
  (LABEL_TAC "count") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "wgt" THEN
    REWRITE_TAC[GSYM INT_MUL_ASSOC] THEN
    MATCH_MP_TAC ISUM_CYCLIC_SUBGROUPS_FIXED_LEFT_COSETS THEN
    EXISTS_TAC `ring_char(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  (ABBREV_TAC `N = CARD(group_carrier(G:K group))` THEN
  ABBREV_TAC
   `JA = {(0,group_carrier G,i) | i | i < N} UNION
         {(1,D,i) | D,i | D IN P /\ (wgt:(K->bool)->int) D < &0 /\
                          i < num_of_int(--(wgt D))}` THEN
  ABBREV_TAC
   `JB = {(1,D,i) | D,i | D IN P /\ &0 < (wgt:(K->bool)->int) D /\
                          i < num_of_int(wgt D)}` THEN
  MP_TAC(ISPECL [`P:(K->bool)->bool`; `wgt:(K->bool)->int`;
                 `group_carrier(G:K group)`; `N:num`] NSUM_SIGNED_COPIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "signed")))) THEN
  (SUBGOAL_THEN
   `!j:num#(K->bool)#num. j IN JA UNION JB ==> FST(SND j) subgroup_of G`
  (LABEL_TAC "sub") THENL
   [MAP_EVERY EXPAND_TAC ["JA"; "JB"; "P"] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC]) THEN
  (ABBREV_TAC
   `piece = \j:num#(K->bool)#num.
       IMAGE (\c. j,c) {left_coset G x (FST(SND j)) | x | x IN group_carrier G}`
  THEN
  ABBREV_TAC
   `a = \g (z:(num#(K->bool)#num)#(K->bool)).
          FST z,IMAGE (group_mul G g) (SND z)`) THEN
  (SUBGOAL_THEN
   `!J. J SUBSET JA UNION JB
        ==> group_action G
             (UNIONS(IMAGE (piece:num#(K->bool)#num->
                                  (num#(K->bool)#num)#(K->bool)->bool) J))
             (a:K->(num#(K->bool)#num)#(K->bool)->
                 (num#(K->bool)#num)#(K->bool))`
  (LABEL_TAC "action") THENL
   [GEN_TAC THEN DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["piece"; "a"] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`G:K group`; `J:num#(K->bool)#num->bool`;
      `\j:num#(K->bool)#num. FST(SND j)`] GROUP_ACTION_COSET_PIECES)) THEN
    X_GEN_TAC `j:num#(K->bool)#num` THEN DISCH_TAC THEN
    USE_THEN "sub" (MP_TAC o SPEC `j:num#(K->bool)#num`) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[subgroup_of]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!j. FINITE((piece:num#(K->bool)#num->(num#(K->bool)#num)#(K->bool)->bool)
               j)`
  (LABEL_TAC "finpiece") THENL
   [GEN_TAC THEN EXPAND_TAC "piece" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SET_RULE `{x:A | x IN s} = s`];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!J. FINITE J
        ==> FINITE(UNIONS(IMAGE (piece:num#(K->bool)#num->
                                       (num#(K->bool)#num)#(K->bool)->bool) J))`
  (LABEL_TAC "finX") THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!j g x. j IN JA UNION JB /\ g IN group_carrier G /\
            x IN
                (piece:num#(K->bool)#num->(num#(K->bool)#num)#(K->bool)->bool) j
            ==>
                (a:K->(num#(K->bool)#num)#(K->bool)->
                    (num#(K->bool)#num)#(K->bool))
                  g x IN piece j`
  (LABEL_TAC "inv") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "action" (MP_TAC o SPEC `{j:num#(K->bool)#num}`) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IMAGE_CLAUSES; UNIONS_1; group_action] THEN ASM_SMT_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!i j. ~(i = j)
          ==> DISJOINT
               ((piece:num#(K->bool)#num->(num#(K->bool)#num)#(K->bool)->bool)
                   i)
               (piece j)`
  (LABEL_TAC "disj") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "piece" THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[PAIR_EQ];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!X. group_action G X
          (a:K->(num#(K->bool)#num)#(K->bool)->(num#(K->bool)#num)#(K->bool)) /\
        FINITE X
        ==> ?V actV f.
              group_module k G (V:(num->A)group#(A->(num->A)->(num->A))) actV /\
              FINITE(group_carrier(FST V)) /\
              group_module_homomorphism k G
               (product_module X (\x.
                   M:(num->A)group#(A->(num->A)->(num->A))),V)
               ((\g f. RESTRICTION X
                         (\x. (act:K->(num->A)->(num->A)) g
                                (f(a (group_inv G g) x)))),actV) f /\
              module_isomorphism k
               (product_module X (\x.
                   M:(num->A)group#(A->(num->A)->(num->A))),V)
               f`
  (LABEL_TAC "copy") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MODULE_ISOMORPHIC_NUM_COPY THEN
    ASM_SIMP_TAC[GROUP_MODULE_PERMUTATION_MODULE] THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
    ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT; FINITE_RESTRICT];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!j. ?w aw. j IN JA UNION JB
               ==> group_module k G
                    (w:(num->A)group#(A->(num->A)->(num->A))) aw /\
                   ?f. group_module_homomorphism k G
                        (product_module
                          ((piece:num#(K->bool)#num->
                                  (num#(K->bool)#num)#(K->bool)->bool) j)
                          (\x. M:(num->A)group#(A->(num->A)->(num->A))),w)
                        ((\g f. RESTRICTION (piece j)
                                 (\x. (act:K->(num->A)->(num->A)) g
                                        (f((a:K->(num#(K->bool)#num)#(K->bool)->
                                               (num#(K->bool)#num)#(K->bool))
                                           (group_inv G g) x)))),aw) f /\
                       module_isomorphism k
                        (product_module (piece j) (\x. M),w) f`
  (X_CHOOSE_THEN `W:num#(K->bool)#num->(num->A)group#(A->(num->A)->(num->A))`
    (X_CHOOSE_THEN `actW:num#(K->bool)#num->K->(num->A)->(num->A)`
      (LABEL_TAC "W")) o REWRITE_RULE[SKOLEM_THM]) THENL
   [X_GEN_TAC `j:num#(K->bool)#num` THEN
    ASM_CASES_TAC `(j:num#(K->bool)#num) IN JA UNION JB` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "copy" (MP_TAC o SPEC
     `(piece:num#(K->bool)#num->(num#(K->bool)#num)#(K->bool)->bool)
      (j:num#(K->bool)#num)`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "action" (MP_TAC o SPEC `{j:num#(K->bool)#num}`) THEN
      REWRITE_TAC[IMAGE_CLAUSES; UNIONS_1] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM SET_TAC[];
      SMT_TAC[]];
    ALL_TAC]) THEN
  ((SUBGOAL_THEN
   `!j. j IN JA UNION JB
        ==> (kappa:(num->A)group#(A->(num->A)->(num->A))->
                   (K->(num->A)->(num->A))->int)
             ((W:num#(K->bool)#num->(num->A)group#(A->(num->A)->(num->A)))
                    j)
                  ((actW:num#(K->bool)#num->K->(num->A)->(num->A)) j) =
            if FST j = 0
            then kappa (M:(num->A)group#(A->(num->A)->(num->A))) act
            else &0`
  (LABEL_TAC "kW")) THENL
  [((X_GEN_TAC `j:num#(K->bool)#num` THEN DISCH_TAC THEN
  USE_THEN "W" (MP_TAC o SPEC `j:num#(K->bool)#num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `fw:((num#(K->bool)#num)#(K->bool)->(num->A))->(num->A)`
     MP_TAC)) THEN
  UNDISCH_TAC `(j:num#(K->bool)#num) IN JA UNION JB` THEN
  MAP_EVERY EXPAND_TAC ["JA"; "JB"] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; GSYM DISJ_ASSOC] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC)) THENL
 [(DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC))) THEN
  (SUBGOAL_THEN
   `(piece:num#(K->bool)#num->(num#(K->bool)#num)#(K->bool)->bool)
      (0,group_carrier G,i) =
    {((0,group_carrier G,i),group_carrier G)}`
  SUBST1_TAC THENL
   [EXPAND_TAC "piece" THEN REWRITE_TAC[FST; SND] THEN
    SUBGOAL_THEN
     `{left_coset G x (group_carrier G) | x | x IN group_carrier G} =
      {group_carrier(G:K group)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `c:K->bool` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_SIMP_TAC[LEFT_COSET_CARRIER];
        DISCH_TAC THEN EXISTS_TAC `group_id G:K` THEN
        ASM_SIMP_TAC[GROUP_ID; LEFT_COSET_CARRIER]];
      REWRITE_TAC[IMAGE_CLAUSES]];
    ALL_TAC] THEN
  REWRITE_TAC[FST] THEN STRIP_TAC) THEN
  (MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                 `M:(num->A)group#(A->(num->A)->(num->A))`;
                 `act:K->(num->A)->(num->A)`;
                 `a:K->(num#(K->bool)#num)#(K->bool)->
                     (num#(K->bool)#num)#(K->bool)`;
                 `((0,group_carrier G,i),group_carrier G):
                  (num#(K->bool)#num)#(K->bool)`]
    GROUP_MODULE_ISOMORPHISM_PERMUTATION_SING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN
    REWRITE_TAC[FST; SND; PAIR_EQ; GSYM LEFT_COSET_AS_IMAGE] THEN
    SIMP_TAC[LEFT_COSET_CARRIER];
    STRIP_TAC]) THEN
  (USE_THEN "add" (MP_TAC o SPECL
   [`M:(num->A)group#(A->(num->A)->(num->A))`; `act:K->(num->A)->(num->A)`;
    `(W:num#(K->bool)#num->(num->A)group#(A->(num->A)->(num->A)))
       (0,group_carrier G,i)`;
    `(actW:num#(K->bool)#num->K->(num->A)->(num->A)) (0,group_carrier G,i)`;
    `(fw:((num#(K->bool)#num)#(K->bool)->(num->A))->(num->A)) o
     (\m:num->A. RESTRICTION {((0,group_carrier G,i),group_carrier G)}
                   (\x:(num#(K->bool)#num)#(K->bool). m))`] o
    MATCH_MP ADDITIVE_ON_GROUP_MODULES_ISOMORPHISM) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE;
    MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE] THEN
  EXISTS_TAC
   `product_module {((0,group_carrier G,i),group_carrier G)}
     (\x:(num#(K->bool)#num)#(K->bool).
        M:(num->A)group#(A->(num->A)->(num->A)))` THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `\g f. RESTRICTION {((0,group_carrier G,i),group_carrier G)}
           (\x. (act:K->(num->A)->(num->A)) g
                  (f((a:K->(num#(K->bool)#num)#(K->bool)->
                         (num#(K->bool)#num)#(K->bool))
                     (group_inv G g) x)))` THEN
  ASM_REWRITE_TAC[]);
 (DISCH_THEN(fun th ->
    SUBGOAL_THEN `?D i. (j:num#(K->bool)#num) = (1,D,i) /\
                        (D:K->bool) IN P`
    MP_TAC THENL [MP_TAC th THEN MESON_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `D:K->bool` (X_CHOOSE_THEN `i:num`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[FST; ARITH_RULE `~(1 = 0)`]) THEN
  (MAP_EVERY EXPAND_TAC ["piece"; "a"] THEN REWRITE_TAC[FST; SND] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `(D:K->bool) IN P` THEN EXPAND_TAC "P" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `D:K->bool`;
                 `M:(num->A)group#(A->(num->A)->(num->A))`;
                 `act:K->(num->A)->(num->A)`; `(1,D,i):num#(K->bool)#num`]
    GROUP_MODULE_ISOMORPHISM_COINDUCED_COSET_PIECE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fc:(K->num->A)->
                              ((num#(K->bool)#num)#(K->bool)->(num->A))`
    STRIP_ASSUME_TAC)) THEN
  (USE_THEN "coind" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`D:K->bool`; `M:(num->A)group#(A->(num->A)->(num->A))`;
    `act:K->(num->A)->(num->A)`;
    `(fw:((num#(K->bool)#num)#(K->bool)->(num->A))->(num->A)) o
     (fc:(K->num->A)->((num#(K->bool)#num)#(K->bool)->(num->A)))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE;
    MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE] THEN
  EXISTS_TAC
   `product_module
     (IMAGE (\c. (1,D,i),c) {left_coset G x D | x | x IN group_carrier G})
     (\x:(num#(K->bool)#num)#(K->bool).
        M:(num->A)group#(A->(num->A)->(num->A)))` THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `\g f. RESTRICTION
           (IMAGE (\c. (1,D,i),c) {left_coset G x D | x | x IN group_carrier G})
           (\x:(num#(K->bool)#num)#(K->bool).
              (act:K->(num->A)->(num->A)) g
                (f(FST x,IMAGE (group_mul G (group_inv G g)) (SND x))))` THEN
  ASM_REWRITE_TAC[])]);
 ALL_TAC]) THEN
  (SUBGOAL_THEN
   `group_action G (UNIONS(IMAGE (piece:num#(K->bool)#num->
                                       (num#(K->bool)#num)#(K->bool)->bool) JA))
      (a:K->(num#(K->bool)#num)#(K->bool)->(num#(K->bool)#num)#(K->bool)) /\
    FINITE(UNIONS(IMAGE piece JA)) /\
    group_action G (UNIONS(IMAGE piece JB)) a /\
    FINITE(UNIONS(IMAGE piece JB))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(USE_THEN "action" MATCH_MP_TAC THEN SET_TAC[]) THEN
    USE_THEN "finX" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (USE_THEN "copy" (MP_TAC o SPEC
   `UNIONS(IMAGE (piece:num#(K->bool)#num->
                        (num#(K->bool)#num)#(K->bool)->bool) JA)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `VA:(num->A)group#(A->(num->A)->(num->A))`
   (X_CHOOSE_THEN `actVA:K->(num->A)->(num->A)`
   (X_CHOOSE_THEN `fA:((num#(K->bool)#num)#(K->bool)->(num->A))->(num->A)`
     STRIP_ASSUME_TAC))) THEN
  USE_THEN "copy" (MP_TAC o SPEC
   `UNIONS(IMAGE (piece:num#(K->bool)#num->
                        (num#(K->bool)#num)#(K->bool)->bool) JB)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `VB:(num->A)group#(A->(num->A)->(num->A))`
   (X_CHOOSE_THEN `actVB:K->(num->A)->(num->A)`
   (X_CHOOSE_THEN `fB:((num#(K->bool)#num)#(K->bool)->(num->A))->(num->A)`
     STRIP_ASSUME_TAC)))) THEN
  (SUBGOAL_THEN
   `!J. J SUBSET JA UNION JB /\ FINITE J
        ==> !V actV.
              group_module k G V actV /\
              (?f. group_module_homomorphism k G
                    (product_module (UNIONS(IMAGE piece J))
                      (\x. M:(num->A)group#(A->(num->A)->(num->A))),V)
                    ((\g f. RESTRICTION (UNIONS(IMAGE piece J))
                              (\x. (act:K->(num->A)->(num->A)) g
                                     (f((a:K->(num#(K->bool)#num)#(K->bool)->
                                            (num#(K->bool)#num)#(K->bool))
                                        (group_inv G g) x)))),actV) f /\
                   module_isomorphism k
                    (product_module (UNIONS(IMAGE piece J)) (\x. M),V) f)
              ==> (kappa:(num->A)group#(A->(num->A)->(num->A))->
                         (K->(num->A)->(num->A))->int) V actV =
                  isum J (\j. kappa
                    ((W:num#(K->bool)#num->(num->A)group#(A->(num->A)->
                        (num->A)))
                      j)
                    ((actW:num#(K->bool)#num->K->(num->A)->(num->A)) j))`
  (LABEL_TAC "unions") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `G:K group`;
      `kappa:(num->A)group#(A->(num->A)->(num->A))->
             (K->(num->A)->(num->A))->int`;
      `M:(num->A)group#(A->(num->A)->(num->A))`; `act:K->(num->A)->(num->A)`;
      `a:K->(num#(K->bool)#num)#(K->bool)->(num#(K->bool)#num)#(K->bool)`;
      `J:num#(K->bool)#num->bool`;
      `piece:num#(K->bool)#num->(num#(K->bool)#num)#(K->bool)->bool`]
     ADDITIVE_ON_GROUP_MODULES_PERMUTATION_UNIONS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [USE_THEN "action" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "finX" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "inv" MATCH_MP_TAC THEN ASM SET_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "disj" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "pu") THEN
    MAP_EVERY X_GEN_TAC [`V:(num->A)group#(A->(num->A)->(num->A))`;
                         `actV:K->(num->A)->(num->A)`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `f:((num#(K->bool)#num)#(K->bool)->(num->A))->(num->A)`
       STRIP_ASSUME_TAC)) THEN
    USE_THEN "pu" (MP_TAC o SPECL
     [`V:(num->A)group#(A->(num->A)->(num->A))`; `actV:K->(num->A)->(num->A)`;
      `W:num#(K->bool)#num->(num->A)group#(A->(num->A)->(num->A))`;
      `actW:num#(K->bool)#num->K->(num->A)->(num->A)`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `f:((num#(K->bool)#num)#(K->bool)->(num->A))->(num->A)` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num#(K->bool)#num` THEN DISCH_TAC THEN
      USE_THEN "W" MATCH_MP_TAC THEN ASM SET_TAC[]];
    ALL_TAC]) THEN
  ((SUBGOAL_THEN
   `(kappa:(num->A)group#(A->(num->A)->(num->A))->(K->(num->A)->(num->A))->int)
      VA actVA = &N * kappa M act /\
    kappa VB actVB = &0`
  STRIP_ASSUME_TAC) THENL
  [CONJ_TAC THENL
 [(USE_THEN "unions" (MP_TAC o SPEC `JA:num#(K->bool)#num->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_UNION]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`VA:(num->A)group#(A->(num->A)->(num->A))`;
                             `actVA:K->(num->A)->(num->A)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `fA:((num#(K->bool)#num)#(K->bool)->(num->A))->(num->A)` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC]) THEN
  (TRANS_TAC EQ_TRANS
   `isum JA (\j:num#(K->bool)#num.
       if FST j = 0
       then (kappa:(num->A)group#(A->(num->A)->(num->A))->
                   (K->(num->A)->(num->A))->int) M act
       else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `j:num#(K->bool)#num` THEN
    DISCH_TAC THEN BETA_TAC THEN USE_THEN "kW" MATCH_MP_TAC THEN
    ASM SET_TAC[];
    ALL_TAC]) THEN
  (REWRITE_TAC[GSYM ISUM_RESTRICT_SET]) THEN
  (ASM_SIMP_TAC[ISUM_CONST; FINITE_RESTRICT]) THEN
  (AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `{j:num#(K->bool)#num | j IN JA /\ FST j = 0} =
    IMAGE (\i. (0,group_carrier G,i)) {i:num | i < N}`
  SUBST1_TAC THENL
   [EXPAND_TAC "JA" THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNION; IN_IMAGE] THEN
    X_GEN_TAC `j:num#(K->bool)#num` THEN EQ_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[FST] THEN TRY(ASM_MESON_TAC[]) THEN
    UNDISCH_TAC `FST(j:num#(K->bool)#num) = 0` THEN ASM_REWRITE_TAC[FST] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `CARD {i:num | i < N}` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_NUMSEG_LT]] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; PAIR_EQ] THEN MESON_TAC[]);
 (USE_THEN "unions" (MP_TAC o SPEC `JB:num#(K->bool)#num->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_UNION]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`VB:(num->A)group#(A->(num->A)->(num->A))`;
                             `actVB:K->(num->A)->(num->A)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `fB:((num#(K->bool)#num)#(K->bool)->(num->A))->(num->A)` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `j:num#(K->bool)#num` THEN
  DISCH_TAC THEN BETA_TAC THEN
  USE_THEN "kW" (MP_TAC o SPEC `j:num#(K->bool)#num`) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  UNDISCH_TAC `(j:num#(K->bool)#num) IN JB` THEN EXPAND_TAC "JB" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FST; ARITH_RULE `~(1 = 0)`])];
 ALL_TAC]) THEN
  ((SUBGOAL_THEN
   `!c. c IN group_carrier G /\
        coprime(group_element_order G c,ring_char(k:A ring))
        ==> CARD {x | x IN UNIONS(IMAGE (piece:num#(K->bool)#num->
                                  (num#(K->bool)#num)#(K->bool)->bool) JB) /\
                      (a:K->(num#(K->bool)#num)#(K->bool)->
                         (num#(K->bool)#num)#(K->bool)) c x = x} =
            CARD {x | x IN UNIONS(IMAGE piece JA) /\ a c x = x}`
  (LABEL_TAC "fixeq")) THENL
  [((X_GEN_TAC `c:K` THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`G:K group`; `JA:num#(K->bool)#num->bool`;
                           `\j:num#(K->bool)#num. FST(SND j)`; `c:K`]
    CARD_FIXED_COSET_PIECES)) THEN
  MP_TAC(BETA_RULE(ISPECL [`G:K group`; `JB:num#(K->bool)#num->bool`;
                           `\j:num#(K->bool)#num. FST(SND j)`; `c:K`]
    CARD_FIXED_COSET_PIECES)) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN REWRITE_TAC[]) THEN
  (DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV) THEN
  (USE_THEN "signed" (MP_TAC o SPEC
   `\D:K->bool. CARD {y | y IN {left_coset G x D | x | x IN group_carrier G} /\
                          IMAGE (group_mul G (c:K)) y = y}`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC) THEN
 CONJ_TAC THENL
 [(SUBGOAL_THEN
     `{left_coset G x (group_carrier G) | x | x IN group_carrier G} =
      {group_carrier(G:K group)}`
    (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `y:K->bool` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[LEFT_COSET_CARRIER];
      DISCH_TAC THEN EXISTS_TAC `group_id G:K` THEN
      ASM_SIMP_TAC[GROUP_ID; LEFT_COSET_CARRIER]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
     `{y | y IN {group_carrier G} /\ IMAGE (group_mul G (c:K)) y = y} =
      {group_carrier G}`
    (fun th -> REWRITE_TAC[th; CARD_SING]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `y:K->bool` THEN EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM LEFT_COSET_AS_IMAGE] THEN
  ASM_SIMP_TAC[LEFT_COSET_CARRIER]);
 (USE_THEN "count" (MP_TAC o SPEC `c:K`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC])]);
 ALL_TAC]) THEN
  ((SUBGOAL_THEN
   `(kappa:(num->A)group#(A->(num->A)->(num->A))->(K->(num->A)->(num->A))->int)
      VA actVA = kappa VB actVB`
  ASSUME_TAC) THENL
  [(USE_THEN "core" (MP_TAC o SPECL
   [`VA:(num->A)group#(A->(num->A)->(num->A))`; `actVA:K->(num->A)->(num->A)`;
    `VB:(num->A)group#(A->(num->A)->(num->A))`;
    `actVB:K->(num->A)->(num->A)`]) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC
     `kappa:(num->A)group#(A->(num->A)->(num->A))->
            (K->(num->A)->(num->A))->int`) THEN
    ANTS_TAC THENL [USE_THEN "add" ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:K` THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated G {g:K}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(G:K group)` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`subgroup_generated G {g:K}`;
    `UNIONS(IMAGE (piece:num#(K->bool)#num->(num#(K->bool)#num)#(K->bool)->bool)
                  JB)`;
    `a:K->(num#(K->bool)#num)#(K->bool)->(num#(K->bool)#num)#(K->bool)`;
    `UNIONS(IMAGE (piece:num#(K->bool)#num->(num#(K->bool)#num)#(K->bool)->bool)
                  JA)`;
    `a:K->(num#(K->bool)#num)#(K->bool)->(num#(K->bool)#num)#(K->bool)`]
   CYCLIC_GROUP_ACTIONS_ISOMORPHIC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CYCLIC_GROUP_GENERATED; GROUP_ACTION_FROM_SUBGROUP] THEN
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN USE_THEN "fixeq" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ASM_REWRITE_TAC[]] THEN
    UNDISCH_TAC `(y:K) IN group_carrier(subgroup_generated G {g})` THEN
    ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_EXPLICIT; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `g:K`; `n:num`]
      GROUP_ELEMENT_ORDER_POW_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `coprime(group_element_order G (g:K),ring_char(k:A ring))` THEN
    NUMBER_TAC;
    DISCH_THEN(X_CHOOSE_THEN
      `h:(num#(K->bool)#num)#(K->bool)->(num#(K->bool)#num)#(K->bool)`
      STRIP_ASSUME_TAC)]) THEN
  (MP_TAC(ISPECL
   [`k:A ring`; `subgroup_generated G {g:K}`;
    `UNIONS(IMAGE (piece:num#(K->bool)#num->(num#(K->bool)#num)#(K->bool)->bool)
                  JB)`;
    `a:K->(num#(K->bool)#num)#(K->bool)->(num#(K->bool)#num)#(K->bool)`;
    `UNIONS(IMAGE (piece:num#(K->bool)#num->(num#(K->bool)#num)#(K->bool)->bool)
                  JA)`;
    `a:K->(num#(K->bool)#num)#(K->bool)->(num#(K->bool)#num)#(K->bool)`;
    `M:(num->A)group#(A->(num->A)->(num->A))`; `act:K->(num->A)->(num->A)`;
    `h:(num#(K->bool)#num)#(K->bool)->(num#(K->bool)#num)#(K->bool)`]
   GROUP_MODULE_ISOMORPHISM_PERMUTATION_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_ACTION_FROM_SUBGROUP; GROUP_MODULE_SUBGROUP_GENERATED];
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN STRIP_TAC]) THEN
  (MP_TAC(ISPECL
   [`k:A ring`; `G:K group`;
    `product_module (UNIONS(IMAGE (piece:num#(K->bool)#num->
                     (num#(K->bool)#num)#(K->bool)->bool) JA))
                    (\x:(num#(K->bool)#num)#(K->bool).
                       M:(num->A)group#(A->(num->A)->(num->A)))`;
    `VA:(num->A)group#(A->(num->A)->(num->A))`;
    `\g f. RESTRICTION (UNIONS(IMAGE (piece:num#(K->bool)#num->
                     (num#(K->bool)#num)#(K->bool)->bool) JA))
             (\x. (act:K->(num->A)->(num->A)) g
                    (f((a:K->(num#(K->bool)#num)#(K->bool)->
                           (num#(K->bool)#num)#(K->bool))
                       (group_inv G g) x)))`;
    `actVA:K->(num->A)->(num->A)`;
    `fA:((num#(K->bool)#num)#(K->bool)->(num->A))->(num->A)`]
   GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MODULE_PERMUTATION_MODULE THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN
      `fA':(num->A)->((num#(K->bool)#num)#(K->bool)->(num->A))`
      STRIP_ASSUME_TAC)]) THEN
  (EXISTS_TAC
   `(fB:((num#(K->bool)#num)#(K->bool)->(num->A))->(num->A)) o
    (\f. RESTRICTION (UNIONS(IMAGE (piece:num#(K->bool)#num->
                       (num#(K->bool)#num)#(K->bool)->bool) JB))
           (f o (h:(num#(K->bool)#num)#(K->bool)->
                   (num#(K->bool)#num)#(K->bool)))) o
    (fA':(num->A)->((num#(K->bool)#num)#(K->bool)->(num->A)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE;
    MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE] THEN
  EXISTS_TAC
   `product_module (UNIONS(IMAGE (piece:num#(K->bool)#num->
                     (num#(K->bool)#num)#(K->bool)->bool) JB))
                   (\x:(num#(K->bool)#num)#(K->bool).
                      M:(num->A)group#(A->(num->A)->(num->A)))` THEN
  TRY(EXISTS_TAC
   `\g f. RESTRICTION (UNIONS(IMAGE (piece:num#(K->bool)#num->
                     (num#(K->bool)#num)#(K->bool)->bool) JB))
             (\x. (act:K->(num->A)->(num->A)) g
                    (f((a:K->(num#(K->bool)#num)#(K->bool)->
                           (num#(K->bool)#num)#(K->bool))
                       (group_inv G g) x)))`) THEN
  (CONJ_TAC THENL
   [TRY(MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE) THEN
    TRY(MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE) THEN
    EXISTS_TAC
     `product_module (UNIONS(IMAGE (piece:num#(K->bool)#num->
                       (num#(K->bool)#num)#(K->bool)->bool) JA))
                     (\x:(num#(K->bool)#num)#(K->bool).
                        M:(num->A)group#(A->(num->A)->(num->A)))` THEN
    TRY(EXISTS_TAC
     `\g f. RESTRICTION (UNIONS(IMAGE (piece:num#(K->bool)#num->
                       (num#(K->bool)#num)#(K->bool)->bool) JA))
               (\x. (act:K->(num->A)->(num->A)) g
                      (f((a:K->(num#(K->bool)#num)#(K->bool)->
                             (num#(K->bool)#num)#(K->bool))
                         (group_inv G g) x)))`) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]) THEN
  W(fun (asl,w) ->
     MP_TAC(ASSUME(subst [`G:K group`,`subgroup_generated G {g:K}`] w))) THEN
  REWRITE_TAC[group_module_homomorphism] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);
 ALL_TAC]) THEN
  (SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
    MESON_TAC[GROUP_ID; NOT_IN_EMPTY];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(kappa:(num->A)group#(A->(num->A)->(num->A))->(K->(num->A)->(num->A))->int)
      VA actVA = kappa VB actVB` THEN
  ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ]));;

let ADDITIVE_ON_GROUP_MODULES_EQ_0_CYCLIC_COINDUCED = prove
 (`!k (G:K group).
     field k /\ FINITE(ring_carrier k) /\ FINITE(group_carrier G)
     ==> !kappa:(num->A)group#(A->(num->A)->(num->A))->
               (K->(num->A)->(num->A))->int.
          (!M1 act1 M2 act2 M3 act3 u v.
             group_module k G M1 act1 /\ group_module k G M2 act2 /\
             group_module k G M3 act3 /\ FINITE(group_carrier(FST M2)) /\
             group_module_homomorphism k G (M1,M2) (act1,act2) u /\
             group_module_homomorphism k G (M2,M3) (act2,act3) v /\
             short_exact_module_sequence k (M1,M2,M3) (u,v)
             ==> kappa M2 act2 = kappa M1 act1 + kappa M3 act3) /\
          (!D (M:(num->A)group#(A->(num->A)->(num->A))) act
              (X:(num->A)group#(A->(num->A)->(num->A))) actX f.
             D subgroup_of G /\ cyclic_group(subgroup_generated G D) /\
             coprime(CARD D,ring_char k) /\
             group_module k G M act /\ FINITE(group_carrier(FST M)) /\
             group_module k G X actX /\
             group_module_homomorphism k G
              (group_coinduced G D M act,X)
              (group_coinduced_action G,actX) f /\
             module_isomorphism k (group_coinduced G D M act,X) f
             ==> kappa X actX = &0)
          ==> !M act. group_module k G M act /\
                      FINITE(group_carrier(FST M))
                      ==> kappa M act = &0`,
  ASSUME_TAC ADDITIVE_ON_GROUP_MODULES_EQ_CYCLIC_ISOMORPHIC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:A ring`; `G:K group`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC TATE_REDUCTION_ASSEMBLY THEN ASM_REWRITE_TAC[]);;
