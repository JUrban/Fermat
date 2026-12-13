(* ========================================================================= *)
(* Langlands-Tunnell at 3, cyclic base change for GL2 by a simple trace      *)
(* formula, the global elliptic comparison: the measure data, the characters *)
(* of k above a character of l, and the sum of the lower sides over them.    *)
(* Setting: (k,l) h a cyclic extension of number fields of prime degree with *)
(* generator sg (cbd_cyclic_extension), xil a Hecke character of l. Notation *)
(* of this header: J_k the ideles of k, P the principal ideles, NI the       *)
(* idelic norms of l, n = [l:k].                                             *)
(*                                                                           *)
(* STATEMENTS PROVED DIRECTLY:                                               *)
(*   ORB_DATA         a slab domain, a Haar measure of J_k and a             *)
(*                    fundamental domain of P exist (three theorems of the   *)
(*                    tree).                                                 *)
(*   ORB_VOLUME       the central volume is positive (EXISTS_IDELE_          *)
(*                    FUNDAMENTAL_DOMAIN_NORM_SQ_BAND_CONST at r = 1).       *)
(*   ORB_XI_MODULUS   a character above xil has the modulus of xil (z^n is   *)
(*                    an idelic norm: IDELIC_NORM_POW_EXTENSION_DEGREE).     *)
(*   ORB_XI_POSITIVE  a character above a positive xil is positive (an       *)
(*                    idele with finite part 1 is the norm of an idele with  *)
(*                    finite part 1: the preimage of IDELIC_NORM_FINITE_     *)
(*                    PART_ONE with its finite part replaced by 1;           *)
(*                    cbd_arch_kind is not used).                            *)
(*                                                                           *)
(* THE OTHER THREE (ORB_XI_SUM, ORB_FINITE_XI, ORB_LOWER_NORM_SUM) need the  *)
(* clause of the definition of cbd_norm_characters (FLT/cbd_defs.ml) that    *)
(* its members are 0 off the ideles: without it the                          *)
(* set would be empty or infinite, since hecke_character reads a function at *)
(* ideles only. They are proved in forms that do not depend on the           *)
(* definition and bound in PART 7:                                           *)
(*   ORB_XI_SUM_ALT, ORB_FINITE_XI_ALT, ORB_LOWER_NORM_SUM_ALT               *)
(*                    the statements with the normalized set (the body       *)
(*                    of the definition) written out;                        *)
(*   ORBX_XI_SUM_REPRESENTATIVES, ORBX_LOWER_NORM_SUM_REPRESENTATIVES        *)
(*                    the same for any set of characters above xil with      *)
(*                    exactly one representative of each class modulo        *)
(*                    equality on the ideles;                                *)
(*   ORB_XI_SUM, ORB_FINITE_XI, ORB_LOWER_NORM_SUM                           *)
(*                    the three statements, by the equation                  *)
(*                    "cbd_norm_characters (k,l) h xil = the normalized      *)
(*                    set", which is the definition (stated once more as     *)
(*                    ORBX_NORM_CHARACTERS_REPAIRED).                        *)
(*                                                                           *)
(* ROUTE. The characters above an invariant xil: one exists (HECKE_          *)
(* CHARACTER_DESCENT_CYCLIC, cut off outside the ideles); two differ by a    *)
(* character of J_k that is 1 on P NI; J_k / P NI is cyclic of order n       *)
(* (IDELE_NORM_INDEX_CYCLIC, n prime); a finite cyclic group of order n has  *)
(* n characters and their sum at an element is n or 0 as the element is the  *)
(* identity or not (the n-th roots of unity: VSUM_COMPLEX_ROOT_UNITY);       *)
(* characters of the quotient are continuous on J_k because P NI is open     *)
(* (IDELIC_NORM_IMAGE_OPEN). The sum of the lower sides: the sum of the      *)
(* sides is the side of the sum of the characters                            *)
(* (ORB_ELLIPTIC_SIDE_CHARACTER_VSUM), that sum is n chi0 on P NI and 0      *)
(* elsewhere, and the lower unfolding for the open subgroup NI               *)
(* (ORB_UNFOLD_LOWER_OPEN) is the sum over the classes modulo                *)
(* conjugation and the scalars of k in NI, which are the norms of units of   *)
(* l (NUMBER_FIELD_HASSE_NORM_CYCLIC).                                       *)
(*                                                                           *)
(* STATEMENTS OF OTHER FILES: ORB_ELLIPTIC_SIDE_CHARACTER_VSUM               *)
(* (FLT/cbd_orb_integrable.ml) and ORB_UNFOLD_LOWER_OPEN                     *)
(* (FLT/cbd_orb_unfold.ml).                                                  *)
(*                                                                           *)
(* PARTS. 1 general lemmas (sums over roots of unity; the characters of a    *)
(* finite cyclic group and of a group modulo a normal subgroup with finite   *)
(* cyclic quotient; continuity of functions invariant under an open          *)
(* subgroup; sums with infinite support). 2 ideles (general lemmas with      *)
(* library names; the setting). 3 the characters above xil. 4 the four       *)
(* statements proved directly. 5, 6 the sum of the lower sides. 7 the three  *)
(* statements that need the definition of cbd_norm_characters.               *)
(*                                                                           *)
(* Loading: the needs lines in this order (the definitions of                *)
(* FLT/cbd_defs.ml with their closure; three small files;                    *)
(* FLT/cbd_orb_integrable.ml and FLT/cbd_orb_unfold.ml);                     *)
(* type_invention_error is off before every needs line and on for the text;  *)
(* the file sets its numeral priorities and restores the interface at its    *)
(* end.                                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 42 of the 45 theorems of this file are kept.  *)

let cbd_orb_characters_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/idele_haarexist.ml";;
type_invention_error := false;;
needs "FLT/quadideles.ml";;
(* ORB_ELLIPTIC_SIDE_CHARACTER_VSUM and the lemma                            *)
(* HECKE_CHARACTER_PRINCIPAL_INVARIANT.                                      *)
type_invention_error := false;;
needs "FLT/cbd_orb_integrable.ml";;
(* ORB_UNFOLD_LOWER_OPEN.                                                    *)
type_invention_error := false;;
needs "FLT/cbd_orb_unfold.ml";;
type_invention_error := true;;

let cbd_orb_characters_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Instantiation of a theorem at variables of the goal given by their names  *)
(* (the terms of this file have long types).                                 *)

let ORBX_ISPECL_TAC (names:string list) (th:thm) : tactic =
  fun (asl,w as gl) ->
    let fvs = freesl (w :: map (concl o snd) asl) in
    let v s = find (fun x -> fst(dest_var x) = s) fvs in
    MP_TAC(ISPECL (map v names) th) gl;;

(* ========================================================================= *)
(* PART 1. GENERAL LEMMAS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 1a. Sums over the n-th roots of unity.                                    *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POW_CONG_ROOT_UNITY = prove
 (`!(w:complex) n i j.
        w pow n = Cx(&1) /\ (i == j) (mod n) ==> w pow i = w pow j`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cong; nat_mod; LEFT_IMP_EXISTS_THM; IMP_CONJ] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`q1:num`; `q2:num`] THEN
  DISCH_THEN(MP_TAC o AP_TERM `(pow) (w:complex)`) THEN
  ASM_REWRITE_TAC[COMPLEX_POW_ADD; GSYM COMPLEX_POW_POW; COMPLEX_POW_ONE;
                  COMPLEX_MUL_RID]);;

let VSUM_COMPLEX_ROOTS_UNITY_POW = prove
 (`!n m. ~(n = 0)
         ==> vsum {w | w pow n = Cx(&1)} (\w. w pow m) =
             if n divides m then Cx(&n) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_ROOTS_UNITY; LE_1] THEN
  ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LT] THEN
    ASM_SIMP_TAC[COMPLEX_ROOT_UNITY_EQ] THEN MESON_TAC[CONG_IMP_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  MP_TAC(SPECL [`n:num`; `m:num`] VSUM_COMPLEX_ROOT_UNITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* 1b. The characters of a finite cyclic group G (homomorphisms to the unit  *)
(* group of the complex numbers, extended by zero off the carrier): there    *)
(* are CARD(group_carrier G) of them, and their sum at an element x of G is  *)
(* the order of G if x is the identity and 0 otherwise.                      *)
(* ------------------------------------------------------------------------- *)

let FINITE_CYCLIC_GROUP_INDEX = prove
 (`!(G:A group) a.
        FINITE(group_carrier G) /\ a IN group_carrier G /\
        subgroup_generated G {a} = G
        ==> ?d. !x. x IN group_carrier G
                    ==> d x < CARD(group_carrier G) /\
                        group_pow G a (d x) = x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`] FINITE_CYCLIC_GROUP_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let FINITE_CYCLIC_GROUP_CHARACTER_OF_ROOT = prove
 (`!(G:A group) a (d:A->num) (w:complex).
        FINITE(group_carrier G) /\ a IN group_carrier G /\
        subgroup_generated G {a} = G /\
        (!x. x IN group_carrier G
             ==> d x < CARD(group_carrier G) /\ group_pow G a (d x) = x) /\
        w pow (CARD(group_carrier G)) = Cx(&1)
        ==> group_homomorphism (G,unit_group complex_ring)
              (\x. if x IN group_carrier G then w pow (d x) else Cx(&0)) /\
            w pow (d a) = w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(CARD(group_carrier (G:A group)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `w pow CARD(group_carrier (G:A group)) = Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`] FINITE_CYCLIC_GROUP_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cong" o CONJUNCT2) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP_COMPLEX_RING; SUBSET;
                FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_POW_EQ_0];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN
      MATCH_MP_TAC COMPLEX_POW_CONG_ROOT_UNITY THEN
      EXISTS_TAC `CARD(group_carrier (G:A group))` THEN
      ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "cong" (fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
      ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_MUL]];
    GEN_REWRITE_TAC RAND_CONV [GSYM COMPLEX_POW_1] THEN
    MATCH_MP_TAC COMPLEX_POW_CONG_ROOT_UNITY THEN
    EXISTS_TAC `CARD(group_carrier (G:A group))` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "cong" (fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
    ASM_SIMP_TAC[GROUP_POW_1]]);;

let FINITE_CYCLIC_GROUP_CHARACTER_POW = prove
 (`!(G:A group) a (chi:A->complex).
        FINITE(group_carrier G) /\ a IN group_carrier G /\
        subgroup_generated G {a} = G /\
        group_homomorphism (G,unit_group complex_ring) chi
        ==> chi a pow (CARD(group_carrier G)) = Cx(&1) /\
            !i. chi(group_pow G a i) = chi a pow i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `a:A` o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP_POW; COMPLEX_RING_POW];
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`G:A group`; `a:A`] FINITE_CYCLIC_GROUP_POWERS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`CARD(group_carrier (G:A group))`; `0`] o
      CONJUNCT2) THEN
    REWRITE_TAC[CONG_0; DIVIDES_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[group_pow] THEN
    UNDISCH_TAC
     `group_homomorphism (G:A group,unit_group complex_ring) chi` THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP_COMPLEX_RING] THEN
    SIMP_TAC[]]);;

let FINITE_CYCLIC_GROUP_CHARACTERS = prove
 (`!(G:A group).
        FINITE(group_carrier G) /\ cyclic_group G
        ==> {chi | group_homomorphism (G,unit_group complex_ring) chi /\
                   (!x. ~(x IN group_carrier G) ==> chi x = Cx(&0))}
            HAS_SIZE CARD(group_carrier G) /\
            (!x. x IN group_carrier G
                 ==> vsum {chi | group_homomorphism
                                   (G,unit_group complex_ring) chi /\
                                 (!x. ~(x IN group_carrier G)
                                      ==> chi x = Cx(&0))}
                          (\chi. chi x) =
                     if x = group_id G then Cx(&(CARD(group_carrier G)))
                     else Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[cyclic_group] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(CARD(group_carrier (G:A group)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= CARD(group_carrier (G:A group))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`] FINITE_CYCLIC_GROUP_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A->num` (LABEL_TAC "dx")) THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`] FINITE_CYCLIC_GROUP_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cong" o CONJUNCT2) THEN
  ABBREV_TAC `n = CARD(group_carrier (G:A group))` THEN
  ABBREV_TAC
   `chw = \(w:complex) (x:A).
             if x IN group_carrier G then w pow (d x) else Cx(&0)` THEN
  SUBGOAL_THEN
   `!w. w pow n = Cx(&1)
        ==> group_homomorphism (G,unit_group complex_ring)
              ((chw:complex->A->complex) w) /\
            chw w (a:A) = w`
  (LABEL_TAC "chw") THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `a:A`; `d:A->num`; `w:complex`]
      FINITE_CYCLIC_GROUP_CHARACTER_OF_ROOT) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "chw" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{chi | group_homomorphism (G,unit_group complex_ring) chi /\
           (!x:A. ~(x IN group_carrier G) ==> chi x = Cx(&0))} =
    IMAGE (chw:complex->A->complex) {w | w pow n = Cx(&1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `chi:A->complex` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `(chi:A->complex) a` THEN
      MP_TAC(ISPECL [`G:A group`; `a:A`; `chi:A->complex`]
        FINITE_CYCLIC_GROUP_CHARACTER_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pw")) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "chw" THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      REMOVE_THEN "pw" (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `w:complex`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "chw" THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w w'. w IN {w | w pow n = Cx(&1)} /\ w' IN {w | w pow n = Cx(&1)} /\
           (chw:complex->A->complex) w = chw w'
           ==> w = w'`
  (LABEL_TAC "inj") THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `a:A`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC HAS_SIZE_COMPLEX_ROOTS_UNITY THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`chw:complex->A->complex`; `\chi:A->complex. chi (x:A)`;
    `{w:complex | w pow n = Cx(&1)}`] VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_COMPLEX_ROOTS_UNITY THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN EXPAND_TAC "chw" THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `(d:A->num) x`] VSUM_COMPLEX_ROOTS_UNITY_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "dx" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REMOVE_THEN "cong" (MP_TAC o SPECL [`(d:A->num) x`; `0`]) THEN
  ASM_REWRITE_TAC[group_pow; CONG_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 1c. The characters of a group G that are trivial on a normal subgroup hs  *)
(* with finite cyclic quotient: the characters of the quotient composed with *)
(* the quotient map; so there are as many as the index, and their sum at x   *)
(* is the index if x is in hs and 0 otherwise.                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_CHARACTER_QUOTIENT_LIFT = prove
 (`!(G:A group) hs (psi:(A->bool)->complex).
        hs normal_subgroup_of G /\
        group_homomorphism (quotient_group G hs,unit_group complex_ring) psi
        ==> group_homomorphism (G,unit_group complex_ring)
              (\x. if x IN group_carrier G then psi(right_coset G hs x)
                   else Cx(&0)) /\
            (!x. x IN hs ==> psi(right_coset G hs x) = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_RIGHT_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [normal_subgroup_of]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(psi:(A->bool)->complex) o right_coset (G:A group) hs` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `quotient_group (G:A group) hs` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[o_THM]];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `right_coset G hs (x:A) = hs` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]; ALL_TAC] THEN
    UNDISCH_TAC
     `group_homomorphism
        (quotient_group (G:A group) hs,unit_group complex_ring) psi` THEN
    REWRITE_TAC[group_homomorphism] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID; UNIT_GROUP_COMPLEX_RING]]);;

let GROUP_CHARACTER_QUOTIENT_DESCENT = prove
 (`!(G:A group) hs (chi:A->complex).
        hs normal_subgroup_of G /\
        group_homomorphism (G,unit_group complex_ring) chi /\
        (!x. x IN hs ==> chi x = Cx(&1))
        ==> ?psi. group_homomorphism
                    (quotient_group G hs,unit_group complex_ring) psi /\
                  (!c. ~(c IN group_carrier(quotient_group G hs))
                       ==> psi c = Cx(&0)) /\
                  (!x. x IN group_carrier G
                       ==> psi(right_coset G hs x) = chi x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [normal_subgroup_of]) THEN
  MP_TAC(ISPECL
   [`G:A group`; `unit_group complex_ring`; `hs:A->bool`; `chi:A->complex`]
   QUOTIENT_GROUP_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM;
                UNIT_GROUP_COMPLEX_RING] THEN
    ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(A->bool)->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\c:A->bool. if c IN group_carrier(quotient_group (G:A group) hs)
                then (q:(A->bool)->complex) c else Cx(&0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `q:(A->bool)->complex` THEN ASM_SIMP_TAC[];
    SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `right_coset G hs (x:A) IN group_carrier(quotient_group G hs)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
      EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

let FINITE_CYCLIC_QUOTIENT_GROUP_CHARACTERS = prove
 (`!(G:A group) (hs:A->bool).
        hs normal_subgroup_of G /\
        FINITE(group_carrier(quotient_group G hs)) /\
        cyclic_group(quotient_group G hs)
        ==> {chi | group_homomorphism (G,unit_group complex_ring) chi /\
                   (!x. x IN hs ==> chi x = Cx(&1)) /\
                   (!x. ~(x IN group_carrier G) ==> chi x = Cx(&0))}
            HAS_SIZE CARD(group_carrier(quotient_group G hs)) /\
            (!x. x IN group_carrier G
                 ==> vsum {chi | group_homomorphism
                                   (G,unit_group complex_ring) chi /\
                                 (!x. x IN hs ==> chi x = Cx(&1)) /\
                                 (!x. ~(x IN group_carrier G)
                                      ==> chi x = Cx(&0))}
                          (\chi. chi x) =
                     if x IN hs
                     then Cx(&(CARD(group_carrier(quotient_group G hs))))
                     else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [normal_subgroup_of]) THEN
  MP_TAC(ISPEC `quotient_group (G:A group) hs`
    FINITE_CYCLIC_GROUP_CHARACTERS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = CARD(group_carrier(quotient_group (G:A group) hs))` THEN
  ABBREV_TAC
   `xq = {psi | group_homomorphism
                  (quotient_group (G:A group) hs,unit_group complex_ring)
                  psi /\
                (!c. ~(c IN group_carrier(quotient_group G hs))
                     ==> psi c = Cx(&0))}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "orth")) THEN
  ABBREV_TAC
   `lft = \(psi:(A->bool)->complex) (x:A).
              if x IN group_carrier G then psi(right_coset G hs x)
              else Cx(&0)` THEN
  SUBGOAL_THEN
   `{chi | group_homomorphism (G,unit_group complex_ring) chi /\
           (!x:A. x IN hs ==> chi x = Cx(&1)) /\
           (!x. ~(x IN group_carrier G) ==> chi x = Cx(&0))} =
    IMAGE (lft:((A->bool)->complex)->A->complex) xq`
  SUBST1_TAC THENL
   [EXPAND_TAC "xq" THEN EXPAND_TAC "lft" THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `chi:A->complex` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `hs:A->bool`; `chi:A->complex`]
        GROUP_CHARACTER_QUOTIENT_DESCENT) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `psi:(A->bool)->complex` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `psi:(A->bool)->complex`
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`G:A group`; `hs:A->bool`; `psi:(A->bool)->complex`]
        GROUP_CHARACTER_QUOTIENT_LIFT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
          ASM_SIMP_TAC[]];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!psi psi'. psi IN xq /\ psi' IN xq /\
               (lft:((A->bool)->complex)->A->complex) psi = lft psi'
               ==> psi = psi'`
  (LABEL_TAC "inj") THENL
   [EXPAND_TAC "xq" THEN EXPAND_TAC "lft" THEN
    REWRITE_TAC[IN_ELIM_THM; FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`psi:(A->bool)->complex`; `psi':(A->bool)->complex`] THEN
    STRIP_TAC THEN X_GEN_TAC `c:A->bool` THEN
    ASM_CASES_TAC `(c:A->bool) IN group_carrier(quotient_group G hs)` THENL
     [UNDISCH_TAC `(c:A->bool) IN group_carrier(quotient_group G hs)` THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`lft:((A->bool)->complex)->A->complex`; `\chi:A->complex. chi (x:A)`;
    `xq:((A->bool)->complex)->bool`] VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(xq:((A->bool)->complex)->bool) HAS_SIZE m` THEN
      SIMP_TAC[HAS_SIZE];
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN EXPAND_TAC "lft" THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "orth" (MP_TAC o SPEC `right_coset G hs (x:A)`) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `hs:A->bool`] (CONJUNCT1 QUOTIENT_GROUP)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `hs:A->bool`] QUOTIENT_GROUP_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `hs:A->bool`; `x:A`]
    RIGHT_COSET_EQ_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 1d. A function on a topological group that is invariant under right       *)
(* multiplication by an open subgroup is continuous, for any topology on the *)
(* target (FLT/twistedsum.ml has the case of real functions,                 *)
(* CONTINUOUS_MAP_OPEN_SUBGROUP_INVARIANT).                                  *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_OPEN_SUBGROUP_INVARIANT_GEN = prove
 (`!(G:A group) top (top':B topology) hs (f:A->B).
        topological_group G top /\ hs subgroup_of G /\ open_in top hs /\
        IMAGE f (group_carrier G) SUBSET topspace top' /\
        (!x y. x IN group_carrier G /\ y IN hs
               ==> f(group_mul G x y) = f x)
        ==> continuous_map (top,top') f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  ASM_REWRITE_TAC[continuous_map] THEN CONJ_TAC THENL
   [UNDISCH_TAC `IMAGE (f:A->B) (group_carrier G) SUBSET topspace top'` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  EXISTS_TAC `left_coset G (x:A) hs` THEN
  ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; IN_LEFT_COSET_SELF] THEN
  REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

(* ========================================================================= *)
(* PART 2. IDELES: the idele norm of a power, Hecke characters by clauses,   *)
(* the subgroup (principal ideles)(idelic norms) of a cyclic extension of    *)
(* prime degree and the characters of its quotient.                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 2a. General facts on ideles and Hecke characters.                         *)
(* HECKE_CHARACTER_PRINCIPAL_INVARIANT (a Hecke character is continuous and  *)
(* invariant under the principal ideles) is in FLT/cbd_orb_integrable.ml.    *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_POW = prove
 (`!(k:A ring) z n.
        number_field k /\ ring_unit (adele_ring k) z
        ==> idele_norm k (ring_pow (adele_ring k) z n) =
            idele_norm k z pow n`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `idele_norm k (ring_1(adele_ring (k:A ring))) = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `ring_1(adele_ring (k:A ring))`;
      `ring_1(adele_ring (k:A ring))`] IDELE_NORM_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1(adele_ring (k:A ring))`]
      IDELE_NORM_POS) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_LT_IMP_NZ) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; real_pow; IDELE_NORM_MUL; RING_UNIT_POW]);;

let PRINCIPAL_IDELES_UNIT = prove
 (`!(k:A ring) x.
        number_field k /\ x IN principal_ideles k
        ==> ring_unit (adele_ring k) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let HECKE_CHARACTER_CLAUSES = prove
 (`!(k:A ring) chi.
        hecke_character k chi <=>
        (!x. ring_unit (adele_ring k) x ==> ~(chi x = Cx(&0))) /\
        (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
               ==> chi(ring_mul (adele_ring k) x y) = chi x * chi y) /\
        (!x. x IN principal_ideles k ==> chi x = Cx(&1)) /\
        continuous_map (idele_topology k,euclidean) chi`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_character; GROUP_HOMOMORPHISM;
              UNIT_GROUP_COMPLEX_RING] THEN
  REWRITE_TAC[UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              GSYM CONJ_ASSOC]);;

let HECKE_CHARACTER_EQ = prove
 (`!(k:A ring) chi chi'.
        number_field k /\ hecke_character k chi /\
        (!z. ring_unit (adele_ring k) z ==> chi' z = chi z)
        ==> hecke_character k chi'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_character] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `chi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    X_GEN_TAC `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) x` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRINCIPAL_IDELES_UNIT]; ASM_SIMP_TAC[]];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `chi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM]]);;

let IDELIC_NORM_UNIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) y.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        ring_unit (adele_ring l) y
        ==> ring_unit (adele_ring k) (idelic_norm (k,l) h y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

let IDELIC_NORM_IMAGE_OPEN_SUBGROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        galois_extension (k,l) h
        ==> IMAGE (idelic_norm ((k:A ring),(l:B ring)) (h:A->B)) {y | ring_unit
          (adele_ring l) y} subgroup_of unit_group(adele_ring k) /\
            open_in (idele_topology k) (IMAGE (idelic_norm ((k:A ring),(l:B
              ring)) (h:A->B)) {y | ring_unit (adele_ring l) y})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1 UNIT_GROUP)] THEN
  ASM_SIMP_TAC[IDELIC_NORM_IMAGE_OPEN] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `unit_group(adele_ring (l:B ring))` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; CARRIER_SUBGROUP_OF]);;

(* The subgroup (principal ideles)(idelic norms): normal, open, it contains  *)
(* both factors. A twin of OPEN_IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE *)
(* of FLT/heckecharartin.ml, which is not in the closure of this file.       *)

let PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        galois_extension (k,l) h
        ==> group_setmul (unit_group(adele_ring (k:A ring))) (principal_ideles
          k) (IMAGE (idelic_norm (k,(l:B ring)) (h:A->B)) {y | ring_unit
          (adele_ring l) y}) normal_subgroup_of unit_group(adele_ring k) /\
            open_in (idele_topology k) (group_setmul (unit_group(adele_ring
              (k:A ring))) (principal_ideles k) (IMAGE (idelic_norm (k,(l:B
              ring)) (h:A->B)) {y | ring_unit (adele_ring l) y})) /\
            principal_ideles k SUBSET group_setmul (unit_group(adele_ring (k:A
              ring))) (principal_ideles k) (IMAGE (idelic_norm (k,(l:B ring))
              (h:A->B)) {y | ring_unit (adele_ring l) y}) /\
            IMAGE (idelic_norm ((k:A ring),(l:B ring)) (h:A->B)) {y | ring_unit
              (adele_ring l) y} SUBSET group_setmul (unit_group(adele_ring (k:A
              ring))) (principal_ideles k) (IMAGE (idelic_norm (k,(l:B ring))
              (h:A->B)) {y | ring_unit (adele_ring l) y})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_IMAGE_OPEN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ni = IMAGE (idelic_norm ((k:A ring),(l:B ring)) (h:A->B)) {y |
    ring_unit (adele_ring l) y}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `principal_ideles k subgroup_of unit_group(adele_ring (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul (unit_group(adele_ring (k:A ring))) (principal_ideles k) ni
    subgroup_of unit_group(adele_ring k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_SETMUL_NORMAL_SUBGROUP_LEFT THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
               GROUP_SETMUL_INC] THEN
  MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  MAP_EVERY EXISTS_TAC
   [`unit_group(adele_ring(k:A ring))`;
    `ni:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; IN_SUBGROUP_ID; GROUP_SETMUL_INC]);;

let IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) z.
        z IN group_setmul (unit_group(adele_ring (k:A ring))) (principal_ideles
          k) (IMAGE (idelic_norm (k,(l:B ring)) (h:A->B)) {y | ring_unit
          (adele_ring l) y}) <=>
        ?a y. a IN principal_ideles k /\ ring_unit (adele_ring l) y /\
              z = ring_mul (adele_ring k) a (idelic_norm (k,l) h y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_GROUP_SETMUL; IN_IMAGE; IN_ELIM_THM; UNIT_GROUP] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 2b. The setting cbd_cyclic_extension: its clauses in the forms that the   *)
(* theorems of the tree ask for; the scalars of k that are idelic norms are  *)
(* the norms of units of l (Hasse); the quotient of the ideles by            *)
(* (principal ideles)(idelic norms) is cyclic of order the degree.           *)
(* ------------------------------------------------------------------------- *)

let ORBX_CYCLIC_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
        cbd_cyclic_extension (k,l) h sg
        ==> number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
            galois_extension (k,l) h /\ prime(extension_degree (k,l) h) /\
            sg IN group_carrier(galois_group (k,l) h) /\
            (!f. f IN group_carrier(galois_group (k,l) h)
                 ==> ?n:int. f = group_zpow (galois_group (k,l) h) sg n) /\
            cyclic_group(galois_group (k,l) h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `sg:B->B`]
      CARRIER_SUBGROUP_GENERATED_BY_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV];
    REWRITE_TAC[CYCLIC_GROUP_ALT] THEN EXISTS_TAC `sg:B->B` THEN
    ASM_REWRITE_TAC[]]);;

let ORBX_IDELIC_NORM_SCALARS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) a.
        cbd_cyclic_extension (k,l) h sg
        ==> (ring_unit k a /\ adele_map k a IN IMAGE (idelic_norm ((k:A
          ring),(l:B ring)) (h:A->B)) {y | ring_unit (adele_ring l) y} <=>
             ?b. ring_unit l b /\ algebra_norm (k,l) h b = a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBX_CYCLIC_FACTS) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN
       `x:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
       STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC NUMBER_FIELD_HASSE_NORM_CYCLIC THEN
    MAP_EVERY EXISTS_TAC
     [`sg:B->B`;
      `x:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `b:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRA_NORM_UNIT_IMP THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `adele_map (l:B ring) b` THEN
      ASM_SIMP_TAC[IDELIC_NORM_ADELE_MAP; RING_UNIT_IN_CARRIER;
                   RING_UNIT_ADELE_MAP]]]);;

let ORBX_NORM_QUOTIENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
        cbd_cyclic_extension (k,l) h sg
        ==> FINITE(group_carrier
                    (quotient_group (unit_group(adele_ring k)) (group_setmul
                      (unit_group(adele_ring (k:A ring))) (principal_ideles k)
                      (IMAGE (idelic_norm (k,(l:B ring)) (h:A->B)) {y |
                      ring_unit (adele_ring l) y})))) /\
            CARD(group_carrier
                  (quotient_group (unit_group(adele_ring k)) (group_setmul
                    (unit_group(adele_ring (k:A ring))) (principal_ideles k)
                    (IMAGE (idelic_norm (k,(l:B ring)) (h:A->B)) {y | ring_unit
                    (adele_ring l) y})))) =
            extension_degree (k,l) h /\
            cyclic_group(quotient_group (unit_group(adele_ring k))
              (group_setmul (unit_group(adele_ring (k:A ring)))
              (principal_ideles k) (IMAGE (idelic_norm (k,(l:B ring)) (h:A->B))
              {y | ring_unit (adele_ring l) y})))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBX_CYCLIC_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELE_NORM_INDEX_CYCLIC) THEN
  ASM_REWRITE_TAC[CONJUNCT1 UNIT_GROUP; HAS_SIZE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN ASM_REWRITE_TAC[]);;

(* The characters of the ideles of k that are 1 on (principal ideles)        *)
(* (idelic norms), extended by zero off the ideles: there are [l:k] of       *)
(* them, their sum at an idele z is [l:k] or 0 as z is in the subgroup or    *)
(* not, and each is continuous (the subgroup is open).                       *)

let ORBX_NORM_QUOTIENT_CHARACTERS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
        cbd_cyclic_extension (k,l) h sg
        ==> {psi | group_homomorphism (unit_group(adele_ring (k:A
          ring)),unit_group complex_ring) psi /\ (!x. x IN group_setmul
          (unit_group(adele_ring k)) (principal_ideles k) (IMAGE (idelic_norm
          (k,(l:B ring)) (h:A->B)) {y | ring_unit (adele_ring l) y}) ==> psi x
          = Cx(&1)) /\ (!x. ~ring_unit (adele_ring k) x ==> psi x = Cx(&0))}
          HAS_SIZE extension_degree (k,l) h /\
            (!z. ring_unit (adele_ring k) z
                 ==> vsum ({psi | group_homomorphism (unit_group(adele_ring
                   (k:A ring)),unit_group complex_ring) psi /\ (!x. x IN
                   group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                   (IMAGE (idelic_norm (k,(l:B ring)) (h:A->B)) {y | ring_unit
                   (adele_ring l) y}) ==> psi x = Cx(&1)) /\ (!x. ~ring_unit
                   (adele_ring k) x ==> psi x = Cx(&0))}) (\psi. psi z) =
                     if z IN group_setmul (unit_group(adele_ring (k:A ring)))
                       (principal_ideles k) (IMAGE (idelic_norm (k,(l:B ring))
                       (h:A->B)) {y | ring_unit (adele_ring l) y})
                     then Cx(&(extension_degree (k,l) h)) else Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBX_CYCLIC_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBX_NORM_QUOTIENT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`;
    `group_setmul (unit_group(adele_ring (k:A ring))) (principal_ideles k)
      (IMAGE (idelic_norm (k,(l:B ring)) (h:A->B)) {y | ring_unit (adele_ring
      l) y})`]
   FINITE_CYCLIC_QUOTIENT_GROUP_CHARACTERS) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]);;

let ORBX_NORM_QUOTIENT_CHARACTER_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) psi.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        galois_extension (k,l) h /\
        group_homomorphism
          (unit_group(adele_ring k),unit_group complex_ring) psi /\
        (!x. x IN group_setmul (unit_group(adele_ring (k:A ring)))
          (principal_ideles k) (IMAGE (idelic_norm (k,(l:B ring)) (h:A->B)) {y
          | ring_unit (adele_ring l) y}) ==> psi x = Cx(&1))
        ==> (!x. ring_unit (adele_ring k) x ==> ~(psi x = Cx(&0))) /\
            (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
                   ==> psi(ring_mul (adele_ring k) x y) = psi x * psi y) /\
            (!x. x IN principal_ideles k ==> psi x = Cx(&1)) /\
            (!y. ring_unit (adele_ring l) y
                 ==> psi(idelic_norm (k,l) h y) = Cx(&1)) /\
            continuous_map (idele_topology k,euclidean) psi`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  REWRITE_TAC[UNIT_GROUP_COMPLEX_RING] THEN
  REWRITE_TAC[UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ABBREV_TAC `hs = group_setmul (unit_group(adele_ring (k:A ring)))
    (principal_ideles k) (IMAGE (idelic_norm (k,(l:B ring)) (h:A->B)) {y |
    ring_unit (adele_ring l) y})` THEN
  REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `(hs:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) subgroup_of
       unit_group(adele_ring (k:A ring))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(hs:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)
         normal_subgroup_of
        unit_group(adele_ring (k:A ring))` THEN
      SIMP_TAC[normal_subgroup_of];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_OPEN_SUBGROUP_INVARIANT_GEN THEN
    MAP_EVERY EXISTS_TAC
     [`unit_group(adele_ring (k:A ring))`;
      `hs:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`] THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; TOPSPACE_EUCLIDEAN; SUBSET_UNIV]
      THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `y:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) y` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[COMPLEX_MUL_RID]]]);;

(* ========================================================================= *)
(* PART 3. THE CHARACTERS OF k ABOVE A CHARACTER xil OF l.                   *)
(* "chi is above xil" is written out: hecke_character k chi /\ (!z.          *)
(* ring_unit (adele_ring l) z ==> chi(idelic_norm (k,l) h z) = xil z). The   *)
(* normalized characters above xil are those that are zero off the ideles;   *)
(* nothing in this part mentions cbd_norm_characters.                        *)
(* ========================================================================= *)

(* A normalized character above an invariant xil exists (the descent of the  *)
(* tree, cut off outside the ideles).                                        *)

let ORBX_ABOVE_EXISTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) xil.
        cbd_cyclic_extension (k,l) h sg /\ hecke_character l xil /\
        (!z. ring_unit (adele_ring (l:B ring)) z ==> xil(adele_transport (l,l)
          sg z) = xil z)
        ==> ?chi. hecke_character k chi /\
                  (!z. ~ring_unit (adele_ring k) z ==> chi z = Cx(&0)) /\
                  (!z. ring_unit (adele_ring l) z
                       ==> chi(idelic_norm (k,l) h z) = xil z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBX_CYCLIC_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `xil:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`]
   HECKE_CHARACTER_DESCENT_CYCLIC) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `chi:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
   STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
       if ring_unit (adele_ring (k:A ring)) z
       then (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z
       else Cx(&0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_CHARACTER_EQ THEN
    EXISTS_TAC
     `chi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[];
    X_GEN_TAC `z:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring (k:A ring)) (idelic_norm (k,l) (h:A->B) z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IDELIC_NORM_UNIT THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

(* Two characters above xil agree on (principal ideles)(idelic norms).       *)

let ORBX_ABOVE_EQ_ON_NORMS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) xil chi0 chi1 a y.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        hecke_character (k:A ring) chi0 /\ (!z. ring_unit (adele_ring (l:B
          ring)) z ==> chi0(idelic_norm (k,l) (h:A->B) z) = xil z) /\
        hecke_character (k:A ring) chi1 /\ (!z. ring_unit (adele_ring (l:B
          ring)) z ==> chi1(idelic_norm (k,l) (h:A->B) z) = xil z) /\
        a IN principal_ideles k /\ ring_unit (adele_ring l) y
        ==> chi0(ring_mul (adele_ring k) a (idelic_norm (k,l) h y)) =
            chi1(ring_mul (adele_ring k) a (idelic_norm (k,l) h y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HECKE_CHARACTER_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) a /\
    ring_unit (adele_ring k) (idelic_norm (k,l) (h:A->B) y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC PRINCIPAL_IDELES_UNIT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IDELIC_NORM_UNIT THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[]]);;

(* THE MAIN THEOREM OF THIS PART: for xil invariant under sg there are       *)
(* exactly [l:k] normalized characters above xil, and their sum at an idele  *)
(* z is [l:k] chi0 z if z is a principal idele times an idelic norm (chi0    *)
(* any character above xil) and 0 otherwise.                                 *)

let ORBX_XI_SUM_NORMALIZED = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) xil.
        cbd_cyclic_extension (k,l) h sg /\ hecke_character l xil /\
        (!z. ring_unit (adele_ring (l:B ring)) z ==> xil(adele_transport (l,l)
          sg z) = xil z)
        ==> {chi | hecke_character (k:A ring) chi /\ (!z. ~ring_unit
          (adele_ring k) z ==> chi z = Cx(&0)) /\ (!z. ring_unit (adele_ring
          (l:B ring)) z ==> chi(idelic_norm (k,l) (h:A->B) z) = xil z)}
            HAS_SIZE extension_degree (k,l) h /\
            !chi0 z.
                hecke_character (k:A ring) chi0 /\ (!z. ring_unit (adele_ring
                  (l:B ring)) z ==> chi0(idelic_norm (k,l) (h:A->B) z) = xil z)
                  /\
                ring_unit (adele_ring k) z
                ==> vsum ({chi | hecke_character (k:A ring) chi /\ (!z.
                  ~ring_unit (adele_ring k) z ==> chi z = Cx(&0)) /\ (!z.
                  ring_unit (adele_ring (l:B ring)) z ==> chi(idelic_norm (k,l)
                  (h:A->B) z) = xil z)})
                         (\chi. chi z) =
                    if ?a y. a IN principal_ideles (k:A ring) /\ ring_unit
                      (adele_ring (l:B ring)) y /\ z = ring_mul (adele_ring k)
                      a (idelic_norm (k,l) (h:A->B) y)
                    then Cx(&(extension_degree (k,l) h)) * chi0 z
                    else Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBX_CYCLIC_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `xil:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`]
   ORBX_ABOVE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `chi1:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
   STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi1:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
   HECKE_CHARACTER_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBX_NORM_QUOTIENT_CHARACTERS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE] THEN
  ABBREV_TAC `n = extension_degree (k:A ring,l:B ring) h` THEN
  ABBREV_TAC `hs = group_setmul (unit_group(adele_ring (k:A ring)))
    (principal_ideles k) (IMAGE (idelic_norm (k,(l:B ring)) (h:A->B)) {y |
    ring_unit (adele_ring l) y})` THEN
  ABBREV_TAC
   `ys = {psi | group_homomorphism
                  (unit_group(adele_ring (k:A ring)),unit_group complex_ring)
                  psi /\
                (!x. x IN (hs:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) ==>
                  psi x = Cx(&1)) /\
                (!x. ~ring_unit (adele_ring k) x ==> psi x = Cx(&0))}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "orth")) THEN
  ABBREV_TAC
   `mul1 = \(psi:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     (z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
              (chi1:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z *
                psi z` THEN
  SUBGOAL_THEN
   `{chi | hecke_character (k:A ring) chi /\ (!z. ~ring_unit (adele_ring k) z
     ==> chi z = Cx(&0)) /\ (!z. ring_unit (adele_ring (l:B ring)) z ==>
     chi(idelic_norm (k,l) (h:A->B) z) = xil z)} =
    IMAGE (mul1:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->((A->
      complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) ys`
  SUBST1_TAC THENL
   [EXPAND_TAC "ys" THEN EXPAND_TAC "mul1" THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN EQ_TAC
      THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
       HECKE_CHARACTER_CLAUSES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      EXISTS_TAC
       `\z:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
           if ring_unit (adele_ring (k:A ring)) z
           then (chi:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z /
             chi1 z
           else Cx(&0)` THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN
        X_GEN_TAC `z:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        COND_CASES_TAC THENL
         [ASM_SIMP_TAC[COMPLEX_DIV_LMUL];
          ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
        REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP_COMPLEX_RING] THEN
        REWRITE_TAC[UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [X_GEN_TAC `x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC
           THEN
          ASM_SIMP_TAC[COMPLEX_DIV_EQ_0];
          MAP_EVERY X_GEN_TAC
           [`x:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
            `y:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
          STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_MUL] THEN
          REWRITE_TAC[complex_div; COMPLEX_INV_MUL] THEN
          CONV_TAC COMPLEX_RING];
        X_GEN_TAC `x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        EXPAND_TAC "hs" THEN
        REWRITE_TAC[IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN
         `a:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
         (X_CHOOSE_THEN
           `y:((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
        SUBGOAL_THEN
         `ring_unit (adele_ring (k:A ring))
           (ring_mul (adele_ring k) a (idelic_norm (k,l) (h:A->B) y))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THENL
           [MATCH_MP_TAC PRINCIPAL_IDELES_UNIT THEN ASM_REWRITE_TAC[];
            MATCH_MP_TAC IDELIC_NORM_UNIT THEN ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`k:A ring`; `l:B ring`; `h:A->B`;
          `xil:((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
          `chi:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
          `chi1:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
          `a:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
          `y:((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
         ORBX_ABOVE_EQ_ON_NORMS) THEN
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC
         `w = ring_mul (adele_ring (k:A ring)) a
                (idelic_norm (k,l) (h:A->B) y)` THEN
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[COMPLEX_DIV_REFL];
        SIMP_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN
       `psi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`;
        `psi:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
       ORBX_NORM_QUOTIENT_CHARACTER_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[HECKE_CHARACTER_CLAUSES] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[COMPLEX_ENTIRE];
        MAP_EVERY X_GEN_TAC
         [`x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
          `y:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
        X_GEN_TAC `x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[COMPLEX_MUL_LID];
        MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
        ASM_REWRITE_TAC[ETA_AX];
        X_GEN_TAC `z:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
        X_GEN_TAC `z:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[COMPLEX_MUL_RID]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!psi psi'.
        psi IN ys /\ psi' IN ys /\
        (mul1:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->((A->
          complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) psi = mul1
          psi'
        ==> psi = psi'`
  (LABEL_TAC "inj") THENL
   [EXPAND_TAC "ys" THEN EXPAND_TAC "mul1" THEN
    REWRITE_TAC[IN_ELIM_THM; FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`psi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `psi':((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "eq"))) THEN
    X_GEN_TAC `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_CASES_TAC `ring_unit (adele_ring (k:A ring)) z` THENL
     [REMOVE_THEN "eq" (MP_TAC o SPEC `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
      REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL] THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ys:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `(ys:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool) HAS_SIZE
     n` THEN
    SIMP_TAC[HAS_SIZE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`chi0:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`mul1:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->((A->
     complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `\chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex. chi
      (z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
    `ys:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool`]
      VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN EXPAND_TAC "mul1" THEN
  MP_TAC(ISPECL
   [`(chi1:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z`;
    `\psi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex. psi
      (z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
    `ys:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool`]
      VSUM_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "orth" (MP_TAC o SPEC `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THENL
   [UNDISCH_TAC `(z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN hs` THEN
    EXPAND_TAC "hs" THEN
    REWRITE_TAC[IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
     (X_CHOOSE_THEN
       `y:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `xil:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
      `chi1:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `chi0:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `a:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `y:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
     ORBX_ABOVE_EQ_ON_NORMS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The statements ORB_XI_SUM and ORB_FINITE_XI with the normalized set       *)
(* written out in the place of cbd_norm_characters (k,l) h xil (the          *)
(* body of the definition), and                                              *)
(* the form for any set xs that contains exactly one representative of each  *)
(* character above xil modulo equality on the ideles.                        *)
(* ------------------------------------------------------------------------- *)

let ORB_XI_SUM_ALT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) xil.
   cbd_cyclic_extension (k,l) h sg /\ hecke_character l xil /\
   (!z. ring_unit (adele_ring l) z ==> xil(adele_transport (l,l) sg z) = xil z)
   ==> ({chi | hecke_character k chi /\ (!z. ~ring_unit (adele_ring k) z ==>
     chi z = Cx(&0)) /\ (!z. ring_unit (adele_ring l) z ==> chi(idelic_norm
     (k,l) h z) = xil z)}) HAS_SIZE extension_degree(k,l) h /\
       !chi0 z. chi0 IN ({chi | hecke_character k chi /\ (!z. ~ring_unit
         (adele_ring k) z ==> chi z = Cx(&0)) /\ (!z. ring_unit (adele_ring l)
         z ==> chi(idelic_norm (k,l) h z) = xil z)}) /\
                ring_unit (adele_ring k) z
                ==> vsum (({chi | hecke_character k chi /\ (!z. ~ring_unit
                  (adele_ring k) z ==> chi z = Cx(&0)) /\ (!z. ring_unit
                  (adele_ring l) z ==> chi(idelic_norm (k,l) h z) = xil z)}))
                  (\chi. chi z) =
                    if ?a y. a IN principal_ideles k /\ ring_unit (adele_ring
                      l) y /\
                             z = ring_mul (adele_ring k) a (idelic_norm (k,l) h
                               y)
                    then Cx(&(extension_degree(k,l) h)) * chi0 z else Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ORBX_XI_SUM_NORMALIZED) THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));;

let ORB_FINITE_XI_ALT = prove
 (`!(k:A ring) (l:B ring) h sg xil.
     cbd_cyclic_extension (k,l) h sg /\ hecke_character l xil
     ==> FINITE(({chi | hecke_character k chi /\ (!z. ~ring_unit (adele_ring k)
       z ==> chi z = Cx(&0)) /\ (!z. ring_unit (adele_ring l) z ==>
       chi(idelic_norm (k,l) h z) = xil z)}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `{chi | hecke_character (k:A ring) chi /\ (!z. ~ring_unit (adele_ring k) z
     ==> chi z = Cx(&0)) /\ (!z. ring_unit (adele_ring (l:B ring)) z ==>
     chi(idelic_norm (k,l) (h:A->B) z) = xil z)} = {}` THEN
  ASM_REWRITE_TAC[FINITE_EMPTY] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN
    `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` MP_TAC o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `xil:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`]
   ORBX_XI_SUM_NORMALIZED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBX_CYCLIC_FACTS) THEN
    X_GEN_TAC `z:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring l) (adele_transport (l:B ring,l) sg z)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
        IDELE_GALOIS_ACTION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `(chi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
      (idelic_norm (k:A ring,l:B ring) h z)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
        `z:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
       IDELIC_NORM_GALOIS_CONJUGATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN SIMP_TAC[HAS_SIZE]]);;

let ORBX_XI_SUM_REPRESENTATIVES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) xil xs.
        cbd_cyclic_extension (k,l) h sg /\ hecke_character l xil /\
        (!z. ring_unit (adele_ring (l:B ring)) z ==> xil(adele_transport (l,l)
          sg z) = xil z) /\
        (!chi. chi IN xs
               ==> hecke_character (k:A ring) chi /\ (!z. ring_unit (adele_ring
                 (l:B ring)) z ==> chi(idelic_norm (k,l) (h:A->B) z) = xil z))
                 /\
        (!chi. hecke_character (k:A ring) chi /\ (!z. ring_unit (adele_ring
          (l:B ring)) z ==> chi(idelic_norm (k,l) (h:A->B) z) = xil z)
               ==> ?!chi'. chi' IN xs /\
                           !z. ring_unit (adele_ring k) z
                               ==> chi' z = chi z)
        ==> xs HAS_SIZE extension_degree (k,l) h /\
            !chi0 z.
                hecke_character (k:A ring) chi0 /\ (!z. ring_unit (adele_ring
                  (l:B ring)) z ==> chi0(idelic_norm (k,l) (h:A->B) z) = xil z)
                  /\
                ring_unit (adele_ring k) z
                ==> vsum xs (\chi. chi z) =
                    if ?a y. a IN principal_ideles (k:A ring) /\ ring_unit
                      (adele_ring (l:B ring)) y /\ z = ring_mul (adele_ring k)
                      a (idelic_norm (k,l) (h:A->B) y)
                    then Cx(&(extension_degree (k,l) h)) * chi0 z
                    else Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "mem") (LABEL_TAC "rep"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBX_CYCLIC_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `xil:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`]
   ORBX_XI_SUM_NORMALIZED) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `nz = \(chi:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     (z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
            if ring_unit (adele_ring (k:A ring)) z then chi z else Cx(&0)` THEN
  SUBGOAL_THEN
   `{chi | hecke_character (k:A ring) chi /\ (!z. ~ring_unit (adele_ring k) z
     ==> chi z = Cx(&0)) /\ (!z. ring_unit (adele_ring (l:B ring)) z ==>
     chi(idelic_norm (k,l) (h:A->B) z) = xil z)} =
    IMAGE (nz:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->((A->
      complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) xs`
  SUBST1_TAC THENL
   [EXPAND_TAC "nz" THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN EQ_TAC
      THENL
     [STRIP_TAC THEN
      REMOVE_THEN "rep" (MP_TAC o SPEC
        `chi:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`) THEN
      ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `chi':((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
        STRIP_TAC THEN
      ASM_REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN
       `chi':((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      REMOVE_THEN "mem" (MP_TAC o SPEC
        `chi':((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HECKE_CHARACTER_EQ THEN
        EXISTS_TAC
         `chi':((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
        ASM_SIMP_TAC[];
        SIMP_TAC[];
        X_GEN_TAC `z:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_unit (adele_ring (k:A ring)) (idelic_norm (k,l) (h:A->B) z)`
        ASSUME_TAC THENL
         [MATCH_MP_TAC IDELIC_NORM_UNIT THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[]]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c c'. c IN xs /\ c' IN xs /\
           (nz:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->((A->
             complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) c = nz
             c'
           ==> c = c'`
  (LABEL_TAC "inj") THENL
   [EXPAND_TAC "nz" THEN
    MAP_EVERY X_GEN_TAC
     [`c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `c':((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "eq" o REWRITE_RULE[] o
      GEN_REWRITE_RULE I [FUN_EQ_THM]))) THEN
    REMOVE_THEN "mem" (MP_TAC o SPEC
      `c:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "rep" (MP_TAC o SPEC
      `c:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `c':((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] o
        CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
    REMOVE_THEN "eq" (MP_TAC o SPEC `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "size") (LABEL_TAC "sum")) THEN
  SUBGOAL_THEN `FINITE (xs:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool)`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`nz:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->((A->
       complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `xs:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool`]
        FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "size" MP_TAC THEN SIMP_TAC[HAS_SIZE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[HAS_SIZE] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`nz:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->((A->
       complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `xs:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool`]
        CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "size" MP_TAC THEN SIMP_TAC[HAS_SIZE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`chi0:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "sum" (MP_TAC o SPECL
   [`chi0:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`nz:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->((A->
     complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `\chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex. chi
      (z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
    `xs:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool`]
      VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN EXPAND_TAC "nz" THEN ASM_REWRITE_TAC[]);;

(* The normalized characters above xil are such a set of representatives.    *)

let ORBX_NORMALIZED_REPRESENTATIVES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) xil.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h
        ==> (!chi. chi IN {chi | hecke_character (k:A ring) chi /\ (!z.
          ~ring_unit (adele_ring k) z ==> chi z = Cx(&0)) /\ (!z. ring_unit
          (adele_ring (l:B ring)) z ==> chi(idelic_norm (k,l) (h:A->B) z) = xil
          z)}
                   ==> hecke_character (k:A ring) chi /\ (!z. ring_unit
                     (adele_ring (l:B ring)) z ==> chi(idelic_norm (k,l)
                     (h:A->B) z) = xil z)) /\
            (!chi. hecke_character (k:A ring) chi /\ (!z. ring_unit (adele_ring
              (l:B ring)) z ==> chi(idelic_norm (k,l) (h:A->B) z) = xil z)
                   ==> ?!chi'. chi' IN {chi | hecke_character (k:A ring) chi /\
                     (!z. ~ring_unit (adele_ring k) z ==> chi z = Cx(&0)) /\
                     (!z. ring_unit (adele_ring (l:B ring)) z ==>
                     chi(idelic_norm (k,l) (h:A->B) z) = xil z)} /\
                               !z. ring_unit (adele_ring k) z
                                   ==> chi' z = chi z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `chi:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN STRIP_TAC
    THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC
     `\z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
         if ring_unit (adele_ring (k:A ring)) z
         then (chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z
         else Cx(&0)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_CHARACTER_EQ THEN
      EXISTS_TAC
       `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
      ASM_SIMP_TAC[];
      SIMP_TAC[];
      X_GEN_TAC `z:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_unit (adele_ring (k:A ring)) (idelic_norm (k,l) (h:A->B) z)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC IDELIC_NORM_UNIT THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC
     [`c:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `c':((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_CASES_TAC `ring_unit (adele_ring (k:A ring)) z` THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* PART 4. THE STATEMENTS ORB_DATA, ORB_VOLUME (joinings of theorems of the  *)
(* tree), ORB_XI_MODULUS, ORB_XI_POSITIVE. The last two read                 *)
(* a member of cbd_norm_characters only through "hecke character above xil": *)
(* their proofs unfold the definition and strip. (The member is the variable *)
(* xi in the two statements; the proofs name it chi.)                        *)
(* ========================================================================= *)

let ORB_DATA = prove
 (`!(k:A ring).
     number_field k
     ==> ?alpha beta s0 nuz omega.
            cbd_measure_data k alpha beta s0 nuz omega`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[cbd_measure_data] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    EXISTS_IS_SLAB_FUNDAMENTAL_DOMAIN) THEN
  FIRST_ASSUM(X_CHOOSE_TAC
    `nuz0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space` o
    MATCH_MP EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `nuz0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`]
   EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let ORB_VOLUME = prove
 (`!(k:A ring) alpha beta s0 nuz omega.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega
     ==> &0 < cbd_central_volume k nuz omega alpha beta`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_measure_data; cbd_central_volume;
              is_slab_fundamental_domain] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `nuz:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `omega:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `alpha:real`; `beta:real`]
   EXISTS_IDELE_FUNDAMENTAL_DOMAIN_NORM_SQ_BAND_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vol0:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `&1`))) THEN
  REWRITE_TAC[REAL_LT_01; REAL_MUL_RID] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `measure_carrier (nuz:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space) =
    {x | ring_unit (adele_ring (k:A ring)) x}`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k)
        nuz` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `omega IN measure_sets (nuz:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `fundamental_domain (principal_ideles (k:A ring))
        (ring_mul (adele_ring k)) nuz omega` THEN
    SIMP_TAC[fundamental_domain];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN omega ==> ring_unit (adele_ring (k:A ring)) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `z IN measure_carrier (nuz:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)`
    MP_TAC THENL
     [REWRITE_TAC[measure_carrier; IN_UNIONS] THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `omega INTER {z | alpha <= idele_norm (k:A ring) z pow 2 /\
                     idele_norm k z pow 2 <= beta} =
    omega INTER {x | ring_unit (adele_ring k) x /\
                     alpha <= idele_norm k x pow 2 /\
                     idele_norm k x pow 2 <= beta}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let ORB_XI_MODULUS = prove
 (`!(k:A ring) (l:B ring) h sg xil md xi.
     cbd_cyclic_extension (k,l) h sg /\ hecke_character l xil /\
     has_modulus l xil md /\ xi IN cbd_norm_characters (k,l) h xil
     ==> has_modulus k xi md`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `xil:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`; `md:real`;
    `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
  REWRITE_TAC[cbd_norm_characters; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBX_CYCLIC_FACTS) THEN
  REWRITE_TAC[has_modulus] THEN
  X_GEN_TAC `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
  ABBREV_TAC `n = extension_degree (k:A ring,l:B ring) h` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   IDELIC_NORM_POW_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `x:((B->complex)->complex)#
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= idele_norm (k:A ring) z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[NORM_POS_LE; RPOW_POS_LE] THEN
  SUBGOAL_THEN
   `(chi:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z pow n =
    xil (x:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `hecke_character (k:A ring)
       (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)` THEN
    REWRITE_TAC[hecke_character] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`; `n:num`] o
     MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; UNIT_GROUP_POW;
                    COMPLEX_RING_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      (try fst(dest_const(rator(rator(rator(rhs(concl th)))))) = "ring_pow"
       with Failure _ -> false))) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_POW] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `x:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` o
    GEN_REWRITE_RULE I [has_modulus]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `idele_norm (l:B ring) x = idele_norm (k:A ring) z pow n`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `x:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
     IDELE_NORM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IDELE_NORM_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[RPOW_RPOW] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let ORB_XI_POSITIVE = prove
 (`!(k:A ring) (l:B ring) h sg xil xi.
     cbd_cyclic_extension (k,l) h sg /\ hecke_character l xil /\
     cbd_xi_positive l xil /\ real_infinite_places k = {} /\
     cbd_arch_kind (k,l) h /\ xi IN cbd_norm_characters (k,l) h xil
     ==> cbd_xi_positive k xi`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `xil:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
    `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
  REWRITE_TAC[cbd_norm_characters; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBX_CYCLIC_FACTS) THEN
  REWRITE_TAC[cbd_xi_positive] THEN
  X_GEN_TAC `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   IDELIC_NORM_FINITE_PART_ONE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `real_infinite_places (k:A ring) = {}` THEN
    REWRITE_TAC[real_infinite_places; IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM; idelic_norm; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`xa:(B->complex)->complex`;
    `xf:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_pair(lhs(concl th)))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SND]) THEN
  SUBGOAL_THEN
   `(infinite_idelic_norm (k:A ring,l:B ring) h xa,
     finite_idelic_norm (k,l) h xf) =
    idelic_norm (k,l) h
     (xa,ring_1(finite_adele_ring(ring_of_integers l)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[idelic_norm; FST; SND; PAIR_EQ] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      IDELIC_NORM_UNIT_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[adele_ring; PROD_RING; idelic_norm; FST; SND; PAIR_EQ] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (l:B ring))
     (xa,ring_1(finite_adele_ring(ring_of_integers l)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (adele_ring (l:B ring)) (xa,xf)` THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN SIMP_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(chi:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     (idelic_norm (k:A ring,l:B ring) h
       (xa,ring_1(finite_adele_ring(ring_of_integers l)))) =
    xil (xa,ring_1(finite_adele_ring(ring_of_integers l)))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [cbd_xi_positive]) THEN
  ASM_REWRITE_TAC[SND]);;

(* ========================================================================= *)
(* PART 5. THE SUM OF THE LOWER SIDES OVER THE CHARACTERS ABOVE xil.         *)
(* For a finite set xs of Hecke characters of k whose sum at an idele z is   *)
(* [l:k] chi0 z on (principal ideles)(idelic norms) and 0 elsewhere, the     *)
(* sum of the elliptic sides is the side of the sum                          *)
(* (ORB_ELLIPTIC_SIDE_CHARACTER_VSUM), the sum is the cut-off of [l:k]       *)
(* chi0, and the lower unfolding for the open subgroup of the idelic norms   *)
(* (ORB_UNFOLD_LOWER_OPEN) gives the sum over the classes modulo norms;      *)
(* the scalars of k in that subgroup are the norms of units of l (Hasse).    *)
(* ========================================================================= *)

(* The elliptic side reads its character at ideles only.                     *)

let ORBX_ELLIPTIC_SIDE_EQ = prove
 (`!(k:A ring) alpha beta s0 nuz omega chi chi' f.
        cbd_measure_data k alpha beta s0 nuz omega /\
        (!z. ring_unit (adele_ring k) z ==> chi' z = chi z)
        ==> cbd_elliptic_side k s0 nuz omega chi' f =
            cbd_elliptic_side k s0 nuz omega chi f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_measure_data; cbd_elliptic_side] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier (nuz:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space) =
    {x | ring_unit (adele_ring (k:A ring)) x}`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k)
        nuz` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `omega IN measure_sets (nuz:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `fundamental_domain (principal_ideles (k:A ring))
        (ring_mul (adele_ring k)) nuz omega` THEN
    SIMP_TAC[fundamental_domain];
    ALL_TAC] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:C measure_space) (f1:C->complex) f2.
        (!x. x IN measure_carrier m ==> f1 x = f2 x)
        ==> measure_integral m f1 = measure_integral m f2`) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
  X_GEN_TAC `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* An unordered sum with weights of absolute value at most 1 and a constant  *)
(* factor that is not 0.                                                     *)

let ORBX_USUM_SCALE = prove
 (`!(s:A->bool) (ga:A->complex) (wt:A->real) c.
        ~(c = Cx(&0)) /\ (!x. x IN s ==> abs(wt x) <= &1) /\
        family_summable s (\x. c * ga x)
        ==> family_summable s ga /\
            family_sum s (\x. Cx(wt x) * c * ga x) =
            c * family_sum s (\x. Cx(wt x) * ga x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `family_summable s (ga:A->complex)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`s:A->bool`; `\x:A. (c:complex) * (ga:A->complex) x`; `inv(c:complex)`]
     USUMMABLE_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                 ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `family_summable s (\x:A. Cx(wt x) * (ga:A->complex) x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC USUMMABLE_NORM_LE THEN
    MAP_EVERY EXISTS_TAC [`ga:A->complex`; `&1`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:A. Cx(wt x) * c * (ga:A->complex) x) =
    (\x. c * (\x. Cx(wt x) * ga x) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
  MATCH_MP_TAC USUMS_USUM THEN ASM_REWRITE_TAC[]);;

(* The theorem of this part. It uses ORB_ELLIPTIC_SIDE_CHARACTER_VSUM and    *)
(* ORB_UNFOLD_LOWER_OPEN.                                                    *)

let ORBX_LOWER_NORM_SUM_GEN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) alpha beta s0 nuz omega
    xil xs chi0 f rs ds.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data k alpha beta s0 nuz omega /\
        FINITE xs /\
        (!chi. chi IN xs ==> hecke_character k chi) /\
        hecke_character (k:A ring) chi0 /\ (!z. ring_unit (adele_ring (l:B
          ring)) z ==> chi0(idelic_norm (k,l) (h:A->B) z) = xil z) /\
        (!z. ring_unit (adele_ring k) z
             ==> vsum xs (\chi. chi z) =
                 if ?a y. a IN principal_ideles (k:A ring) /\ ring_unit
                   (adele_ring (l:B ring)) y /\ z = ring_mul (adele_ring k) a
                   (idelic_norm (k,l) (h:A->B) y)
                 then Cx(&(extension_degree (k,l) h)) * chi0 z
                 else Cx(&0)) /\
        continuous_map (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k),euclidean) (f) /\ (?c. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x.
          ~(x IN c) ==> (f) x = Cx(&0)) /\
        rs SUBSET gl2_elliptic_cell k /\
        (!c. c IN gl2_elliptic_cell (k:A ring) ==> ?!r. r IN rs /\ ?b p.
          ring_unit (l:B ring) b /\ p IN group_carrier(general_linear_group
          k:(A^2^2)group) /\ c = ring_matrix_mul k (ring_matrix_scalar k
          (algebra_norm (k,l) (h:A->B) b)) (ring_matrix_mul k (ring_matrix_mul
          k (group_inv (general_linear_group k:(A^2^2)group) (p)) (r)) (p))) /\
        (!r. r IN rs ==> ds r SUBSET det_norm_slab (k:A ring) alpha beta /\
          fundamental_domain (IMAGE (ring_matrix_map (adele_map k))
          (group_centralizer (general_linear_group k:(A^2^2)group) {r})) (\a x.
          ring_matrix_mul (adele_ring k) a x) (restrict_measure (@m.
          haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
          (det_norm_slab k alpha beta)) (ds r))
        ==> family_summable rs (\r. measure_integral (restrict_measure (@m.
          haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) (ds
          r)) (\x. measure_integral (restrict_measure nuz (IMAGE (idelic_norm
          (k,(l:B ring)) (h:A->B)) {y | ring_unit (adele_ring l) y})) (\z. chi0
          z * f(ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
          (group_inv (general_linear_group(adele_ring
          k):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) x)
          (ring_matrix_map (adele_map k) (r):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))
          (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
          (z)) (x)))))) /\
            vsum xs (\chi. cbd_elliptic_side k s0 nuz omega chi f) =
            Cx(&(extension_degree (k,l) h)) *
            family_sum rs
             (\r. Cx(if (ring_matrix_trace (k:A ring) (r) = ring_0 k /\ ?b.
               ring_unit (l:B ring) b /\ algebra_norm (k,l) (h:A->B) b =
               ring_neg k (ring_1 k)) then &1 / &2 else &1) *
                  measure_integral (restrict_measure (@m. haar_measure
                    (general_linear_group(adele_ring (k:A ring)))
                    (general_linear_topology (adele_ring k) (adele_topology k))
                    m) (ds r)) (\x. measure_integral (restrict_measure nuz
                    (IMAGE (idelic_norm (k,(l:B ring)) (h:A->B)) {y | ring_unit
                    (adele_ring l) y})) (\z. chi0 z * f(ring_matrix_mul
                    (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
                    (general_linear_group(adele_ring
                    k):((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->
                    bool))^2^2)group) x) (ring_matrix_map (adele_map k)
                    (r):((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))
                    (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                    (adele_ring k) (z)) (x))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
     (zip ["cyc"; "md"; "finxs"; "hecxs"; "hec0"; "nrm0"; "sumf"; "fcont";
           "fsupp"; "rsub"; "repn"; "dom"] (CONJUNCTS th))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o MATCH_MP ORBX_CYCLIC_FACTS) THEN
  ABBREV_TAC `n = extension_degree (k:A ring,l:B ring) h` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `ni = IMAGE (idelic_norm ((k:A ring),(l:B ring)) (h:A->B)) {y |
    ring_unit (adele_ring l) y}` THEN
  (* the idelic norms: an open subgroup *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_IMAGE_OPEN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the scalars of k in that subgroup *)
  MP_TAC(GEN `a:A` (ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `a:A`]
   ORBX_IDELIC_NORM_SCALARS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sc") THEN
  USE_THEN "sc" (MP_TAC o SPEC `ring_neg k (ring_1 (k:A ring))`) THEN
  SIMP_TAC[RING_UNIT_NEG; RING_UNIT_1] THEN DISCH_THEN(LABEL_TAC "neg1") THEN
  (* the sum of the characters as a cut-off *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hsin") THEN
  REMOVE_THEN "sumf" (fun th -> USE_THEN "hsin" (fun hs ->
    LABEL_TAC "sumf" (REWRITE_RULE[GSYM hs] th))) THEN
  REMOVE_THEN "hsin" (K ALL_TAC) THEN
  (* the character chi0: continuous, invariant under the principal ideles *)
  MP_TAC(ISPECL
   [`k:A ring`; `chi0:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
   HECKE_CHARACTER_PRINCIPAL_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c0cont") (LABEL_TAC "c0inv")) THEN
  (* the representatives in the form of the unfolding *)
  SUBGOAL_THEN
   `!c. c IN gl2_elliptic_cell (k:A ring) ==> ?!r. r IN rs /\ ?a p. ring_unit k
     a /\ adele_map k a IN ni /\ p IN group_carrier(general_linear_group
     k:(A^2^2)group) /\ c = ring_matrix_mul k (ring_matrix_scalar k (a))
     (ring_matrix_mul k (ring_matrix_mul k (group_inv (general_linear_group
     k:(A^2^2)group) (p)) (r)) (p))`
  (LABEL_TAC "repv") THENL
   [X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN
    REMOVE_THEN "repn" (MP_TAC o SPEC `c:A^2^2`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `p:A^2^2`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC
       [`algebra_norm (k:A ring,l:B ring) h b`; `p:A^2^2`] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "sc" (fun th -> REWRITE_TAC[th]) THEN
      EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `p:A^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          STRIP_ASSUME_TAC)))) THEN
      REMOVE_THEN "sc" (MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`b:B`; `p:A^2^2`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the lower term of a class as a function of the class *)
  ABBREV_TAC
   `lw = \(r:A^2^2). measure_integral (restrict_measure (@m. haar_measure
     (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
     (adele_ring k) (adele_topology k)) m) (ds r)) (\x. measure_integral
     (restrict_measure nuz ni) (\z. chi0 z * f(ring_matrix_mul (adele_ring k)
     (ring_matrix_mul (adele_ring k) (group_inv
     (general_linear_group(adele_ring k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) x)
     (ring_matrix_map (adele_map k) (r):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))) (ring_matrix_mul
     (adele_ring k) (ring_matrix_scalar (adele_ring k) (z)) (x)))))` THEN
  FIRST_ASSUM(LABEL_TAC "lw" o GEN `r:A^2^2` o
    CONV_RULE(LAND_CONV BETA_CONV) o C AP_THM `r:A^2^2` o
    check (fun th -> is_eq(concl th) && is_var(rhs(concl th)) &&
                     fst(dest_var(rhs(concl th))) = "lw")) THEN
  USE_THEN "lw" (fun th -> REWRITE_TAC[th]) THEN
  (* the sum of the sides is the side of the sum *)
  ORBX_ISPECL_TAC ["k"; "alpha"; "beta"; "s0"; "nuz"; "omega"; "xs"; "f"]
    ORB_ELLIPTIC_SIDE_CHARACTER_VSUM THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN DISCH_TAC
      THEN
    MATCH_MP_TAC HECKE_CHARACTER_PRINCIPAL_INVARIANT THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  (* the sum is the cut-off of [l:k] chi0 at ideles *)
  SUBGOAL_THEN
   `cbd_elliptic_side (k:A ring) s0 nuz omega
      (\z. vsum xs (\chi. chi z)) f =
    cbd_elliptic_side k s0 nuz omega
      (\z. if z IN group_setmul (unit_group(adele_ring k))
                     (principal_ideles k) ni
           then Cx(&n) * chi0 z else Cx(&0)) f`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ORBX_ELLIPTIC_SIDE_EQ THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the lower unfolding for the open subgroup of the idelic norms *)
  ABBREV_TAC
   `chin = \z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool). Cx(&n) *
     (chi0:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z` THEN
  SUBGOAL_THEN
   `continuous_map (idele_topology (k:A ring),euclidean)
      (chin:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) /\
    (!a z. a IN principal_ideles k /\ ring_unit (adele_ring k) z
           ==> chin(ring_mul (adele_ring k) a z) = chin z)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "chin" THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                      ETA_AX];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ORBX_ISPECL_TAC
   ["k"; "alpha"; "beta"; "s0"; "nuz"; "omega"; "chin"; "f"; "ni"; "rs";
    "ds"] ORB_UNFOLD_LOWER_OPEN THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "chin" THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  USE_THEN "lw" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "neg1" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`rs:A^2^2->bool`; `lw:A^2^2->complex`;
    `\r:A^2^2. if (ring_matrix_trace (k:A ring) (r) = ring_0 k /\ ?b. ring_unit
      (l:B ring) b /\ algebra_norm (k,l) (h:A->B) b = ring_neg k (ring_1 k))
      then &1 / &2 else &1`;
    `Cx(&n)`] ORBX_USUM_SCALE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ========================================================================= *)
(* PART 6. ORB_LOWER_NORM_SUM: the form for a set of representatives, and    *)
(* the statement with the normalized set written out.                        *)
(* ========================================================================= *)

let ORBX_LOWER_NORM_SUM_REPRESENTATIVES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) alpha beta s0 nuz omega
    xil xs chi0 f rs ds.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character l xil /\
        (!z. ring_unit (adele_ring (l:B ring)) z ==> xil(adele_transport (l,l)
          sg z) = xil z) /\
        (!chi. chi IN xs
               ==> hecke_character (k:A ring) chi /\ (!z. ring_unit (adele_ring
                 (l:B ring)) z ==> chi(idelic_norm (k,l) (h:A->B) z) = xil z))
                 /\
        (!chi. hecke_character (k:A ring) chi /\ (!z. ring_unit (adele_ring
          (l:B ring)) z ==> chi(idelic_norm (k,l) (h:A->B) z) = xil z)
               ==> ?!chi'. chi' IN xs /\
                           !z. ring_unit (adele_ring k) z
                               ==> chi' z = chi z) /\
        hecke_character (k:A ring) chi0 /\ (!z. ring_unit (adele_ring (l:B
          ring)) z ==> chi0(idelic_norm (k,l) (h:A->B) z) = xil z) /\
        continuous_map (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k),euclidean) (f) /\ (?c. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x.
          ~(x IN c) ==> (f) x = Cx(&0)) /\
        rs SUBSET gl2_elliptic_cell k /\
        (!c. c IN gl2_elliptic_cell (k:A ring) ==> ?!r. r IN rs /\ ?b p.
          ring_unit (l:B ring) b /\ p IN group_carrier(general_linear_group
          k:(A^2^2)group) /\ c = ring_matrix_mul k (ring_matrix_scalar k
          (algebra_norm (k,l) (h:A->B) b)) (ring_matrix_mul k (ring_matrix_mul
          k (group_inv (general_linear_group k:(A^2^2)group) (p)) (r)) (p))) /\
        (!r. r IN rs ==> ds r SUBSET det_norm_slab (k:A ring) alpha beta /\
          fundamental_domain (IMAGE (ring_matrix_map (adele_map k))
          (group_centralizer (general_linear_group k:(A^2^2)group) {r})) (\a x.
          ring_matrix_mul (adele_ring k) a x) (restrict_measure (@m.
          haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
          (det_norm_slab k alpha beta)) (ds r))
        ==> family_summable rs (\r. measure_integral (restrict_measure (@m.
          haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) (ds
          r)) (\x. measure_integral (restrict_measure nuz (IMAGE (idelic_norm
          (k,(l:B ring)) (h:A->B)) {y | ring_unit (adele_ring l) y})) (\z. chi0
          z * f(ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
          (group_inv (general_linear_group(adele_ring
          k):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) x)
          (ring_matrix_map (adele_map k) (r):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))
          (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
          (z)) (x)))))) /\
            vsum xs (\chi. cbd_elliptic_side k s0 nuz omega chi f) =
            Cx(&(extension_degree (k,l) h)) *
            family_sum rs
             (\r. Cx(if (ring_matrix_trace (k:A ring) (r) = ring_0 k /\ ?b.
               ring_unit (l:B ring) b /\ algebra_norm (k,l) (h:A->B) b =
               ring_neg k (ring_1 k)) then &1 / &2 else &1) *
                  measure_integral (restrict_measure (@m. haar_measure
                    (general_linear_group(adele_ring (k:A ring)))
                    (general_linear_topology (adele_ring k) (adele_topology k))
                    m) (ds r)) (\x. measure_integral (restrict_measure nuz
                    (IMAGE (idelic_norm (k,(l:B ring)) (h:A->B)) {y | ring_unit
                    (adele_ring l) y})) (\z. chi0 z * f(ring_matrix_mul
                    (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
                    (general_linear_group(adele_ring
                    k):((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->
                    bool))^2^2)group) x) (ring_matrix_map (adele_map k)
                    (r):((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))
                    (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                    (adele_ring k) (z)) (x))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
     (zip ["cyc"; "md"; "hecl"; "sginv"; "mem"; "rep"; "hec0"; "nrm0";
           "fcont"; "fsupp"; "rsub"; "repn"; "dom"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `xil:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
    `xs:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool`]
   ORBX_XI_SUM_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "size") (LABEL_TAC "sum")) THEN
  MATCH_MP_TAC ORBX_LOWER_NORM_SUM_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`sg:B->B`; `alpha:real`; `beta:real`;
    `xil:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "size" MP_TAC THEN SIMP_TAC[HAS_SIZE];
    X_GEN_TAC `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN DISCH_TAC
      THEN
    REMOVE_THEN "mem" (MP_TAC o SPEC `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
    USE_THEN "sum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ORB_LOWER_NORM_SUM_ALT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) alpha beta s0 nuz omega xil chi0 f
   rs ds.
   cbd_cyclic_extension (k,l) h sg /\ cbd_measure_data k alpha beta s0 nuz
     omega /\
   hecke_character l xil /\
   (!z. ring_unit (adele_ring l) z ==> xil(adele_transport (l,l) sg z) = xil z)
     /\
   chi0 IN ({chi | hecke_character k chi /\ (!z. ~ring_unit (adele_ring k) z
     ==> chi z = Cx(&0)) /\ (!z. ring_unit (adele_ring l) z ==> chi(idelic_norm
     (k,l) h z) = xil z)}) /\
   continuous_map (general_linear_topology (adele_ring k) (adele_topology
     k),euclidean) (f) /\
   (?c. compact_in (general_linear_topology (adele_ring k) (adele_topology k))
     c /\
        !x. ~(x IN c) ==> (f) x = Cx(&0)) /\
   rs SUBSET gl2_elliptic_cell k /\
   (!c. c IN gl2_elliptic_cell k
        ==> ?!r. r IN rs /\
                 ?b p. ring_unit l b /\ p IN group_carrier(general_linear_group
                   k:(A^2^2)group) /\
                       c = ring_matrix_mul k (ring_matrix_scalar k
                         (algebra_norm (k,l) h b)) (ring_matrix_mul k
                         (ring_matrix_mul k (group_inv (general_linear_group
                         k:(A^2^2)group) (p)) (r)) (p))) /\
   (!r. r IN rs ==> ds r SUBSET det_norm_slab k alpha beta /\
   fundamental_domain (IMAGE (ring_matrix_map (adele_map k)) (group_centralizer
     (general_linear_group k:(A^2^2)group) {r})) (\a x. ring_matrix_mul
     (adele_ring k) a x)
     (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
            (det_norm_slab k alpha beta)) (ds r))
   ==> family_summable rs
       (\r. measure_integral (restrict_measure (@m. haar_measure
     (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) (ds
            r))
     (\x. measure_integral (restrict_measure nuz (IMAGE (idelic_norm (k,l) h)
       {y | ring_unit (adele_ring l) y}))
            (\z. chi0 z * f(ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) (group_inv
                (general_linear_group(adele_ring
                k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2)group) x) (ring_matrix_map (adele_map k)
                (r):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2)))
              (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring
                k) (z)) (x)))))) /\
       vsum (({chi | hecke_character k chi /\ (!z. ~ring_unit (adele_ring k) z
         ==> chi z = Cx(&0)) /\ (!z. ring_unit (adele_ring l) z ==>
         chi(idelic_norm (k,l) h z) = xil z)}))
            (\chi. cbd_elliptic_side k s0 nuz omega chi f) =
       Cx(&(extension_degree(k,l) h)) *
       family_sum rs
        (\r. Cx(if (ring_matrix_trace k (r) = ring_0 k /\
      ?b. ring_unit l b /\ algebra_norm (k,l) h b = ring_neg k (ring_1 k)) then
        &1 / &2 else &1) *
             measure_integral (restrict_measure (@m. haar_measure
               (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) (ds
            r))
     (\x. measure_integral (restrict_measure nuz (IMAGE (idelic_norm (k,l) h)
       {y | ring_unit (adele_ring l) y}))
            (\z. chi0 z * f(ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) (group_inv
                (general_linear_group(adele_ring
                k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2)group) x) (ring_matrix_map (adele_map k)
                (r):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2)))
              (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring
                k) (z)) (x))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
     (zip ["cyc"; "md"; "hecl"; "sginv"; "c0in"; "fcont"; "fsupp"; "rsub";
           "repn"; "dom"] (CONJUNCTS th))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o MATCH_MP ORBX_CYCLIC_FACTS) THEN
  REMOVE_THEN "c0in" (STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `xil:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`]
   ORBX_NORMALIZED_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC ORBX_LOWER_NORM_SUM_REPRESENTATIVES THEN
  MAP_EVERY EXISTS_TAC
   [`sg:B->B`; `alpha:real`; `beta:real`;
    `xil:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* PART 7. THE THREE STATEMENTS FROM THE DEFINITION. Each of ORB_XI_SUM,     *)
(* ORB_FINITE_XI, ORB_LOWER_NORM_SUM follows from its _ALT form since        *)
(* cbd_norm_characters (k,l) h xil is the normalized set: that equation is   *)
(* the definition (stated once more as ORBX_NORM_CHARACTERS_REPAIRED below). *)
(* ========================================================================= *)

let ORB_XI_SUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) xil.
   cbd_cyclic_extension (k,l) h sg /\ hecke_character l xil /\
   (!z. ring_unit (adele_ring l) z ==> xil(adele_transport (l,l) sg z) = xil z)
   ==> cbd_norm_characters (k,l) h xil HAS_SIZE extension_degree(k,l) h /\
       !chi0 z. chi0 IN cbd_norm_characters (k,l) h xil /\
                ring_unit (adele_ring k) z
                ==> vsum (cbd_norm_characters (k,l) h xil) (\chi. chi z) =
                    if ?a y. a IN principal_ideles k /\ ring_unit (adele_ring
                      l) y /\
                             z = ring_mul (adele_ring k) a (idelic_norm (k,l) h
                               y)
                    then Cx(&(extension_degree(k,l) h)) * chi0 z else Cx(&0)`,
  MP_TAC cbd_norm_characters THEN
  DISCH_THEN(fun th -> PURE_REWRITE_TAC[th]) THEN
  ACCEPT_TAC ORB_XI_SUM_ALT);;

let ORB_FINITE_XI = prove
 (`!(k:A ring) (l:B ring) h sg xil.
     cbd_cyclic_extension (k,l) h sg /\ hecke_character l xil
     ==> FINITE(cbd_norm_characters (k,l) h xil)`,
  MP_TAC cbd_norm_characters THEN
  DISCH_THEN(fun th -> PURE_REWRITE_TAC[th]) THEN
  ACCEPT_TAC ORB_FINITE_XI_ALT);;

let ORB_LOWER_NORM_SUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) alpha beta s0 nuz omega xil
     chi0 f rs ds.
   cbd_cyclic_extension (k,l) h sg /\ cbd_measure_data k alpha beta s0 nuz
     omega /\
   hecke_character l xil /\
   (!z. ring_unit (adele_ring l) z ==> xil(adele_transport (l,l) sg z) = xil z)
     /\
   chi0 IN cbd_norm_characters (k,l) h xil /\
   continuous_map (general_linear_topology (adele_ring k) (adele_topology
     k),euclidean) (f) /\
   (?c. compact_in (general_linear_topology (adele_ring k) (adele_topology k))
     c /\
        !x. ~(x IN c) ==> (f) x = Cx(&0)) /\
   rs SUBSET gl2_elliptic_cell k /\
   (!c. c IN gl2_elliptic_cell k
        ==> ?!r. r IN rs /\
                 ?b p. ring_unit l b /\ p IN group_carrier(general_linear_group
                   k:(A^2^2)group) /\
                       c = ring_matrix_mul k (ring_matrix_scalar k
                         (algebra_norm (k,l) h b)) (ring_matrix_mul k
                         (ring_matrix_mul k (group_inv (general_linear_group
                         k:(A^2^2)group) (p)) (r)) (p))) /\
   (!r. r IN rs ==> ds r SUBSET det_norm_slab k alpha beta /\
   fundamental_domain (IMAGE (ring_matrix_map (adele_map k)) (group_centralizer
     (general_linear_group k:(A^2^2)group) {r})) (\a x. ring_matrix_mul
     (adele_ring k) a x)
     (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
            (det_norm_slab k alpha beta)) (ds r))
   ==> family_summable rs
       (\r. measure_integral (restrict_measure (@m. haar_measure
     (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) (ds
            r))
     (\x. measure_integral (restrict_measure nuz (IMAGE (idelic_norm (k,l) h)
       {y | ring_unit (adele_ring l) y}))
            (\z. chi0 z * f(ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) (group_inv
                (general_linear_group(adele_ring
                k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2)group) x) (ring_matrix_map (adele_map k)
                (r):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2)))
              (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring
                k) (z)) (x)))))) /\
       vsum (cbd_norm_characters (k,l) h xil)
            (\chi. cbd_elliptic_side k s0 nuz omega chi f) =
       Cx(&(extension_degree(k,l) h)) *
       family_sum rs
        (\r. Cx(if (ring_matrix_trace k (r) = ring_0 k /\
      ?b. ring_unit l b /\ algebra_norm (k,l) h b = ring_neg k (ring_1 k)) then
        &1 / &2 else &1) *
             measure_integral (restrict_measure (@m. haar_measure
               (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) (ds
            r))
     (\x. measure_integral (restrict_measure nuz (IMAGE (idelic_norm (k,l) h)
       {y | ring_unit (adele_ring l) y}))
            (\z. chi0 z * f(ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) (group_inv
                (general_linear_group(adele_ring
                k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2)group) x) (ring_matrix_map (adele_map k)
                (r):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2)))
              (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring
                k) (z)) (x))))))`,
  MP_TAC cbd_norm_characters THEN
  DISCH_THEN(fun th -> PURE_REWRITE_TAC[th]) THEN
  ACCEPT_TAC ORB_LOWER_NORM_SUM_ALT);;

the_interface := cbd_orb_characters_saved_interface;;
type_invention_error := cbd_orb_characters_saved_tie;;
