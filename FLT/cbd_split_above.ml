(* ========================================================================= *)
(* The two vocabularies for test functions over l (the Langlands-Tunnell     *)
(* theorem: cyclic base change for GL2 by a cuspidal simple trace formula).  *)
(*                                                                           *)
(* Setting: l over k an extension of number fields (h the inclusion), v a    *)
(* nonzero prime of the integers of k. The fibre ring completion_fibre (k,l) *)
(* h v is the product of the completions L_q of l at the primes q above v    *)
(* (prime_fibre (k,l) h v), and GL2 of it is the product of the groups       *)
(* GL2(L_q), as a topological group (COMPLETION_FIBRE_GL_PRODUCT).           *)
(* Test functions over l occur in two vocabularies: finite sums of pure      *)
(* tensors with SEMI-LOCAL components on GL2 of the fibre rings at the       *)
(* primes of a finite set s of primes of k (cbd_test_fn_above; the twisted   *)
(* trace formula and matching use it), and finite sums of pure tensors with  *)
(* LOCAL components on the groups GL2(L_q) at the primes q above s           *)
(* (cbd_test_fn at the field l).                                             *)
(*                                                                           *)
(* The four statements:                                                      *)
(*  LS_SEMILOCAL_TEST_FN_TENSOR  a tensor over the fibre of local test       *)
(*     functions (cbd_fibre_tensor) is a semi-local test function.           *)
(*  LS_SEMILOCAL_TEST_FN_SUM     a semi-local test function that is          *)
(*     invariant on both sides under the elements with components in open    *)
(*     subgroups uq q of the GL2(L_q) is a finite sum of tensors of local    *)
(*     test functions with the same invariance.                              *)
(*  LS_ABOVE_PURE                a unit factorization over the primes above  *)
(*     s is a semi-local factorization over s, with the tensors over the     *)
(*     fibres as components.                                                 *)
(*  LS_ABOVE                     for a level whose bad primes are the primes *)
(*     above a subset of s, the two classes of test functions agree.         *)
(*                                                                           *)
(* In the order of the file:                                                 *)
(*  1. General lemmas. Products over a union of disjoint finite sets;        *)
(*     double cosets u x u of a subgroup (classes of an equivalence          *)
(*     relation; open when u is open in a topological group; finitely many   *)
(*     meet a compact set); a function with compact support that is          *)
(*     invariant on both sides under an open subgroup is a finite sum of     *)
(*     multiples of indicators of double cosets                              *)
(*     (COMPACT_SUPPORT_BI_INVARIANT_VSUM_DOUBLE_COSETS); on a finite        *)
(*     product of topological groups, with a box of open subgroups, the      *)
(*     terms are pure tensors of locally constant functions with compact     *)
(*     support (PRODUCT_GROUP_BI_INVARIANT_VSUM_TENSORS: a double coset of   *)
(*     the box is the box of the double cosets); a pure tensor of locally    *)
(*     constant functions with compact supports is one                       *)
(*     (CPRODUCT_LOCALLY_CONSTANT_COMPACT_SUPPORT); pullback along a         *)
(*     homeomorphism (LOCALLY_CONSTANT_COMPACT_SUPPORT_PULLBACK).            *)
(*  2. The two statements on the fibre ring, by transport along the          *)
(*     component map of COMPLETION_FIBRE_GL_PRODUCT.                         *)
(*  3. LS_ABOVE_PURE: the clauses of is_semilocal_factorization from those   *)
(*     of is_unit_factorization. A prime of l outside the primes above s     *)
(*     lies above a prime of k outside s, and conversely                     *)
(*     (LSA_PRIME_BELOW, LSA_PRIME_FIBRE_UNIQUE); a finite adelic matrix is  *)
(*     semi-locally integral at v iff it is integral at the primes above v   *)
(*     (LSA_SEMILOCAL_INTEGRAL_IFF, from SEMILOCAL_INTEGRAL_SET_PRODUCT);    *)
(*     the product over the primes above s is the product over s of the      *)
(*     products over the fibres.                                             *)
(*  4. LS_ABOVE. From local to semi-local components: LS_ABOVE_PURE term by  *)
(*     term. From semi-local to local components, for one pure tensor ph =   *)
(*     pa * pf (LSA_FIN_FACTOR_TEST_FN, a statement over l alone): if pa is  *)
(*     not 0, the finite factor pf is invariant under the finite parts of    *)
(*     the level (LSA_FIN_INVARIANT), so its value at a matrix that is       *)
(*     integral outside the set S of the primes above s depends only on the  *)
(*     components at S (LSA_FIN_EQ), and it is 0 at the other matrices. As a *)
(*     function of the components at S it has compact support and is         *)
(*     invariant under the box of the local images of the level, which are   *)
(*     open subgroups; so it is a finite sum of tensors of local test        *)
(*     functions that are invariant under the local images, and each tensor  *)
(*     is the family of components of a pure test function with the          *)
(*     archimedean factor pa (STF_PURE_EXISTS_GEN). The                      *)
(*     semi-local components themselves are not used in this direction. The  *)
(*     sums over the terms are joined by VSUM_NUMSEG_LT_FAMILY_CLOSED. (For  *)
(*     s empty the tensor is pure in both vocabularies.)                     *)
(*                                                                           *)
(* COMPLETION_FIBRE_GL_PRODUCT and SEMILOCAL_INTEGRAL_SET_PRODUCT are        *)
(* theorems of FLT/splitfibre.ml. The names LSA_... are the                  *)
(* auxiliary lemmas of this file.                                            *)
(*                                                                           *)
(* Loading: after FLT/cbd_defs.ml, FLT/localhaar.ml (the                     *)
(* topological group GL2 of a completion and its integral subgroup),         *)
(* FLT/cbd_stf_testfn.ml (levels and their local images, finite adelic       *)
(* matrices with prescribed components, pure test functions with prescribed  *)
(* components), FLT/cbd_stf_doublecoset.ml (two general lemmas on            *)
(* cosets and double cosets), FLT/cbd_stf_convolution.ml and                 *)
(* FLT/splitfibre.ml. Numeral priorities are                                 *)
(* pinned for the text and the interface is restored at the end;             *)
(* type_invention_error is on for the text.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 38 theorems of this file are kept.  *)

let cbd_split_above_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
(* Test functions on GL2 of the adeles: the levels and their local images,   *)
(* elements of GL2 of the finite adeles with prescribed components,          *)
(* STF_PURE_EXISTS_GEN.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* Two general lemmas: the left cosets of an open subgroup that meet a       *)
(* compact set are finitely many                                             *)
(* (COMPACT_IN_TOPOLOGICAL_GROUP_FINITE_LEFT_COSETS), and membership in a    *)
(* double coset is invariant under the subgroup on either side               *)
(* (DOUBLE_COSET_MUL_INVARIANT).                                             *)
type_invention_error := false;;
needs "FLT/cbd_stf_doublecoset.ml";;
(* The parts of an adelic matrix (STFC_ADELE_PARTS) and finite sums of       *)
(* finite sums of members of a class of functions                            *)
(* (VSUM_NUMSEG_LT_FAMILY_CLOSED).                                           *)
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
(* A prime and the primes above it:                                          *)
(* COMPLETION_FIBRE_GL_PRODUCT, SEMILOCAL_INTEGRAL_SET_PRODUCT.              *)
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
type_invention_error := true;;

let cbd_split_above_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The instance at the terms tms of the assumption with the label lab, its   *)
(* antecedent proved by rewriting with the assumptions. (An instance of an   *)
(* assumption must not be rewritten with the assumptions as a whole: it      *)
(* would become T.)                                                          *)

let LSA_USE_TAC (lab:string) (tms:term list) =
  USE_THEN lab (fun th -> MP_TAC(SPECL tms th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

(* Types over the field l:B ring, for parsing only (removed at the end): an  *)
(* element of a completion, a finite adele (or an element of a fibre ring),  *)
(* an infinite adele, an adele.                                              *)

new_type_abbrev("lsa_lf",`:(num->B->bool)#(num->B->bool)->bool`);;
new_type_abbrev("lsa_fa",
 `:(B->bool)->(num->B->bool)#(num->B->bool)->bool`);;
new_type_abbrev("lsa_ia",`:(B->complex)->complex`);;
new_type_abbrev("lsa_ad",
 `:((B->complex)->complex)#
   ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;

(* ========================================================================= *)
(* Part 1. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A complex product over the union of a finite family of pairwise           *)
(* disjoint finite sets is the product of the products.                      *)
(* ------------------------------------------------------------------------- *)

let CPRODUCT_UNIONS_DISJOINT_FAMILY = prove
 (`!(f:A->B->bool) (c:B->complex) s.
        FINITE s /\ (!x. x IN s ==> FINITE(f x)) /\
        (!x y. x IN s /\ y IN s /\ ~(x = y) ==> DISJOINT (f x) (f y))
        ==> cproduct (UNIONS {f x | x IN s}) c =
            cproduct s (\x. cproduct (f x) c)`,
  GEN_TAC THEN GEN_TAC THEN GEN_REWRITE_TAC BINDER_CONV [IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[SIMPLE_IMAGE; IMAGE_CLAUSES; UNIONS_0; UNIONS_INSERT;
              CPRODUCT_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `t:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INSERT];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT]];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CPRODUCT_UNION THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT];
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_INSERT];
    REWRITE_TAC[SET_RULE
     `DISJOINT s (UNIONS (IMAGE (f:A->B->bool) t)) <=>
      !x. x IN t ==> DISJOINT s (f x)`] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A finite set is enumerated without repetition by an initial segment of    *)
(* the numbers.                                                              *)
(* ------------------------------------------------------------------------- *)

let FINITE_INDEX_UNIQUE_LT = prove
 (`!s:A->bool.
        FINITE s
        ==> ?m (e:num->A).
               (!j. j < m ==> e j IN s) /\
               (!x. x IN s ==> ?!j. j < m /\ e j = x)`,
  GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `CARD(s:A->bool)` THEN
  MATCH_MP_TAC HAS_SIZE_INDEX THEN ASM_REWRITE_TAC[HAS_SIZE]);;

(* ------------------------------------------------------------------------- *)
(* The double coset u x u of a subgroup u is group_setmul G (right_coset G   *)
(* u x) u, as in hecke_indicator. Double cosets are the classes of an        *)
(* equivalence relation: x is in its double coset, and the double coset of   *)
(* a member is the same double coset. A function that is invariant under u   *)
(* on both sides is constant on double cosets. (Membership in a double       *)
(* coset is invariant under u on either side: DOUBLE_COSET_MUL_INVARIANT     *)
(* of FLT/cbd_stf_doublecoset.ml.)                                           *)
(* ------------------------------------------------------------------------- *)

let DOUBLE_COSET_REFL = prove
 (`!G (u:A->bool) x.
        u subgroup_of G /\ x IN group_carrier G
        ==> x IN group_setmul G (right_coset G u x) u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_DOUBLE_COSET] THEN
  MAP_EVERY EXISTS_TAC [`group_id G:A`; `group_id G:A`] THEN
  ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID]);;

let DOUBLE_COSET_IN_CARRIER = prove
 (`!G (u:A->bool) x y.
        u subgroup_of G /\ x IN group_carrier G /\
        y IN group_setmul G (right_coset G u x) u
        ==> y IN group_carrier G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_DOUBLE_COSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN ASM SET_TAC[]);;

let DOUBLE_COSET_EQ = prove
 (`!G (u:A->bool) x y.
        u subgroup_of G /\ x IN group_carrier G /\
        y IN group_setmul G (right_coset G u x) u
        ==> group_setmul G (right_coset G u y) u =
            group_setmul G (right_coset G u x) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_DOUBLE_COSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  REWRITE_TAC[EXTENSION; IN_DOUBLE_COSET] THEN X_GEN_TAC `z:A` THEN
  EQ_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `d:A`] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`group_mul G c a:A`; `group_mul G b d:A`] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G (a:A) b c d x.
        a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G /\
        x IN group_carrier G
        ==> group_mul G (group_mul G c (group_mul G (group_mul G a x) b)) d =
            group_mul G (group_mul G (group_mul G c a) x)
                        (group_mul G b d)`) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY EXISTS_TAC
     [`group_mul G c (group_inv G a):A`;
      `group_mul G (group_inv G b) d:A`] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G (a:A) b c d x.
        a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G /\
        x IN group_carrier G
        ==> group_mul G (group_mul G c x) d =
            group_mul G
              (group_mul G (group_mul G c (group_inv G a))
                           (group_mul G (group_mul G a x) b))
              (group_mul G (group_inv G b) d)`) THEN
    ASM_SIMP_TAC[]]);;

let BI_INVARIANT_DOUBLE_COSET_CONSTANT = prove
 (`!G (u:A->bool) (f:A->B) x y.
        u subgroup_of G /\
        (!x y z. x IN group_carrier G /\ y IN u /\ z IN u
                 ==> f(group_mul G y (group_mul G x z)) = f x) /\
        x IN group_carrier G /\
        y IN group_setmul G (right_coset G u x) u
        ==> f y = f x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_DOUBLE_COSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G a x) b:A = group_mul G a (group_mul G x b)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    ASM SET_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In a topological group the double cosets of an open subgroup are open     *)
(* (unions of left cosets), and only finitely many of them meet a compact    *)
(* set: if every x with P x lies in a compact set, the double cosets of      *)
(* these x are finitely many (the double coset of x is u times the left      *)
(* coset x u, and the left cosets that meet a compact set are finitely many: *)
(* COMPACT_IN_TOPOLOGICAL_GROUP_FINITE_LEFT_COSETS of                        *)
(* FLT/cbd_stf_doublecoset.ml).                                              *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_DOUBLE_COSET = prove
 (`!G (top:A topology) u x.
        topological_group G top /\ u subgroup_of G /\ open_in top u /\
        x IN group_carrier G
        ==> open_in top (group_setmul G (right_coset G u x) u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `group_setmul G (right_coset G u (x:A)) u =
    UNIONS {left_coset G a u | a | a IN right_coset G u x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; left_coset;
                IN_GROUP_SETMUL; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `a:A`; `u:A->bool`]
    OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `x:A`] RIGHT_COSET) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let FINITE_DOUBLE_COSETS_COMPACT_SUPPORT = prove
 (`!G (top:A topology) u c P.
        topological_group G top /\ u subgroup_of G /\ open_in top u /\
        compact_in top c /\
        (!x. x IN group_carrier G /\ P x ==> x IN c)
        ==> FINITE {group_setmul G (right_coset G u x) u | x |
                    x IN group_carrier G /\ P x}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\t:A->bool. group_setmul G u t)
          {left_coset G x u | x IN c}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN
    MATCH_MP_TAC COMPACT_IN_TOPOLOGICAL_GROUP_FINITE_LEFT_COSETS THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:A` THEN
  STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `left_coset G (x:A) u` THEN CONJ_TAC THENL
   [REWRITE_TAC[right_coset; left_coset] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_SETMUL_ASSOC THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SING_SUBSET];
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:A` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A complex function on a topological group that vanishes off a compact set *)
(* and is invariant on both sides under an open subgroup u is a finite sum   *)
(* of multiples of indicators of double cosets of u: f is the sum over j < m *)
(* of f(r j) on the double coset of r j, with f(r j) not 0. (The double      *)
(* cosets on which f is not 0 are finitely many; r picks one point in each.) *)
(* ------------------------------------------------------------------------- *)

let COMPACT_SUPPORT_BI_INVARIANT_VSUM_DOUBLE_COSETS = prove
 (`!G (top:A topology) u c (f:A->complex).
        topological_group G top /\ u subgroup_of G /\ open_in top u /\
        compact_in top c /\
        (!x. x IN group_carrier G /\ ~(x IN c) ==> f x = Cx(&0)) /\
        (!x y z. x IN group_carrier G /\ y IN u /\ z IN u
                 ==> f(group_mul G y (group_mul G x z)) = f x)
        ==> ?m (r:num->A).
               (!j. j < m
                    ==> r j IN group_carrier G /\ ~(f(r j) = Cx(&0))) /\
               (!x. x IN group_carrier G
                    ==> f x =
                        vsum {j | j < m}
                             (\j. if x IN group_setmul G
                                            (right_coset G u (r j)) u
                                  then f(r j) else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "supp") (LABEL_TAC "inv")))))) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:A->bool`; `c:A->bool`;
                 `\x:A. ~((f:A->complex) x = Cx(&0))`]
    FINITE_DOUBLE_COSETS_COMPACT_SUPPORT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((f:A->complex) x = Cx(&0))` THEN REWRITE_TAC[] THEN
    USE_THEN "supp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_INDEX_UNIQUE_LT) THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `e:num->A->bool`
   (CONJUNCTS_THEN2
     (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
     (LABEL_TAC "euniq")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->A` (LABEL_TAC "r")) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `r:num->A`] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    LSA_USE_TAC "r" [`j:num`] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(f:A->complex) x = Cx(&0)` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    LSA_USE_TAC "r" [`j:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `f:A->complex`;
                   `(r:num->A) j`; `x:A`]
      BI_INVARIANT_DOUBLE_COSET_CONSTANT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0];
    ALL_TAC] THEN
  LSA_USE_TAC "euniq" [`x:A`] THEN REWRITE_TAC[EXISTS_UNIQUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:num`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "u0"))) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {j:num | j < m} (\j. if j = j0 then (f:A->complex) x else vec 0)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j:num = j0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    LSA_USE_TAC "r" [`j0:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:A) IN group_setmul G (right_coset G u ((r:num->A) j0)) u`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_setmul G (right_coset G u ((r:num->A) j0)) u =
        group_setmul G (right_coset G u (x:A)) u`
      SUBST1_TAC THENL
       [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(e:num->A->bool) j0` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        MATCH_MP_TAC DOUBLE_COSET_REFL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `f:A->complex`;
                   `(r:num->A) j0`; `x:A`]
      BI_INVARIANT_DOUBLE_COSET_CONSTANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `~((x:A) IN group_setmul G (right_coset G u ((r:num->A) j)) u)`
     (fun th -> REWRITE_TAC[th; COMPLEX_VEC_0]) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(j:num = j0)` THEN REWRITE_TAC[] THEN
    USE_THEN "u0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    LSA_USE_TAC "r" [`j:num`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC DOUBLE_COSET_EQ THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* On a finite product of spaces the pure tensor of locally constant complex *)
(* functions with compact supports is locally constant (constant on a box of *)
(* neighbourhoods) and vanishes off a compact set (the box of the supports). *)
(* ------------------------------------------------------------------------- *)

let CPRODUCT_LOCALLY_CONSTANT_COMPACT_SUPPORT = prove
 (`!(k:K->bool) (top:K->A topology) (f:K->A->complex).
        FINITE k /\
        (!i. i IN k
             ==> (!x. x IN topspace(top i)
                      ==> ?v. open_in (top i) v /\ x IN v /\
                              !y. y IN v ==> f i y = f i x) /\
                 (?c. compact_in (top i) c /\
                      !x. x IN topspace(top i) /\ ~(x IN c)
                          ==> f i x = Cx(&0)))
        ==> (!x. x IN topspace(product_topology k top)
                 ==> ?v. open_in (product_topology k top) v /\ x IN v /\
                         !y. y IN v
                             ==> cproduct k (\i. f i (y i)) =
                                 cproduct k (\i. f i (x i))) /\
            (?c. compact_in (product_topology k top) c /\
                 !x. x IN topspace(product_topology k top) /\ ~(x IN c)
                     ==> cproduct k (\i. f i (x i)) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loc")) THEN
  REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT; o_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:K->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xin")) THEN
    SUBGOAL_THEN
     `?vq:K->A->bool.
        !i. i IN k
            ==> open_in (top i) (vq i) /\ x i IN vq i /\
                !y. y IN vq i ==> (f:K->A->complex) i y = f i (x i)`
    (X_CHOOSE_THEN `vq:K->A->bool` (LABEL_TAC "vv")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      LSA_USE_TAC "loc" [`i:K`] THEN
      DISCH_THEN(MP_TAC o SPEC `(x:K->A) i` o CONJUNCT1) THEN
      ANTS_TAC THENL
       [USE_THEN "xin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    EXISTS_TAC `cartesian_product k (vq:K->A->bool)` THEN
    REWRITE_TAC[OPEN_IN_CARTESIAN_PRODUCT_GEN; IN_CARTESIAN_PRODUCT] THEN
    CONJ_TAC THENL
     [DISJ2_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `k:K->bool` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SET_TAC[]];
        X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        LSA_USE_TAC "vv" [`i:K`] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      LSA_USE_TAC "vv" [`i:K`] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
      ALL_TAC] THEN
    X_GEN_TAC `y:K->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yin")) THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    LSA_USE_TAC "vv" [`i:K`] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "yin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?cq:K->A->bool.
      !i. i IN k
          ==> compact_in (top i) (cq i) /\
              !x. x IN topspace(top i) /\ ~(x IN cq i)
                  ==> (f:K->A->complex) i x = Cx(&0)`
  (X_CHOOSE_THEN `cq:K->A->bool` (LABEL_TAC "cc")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    LSA_USE_TAC "loc" [`i:K`] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  EXISTS_TAC `cartesian_product k (cq:K->A->bool)` THEN
  REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    LSA_USE_TAC "cc" [`i:K`] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  X_GEN_TAC `x:K->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xin")) MP_TAC) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(MESON[CPRODUCT_EQ_0]
   `FINITE s /\ (?x:K. x IN s /\ f x = Cx(&0))
    ==> cproduct s f = Cx(&0)`) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN EXISTS_TAC `i:K` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  LSA_USE_TAC "cc" [`i:K`] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  CONJ_TAC THENL
   [USE_THEN "xin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The function that is w on a double coset of an open subgroup u of a       *)
(* topological group and 0 elsewhere is locally constant and invariant under *)
(* u on both sides (DOUBLE_COSET_MUL_INVARIANT).                             *)
(* ------------------------------------------------------------------------- *)

let DOUBLE_COSET_INDICATOR_LOCALLY_CONSTANT = prove
 (`!G (top:A topology) u r (w:complex).
        topological_group G top /\ u subgroup_of G /\ open_in top u /\
        r IN group_carrier G
        ==> (!x. x IN topspace top
                 ==> ?v. open_in top v /\ x IN v /\
                         !y. y IN v
                             ==> (if y IN group_setmul G (right_coset G u r) u
                                  then w else Cx(&0)) =
                                 (if x IN group_setmul G (right_coset G u r) u
                                  then w else Cx(&0))) /\
            (!x y z. x IN group_carrier G /\ y IN u /\ z IN u
                     ==> (if group_mul G y (group_mul G x z) IN
                             group_setmul G (right_coset G u r) u
                          then w else Cx(&0)) =
                         (if x IN group_setmul G (right_coset G u r) u
                          then w else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` SUBST1_TAC THENL
   [UNDISCH_TAC `topological_group (G:A group) top` THEN
    SIMP_TAC[topological_group];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:A) IN group_setmul G (right_coset G u r) u` THENL
     [EXISTS_TAC `group_setmul G (right_coset G u (r:A)) u` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_DOUBLE_COSET THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `y:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[]];
      EXISTS_TAC `group_setmul G (right_coset G u (x:A)) u` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_DOUBLE_COSET THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC DOUBLE_COSET_REFL THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `y:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `~((y:A) IN group_setmul G (right_coset G u r) u)`
         (fun th -> REWRITE_TAC[th]) THEN
        DISCH_TAC THEN
        UNDISCH_TAC `~((x:A) IN group_setmul G (right_coset G u r) u)` THEN
        REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r:A`; `y:A`]
          DOUBLE_COSET_EQ) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `x:A`; `y:A`]
          DOUBLE_COSET_EQ) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC DOUBLE_COSET_REFL THEN ASM_REWRITE_TAC[]]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r:A`; `group_mul G (x:A) z`;
                   `y:A`] DOUBLE_COSET_MUL_INVARIANT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r:A`; `x:A`; `z:A`]
      DOUBLE_COSET_MUL_INVARIANT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REFL_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* In a product of groups, if f vanishes off a set c and is invariant on     *)
(* both sides under a box of subgroups, and f r is not 0, then the i-th      *)
(* component of the double coset of r lies in the i-th projection of c: an   *)
(* element y of that component is the component of the point that is y at i  *)
(* and r elsewhere, which lies in the double coset of r, so f is not 0       *)
(* there.                                                                    *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_GROUP_DOUBLE_COSET_COMPONENT_SUPPORT = prove
 (`!(k:K->bool) (G:K->A group) (u:K->A->bool) c (f:(K->A)->complex)
    (r:K->A) i.
        (!i. i IN k ==> (u i) subgroup_of (G i)) /\
        (!x. x IN group_carrier(product_group k G) /\ ~(x IN c)
             ==> f x = Cx(&0)) /\
        (!x y z. x IN group_carrier(product_group k G) /\
                 y IN cartesian_product k u /\ z IN cartesian_product k u
                 ==> f(group_mul (product_group k G) y
                         (group_mul (product_group k G) x z)) = f x) /\
        r IN group_carrier(product_group k G) /\ ~(f r = Cx(&0)) /\ i IN k
        ==> group_setmul (G i) (right_coset (G i) (u i) (r i)) (u i) SUBSET
            IMAGE (\x. x i) c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
   (LABEL_TAC "supp") (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))
  THEN
  SUBGOAL_THEN `!i':K. i' IN k ==> (r:K->A) i' IN group_carrier (G i')`
  (LABEL_TAC "rin") THENL
   [UNDISCH_TAC `(r:K->A) IN group_carrier (product_group k G)` THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  ABBREV_TAC
   `z = RESTRICTION k (\i':K. if i' = i then (y:A) else (r:K->A) i')` THEN
  SUBGOAL_THEN `(z:K->A) i = y` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:K->A) IN
    cartesian_product k
     (\i'. group_setmul (G i')
             (right_coset (G i') (u i') ((r:K->A) i')) (u i'))`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `i':K` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC DOUBLE_COSET_REFL THEN CONJ_TAC THENL
       [USE_THEN "sub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "rin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:K->A) IN group_carrier (product_group k G)`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `i':K` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MATCH_MP_TAC DOUBLE_COSET_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`(u:K->A->bool) i`; `(r:K->A) i`] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "sub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "rin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "rin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:(K->A)->complex) z = f r` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`product_group k (G:K->A group)`;
      `cartesian_product k (u:K->A->bool)`; `f:(K->A)->complex`;
      `r:K->A`; `z:K->A`] BI_INVARIANT_DOUBLE_COSET_CONSTANT) THEN
    REWRITE_TAC[RIGHT_COSET_PRODUCT_GROUP; GROUP_SETMUL_PRODUCT_GROUP;
                CARTESIAN_PRODUCT_SUBGROUP_OF_PRODUCT_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `z:K->A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `~((f:(K->A)->complex) r = Cx(&0))` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(f:(K->A)->complex) z` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "supp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* On a finite nonempty product of topological groups, a complex function    *)
(* that vanishes off a compact set and is invariant on both sides under a    *)
(* box of open subgroups u i is a finite sum of pure tensors of functions    *)
(* on the factors, each of them locally constant, 0 off a compact set and    *)
(* invariant under u i on both sides. (A double coset of the box is the box  *)
(* of the double cosets:                                                     *)
(* RIGHT_COSET_PRODUCT_GROUP, GROUP_SETMUL_PRODUCT_GROUP; the factors are    *)
(* indicators of double cosets, one of them multiplied by the value of the   *)
(* function.)                                                                *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_GROUP_BI_INVARIANT_VSUM_TENSORS = prove
 (`!(k:K->bool) (G:K->A group) (top:K->A topology) (u:K->A->bool) c
    (f:(K->A)->complex).
        FINITE k /\ ~(k = {}) /\
        (!i. i IN k
             ==> topological_group (G i) (top i) /\
                 (u i) subgroup_of (G i) /\ open_in (top i) (u i)) /\
        compact_in (product_topology k top) c /\
        (!x. x IN group_carrier(product_group k G) /\ ~(x IN c)
             ==> f x = Cx(&0)) /\
        (!x y z. x IN group_carrier(product_group k G) /\
                 y IN cartesian_product k u /\ z IN cartesian_product k u
                 ==> f(group_mul (product_group k G) y
                         (group_mul (product_group k G) x z)) = f x)
        ==> ?m (fj:num->K->A->complex).
               (!j i. j < m /\ i IN k
                      ==> (!x. x IN topspace(top i)
                               ==> ?v. open_in (top i) v /\ x IN v /\
                                       !y. y IN v ==> fj j i y = fj j i x) /\
                          (?c'. compact_in (top i) c' /\
                                !x. x IN topspace(top i) /\ ~(x IN c')
                                    ==> fj j i x = Cx(&0)) /\
                          (!x y z. x IN group_carrier(G i) /\
                                   y IN u i /\ z IN u i
                                   ==> fj j i (group_mul (G i) y
                                                (group_mul (G i) x z)) =
                                       fj j i x)) /\
               (!x. x IN group_carrier(product_group k G)
                    ==> f x = vsum {j | j < m}
                                (\j. cproduct k (\i. fj j i (x i))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_TAC `i0:K` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])
   (CONJUNCTS_THEN2 (LABEL_TAC "grp") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "supp") (LABEL_TAC "inv")))))) THEN
  SUBGOAL_THEN
   `topological_group (product_group k (G:K->A group))
                      (product_topology k top) /\
    cartesian_product k (u:K->A->bool) subgroup_of product_group k G /\
    open_in (product_topology k top) (cartesian_product k u)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_PRODUCT_GROUP THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      LSA_USE_TAC "grp" [`i:K`] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      REWRITE_TAC[CARTESIAN_PRODUCT_SUBGROUP_OF_PRODUCT_GROUP] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      LSA_USE_TAC "grp" [`i:K`] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
      REWRITE_TAC[OPEN_IN_CARTESIAN_PRODUCT_GEN] THEN DISJ2_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `k:K->bool` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SET_TAC[]];
        X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        LSA_USE_TAC "grp" [`i:K`] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`product_group k (G:K->A group)`;
    `product_topology k (top:K->A topology)`;
    `cartesian_product k (u:K->A->bool)`; `c:(K->A)->bool`;
    `f:(K->A)->complex`]
    COMPACT_SUPPORT_BI_INVARIANT_VSUM_DOUBLE_COSETS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[RIGHT_COSET_PRODUCT_GROUP; GROUP_SETMUL_PRODUCT_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `r:num->K->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "r") (LABEL_TAC "sum")))) THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`;
    `\(j:num) (i:K) (y:A).
        if y IN group_setmul (G i)
                  (right_coset (G i) (u i) ((r:num->K->A) j i)) (u i)
        then (if i = i0 then (f:(K->A)->complex) (r j) else Cx(&1))
        else Cx(&0)`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `i:K`] THEN STRIP_TAC THEN
    LSA_USE_TAC "r" [`j:num`] THEN STRIP_TAC THEN
    LSA_USE_TAC "grp" [`i:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r:num->K->A) j i IN group_carrier (G i)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(r:num->K->A) j IN group_carrier (product_group k G)` THEN
      REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(G:K->A group) i`; `(top:K->A topology) i`; `(u:K->A->bool) i`;
      `(r:num->K->A) j i`;
      `if (i:K) = i0 then (f:(K->A)->complex) ((r:num->K->A) j)
       else Cx(&1)`] DOUBLE_COSET_INDICATOR_LOCALLY_CONSTANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `IMAGE (\x:K->A. x i) c` THEN CONJ_TAC THENL
       [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
        EXISTS_TAC `product_topology k (top:K->A topology)` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      X_GEN_TAC `y:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `~((y:A) IN group_setmul (G i)
                    (right_coset (G i) (u i) ((r:num->K->A) j i)) (u i))`
       (fun th -> REWRITE_TAC[th]) THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~((y:A) IN IMAGE (\x:K->A. x i) c)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:K->bool`; `G:K->A group`; `u:K->A->bool`; `c:(K->A)->bool`;
        `f:(K->A)->complex`; `(r:num->K->A) j`; `i:K`]
        PRODUCT_GROUP_DOUBLE_COSET_COMPONENT_SUPPORT) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `i':K` THEN DISCH_TAC THEN
          LSA_USE_TAC "grp" [`i':K`] THEN
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
          REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
  LSA_USE_TAC "sum" [`x:K->A`] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
  SUBGOAL_THEN `EXTENSIONAL k (x:K->A)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `(x:K->A) IN group_carrier (product_group k G)` THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `cproduct k (\i:K. if i = i0 then (f:(K->A)->complex) ((r:num->K->A) j)
                        else Cx(&1))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CPRODUCT_DELTA] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (is_forall o concl)) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      ASM_REWRITE_TAC[]];
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MESON[CPRODUCT_EQ_0]
     `FINITE s /\ (?x:K. x IN s /\ f x = Cx(&0))
      ==> cproduct s f = Cx(&0)`) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `i:K` THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A function that is, on the space, the pullback along a homeomorphism of   *)
(* a locally constant function that takes the value w off a compact set is   *)
(* locally constant and takes the value w off a compact set.                 *)
(* ------------------------------------------------------------------------- *)

let LOCALLY_CONSTANT_COMPACT_SUPPORT_PULLBACK = prove
 (`!(top:A topology) (top':B topology) (th:A->B) (f:B->C) (psi:A->C)
    (w:C).
        homeomorphic_map (top,top') th /\
        (!y. y IN topspace top'
             ==> ?v. open_in top' v /\ y IN v /\ !z. z IN v ==> f z = f y) /\
        (?c. compact_in top' c /\
             !y. y IN topspace top' /\ ~(y IN c) ==> f y = w) /\
        (!x. x IN topspace top ==> psi x = f(th x))
        ==> (!x. x IN topspace top
                 ==> ?v. open_in top v /\ x IN v /\
                         !z. z IN v ==> psi z = psi x) /\
            (?c. compact_in top c /\
                 !x. x IN topspace top /\ ~(x IN c) ==> psi x = w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "loc")
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c':B->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp")))
     (LABEL_TAC "psi")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP) THEN
  SUBGOAL_THEN `!x:A. x IN topspace top ==> (th:A->B) x IN topspace top'`
  (LABEL_TAC "thin") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `(th:A->B) x`) THEN
    ANTS_TAC THENL
     [USE_THEN "thin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:B->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "const")))) THEN
    EXISTS_TAC `{z:A | z IN topspace top /\ (th:A->B) z IN v}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `top':B topology` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `z:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(psi:A->C) z = f((th:A->B) z) /\ psi x = f(th x)`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [CONJ_TAC THEN USE_THEN "psi" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "const" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    EXISTS_TAC `{x:A | x IN topspace top /\ (th:A->B) x IN c'}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_PROPER_MAP_PREIMAGE THEN
      EXISTS_TAC `top':B topology` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOMEOMORPHIC_IMP_PROPER_MAP THEN
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      X_GEN_TAC `x:A` THEN
      REWRITE_TAC[IN_ELIM_THM; TAUT `a /\ ~(a /\ b) <=> a /\ ~b`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(psi:A->C) x = f((th:A->B) x)` SUBST1_TAC THENL
       [USE_THEN "psi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "supp" MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "thin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]]]);;

(* ========================================================================= *)
(* Part 2. Test functions on GL2 of the fibre ring.                          *)
(* ========================================================================= *)

(* The terms of the fibre at a prime v of k (in the variables k, l, h, v of  *)
(* the statements): the fibre, the groups GL2 of the completions at the      *)
(* primes above v and their topologies as families, the topology of GL2 of   *)
(* the fibre ring, and the component map of COMPLETION_FIBRE_GL_PRODUCT.     *)

let lsa_fib = `prime_fibre (k:A ring,l:B ring) h v`;;

let lsa_glq =
 `\q:B->bool.
     (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q))
      :(lsa_lf^2^2)group)`;;

let lsa_topq =
 `\q:B->bool.
     (general_linear_topology
       (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q))
       (adic_completion_field_topology (ring_of_integers l) q)
      :(lsa_lf^2^2)topology)`;;

let lsa_topfv =
 `(general_linear_topology (completion_fibre (k:A ring,l:B ring) h v)
     (product_topology (prime_fibre (k,l) h v)
        (\q. adic_completion_field_topology (ring_of_integers l) q))
   :(lsa_fa^2^2)topology)`;;

let lsa_th =
 `\x:lsa_fa^2^2.
     RESTRICTION (prime_fibre (k:A ring,l:B ring) h v)
       (\q. (ring_matrix_map (\y. y q) x:lsa_lf^2^2))`;;

let lsa_ptop =
 `product_topology (prime_fibre (k:A ring,l:B ring) h v)
   (\q:B->bool.
      (general_linear_topology
        (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q))
        (adic_completion_field_topology (ring_of_integers l) q)
       :(lsa_lf^2^2)topology))`;;

(* ------------------------------------------------------------------------- *)
(* The fibre above a nonzero prime is finite and not empty; its members are  *)
(* nonzero primes of l, and GL2 of the completion at each is a topological   *)
(* group (FINITE_PRIME_FIBRE, NUMBER_FIELD_PRIME_IDEALS_ABOVE,               *)
(* PRIME_FIBRE_NONZERO, STF_TOPOLOGICAL_GROUP_LOCAL).                        *)
(* ------------------------------------------------------------------------- *)

let LSA_FIBRE_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k})
     ==> FINITE(prime_fibre (k,l) h v) /\
         ~(prime_fibre (k,l) h v = {}) /\
         (!q. q IN prime_fibre (k,l) h v
              ==> prime_ideal (ring_of_integers l) q /\
                  ~(q = {ring_0 l}) /\
                  topological_group
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers l) q))
                    :(lsa_lf^2^2)group)
                   (general_linear_topology
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers l) q))
                     (adic_completion_field_topology
                       (ring_of_integers l) q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRIME_FIBRE THEN ASM_REWRITE_TAC[RING_OF_INTEGERS];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      REWRITE_TAC[prime_fibre] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `q:B->bool`] PRIME_FIBRE_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC STF_TOPOLOGICAL_GROUP_LOCAL THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS]]);;

(* ------------------------------------------------------------------------- *)
(* LS_SEMILOCAL_TEST_FN_TENSOR: a tensor of local test functions over the    *)
(* fibre is a semi-local test function. On the product of the groups GL2 of  *)
(* the completions the tensor is locally constant with compact support       *)
(* (CPRODUCT_LOCALLY_CONSTANT_COMPACT_SUPPORT); the component map is a       *)
(* homeomorphism of GL2 of the fibre ring onto that product                  *)
(* (COMPLETION_FIBRE_GL_PRODUCT).                                            *)
(* ------------------------------------------------------------------------- *)

let LS_SEMILOCAL_TEST_FN_TENSOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (fq:(B->bool)->lsa_lf^2^2->complex).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     (!q. q IN prime_fibre (k,l) h v ==> is_local_test_fn l q (fq q))
     ==> is_semilocal_test_fn (k,l) h v (cbd_fibre_tensor (k,l) h v fq)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "fq" (last ths)) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_GL_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    LSA_FIBRE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[is_semilocal_test_fn; LET_DEF; LET_END_DEF] THEN
  MP_TAC(ISPECL
   [lsa_topfv; lsa_ptop; lsa_th;
    `\z:(B->bool)->lsa_lf^2^2.
        cproduct (prime_fibre (k:A ring,l:B ring) h v)
                 (\i. (fq:(B->bool)->lsa_lf^2^2->complex) i (z i))`;
    `cbd_fibre_tensor (k:A ring,l:B ring) h v fq`; `Cx(&0)`]
    LOCALLY_CONSTANT_COMPACT_SUPPORT_PULLBACK) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [REWRITE_TAC[] THEN
    MP_TAC(ISPECL [lsa_fib; lsa_topq;
                   `fq:(B->bool)->lsa_lf^2^2->complex`]
      CPRODUCT_LOCALLY_CONSTANT_COMPACT_SUPPORT) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    LSA_USE_TAC "fq" [`q:B->bool`] THEN
    REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF] THEN
    DISCH_THEN ACCEPT_TAC;
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; cbd_fibre_tensor] THEN
    X_GEN_TAC `x:lsa_fa^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Part 3. LS_ABOVE_PURE.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The primes of l above a finite set of nonzero primes of k form a finite   *)
(* set of nonzero primes of l (FINITE_PRIME_FIBRE, PRIME_FIBRE_NONZERO; the  *)
(* statement is STFTM_PRIMES_ABOVE_FINITE, whose file is not under the needs *)
(* lines of this one). Every nonzero prime of l lies above a nonzero prime   *)
(* of k (NUMBER_FIELD_PRIME_IDEAL_CONTRACTION), which is unique              *)
(* (NUMBER_FIELD_PRIMES_ABOVE: it is the contraction); so a prime above a    *)
(* prime outside s is not above s.                                           *)
(* ------------------------------------------------------------------------- *)

let LSA_PRIMES_ABOVE = prove
 (`!(k:A ring) (l:B ring) h s.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        FINITE s /\
        (!p. p IN s
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
        ==> FINITE(cbd_primes_above (k,l) h s) /\
            (!q. q IN cbd_primes_above (k,l) h s
                 ==> prime_ideal (ring_of_integers l) q /\
                     ~(q = {ring_0 l}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "pr"))))) THEN
  REWRITE_TAC[cbd_primes_above; SIMPLE_IMAGE; FINITE_UNIONS] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_PRIME_FIBRE THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    X_GEN_TAC `q:B->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC PRIME_FIBRE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `p:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS]]);;

let LSA_PRIME_BELOW = prove
 (`!(k:A ring) (l:B ring) h q.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})
        ==> ?p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                q IN prime_fibre (k,l) h p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  EXISTS_TAC
   `{x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
         (h:A->B) x IN q}` THEN
  ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM]);;

let LSA_PRIME_FIBRE_UNIQUE = prove
 (`!(k:A ring) (l:B ring) h p p' q.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers k) p' /\ ~(p' = {ring_0 k}) /\
        q IN prime_fibre (k,l) h p /\ q IN prime_fibre (k,l) h p'
        ==> p = p'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:B->bool` o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p':A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:B->bool` o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [CONJUNCT2 th]) THEN
  REFL_TAC);;

let LSA_NOT_IN_PRIMES_ABOVE = prove
 (`!(k:A ring) (l:B ring) h s p q.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        (!p. p IN s
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        ~(p IN s) /\ q IN prime_fibre (k,l) h p
        ==> ~(q IN cbd_primes_above (k,l) h s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths] THEN
    LABEL_TAC "pr" (el 3 ths) THEN
    MAP_EVERY ASSUME_TAC [el 4 ths; el 5 ths; el 6 ths; el 7 ths]) THEN
  REWRITE_TAC[cbd_primes_above; IN_UNIONS; EXISTS_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p':A->bool` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~((p:A->bool) IN s)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `p:A->bool = p'` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC LSA_PRIME_FIBRE_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "pr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The restriction of the finite adeles of l to the fibre ring is a ring     *)
(* homomorphism (the local lemma RING_HOMOMORPHISM_SEMILOCAL_EVAL of         *)
(* FLT/twistedcutshift.ml, statement and proof), so semilocal_component      *)
(* maps GL2 of the finite adeles into GL2 of the fibre ring; its component   *)
(* at a prime q of the fibre is the component at q. With                     *)
(* SEMILOCAL_INTEGRAL_SET_PRODUCT: the semi-local component is integral iff  *)
(* the components at the primes of the fibre are.                            *)
(* ------------------------------------------------------------------------- *)

let LSA_SEMILOCAL_EVAL_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) h v.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k})
        ==> ring_homomorphism
             (finite_adele_ring (ring_of_integers l),
              completion_fibre (k,l) h v)
             (semilocal_eval (k,l) h v)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE;
              RING_HOMOMORPHISM_COMPONENTWISE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; semilocal_eval;
              RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `\a:lsa_fa. a (P:B->bool)` THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS]);;

let LSA_SEMILOCAL_COMPONENT = prove
 (`!(k:A ring) (l:B ring) h v (gx:lsa_fa^2^2).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        gx IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group)
        ==> semilocal_component (k,l) h v gx IN group_carrier
          (general_linear_group(completion_fibre (k:A ring,l:B ring) h
          v):(lsa_fa^2^2)group) /\
            (!q. q IN prime_fibre (k,l) h v
                 ==> (ring_matrix_map (\y. y q)
                        (semilocal_component (k,l) h v gx):lsa_lf^2^2) =
                     (lambda i j. (gx$i$j) q))`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[semilocal_component] THEN
    MP_TAC(ISPECL
     [`finite_adele_ring (ring_of_integers (l:B ring))`;
      `completion_fibre (k:A ring,l:B ring) h v`;
      `semilocal_eval (k:A ring,l:B ring) h v`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC LSA_SEMILOCAL_EVAL_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[semilocal_component; semilocal_eval; ring_matrix_map] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_REWRITE_TAC[RESTRICTION]]);;

let LSA_SEMILOCAL_INTEGRAL_IFF = prove
 (`!(k:A ring) (l:B ring) h v (gx:lsa_fa^2^2).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        gx IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group)
        ==> (semilocal_component (k,l) h v gx IN
             semilocal_integral_set (k,l) h v <=>
             !q. q IN prime_fibre (k,l) h v
                 ==> ((lambda i j. (gx$i$j) q):lsa_lf^2^2) IN
                     local_integral_set l q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    SEMILOCAL_INTEGRAL_SET_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                `gx:lsa_fa^2^2`] LSA_SEMILOCAL_COMPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ci")) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  EQ_TAC THEN DISCH_THEN(LABEL_TAC "hy") THEN
  X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
  LSA_USE_TAC "hy" [`q:B->bool`] THEN LSA_USE_TAC "ci" [`q:B->bool`] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* LS_ABOVE_PURE: a unit factorization over the primes of l above s is a     *)
(* semi-local factorization over s with the tensors over the fibres as       *)
(* components. The tensors are semi-local test functions                     *)
(* (LS_SEMILOCAL_TEST_FN_TENSOR); a finite adelic matrix is semi-locally     *)
(* integral at the primes of k outside s iff it is integral at the primes of *)
(* l outside the primes above s (LSA_SEMILOCAL_INTEGRAL_IFF and the prime    *)
(* below); and the product over the primes above s is the product over s of  *)
(* the products over the fibres, which are pairwise disjoint                 *)
(* (CPRODUCT_UNIONS_DISJOINT_FAMILY, LSA_PRIME_FIBRE_UNIQUE).                *)
(* ------------------------------------------------------------------------- *)

let LS_ABOVE_PURE = prove
 (`!(k:A ring) (l:B ring) h sg s ph pa pf psl.
     cbd_cyclic_extension (k,l) h sg /\
     FINITE s /\
     (!p. p IN s
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     is_unit_factorization l (cbd_primes_above (k,l) h s) ph pa pf psl
     ==> is_semilocal_factorization (k,l) h s ph pa pf
           (\p. cbd_fibre_tensor (k,l) h p psl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 7 ths] THEN
    LABEL_TAC "pr" (el 8 ths) THEN MP_TAC(el 9 ths)) THEN
  REWRITE_TAC[is_unit_factorization; is_semilocal_factorization] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths] THEN
    LABEL_TAC "u3" (el 2 ths) THEN LABEL_TAC "u4" (el 3 ths) THEN
    LABEL_TAC "u5" (el 4 ths) THEN LABEL_TAC "u6" (el 5 ths)) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    (* the components are semi-local test functions *)
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC LS_SEMILOCAL_TEST_FN_TENSOR THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
     [USE_THEN "pr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "u3" MATCH_MP_TAC THEN
    REWRITE_TAC[cbd_primes_above; IN_UNIONS; EXISTS_IN_GSPEC] THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
    (* the product formula *)
    X_GEN_TAC `gx:lsa_fa^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "int")) THEN
    USE_THEN "u4" (MP_TAC o SPEC `gx:lsa_fa^2^2`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `q:B->bool` THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
        LSA_PRIME_BELOW) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `~((p:A->bool) IN s)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC
         `~((q:B->bool) IN cbd_primes_above (k:A ring,l:B ring) h s)` THEN
        REWRITE_TAC[cbd_primes_above; IN_UNIONS; EXISTS_IN_GSPEC] THEN
        EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "int" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                    `gx:lsa_fa^2^2`] LSA_SEMILOCAL_INTEGRAL_IFF) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[cbd_primes_above] THEN
    MP_TAC(ISPECL
     [`\p:A->bool. prime_fibre (k:A ring,l:B ring) h p`;
      `\q:B->bool. (psl:(B->bool)->lsa_lf^2^2->complex) q
                     (lambda i j. ((gx:lsa_fa^2^2)$i$j) q)`;
      `s:(A->bool)->bool`] CPRODUCT_UNIONS_DISJOINT_FAMILY) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC FINITE_PRIME_FIBRE THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
        USE_THEN "pr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`p:A->bool`; `p':A->bool`] THEN STRIP_TAC THEN
        REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
        X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
        UNDISCH_TAC `~(p:A->bool = p')` THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC LSA_PRIME_FIBRE_UNIQUE THEN
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`] THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(TAUT `(a /\ b) /\ (c /\ d) ==> a /\ b /\ c /\ d`) THEN
        CONJ_TAC THEN USE_THEN "pr" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[cbd_fibre_tensor] THEN
    LSA_USE_TAC "pr" [`p:A->bool`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                  `gx:lsa_fa^2^2`] LSA_SEMILOCAL_COMPONENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
                               (LABEL_TAC "ci")) THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "ci" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* the vanishing *)
    X_GEN_TAC `gx:lsa_fa^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p:A->bool` MP_TAC)) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    USE_THEN "u5" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `~(semilocal_component (k:A ring,l:B ring) h p (gx:lsa_fa^2^2) IN
        semilocal_integral_set (k,l) h p)` THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                  `gx:lsa_fa^2^2`] LSA_SEMILOCAL_INTEGRAL_IFF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRIME_FIBRE_NONZERO THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `p:A->bool`] THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      MATCH_MP_TAC LSA_NOT_IN_PRIMES_ABOVE THEN EXISTS_TAC `p:A->bool` THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "pr" ACCEPT_TAC];
    USE_THEN "u6" ACCEPT_TAC]);;

(* ========================================================================= *)
(* Part 4. LS_ABOVE.                                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The local image of a level at a nonzero prime q of l is an open subgroup  *)
(* of GL2 of the completion (STF_LEVEL_LOCAL_IMAGE_SUBGROUP; at a bad prime  *)
(* STF_LEVEL_LOCAL_IMAGE_COMPACT_OPEN, elsewhere it is the integral group:   *)
(* GPS_LEVEL_LOCAL, COMPACT_OPEN_LOCAL_INTEGRAL_SET). A finite adelic matrix *)
(* whose components at the primes of a set s that contains the bad primes    *)
(* lie in the local images and whose other components are integral lies in   *)
(* the level (STF_LEVEL_MEMBER_LOCAL).                                       *)
(* ------------------------------------------------------------------------- *)

let LSA_LEVEL_LOCAL = prove
 (`!(l:B ring) (t:(B->bool)->bool) (U:lsa_ad^2^2->bool) q.
        number_field l /\ cbd_level l t U /\ prime_ideal (ring_of_integers (l:B
          ring)) q /\ ~(q = {ring_0 l})
        ==> IMAGE (local_at l q) U subgroup_of (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
          q)):(lsa_lf^2^2)group) /\
            open_in (general_linear_topology
              (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
              q)) (adic_completion_field_topology (ring_of_integers l)
              q):(lsa_lf^2^2)topology) (IMAGE (local_at l q) U)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC STF_LEVEL_LOCAL_IMAGE_SUBGROUP THEN
    EXISTS_TAC `t:(B->bool)->bool` THEN ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ASM_CASES_TAC `(q:B->bool) IN t` THENL
     [MP_TAC(ISPECL
       [`l:B ring`; `t:(B->bool)->bool`; `U:lsa_ad^2^2->bool`; `q:B->bool`]
       STF_LEVEL_LOCAL_IMAGE_COMPACT_OPEN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      MP_TAC(ISPECL
       [`l:B ring`; `t:(B->bool)->bool`; `U:lsa_ad^2^2->bool`; `q:B->bool`]
       GPS_LEVEL_LOCAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `q:B->bool`]
        COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_INTEGERS];
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]]);;

let LSA_LEVEL_MEMBER = prove
 (`!(l:B ring) (t:(B->bool)->bool) s (U:lsa_ad^2^2->bool) (b:lsa_fa^2^2).
        number_field l /\ cbd_level l t U /\ t SUBSET s /\
        b IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\
        (!q. q IN s ==> ((lambda i j. ((b:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
          IMAGE (local_at l q) U) /\
        (!q. prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l})
          /\ ~(q IN s)
             ==> ((lambda i j. ((b:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
               local_integral_set l q)
        ==> finite_gl_embedding l b IN U`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths] THEN
    LABEL_TAC "in" (el 4 ths) THEN LABEL_TAC "out" (el 5 ths)) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `t:(B->bool)->bool`; `U:lsa_ad^2^2->bool`; `b:lsa_fa^2^2`]
   STF_LEVEL_MEMBER_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(q:B->bool) IN s` THENL
     [MP_TAC(ISPECL
       [`l:B ring`; `t:(B->bool)->bool`; `U:lsa_ad^2^2->bool`; `q:B->bool`]
       GPS_LEVEL_LOCAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "in" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "out" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "in" MATCH_MP_TAC THEN
    UNDISCH_TAC `(t:(B->bool)->bool) SUBSET s` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The finite factor of a function ph that is bi-invariant under a level and *)
(* is pa * pf on GL2 of the adeles, with pa not 0 somewhere, is invariant on *)
(* both sides under the finite parts of the level (the proof of              *)
(* STF_PURE_FIN_INVARIANT of FLT/cbd_stf_testfn.ml, which is stated for      *)
(* a unit factorization and uses its last clause only). So pf has the same   *)
(* value at two matrices with the same components at the primes of s that    *)
(* are both integral outside s: their quotient lies in the level.            *)
(* ------------------------------------------------------------------------- *)

let LSA_FIN_INVARIANT = prove
 (`!(l:B ring) (U:lsa_ad^2^2->bool) (ph:lsa_ad^2^2->complex)
    (pa:lsa_ia^2^2->complex) (pf:lsa_fa^2^2->complex) (a0:lsa_ia^2^2)
    (xf:lsa_fa^2^2) (b:lsa_fa^2^2).
        is_bi_invariant_under l U ph /\ (!gx. gx IN group_carrier
          (general_linear_group(adele_ring (l:B ring)):(lsa_ad^2^2)group) ==>
          ph gx = pa(lambda i j. FST(gx$i$j)) * pf(lambda i j. SND(gx$i$j))) /\
          a0 IN group_carrier (general_linear_group(infinite_adele_ring (l:B
          ring)):(lsa_ia^2^2)group) /\ ~(pa a0 = Cx(&0)) /\
        xf IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\ finite_gl_embedding l xf IN U /\
        b IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group)
        ==> pf (group_mul
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) xf b) = pf b /\
            pf (group_mul
              (general_linear_group(finite_adele_ring(ring_of_integers (l:B
              ring))):(lsa_fa^2^2)group) b xf) = pf b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (ASSUME_TAC o REWRITE_RULE[GSYM ring_matrix_map]) STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring (l:B ring)):(lsa_ad^2^2)group)
     (arch_gl_embedding l (a0:lsa_ia^2^2))
      (finite_gl_embedding l (b:lsa_fa^2^2)) IN group_carrier
        (general_linear_group(adele_ring (l:B ring)):(lsa_ad^2^2)group) /\
    finite_gl_embedding l (xf:lsa_fa^2^2) IN group_carrier
      (general_linear_group(adele_ring (l:B ring)):(lsa_ad^2^2)group) /\
    ring_matrix_map FST
      (group_mul (general_linear_group(adele_ring (l:B
        ring)):(lsa_ad^2^2)group) (arch_gl_embedding l a0) (finite_gl_embedding
        l b)) =
    a0 /\
    ring_matrix_map SND
      (group_mul (general_linear_group(adele_ring (l:B
        ring)):(lsa_ad^2^2)group) (arch_gl_embedding l a0) (finite_gl_embedding
        l b)) =
    b /\
    ring_matrix_map FST (finite_gl_embedding l xf) = group_id
      (general_linear_group(infinite_adele_ring (l:B ring)):(lsa_ia^2^2)group)
      /\
    ring_matrix_map SND (finite_gl_embedding l xf) = xf`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[STF_FRAME_CLAUSES; GROUP_MUL; GROUP_MUL_RID;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`finite_gl_embedding (l:B ring) (xf:lsa_fa^2^2)`;
    `group_mul (general_linear_group(adele_ring (l:B ring)):(lsa_ad^2^2)group)
      (arch_gl_embedding (l:B ring) (a0:lsa_ia^2^2))
       (finite_gl_embedding l (b:lsa_fa^2^2))`] o
    GEN_REWRITE_RULE I [is_bi_invariant_under]) THEN
  ASM_SIMP_TAC[GROUP_MUL; STF_FRAME_CLAUSES; GROUP_MUL_LID;
               GROUP_MUL_RID] THEN
  ASM_SIMP_TAC[COMPLEX_EQ_MUL_LCANCEL]);;

let LSA_FIN_EQ = prove
 (`!(l:B ring) (t:(B->bool)->bool) (s:(B->bool)->bool) (U:lsa_ad^2^2->bool)
   (ph:lsa_ad^2^2->complex) (pa:lsa_ia^2^2->complex) (pf:lsa_fa^2^2->complex)
   (a0:lsa_ia^2^2) (b1:lsa_fa^2^2) (b2:lsa_fa^2^2).
        number_field (l:B ring) /\ cbd_level l t U /\ t SUBSET s /\ (!q. q IN s
          ==> prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})) /\
          is_bi_invariant_under l U ph /\ (!gx. gx IN group_carrier
          (general_linear_group(adele_ring (l:B ring)):(lsa_ad^2^2)group) ==>
          ph gx = pa(lambda i j. FST(gx$i$j)) * pf(lambda i j. SND(gx$i$j))) /\
          a0 IN group_carrier (general_linear_group(infinite_adele_ring (l:B
          ring)):(lsa_ia^2^2)group) /\ ~(pa a0 = Cx(&0)) /\
        b1 IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\ b2 IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\
        (!q. q IN s ==> ((lambda i j. ((b1:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) =
          ((lambda i j. ((b2:lsa_fa^2^2)$i$j) q):lsa_lf^2^2)) /\
        (!q. prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l})
          /\ ~(q IN s)
             ==> ((lambda i j. ((b1:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
               local_integral_set l q /\
                 ((lambda i j. ((b2:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
                   local_integral_set l q)
        ==> pf b1 = pf b2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths] THEN
    LABEL_TAC "pr" (el 3 ths) THEN ASSUME_TAC(el 4 ths) THEN
    LABEL_TAC "fac" (el 5 ths) THEN
    MAP_EVERY ASSUME_TAC [el 6 ths; el 7 ths; el 8 ths; el 9 ths] THEN
    LABEL_TAC "eq" (el 10 ths) THEN LABEL_TAC "out" (el 11 ths)) THEN
  SUBGOAL_THEN
   `?w:lsa_fa^2^2.
       w IN group_carrier
         (general_linear_group(finite_adele_ring(ring_of_integers (l:B
         ring))):(lsa_fa^2^2)group) /\ group_mul
         (general_linear_group(finite_adele_ring(ring_of_integers (l:B
         ring))):(lsa_fa^2^2)group) b1 w = b2 /\
       (!q. prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l})
            ==> ((lambda i j. ((w:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) =
                group_mul (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                  ring)) q)):(lsa_lf^2^2)group) (group_inv
                  (general_linear_group (fraction_ring(adic_completion_ring
                  (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group) ((lambda
                  i j. ((b1:lsa_fa^2^2)$i$j) q):lsa_lf^2^2))
                                   ((lambda i j. ((b2:lsa_fa^2^2)$i$j)
                                     q):lsa_lf^2^2))`
  (X_CHOOSE_THEN `w:lsa_fa^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "wc")))) THENL
   [EXISTS_TAC `group_mul
     (general_linear_group(finite_adele_ring(ring_of_integers (l:B
     ring))):(lsa_fa^2^2)group) (group_inv
     (general_linear_group(finite_adele_ring(ring_of_integers (l:B
     ring))):(lsa_fa^2^2)group) (b1:lsa_fa^2^2)) b2` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC(GROUP_RULE
       `!G (x:A) y.
          x IN group_carrier G /\ y IN group_carrier G
          ==> group_mul G x (group_mul G (group_inv G x) y) = y`) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `q:B->bool`]
        STF_COMPONENT_HOMOMORPHISM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      REWRITE_TAC[group_homomorphism] THEN
      DISCH_THEN(fun th ->
        let ths = CONJUNCTS th in
        MP_TAC(SPECL [`group_inv
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) (b1:lsa_fa^2^2)`; `b2:lsa_fa^2^2`]
                 (el 3 ths)) THEN
        MP_TAC(SPEC `b1:lsa_fa^2^2` (el 2 ths))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_gl_embedding (l:B ring) (w:lsa_fa^2^2) IN U`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LSA_LEVEL_MEMBER THEN
    MAP_EVERY EXISTS_TAC [`t:(B->bool)->bool`; `s:(B->bool)->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
      LSA_USE_TAC "pr" [`q:B->bool`] THEN STRIP_TAC THEN
      LSA_USE_TAC "wc" [`q:B->bool`] THEN DISCH_THEN SUBST1_TAC THEN
      LSA_USE_TAC "eq" [`q:B->bool`] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `((lambda i j. ((b2:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
        group_carrier (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] STF_COMPONENT_CLAUSES) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[RING_OF_INTEGERS];
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group) (group_inv
         (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group) ((lambda i j.
         ((b2:lsa_fa^2^2)$i$j) q):lsa_lf^2^2)) ((lambda i j.
         ((b2:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) =
        group_id (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC GROUP_MUL_LINV THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBGROUP_ID THEN
      MP_TAC(ISPECL
       [`l:B ring`; `t:(B->bool)->bool`; `U:lsa_ad^2^2->bool`; `q:B->bool`]
       LSA_LEVEL_LOCAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
      LSA_USE_TAC "wc" [`q:B->bool`] THEN DISCH_THEN SUBST1_TAC THEN
      LSA_USE_TAC "out" [`q:B->bool`] THEN STRIP_TAC THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_INV THEN
        ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP];
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `U:lsa_ad^2^2->bool`; `ph:lsa_ad^2^2->complex`;
    `pa:lsa_ia^2^2->complex`; `pf:lsa_fa^2^2->complex`; `a0:lsa_ia^2^2`;
    `w:lsa_fa^2^2`; `b1:lsa_fa^2^2`] LSA_FIN_INVARIANT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The finite factor on the product of the groups GL2 of the completions at  *)
(* the primes of a finite set s. For a point x of the product, bm x is a     *)
(* finite adelic matrix with the components x q at the primes q of s and     *)
(* integral components elsewhere (STF_PRESCRIBED_COMPONENTS). The function   *)
(* x |-> pf (bm x) vanishes off a compact box (the support of pf is compact  *)
(* and the component maps are continuous: STF_CONTINUOUS_COMPONENT) and is   *)
(* invariant on both sides under the box of the local images of the level    *)
(* (LSA_FIN_EQ, LSA_FIN_INVARIANT, LSA_LEVEL_MEMBER).                        *)
(* ------------------------------------------------------------------------- *)

let LSA_COMPONENT_MUL3 = prove
 (`!(l:B ring) q (b1:lsa_fa^2^2) (b2:lsa_fa^2^2) (b3:lsa_fa^2^2).
        prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l}) /\ b1
          IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\ b2 IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\
        b3 IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group)
        ==> ((lambda i j. ((group_mul
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) b1 (group_mul
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) b2 b3):lsa_fa^2^2)$i$j) q):lsa_lf^2^2) =
            group_mul (general_linear_group (fraction_ring(adic_completion_ring
              (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group) ((lambda i
              j. ((b1:lsa_fa^2^2)$i$j) q):lsa_lf^2^2)
              (group_mul (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                ring)) q)):(lsa_lf^2^2)group) ((lambda i j.
                ((b2:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) ((lambda i j.
                ((b3:lsa_fa^2^2)$i$j) q):lsa_lf^2^2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] STF_COMPONENT_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS];
    DISCH_THEN(LABEL_TAC "cm" o CONJUNCT2)] THEN
  USE_THEN "cm" (MP_TAC o SPECL
   [`b1:lsa_fa^2^2`; `group_mul
     (general_linear_group(finite_adele_ring(ring_of_integers (l:B
     ring))):(lsa_fa^2^2)group) (b2:lsa_fa^2^2) b3`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN USE_THEN "cm" MATCH_MP_TAC THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LSA_PRESCRIBED = prove
 (`!(l:B ring) (s:(B->bool)->bool).
        FINITE s /\ (!q. q IN s ==> prime_ideal (ring_of_integers (l:B ring)) q
          /\ ~(q = {ring_0 l}))
        ==> ?(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2). (!x. x IN group_carrier
          (product_group (s:(B->bool)->bool) (\q:B->bool. (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
          q)):(lsa_lf^2^2)group))) ==> bm x IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\ (!q. q IN s ==> ((lambda i j. ((bm
          x:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) = x q) /\ (!q. prime_ideal
          (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l}) /\ ~(q IN s) ==>
          ((lambda i j. ((bm x:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
          local_integral_set l q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pr")) THEN
  REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `x:(B->bool)->lsa_lf^2^2` THEN
  REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
  DISCH_THEN(LABEL_TAC "xin" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`l:B ring`; `x:(B->bool)->lsa_lf^2^2`]
    STF_PRESCRIBED_COMPONENTS) THEN
  DISCH_THEN(MP_TAC o SPEC `s:(B->bool)->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    LSA_USE_TAC "pr" [`q:B->bool`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "xin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;

let LSA_PSI_SUPPORT = prove
 (`!(l:B ring) (s:(B->bool)->bool) (pf:lsa_fa^2^2->complex)
   (bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2)
    (cf:lsa_fa^2^2->bool).
        number_field l /\ (!q. q IN s ==> prime_ideal (ring_of_integers (l:B
          ring)) q /\ ~(q = {ring_0 l})) /\ (!x. x IN group_carrier
          (product_group (s:(B->bool)->bool) (\q:B->bool. (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
          q)):(lsa_lf^2^2)group))) ==> bm x IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\ (!q. q IN s ==> ((lambda i j. ((bm
          x:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) = x q) /\ (!q. prime_ideal
          (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l}) /\ ~(q IN s) ==>
          ((lambda i j. ((bm x:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
          local_integral_set l q)) /\
        compact_in (general_linear_topology (finite_adele_ring(ring_of_integers
          (l:B ring))) (finite_adele_topology(ring_of_integers
          l)):(lsa_fa^2^2)topology) cf /\
        (!gx. gx IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\ ~(gx IN cf) ==> pf gx = Cx(&0))
        ==> compact_in (product_topology (s:(B->bool)->bool) (\q:B->bool.
          (general_linear_topology (fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) q)) (adic_completion_field_topology
          (ring_of_integers l) q):(lsa_lf^2^2)topology)))
              (cartesian_product s
                (\q. IMAGE (\b:lsa_fa^2^2. ((lambda i j. ((b:lsa_fa^2^2)$i$j)
                  q):lsa_lf^2^2)) cf)) /\
            (!x. x IN group_carrier (product_group (s:(B->bool)->bool)
              (\q:B->bool. (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
              q)):(lsa_lf^2^2)group))) /\
                 ~(x IN cartesian_product s
                         (\q. IMAGE (\b:lsa_fa^2^2. ((lambda i j.
                           ((b:lsa_fa^2^2)$i$j) q):lsa_lf^2^2)) cf))
                 ==> pf (bm x) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "pr" (el 1 ths) THEN
    LABEL_TAC "bb" (el 2 ths) THEN ASSUME_TAC(el 3 ths) THEN
    LABEL_TAC "supp" (el 4 ths)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    LSA_USE_TAC "pr" [`q:B->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `(general_linear_topology
      (finite_adele_ring(ring_of_integers (l:B ring)))
      (finite_adele_topology(ring_of_integers l)):(lsa_fa^2^2)topology)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC STF_CONTINUOUS_COMPONENT THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  X_GEN_TAC `x:(B->bool)->lsa_lf^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
  SUBGOAL_THEN `EXTENSIONAL s (x:(B->bool)->lsa_lf^2^2)`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `(x:(B->bool)->lsa_lf^2^2) IN group_carrier (product_group
     (s:(B->bool)->bool) (\q:B->bool. (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
     q)):(lsa_lf^2^2)group)))` THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nq"))) THEN
  LSA_USE_TAC "bb" [`x:(B->bool)->lsa_lf^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "bin") (LABEL_TAC "bout"))) THEN
  USE_THEN "supp" MATCH_MP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN USE_THEN "nq" MP_TAC THEN REWRITE_TAC[] THEN
  EXISTS_TAC `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) x` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "bin" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let LSA_PSI_INVARIANT = prove
 (`!(l:B ring) (t:(B->bool)->bool) (s:(B->bool)->bool) (U:lsa_ad^2^2->bool)
   (ph:lsa_ad^2^2->complex) (pa:lsa_ia^2^2->complex) (pf:lsa_fa^2^2->complex)
   (a0:lsa_ia^2^2) (bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2).
        number_field (l:B ring) /\ cbd_level l t U /\ t SUBSET s /\ (!q. q IN s
          ==> prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})) /\
          is_bi_invariant_under l U ph /\ (!gx. gx IN group_carrier
          (general_linear_group(adele_ring (l:B ring)):(lsa_ad^2^2)group) ==>
          ph gx = pa(lambda i j. FST(gx$i$j)) * pf(lambda i j. SND(gx$i$j))) /\
          a0 IN group_carrier (general_linear_group(infinite_adele_ring (l:B
          ring)):(lsa_ia^2^2)group) /\ ~(pa a0 = Cx(&0)) /\ (!x. x IN
          group_carrier (product_group (s:(B->bool)->bool) (\q:B->bool.
          (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group))) ==> bm x IN
          group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\ (!q. q IN s ==> ((lambda i j. ((bm
          x:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) = x q) /\ (!q. prime_ideal
          (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l}) /\ ~(q IN s) ==>
          ((lambda i j. ((bm x:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
          local_integral_set l q))
        ==> !x y z.
               x IN group_carrier (product_group (s:(B->bool)->bool)
                 (\q:B->bool. (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                 ring)) q)):(lsa_lf^2^2)group))) /\ y IN cartesian_product
                 (s:(B->bool)->bool) (\q:B->bool. IMAGE (local_at (l:B ring) q)
                 (U:lsa_ad^2^2->bool)) /\ z IN cartesian_product
                 (s:(B->bool)->bool) (\q:B->bool. IMAGE (local_at (l:B ring) q)
                 (U:lsa_ad^2^2->bool))
               ==> pf (bm (group_mul (product_group (s:(B->bool)->bool)
                 (\q:B->bool. (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                 ring)) q)):(lsa_lf^2^2)group))) y (group_mul (product_group
                 (s:(B->bool)->bool) (\q:B->bool. (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                 ring)) q)):(lsa_lf^2^2)group))) x z))) =
                   pf (bm x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths] THEN
    LABEL_TAC "pr" (el 3 ths) THEN ASSUME_TAC(el 4 ths) THEN
    LABEL_TAC "fac" (el 5 ths) THEN
    MAP_EVERY ASSUME_TAC [el 6 ths; el 7 ths] THEN
    LABEL_TAC "bb" (el 8 ths)) THEN
  SUBGOAL_THEN `cartesian_product (s:(B->bool)->bool) (\q:B->bool. IMAGE
    (local_at (l:B ring) q) (U:lsa_ad^2^2->bool)) SUBSET group_carrier
    (product_group (s:(B->bool)->bool) (\q:B->bool. (general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
    q)):(lsa_lf^2^2)group)))`
  (LABEL_TAC "boxsub") THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[CARTESIAN_PRODUCT_SUBGROUP_OF_PRODUCT_GROUP] THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    LSA_USE_TAC "pr" [`q:B->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `t:(B->bool)->bool`; `U:lsa_ad^2^2->bool`; `q:B->bool`]
     LSA_LEVEL_LOCAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`x:(B->bool)->lsa_lf^2^2`; `y:(B->bool)->lsa_lf^2^2`;
    `z:(B->bool)->lsa_lf^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "yb") (LABEL_TAC "zb"))) THEN
  USE_THEN "boxsub" (fun th ->
    USE_THEN "yb" (ASSUME_TAC o MATCH_MP (REWRITE_RULE[SUBSET] th)) THEN
    USE_THEN "zb" (ASSUME_TAC o MATCH_MP (REWRITE_RULE[SUBSET] th))) THEN
  SUBGOAL_THEN
   `group_mul (product_group (s:(B->bool)->bool) (\q:B->bool.
     (general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group)))
     (y:(B->bool)->lsa_lf^2^2) (group_mul (product_group (s:(B->bool)->bool)
     (\q:B->bool. (general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group))) x z) IN
    group_carrier (product_group (s:(B->bool)->bool) (\q:B->bool.
      (general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group)))`
  ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  LSA_USE_TAC "bb" [`x:(B->bool)->lsa_lf^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "xi") (LABEL_TAC "xo"))) THEN
  LSA_USE_TAC "bb" [`y:(B->bool)->lsa_lf^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "yi") (LABEL_TAC "yo"))) THEN
  LSA_USE_TAC "bb" [`z:(B->bool)->lsa_lf^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "zi") (LABEL_TAC "zo"))) THEN
  LSA_USE_TAC "bb"
   [`group_mul (product_group (s:(B->bool)->bool) (\q:B->bool.
     (general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group)))
     (y:(B->bool)->lsa_lf^2^2)
       (group_mul (product_group (s:(B->bool)->bool) (\q:B->bool.
         (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group))) x z)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pi") (LABEL_TAC "po"))) THEN
  SUBGOAL_THEN
   `finite_gl_embedding (l:B ring) ((bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) y)
     IN U /\
    finite_gl_embedding l (bm (z:(B->bool)->lsa_lf^2^2)) IN U`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LSA_LEVEL_MEMBER THEN
    MAP_EVERY EXISTS_TAC [`t:(B->bool)->bool`; `s:(B->bool)->bool`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THENL
     [LSA_USE_TAC "yi" [`q:B->bool`] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "yb" MP_TAC;
      LSA_USE_TAC "zi" [`q:B->bool`] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "zb" MP_TAC] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `(pf:lsa_fa^2^2->complex)
    (group_mul (general_linear_group(finite_adele_ring(ring_of_integers (l:B
      ring))):(lsa_fa^2^2)group) ((bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) y)
      (group_mul (general_linear_group(finite_adele_ring(ring_of_integers (l:B
      ring))):(lsa_fa^2^2)group) (bm x) (bm z)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `t:(B->bool)->bool`; `s:(B->bool)->bool`;
      `U:lsa_ad^2^2->bool`; `ph:lsa_ad^2^2->complex`;
      `pa:lsa_ia^2^2->complex`; `pf:lsa_fa^2^2->complex`; `a0:lsa_ia^2^2`;
      `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) (group_mul (product_group
        (s:(B->bool)->bool) (\q:B->bool. (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
        q)):(lsa_lf^2^2)group))) y (group_mul (product_group
        (s:(B->bool)->bool) (\q:B->bool. (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
        q)):(lsa_lf^2^2)group))) x z))`;
      `group_mul (general_linear_group(finite_adele_ring(ring_of_integers (l:B
        ring))):(lsa_fa^2^2)group) ((bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) y)
        (group_mul (general_linear_group(finite_adele_ring(ring_of_integers
        (l:B ring))):(lsa_fa^2^2)group) (bm x) (bm z))`]
     LSA_FIN_EQ) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
      LSA_USE_TAC "pr" [`q:B->bool`] THEN STRIP_TAC THEN
      LSA_USE_TAC "pi" [`q:B->bool`] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`l:B ring`; `q:B->bool`; `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) y`;
        `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) x`;
          `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) z`] LSA_COMPONENT_MUL3)
          THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      LSA_USE_TAC "yi" [`q:B->bool`] THEN DISCH_THEN SUBST1_TAC THEN
      LSA_USE_TAC "xi" [`q:B->bool`] THEN DISCH_THEN SUBST1_TAC THEN
      LSA_USE_TAC "zi" [`q:B->bool`] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[PRODUCT_GROUP; RESTRICTION] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "po" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`l:B ring`; `q:B->bool`; `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) y`;
        `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) x`;
          `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) z`] LSA_COMPONENT_MUL3)
          THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP] THEN CONJ_TAC THENL
       [USE_THEN "yo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP] THEN CONJ_TAC THENL
       [USE_THEN "xo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "zo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `U:lsa_ad^2^2->bool`; `ph:lsa_ad^2^2->complex`;
    `pa:lsa_ia^2^2->complex`; `pf:lsa_fa^2^2->complex`; `a0:lsa_ia^2^2`;
    `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) y`; `group_mul
      (general_linear_group(finite_adele_ring(ring_of_integers (l:B
      ring))):(lsa_fa^2^2)group) ((bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) x)
      (bm z)`] LSA_FIN_INVARIANT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `U:lsa_ad^2^2->bool`; `ph:lsa_ad^2^2->complex`;
    `pa:lsa_ia^2^2->complex`; `pf:lsa_fa^2^2->complex`; `a0:lsa_ia^2^2`;
    `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) z`;
      `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) x`] LSA_FIN_INVARIANT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* The value of the finite factor at a finite adelic matrix b: if pf (bm x)  *)
(* is the sum over j < m of the tensors of the functions fj j at x, and      *)
(* ffn j is a finite factor with the components fj j (the two clauses of a   *)
(* unit factorization over s), then pf b is the sum of the ffn j b. If b is  *)
(* integral outside s, b and bm of its components at s have the same value   *)
(* of pf (LSA_FIN_EQ); otherwise both sides are 0.                           *)
(* ------------------------------------------------------------------------- *)

let LSA_FIN_VSUM_POINT = prove
 (`!(l:B ring) (t:(B->bool)->bool) (s:(B->bool)->bool) (U:lsa_ad^2^2->bool)
   (ph:lsa_ad^2^2->complex) (pa:lsa_ia^2^2->complex) (pf:lsa_fa^2^2->complex)
   (a0:lsa_ia^2^2) (bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) (m:num)
    (fj:num->(B->bool)->lsa_lf^2^2->complex) (ffn:num->lsa_fa^2^2->complex)
    (b:lsa_fa^2^2).
        number_field (l:B ring) /\ cbd_level l t U /\ t SUBSET s /\ (!q. q IN s
          ==> prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})) /\
          is_bi_invariant_under l U ph /\ (!gx. gx IN group_carrier
          (general_linear_group(adele_ring (l:B ring)):(lsa_ad^2^2)group) ==>
          ph gx = pa(lambda i j. FST(gx$i$j)) * pf(lambda i j. SND(gx$i$j))) /\
          a0 IN group_carrier (general_linear_group(infinite_adele_ring (l:B
          ring)):(lsa_ia^2^2)group) /\ ~(pa a0 = Cx(&0)) /\ (!x. x IN
          group_carrier (product_group (s:(B->bool)->bool) (\q:B->bool.
          (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group))) ==> bm x IN
          group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\ (!q. q IN s ==> ((lambda i j. ((bm
          x:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) = x q) /\ (!q. prime_ideal
          (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l}) /\ ~(q IN s) ==>
          ((lambda i j. ((bm x:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
          local_integral_set l q)) /\
        (!gx. gx IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\
             (?q. prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0
               l}) /\ ~(q IN s) /\
                  ~(((lambda i j. ((gx:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
                    local_integral_set l q))
             ==> pf gx = Cx(&0)) /\
        (!x. x IN group_carrier (product_group (s:(B->bool)->bool) (\q:B->bool.
          (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group)))
             ==> pf (bm x) =
                 vsum {j | j < m} (\j. cproduct s (\q. fj j q (x q)))) /\
        (!j. j < m
             ==> (!gx. gx IN group_carrier
               (general_linear_group(finite_adele_ring(ring_of_integers (l:B
               ring))):(lsa_fa^2^2)group) /\
                      (!q. prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q =
                        {ring_0 l}) /\ ~(q IN s)
                           ==> ((lambda i j. ((gx:lsa_fa^2^2)$i$j)
                             q):lsa_lf^2^2) IN local_integral_set l q)
                      ==> ffn j gx = cproduct s (\q. fj j q ((lambda i j.
                        ((gx:lsa_fa^2^2)$i$j) q):lsa_lf^2^2))) /\
                 (!gx. gx IN group_carrier
                   (general_linear_group(finite_adele_ring(ring_of_integers
                   (l:B ring))):(lsa_fa^2^2)group) /\
                      (?q. prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q =
                        {ring_0 l}) /\ ~(q IN s) /\
                           ~(((lambda i j. ((gx:lsa_fa^2^2)$i$j) q):lsa_lf^2^2)
                             IN local_integral_set l q))
                      ==> ffn j gx = Cx(&0))) /\
        b IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group)
        ==> pf b = vsum {j | j < m} (\j. ffn j b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths] THEN
    LABEL_TAC "pr" (el 3 ths) THEN ASSUME_TAC(el 4 ths) THEN
    LABEL_TAC "fac" (el 5 ths) THEN
    MAP_EVERY ASSUME_TAC [el 6 ths; el 7 ths] THEN
    LABEL_TAC "bb" (el 8 ths) THEN LABEL_TAC "van" (el 9 ths) THEN
    LABEL_TAC "sum" (el 10 ths) THEN LABEL_TAC "uf" (el 11 ths) THEN
    ASSUME_TAC(el 12 ths)) THEN
  ASM_CASES_TAC
   `!q. prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l}) /\ ~(q
     IN s)
        ==> ((lambda i j. ((b:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
          local_integral_set l q`
  THENL
   [POP_ASSUM(LABEL_TAC "int") THEN
    SUBGOAL_THEN
     `RESTRICTION s (\q:B->bool. ((lambda i j. ((b:lsa_fa^2^2)$i$j)
       q):lsa_lf^2^2)) IN group_carrier (product_group (s:(B->bool)->bool)
       (\q:B->bool. (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (l:B ring)) q)):(lsa_lf^2^2)group)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
      LSA_USE_TAC "pr" [`q:B->bool`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] STF_COMPONENT_CLAUSES) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_INTEGERS];
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    LSA_USE_TAC "bb" [`RESTRICTION s (\q:B->bool. ((lambda i j.
      ((b:lsa_fa^2^2)$i$j) q):lsa_lf^2^2))`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "xi") (LABEL_TAC "xo"))) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `t:(B->bool)->bool`; `s:(B->bool)->bool`;
      `U:lsa_ad^2^2->bool`; `ph:lsa_ad^2^2->complex`;
      `pa:lsa_ia^2^2->complex`; `pf:lsa_fa^2^2->complex`; `a0:lsa_ia^2^2`;
      `b:lsa_fa^2^2`;
      `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) (RESTRICTION s (\q:B->bool.
        ((lambda i j. ((b:lsa_fa^2^2)$i$j) q):lsa_lf^2^2)))`] LSA_FIN_EQ) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        LSA_USE_TAC "xi" [`q:B->bool`] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
         [USE_THEN "int" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "xo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      DISCH_THEN SUBST1_TAC] THEN
    LSA_USE_TAC "sum" [`RESTRICTION s (\q:B->bool. ((lambda i j.
      ((b:lsa_fa^2^2)$i$j) q):lsa_lf^2^2))`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    LSA_USE_TAC "uf" [`j:num`] THEN
    DISCH_THEN(MP_TAC o SPEC `b:lsa_fa^2^2` o CONJUNCT1) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "int" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[];
    POP_ASSUM(LABEL_TAC "nint") THEN
    SUBGOAL_THEN
     `?q. prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l}) /\
       ~(q IN s) /\
          ~(((lambda i j. ((b:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
            local_integral_set l q)`
    (LABEL_TAC "ex") THENL
     [USE_THEN "nint" MP_TAC THEN MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "van" (MP_TAC o SPEC `b:lsa_fa^2^2`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "ex" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    LSA_USE_TAC "uf" [`j:num`] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "ex" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The core of LS_ABOVE, over l alone. Let U be a level with bad set t, s a  *)
(* finite nonempty set of nonzero primes that contains t, and ph a function  *)
(* that is bi-invariant under U, is 0 off GL2 of the adeles and is pa * pf   *)
(* on it, with pa in the archimedean algebra and pf a finite test factor     *)
(* that vanishes at the matrices that are not integral at some prime outside *)
(* s. Then ph is a test function for s. If pa is 0 the sum has no terms.     *)
(* Otherwise x |-> pf (bm x) is a finite sum of tensors of local test        *)
(* functions that are invariant under the local images of U                  *)
(* (PRODUCT_GROUP_BI_INVARIANT_VSUM_TENSORS with LSA_PSI_SUPPORT and         *)
(* LSA_PSI_INVARIANT), each tensor is the family of components of a pure     *)
(* test function with the archimedean factor pa (STF_PURE_EXISTS_GEN), and   *)
(* ph is the sum of these (LSA_FIN_VSUM_POINT).                              *)
(* ------------------------------------------------------------------------- *)

let LSA_FIN_FACTOR_TEST_FN = prove
 (`!(l:B ring) (t:(B->bool)->bool) (s:(B->bool)->bool) (U:lsa_ad^2^2->bool)
   (ph:lsa_ad^2^2->complex) (pa:lsa_ia^2^2->complex) (pf:lsa_fa^2^2->complex).
        number_field (l:B ring) /\ cbd_level l t U /\ t SUBSET s /\ (!q. q IN s
          ==> prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})) /\
          FINITE s /\ ~(s = {}) /\
        is_bi_invariant_under l U ph /\
        (!gx. ~(gx IN group_carrier (general_linear_group(adele_ring (l:B
          ring)):(lsa_ad^2^2)group)) ==> ph gx = Cx(&0)) /\
        (!gx. gx IN group_carrier (general_linear_group(adele_ring (l:B
          ring)):(lsa_ad^2^2)group)
             ==> ph gx = pa(lambda i j. FST(gx$i$j)) *
                        pf(lambda i j. SND(gx$i$j))) /\
        pa IN cbd_arch_algebra l (cbd_ktypes l) /\
        is_fin_test_factor l pf /\
        (!gx. gx IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers (l:B
          ring))):(lsa_fa^2^2)group) /\
             (?q. prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0
               l}) /\ ~(q IN s) /\
                  ~(((lambda i j. ((gx:lsa_fa^2^2)$i$j) q):lsa_lf^2^2) IN
                    local_integral_set l q))
             ==> pf gx = Cx(&0))
        ==> cbd_test_fn l (cbd_ktypes l) U s ph`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths] THEN
    LABEL_TAC "pr" (el 3 ths) THEN
    MAP_EVERY ASSUME_TAC [el 4 ths; el 5 ths; el 6 ths] THEN
    LABEL_TAC "off" (el 7 ths) THEN LABEL_TAC "fac" (el 8 ths) THEN
    ASSUME_TAC(el 9 ths) THEN LABEL_TAC "van" (el 11 ths) THEN
    MP_TAC(el 10 ths)) THEN
  REWRITE_TAC[is_fin_test_factor; LET_DEF; LET_END_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(X_CHOOSE_THEN `cf:lsa_fa^2^2->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp")) o CONJUNCT2) THEN
  ASM_CASES_TAC
   `!a:lsa_ia^2^2. a IN group_carrier (general_linear_group(infinite_adele_ring
     (l:B ring)):(lsa_ia^2^2)group)
                   ==> (pa:lsa_ia^2^2->complex) a = Cx(&0)`
  THENL
   [POP_ASSUM(LABEL_TAC "pz") THEN REWRITE_TAC[cbd_test_fn] THEN
    MAP_EVERY EXISTS_TAC
     [`0`; `(\j gx. Cx(&0)):num->lsa_ad^2^2->complex`] THEN
    REWRITE_TAC[CONJUNCT1 LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0;
                FUN_EQ_THM] THEN
    X_GEN_TAC `gx:lsa_ad^2^2` THEN
    ASM_CASES_TAC `(gx:lsa_ad^2^2) IN group_carrier
      (general_linear_group(adele_ring (l:B ring)):(lsa_ad^2^2)group)` THENL
     [LSA_USE_TAC "fac" [`gx:lsa_ad^2^2`] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM ring_matrix_map] THEN
      SUBGOAL_THEN
       `(pa:lsa_ia^2^2->complex) (ring_matrix_map FST (gx:lsa_ad^2^2)) =
        Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO]) THEN
      USE_THEN "pz" MATCH_MP_TAC THEN
      MP_TAC(ISPEC `l:B ring` STFC_ADELE_PARTS) THEN
      DISCH_THEN(MP_TAC o SPEC `gx:lsa_ad^2^2` o CONJUNCT1) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      USE_THEN "off" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  POP_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:lsa_ia^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `s:(B->bool)->bool`] LSA_PRESCRIBED) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "pr" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2`
    (LABEL_TAC "bb")) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `s:(B->bool)->bool`; `pf:lsa_fa^2^2->complex`;
    `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2)`; `cf:lsa_fa^2^2->bool`]
      LSA_PSI_SUPPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "psupp")) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `t:(B->bool)->bool`; `s:(B->bool)->bool`;
    `U:lsa_ad^2^2->bool`; `ph:lsa_ad^2^2->complex`;
    `pa:lsa_ia^2^2->complex`; `pf:lsa_fa^2^2->complex`; `a0:lsa_ia^2^2`;
    `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2)`] LSA_PSI_INVARIANT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "pinv") THEN
  MP_TAC(ISPECL
   [`s:(B->bool)->bool`; lsa_glq; lsa_topq; `(\q:B->bool. IMAGE (local_at (l:B
     ring) q) (U:lsa_ad^2^2->bool))`;
    `cartesian_product (s:(B->bool)->bool)
       (\q. IMAGE (\b:lsa_fa^2^2. ((lambda i j. ((b:lsa_fa^2^2)$i$j)
         q):lsa_lf^2^2)) (cf:lsa_fa^2^2->bool))`;
    `\x:(B->bool)->lsa_lf^2^2. (pf:lsa_fa^2^2->complex)
      ((bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2) x)`]
    PRODUCT_GROUP_BI_INVARIANT_VSUM_TENSORS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
      LSA_USE_TAC "pr" [`q:B->bool`] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC STF_TOPOLOGICAL_GROUP_LOCAL THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        MATCH_MP_TAC LSA_LEVEL_LOCAL THEN
        EXISTS_TAC `t:(B->bool)->bool` THEN ASM_REWRITE_TAC[]];
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "psupp" ACCEPT_TAC;
      USE_THEN "pinv" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `fj:num->(B->bool)->lsa_lf^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "fjq") (LABEL_TAC "sum")))) THEN
  SUBGOAL_THEN
   `?(tt:num->lsa_ad^2^2->complex) (ffn:num->lsa_fa^2^2->complex).
       !j. j < m
           ==> (!gx. ~(gx IN group_carrier (general_linear_group(adele_ring
             (l:B ring)):(lsa_ad^2^2)group)) ==> tt j gx = Cx(&0)) /\
               is_unit_factorization l s (tt j) pa (ffn j) (fj j) /\
               cbd_pure_test_fn l (cbd_ktypes l) U s (tt j)`
  (X_CHOOSE_THEN `tt:num->lsa_ad^2^2->complex`
    (X_CHOOSE_THEN `ffn:num->lsa_fa^2^2->complex` (LABEL_TAC "tt"))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC STF_PURE_EXISTS_GEN THEN
    EXISTS_TAC `t:(B->bool)->bool` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    LSA_USE_TAC "fjq" [`j:num`; `q:B->bool`] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF] THEN
      REPEAT CONJ_TAC THENL
       [ACCEPT_TAC(CONJUNCT1 th);
        ACCEPT_TAC(CONJUNCT1(CONJUNCT2 th));
        ACCEPT_TAC(CONJUNCT2(CONJUNCT2 th))]);
    ALL_TAC] THEN
  REWRITE_TAC[cbd_test_fn] THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `tt:num->lsa_ad^2^2->complex`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN LSA_USE_TAC "tt" [`j:num`] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gx:lsa_ad^2^2` THEN
  ASM_CASES_TAC `(gx:lsa_ad^2^2) IN group_carrier
    (general_linear_group(adele_ring (l:B ring)):(lsa_ad^2^2)group)` THENL
   [ALL_TAC;
    USE_THEN "off" (MP_TAC o SPEC `gx:lsa_ad^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    LSA_USE_TAC "tt" [`j:num`] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC] THEN
  MP_TAC(ISPEC `l:B ring` STFC_ADELE_PARTS) THEN
  DISCH_THEN(MP_TAC o SPEC `gx:lsa_ad^2^2` o CONJUNCT1) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  LSA_USE_TAC "fac" [`gx:lsa_ad^2^2`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM ring_matrix_map] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {j | j < m}
         (\j. (pa:lsa_ia^2^2->complex) (ring_matrix_map FST (gx:lsa_ad^2^2)) *
              (ffn:num->lsa_fa^2^2->complex) j (ring_matrix_map SND gx))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `t:(B->bool)->bool`; `s:(B->bool)->bool`;
      `U:lsa_ad^2^2->bool`; `ph:lsa_ad^2^2->complex`;
      `pa:lsa_ia^2^2->complex`; `pf:lsa_fa^2^2->complex`; `a0:lsa_ia^2^2`;
      `(bm:((B->bool)->lsa_lf^2^2)->lsa_fa^2^2)`; `m:num`;
        `fj:num->(B->bool)->lsa_lf^2^2->complex`;
      `ffn:num->lsa_fa^2^2->complex`;
      `ring_matrix_map SND (gx:lsa_ad^2^2):lsa_fa^2^2`]
      LSA_FIN_VSUM_POINT) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN LSA_USE_TAC "tt" [`j:num`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[is_unit_factorization; RING_OF_INTEGERS] THEN
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      CONJ_TAC THENL [ACCEPT_TAC(el 3 ths); ACCEPT_TAC(el 4 ths)]);
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN LSA_USE_TAC "tt" [`j:num`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[is_unit_factorization] THEN
    DISCH_THEN(MP_TAC o SPEC `gx:lsa_ad^2^2` o last o CONJUNCTS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM ring_matrix_map] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* A pure test function above over the empty set of primes of k is a pure    *)
(* test function over the empty set of primes of l: the finite factor is 1   *)
(* at the matrices that are integral everywhere and 0 elsewhere, in both     *)
(* vocabularies (LSA_SEMILOCAL_INTEGRAL_IFF, LSA_PRIME_BELOW).               *)
(* ------------------------------------------------------------------------- *)

let LSA_PURE_EMPTY = prove
 (`!(k:A ring) (l:B ring) h (U:lsa_ad^2^2->bool) (ph:lsa_ad^2^2->complex).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        cbd_pure_test_fn_above (k,l) h (cbd_ktypes l) U {} ph
        ==> cbd_pure_test_fn l (cbd_ktypes l) U {} ph`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_pure_test_fn_above; cbd_pure_test_fn; FINITE_EMPTY;
              NOT_IN_EMPTY] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 4 ths; el 5 ths] THEN
    MP_TAC(el 6 ths)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pa:lsa_ia^2^2->complex`
   (X_CHOOSE_THEN `pf:lsa_fa^2^2->complex`
     (X_CHOOSE_THEN `ps:(A->bool)->lsa_fa^2^2->complex`
       (CONJUNCTS_THEN2 (LABEL_TAC "sf") ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`pa:lsa_ia^2^2->complex`; `pf:lsa_fa^2^2->complex`;
    `(\q x. Cx(&0)):(B->bool)->lsa_lf^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "sf" MP_TAC THEN
  REWRITE_TAC[is_semilocal_factorization; is_unit_factorization;
              NOT_IN_EMPTY; CPRODUCT_CLAUSES; RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths] THEN
    LABEL_TAC "s4" (el 2 ths) THEN LABEL_TAC "s5" (el 3 ths) THEN
    LABEL_TAC "s6" (el 4 ths)) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `gx:lsa_fa^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "int")) THEN
    USE_THEN "s4" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                  `gx:lsa_fa^2^2`] LSA_SEMILOCAL_INTEGRAL_IFF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "int" MATCH_MP_TAC THEN
    MATCH_MP_TAC PRIME_FIBRE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `p:A->bool`] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    X_GEN_TAC `gx:lsa_fa^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC)) THEN
    USE_THEN "s5" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
      LSA_PRIME_BELOW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                  `gx:lsa_fa^2^2`] LSA_SEMILOCAL_INTEGRAL_IFF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `q:B->bool`) THEN ASM_REWRITE_TAC[];
    USE_THEN "s6" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A pure test function above, for a level whose bad primes lie above a      *)
(* subset of s, is a test function over the primes above s. For s empty it   *)
(* is LSA_PURE_EMPTY; otherwise it is LSA_FIN_FACTOR_TEST_FN at the primes   *)
(* above s: the finite factor of a semi-local factorization vanishes at the  *)
(* matrices that are not integral at a prime outside the primes above s (the *)
(* prime below it is outside s, and the semi-local component there is not    *)
(* integral).                                                                *)
(* ------------------------------------------------------------------------- *)

let LSA_PURE_ABOVE_TEST_FN = prove
 (`!(k:A ring) (l:B ring) h s0 s (U:lsa_ad^2^2->bool)
    (ph:lsa_ad^2^2->complex).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        FINITE s /\
        (!p. p IN s
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
        s0 SUBSET s /\
        cbd_level l (cbd_primes_above (k,l) h s0) U /\
        cbd_pure_test_fn_above (k,l) h (cbd_ktypes l) U s ph
        ==> cbd_test_fn l (cbd_ktypes l) U (cbd_primes_above (k,l) h s) ph`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths] THEN
    LABEL_TAC "pr" (el 4 ths) THEN
    MAP_EVERY ASSUME_TAC [el 5 ths; el 6 ths] THEN
    LABEL_TAC "pure" (el 7 ths)) THEN
  ASM_CASES_TAC `s:(A->bool)->bool = {}` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC STF_PURE_IMP_TEST_FN THEN
    SUBGOAL_THEN `cbd_primes_above (k:A ring,l:B ring) h {} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[cbd_primes_above; EXTENSION; IN_UNIONS; EXISTS_IN_GSPEC;
                  NOT_IN_EMPTY];
      ALL_TAC] THEN
    MATCH_MP_TAC LSA_PURE_EMPTY THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "pure" MP_TAC THEN REWRITE_TAC[cbd_pure_test_fn_above] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    X_CHOOSE_THEN `c:lsa_ad^2^2->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "csupp")) (el 3 ths) THEN
    ASSUME_TAC(el 4 ths) THEN MP_TAC(el 5 ths)) THEN
  DISCH_THEN(X_CHOOSE_THEN `pa:lsa_ia^2^2->complex`
   (X_CHOOSE_THEN `pf:lsa_fa^2^2->complex`
     (X_CHOOSE_THEN `ps:(A->bool)->lsa_fa^2^2->complex`
       (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  REWRITE_TAC[is_semilocal_factorization; RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 1 ths) THEN LABEL_TAC "s5" (el 4 ths) THEN
    LABEL_TAC "s6" (el 5 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:(A->bool)->bool`]
    LSA_PRIMES_ABOVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prl")) THEN
  MATCH_MP_TAC LSA_FIN_FACTOR_TEST_FN THEN
  MAP_EVERY EXISTS_TAC
   [`cbd_primes_above (k:A ring,l:B ring) h s0`;
    `pa:lsa_ia^2^2->complex`; `pf:lsa_fa^2^2->complex`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[cbd_primes_above] THEN MATCH_MP_TAC SUBSET_UNIONS THEN
    UNDISCH_TAC `(s0:(A->bool)->bool) SUBSET s` THEN SET_TAC[];
    UNDISCH_TAC `~(s:(A->bool)->bool = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `p:A->bool`) THEN
    LSA_USE_TAC "pr" [`p:A->bool`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      LSA_FIBRE_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `q:B->bool`) THEN EXISTS_TAC `q:B->bool` THEN
    REWRITE_TAC[cbd_primes_above; IN_UNIONS; EXISTS_IN_GSPEC] THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `gx:lsa_ad^2^2` THEN DISCH_TAC THEN
    USE_THEN "csupp" MATCH_MP_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(general_linear_topology (adele_ring (l:B ring))
      (adele_topology l):(lsa_ad^2^2)topology)`; `c:lsa_ad^2^2->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `gx:lsa_ad^2^2`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `b:lsa_fa^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC)) THEN
    USE_THEN "s5" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
      LSA_PRIME_BELOW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `~((q:B->bool) IN cbd_primes_above (k:A ring,l:B ring) h s)` THEN
      REWRITE_TAC[cbd_primes_above; IN_UNIONS; EXISTS_IN_GSPEC] THEN
      EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                    `b:lsa_fa^2^2`] LSA_SEMILOCAL_INTEGRAL_IFF) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `q:B->bool`) THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* LS_ABOVE: for a level whose bad primes are the primes above a subset of   *)
(* s, the test functions above over s (finite sums of pure tensors with      *)
(* semi-local components) are the test functions over the primes above s.    *)
(* From left to right every term is a finite sum of pure test functions      *)
(* (LSA_PURE_ABOVE_TEST_FN), and finite sums of finite sums are finite sums  *)
(* (VSUM_NUMSEG_LT_FAMILY_CLOSED). From right to left every term is a pure   *)
(* test function above, with the same archimedean and finite factors         *)
(* (LS_ABOVE_PURE).                                                          *)
(* ------------------------------------------------------------------------- *)

let LS_ABOVE = prove
 (`!(k:A ring) (l:B ring) h sg U s0 s ph.
     cbd_cyclic_extension (k,l) h sg /\
     FINITE s /\
     (!p. p IN s
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     s0 SUBSET s /\
     cbd_level l (cbd_primes_above (k,l) h s0) U
     ==> (cbd_test_fn_above (k,l) h (cbd_ktypes l) U s ph <=>
          cbd_test_fn l (cbd_ktypes l) U (cbd_primes_above (k,l) h s) ph)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let cs = CONJUNCTS(REWRITE_RULE[cbd_cyclic_extension] (el 0 ths)) in
    ASSUME_TAC(el 0 ths) THEN
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs] THEN
    ASSUME_TAC(el 1 ths) THEN LABEL_TAC "pr" (el 2 ths) THEN
    MAP_EVERY ASSUME_TAC [el 3 ths; el 4 ths]) THEN
  EQ_TAC THENL
   [REWRITE_TAC[cbd_test_fn_above] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num`
     (X_CHOOSE_THEN `pj:num->lsa_ad^2^2->complex`
       (CONJUNCTS_THEN2 (LABEL_TAC "pure") SUBST1_TAC))) THEN
    MP_TAC(ISPECL
     [`cbd_pure_test_fn (l:B ring) (cbd_ktypes l) (U:lsa_ad^2^2->bool)
         (cbd_primes_above (k:A ring,l) h s)`;
      `m:num`; `pj:num->lsa_ad^2^2->complex`]
      VSUM_NUMSEG_LT_FAMILY_CLOSED) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `s0:(A->bool)->bool`;
        `s:(A->bool)->bool`; `U:lsa_ad^2^2->bool`;
        `(pj:num->lsa_ad^2^2->complex) i`] LSA_PURE_ABOVE_TEST_FN) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        USE_THEN "pure" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[cbd_test_fn; FUN_EQ_THM];
      REWRITE_TAC[cbd_test_fn; FUN_EQ_THM]];
    REWRITE_TAC[cbd_test_fn; cbd_test_fn_above] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `fj:num->lsa_ad^2^2->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pure")
     (fun th -> REWRITE_TAC[th])) THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    LSA_USE_TAC "pure" [`j:num`] THEN
    REWRITE_TAC[cbd_pure_test_fn; cbd_pure_test_fn_above] THEN
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "pr" ACCEPT_TAC;
        ACCEPT_TAC(el 2 ths);
        ACCEPT_TAC(el 3 ths);
        ACCEPT_TAC(el 4 ths);
        MP_TAC(el 5 ths)]) THEN
    DISCH_THEN(X_CHOOSE_THEN `fa:lsa_ia^2^2->complex`
     (X_CHOOSE_THEN `ffn:lsa_fa^2^2->complex`
       (X_CHOOSE_THEN `fs:(B->bool)->lsa_lf^2^2->complex`
         STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`fa:lsa_ia^2^2->complex`; `ffn:lsa_fa^2^2->complex`;
      `\p:A->bool. cbd_fibre_tensor (k:A ring,l:B ring) h p
                     (fs:(B->bool)->lsa_lf^2^2->complex)`] THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC LS_ABOVE_PURE THEN EXISTS_TAC `sg:B->B` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* End: the abbreviations of this file go; interface and flag restored.      *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "lsa_lf";;
remove_type_abbrev "lsa_fa";;
remove_type_abbrev "lsa_ia";;
remove_type_abbrev "lsa_ad";;
the_interface := cbd_split_above_saved_interface;;
type_invention_error := cbd_split_above_saved_tie;;
