(* ========================================================================= *)
(* Langlands-Tunnell at 3: the seed eigensystem at the primes over an        *)
(* auxiliary prime p with Frobenius elements of order 8, and its invariance  *)
(* under the Galois group of K6 over Q0. Here L is a number field, Galois    *)
(* over Q0 = subfield_generated L {} with group G = galois_group(Q0,L) I     *)
(* isomorphic to GL2(Z/3) through e (the hypotheses of LT_DIHEDRAL_FORM), K  *)
(* and K6 are the fixed fields of lt_det_ker L e and of the quaternion       *)
(* group H = lt_quat_h L e, and the seed is eigensystem_map lt_iota          *)
(* (lt_lift_trace_seed L e H): its values at a prime w of K6 are lt_iota of  *)
(* the trace and of the determinant of lt_lift_of(e(lt_seed_frob L H w))     *)
(* (FLT/ltgalois.ml).                                                        *)
(*                                                                           *)
(* PART 1, GENERAL LEMMAS.                                                   *)
(*   GL2_MOD_3_ORDER_8_DET_TRACE, GL2_MOD_3_ELEMENT_ORDER_8_EQ: an element   *)
(*     of GL2(Z/3) has order 8                                               *)
(*     exactly when its determinant is 2 and its trace is not 0; its square  *)
(*     then has determinant 1 and trace 0                                    *)
(*   NUMBER_FIELD_PRIME_IDEAL_LYING_OVER: over a                             *)
(*     nonzero prime of the integers of k there is a prime of the integers   *)
(*     of l, whose contraction it is                                         *)
(*   NUMBER_FIELD_INERTIA_GROUP_TRIVIAL_Q: for                               *)
(*     L Galois over its prime subfield, the inertia group at a prime over   *)
(*     a rational prime is trivial exactly when the ramification index over  *)
(*     the integers is 1                                                     *)
(*                                                                           *)
(* PART 2, GENERAL STATEMENTS OF FLT.                                        *)
(*   LT_REL_DEG_CONJUGATION: lt_rel_deg G H is invariant under               *)
(*     conjugation when H is a normal subgroup of G                          *)
(*                                                                           *)
(* PART 3, THE SEED AT CONJUGATE PRIMES.                                     *)
(*   LTSF_PRIME_ABOVE           a prime of a subfield of L that contains a   *)
(*                              rational prime lies under a prime of L       *)
(*   LTSF_SEED_FROB_SAME_PRIME  the key lemma: for a normal subgroup H and   *)
(*                              an unramified rational prime l, the seed     *)
(*                              elements at two primes of the fixed field of *)
(*                              H over l are conjugate in G                  *)
(*   LTSF_SEED_FROB_CONJUGATE, LT_SEED_FROB_CONJUGATE                        *)
(*                              outside a finite set, the seed element at    *)
(*                              IMAGE s P is a conjugate of the one at P     *)
(*   G1_SEED_INVARIANT          the main statement                           *)
(*                                                                           *)
(* PART 4, THE SEED AT A PRIME WITH FROBENIUS OF ORDER 8.                    *)
(*   LTSF_ORDER_EIGHT           an element of order 8 of G: determinant 2,   *)
(*                              order 2 modulo H and modulo lt_det_ker L e   *)
(*   LTSF_LIFT_TRACE_ZERO       the lift of determinant 1 and trace 0 has    *)
(*                              the values 0 and 1                           *)
(*   LTSF_SEED_FROB_ORDER_EIGHT, LT_SEED_AT_FROBENIUS_ORDER_EIGHT            *)
(*                              the seed is (0,1) under a prime of L with    *)
(*                              trivial inertia and Frobenius of order 8     *)
(*   LTSF_PRIMES_OVER_CARD      (number of primes over p of the fixed field  *)
(*                              of H) * n = degree, when p is unramified     *)
(*                              and all Frobenius elements over p have       *)
(*                              order n modulo H                             *)
(*   G1_SEED_AT_P               the main statement                           *)
(*                                                                           *)
(* Method. The seed element lt_seed_frob L H w is defined through a chosen   *)
(* prime of L over w; by LT_G4_DEGD of FLT/ltresidual.ml it is a             *)
(* conjugate under H of Frob(Q)^d, d the order of Frob(Q) modulo H, for      *)
(* every prime Q of L over w with ramification index 1 over the integers,    *)
(* and the residue degree of w is d. So at two primes of K6 over the same    *)
(* unramified rational prime the seed elements are conjugate in G (G is      *)
(* transitive on the primes of L over l, and H is normal), and trace and     *)
(* determinant of lt_lift_of o e are class functions: this gives the         *)
(* invariance, without lifting the automorphism s of K6 to L. An element of  *)
(* order 8 of GL2(Z/3) has determinant 2 and its square has determinant 1    *)
(* and trace 0 (by computation over the 81 matrices): this gives d = 2 for   *)
(* K6 and for K, the values (0,1), and the numbers 6 / 2 and 2 / 2 of primes *)
(* by the fundamental identity. The hypothesis lt_det_dictionary_row L e of  *)
(* the main statements is not used.                                          *)
(*                                                                           *)
(* Loading: the three needs lines below, in this order (they are the first   *)
(* three needs lines of FLT/cbd_tower.ml). Files under them use eta as       *)
(* a variable (FLT/complexaux.ml, mf_alcoeff.ml), and eta is a constant      *)
(* once FLT/cbd_defs.ml is loaded: after cbd_defs.ml these                   *)
(* lines load only between hide_constant "eta" and unhide_constant "eta".    *)
(* So the file hides eta around its                                          *)
(* needs lines and leaves it as it was on entry: it does not matter whether  *)
(* cbd_defs.ml is loaded before or after it. The file pins the numeral       *)
(* priorities after its needs lines and restores the interface at its end.   *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 16 theorems of this file are kept.  *)

let cbd_seed_frob_saved_tie = !type_invention_error;;
let cbd_seed_frob_eta_hidden = is_hidden "eta";;
hide_constant "eta";;
type_invention_error := false;;
needs "FLT/ltcentralchar.ml";;
type_invention_error := false;;
needs "FLT/ltcuberoots.ml";;
type_invention_error := false;;
needs "FLT/ltdihedralgalois.ml";;
if not cbd_seed_frob_eta_hidden then unhide_constant "eta";;
type_invention_error := true;;

let cbd_seed_frob_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. GENERAL LEMMAS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Elements of order 8 of GL2(Z/3): they are the elements of determinant -1  *)
(* and trace other than 0 (the converse of GL2_MOD_3_ELEMENT_ORDER_8), and   *)
(* their squares have determinant 1 and trace 0. By computation over the 81  *)
(* matrices.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GL2_MOD_3_ORDER_8_DET_TRACE = prove
 (`!x:int^2^2.
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        group_element_order (general_linear_group(integer_mod_ring 3)) x = 8
        ==> ring_matrix_det (integer_mod_ring 3) x = &2 /\
            ~(ring_matrix_trace (integer_mod_ring 3) x = &0) /\
            ring_matrix_det (integer_mod_ring 3)
              (group_pow (general_linear_group(integer_mod_ring 3)) x 2) =
            &1 /\
            ring_matrix_trace (integer_mod_ring 3)
              (group_pow (general_linear_group(integer_mod_ring 3)) x 2) =
            &0`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(group_pow (general_linear_group(integer_mod_ring 3)) (x:int^2^2) 4 =
      group_id (general_linear_group(integer_mod_ring 3))) /\
    ~(group_pow (general_linear_group(integer_mod_ring 3)) (x:int^2^2) 6 =
      group_id (general_linear_group(integer_mod_ring 3)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(x:int^2^2) IN
    group_carrier(general_linear_group(integer_mod_ring 3))` THEN
  SPEC_TAC(`x:int^2^2`,`x:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_3_CARRIER; IMP_CONJ] THEN
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 4 (DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[RING_UNIT_INTEGER_MOD_RING_3] THEN
  RING_MAT2_MOD_3_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lying over for number fields, with the contraction: over a nonzero prime  *)
(* p of the integers of k there is a prime P of the integers of l, and p is  *)
(* its contraction (from NUMBER_FIELD_PRIME_IDEALS_ABOVE and                 *)
(* RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION).                                *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_PRIME_IDEAL_LYING_OVER = prove
 (`!k:A ring l:B ring h p.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ?P. prime_ideal (ring_of_integers l) P /\
                IMAGE h p SUBSET P /\
                {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} = p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In a number field L that is Galois over its prime subfield, the inertia   *)
(* group at a prime Q over the rational prime l is trivial exactly when the  *)
(* ramification index of Q over the integers is 1 (the equivalence behind    *)
(* LT_G9_UNRAM_INERTIA of FLT/ltresidual.ml, which is one direction;         *)
(* from NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP).                              *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_INERTIA_GROUP_TRIVIAL_Q = prove
 (`!(L:A ring) l Q.
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q
        ==> (group_carrier
              (inertia_group(subfield_generated L {},L) I
                 (ring_of_integers L) Q) = {I} <=>
             ramification_index (integer_ring,ring_of_integers L)
               (ring_of_int L) Q = 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`L:A ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `Q:A->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) {}`; `L:A ring`;
    `ideal_generated (ring_of_integers(subfield_generated L {}))
       {ring_of_num L l:A}`; `Q:A->bool`]
   NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD]);;

(* ========================================================================= *)
(* PART 2. GENERAL STATEMENTS OF FLT.                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The relative degree lt_rel_deg G H x (the order of x modulo H, of         *)
(* FLT/ltgalois.ml) is invariant under conjugation when H is a normal        *)
(* subgroup of G.                                                            *)
(* ------------------------------------------------------------------------- *)

let LT_REL_DEG_CONJUGATION = prove
 (`!(G:A group) H c x.
        H normal_subgroup_of G /\
        c IN group_carrier G /\ x IN group_carrier G
        ==> lt_rel_deg G H (group_conjugation G c x) = lt_rel_deg G H x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a (h:A). a IN group_carrier G /\ h IN H
              ==> group_conjugation G a h IN H`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(H:A->bool) normal_subgroup_of G` THEN
    REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow G (group_conjugation G c (x:A)) n =
        group_conjugation G c (group_pow G x n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `G:A group`; `group_conjugation G (c:A)`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> (group_conjugation G c y IN H <=> y IN H)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `c:A`; `y:A`] GROUP_CONJUGATION_LINV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[lt_rel_deg] THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_SIMP_TAC[GROUP_POW]);;

(* ========================================================================= *)
(* PART 3. THE SEED AT CONJUGATE PRIMES.                                     *)
(* ========================================================================= *)

(* An instance of a labelled assumption of the form "!x.. p ==> q": p is     *)
(* proved from the assumptions and q is put in front of the goal. (After     *)
(* MP_TAC of the instance, ASM_REWRITE_TAC would rewrite the instance to T   *)
(* with the assumption itself.)                                              *)

let LTSF_USE_TAC lab tms =
  USE_THEN lab (MP_TAC o SPECL tms) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* A prime P of a subfield of L that contains the rational prime l is not    *)
(* zero and lies under a prime Q of L, which contains l as well.             *)
(* ------------------------------------------------------------------------- *)

let LTSF_PRIME_ABOVE = prove
 (`!(L:A ring) s l P.
        number_field L /\ prime l /\
        prime_ideal (ring_of_integers(subfield_generated L s)) P /\
        ring_of_num L l IN P
        ==> ~(P = {ring_0 L}) /\
            ?Q. prime_ideal (ring_of_integers L) Q /\
                ring_of_num L l IN Q /\ P SUBSET Q /\
                {x | x IN ring_carrier
                            (ring_of_integers(subfield_generated L s)) /\
                     x IN Q} = P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!x:A. x IN s /\ ~(x = a) ==> ~(s = {a})`) THEN
    EXISTS_TAC `ring_of_num (L:A ring) l` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0; PRIME_IMP_NZ];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (L:A ring) s`; `L:A ring`; `I:A->A`; `P:A->bool`]
   NUMBER_FIELD_PRIME_IDEAL_LYING_OVER) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
               el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  REWRITE_TAC[IMAGE_I; I_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(P:A->bool) SUBSET Q` THEN
  UNDISCH_TAC `ring_of_num (L:A ring) l IN P` THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The key lemma. H is a normal subgroup of the Galois group G of L over its *)
(* prime subfield and l a rational prime that is unramified in L. Then the   *)
(* seed elements lt_seed_frob L H at any two primes P1, P2 of the fixed      *)
(* field of H that contain l are conjugate in G: over P1 and P2 there are    *)
(* primes Q1, Q2 of L (lying over), the seed element at Pi is a conjugate    *)
(* under H of Frob(Qi)^d(Frob(Qi)) with d = lt_rel_deg G H (LT_G4_DEGD), G   *)
(* is transitive on the primes of L over l, Frob(f Q1) = f Frob(Q1) f^-1     *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT), and d is invariant under conjugation    *)
(* because H is normal.                                                      *)
(* ------------------------------------------------------------------------- *)

let LTSF_SEED_FROB_SAME_PRIME = prove
 (`!(L:A ring) H l P1 P2.
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        H normal_subgroup_of galois_group(subfield_generated L {},L) I /\
        prime l /\
        (!Q. prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q
             ==> ramification_index (integer_ring,ring_of_integers L)
                   (ring_of_int L) Q = 1) /\
        prime_ideal
         (ring_of_integers(subfield_generated L (fixed_field L H))) P1 /\
        ring_of_num L l IN P1 /\
        prime_ideal
         (ring_of_integers(subfield_generated L (fixed_field L H))) P2 /\
        ring_of_num L l IN P2
        ==> lt_seed_frob L H P1 IN
            group_carrier(galois_group(subfield_generated L {},L) I) /\
            ?c. c IN
                group_carrier(galois_group(subfield_generated L {},L) I) /\
                lt_seed_frob L H P2 =
                group_conjugation (galois_group(subfield_generated L {},L) I)
                  c (lt_seed_frob L H P1)`,
  let lemma = prove
   (`!G a b x:A.
          a IN group_carrier G /\ b IN group_carrier G /\
          x IN group_carrier G
          ==> group_conjugation G a x =
              group_conjugation G (group_mul G a (group_inv G b))
                (group_conjugation G b x)`,
    REWRITE_TAC[group_conjugation] THEN GROUP_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  (* primes Q1, Q2 of L over P1, P2 *)
  MP_TAC(ISPECL
   [`L:A ring`; `fixed_field (L:A ring) H`; `l:num`; `P2:A->bool`]
   LTSF_PRIME_ABOVE) THEN
  MP_TAC(ISPECL
   [`L:A ring`; `fixed_field (L:A ring) H`; `l:num`; `P1:A->bool`]
   LTSF_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q1:A->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `Q2:A->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ramification_index (integer_ring,ring_of_integers L)
      (ring_of_int L) (Q1:A->bool) = 1 /\
    ramification_index (integer_ring,ring_of_integers L)
      (ring_of_int L) (Q2:A->bool) = 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the rational prime under them *)
  MP_TAC(ISPECL [`L:A ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (L:A ring) {}))
           {ring_of_num L l}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P0im"))) THEN
  SUBGOAL_THEN
   `IMAGE I P0 SUBSET (Q1:A->bool) /\ IMAGE I P0 SUBSET (Q2:A->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "P0im" (MP_TAC o SPEC `Q1:A->bool`);
      USE_THEN "P0im" (MP_TAC o SPEC `Q2:A->bool`)] THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers(subfield_generated L {}),
      ring_of_integers L) (I:A->A) Q1 = 1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  (* Frobenius elements: conjugation, membership, the seed elements *)
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated L {}:A ring`;
                 `L:A ring`; `P0:A->bool`; `Q1:A->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ASM_REWRITE_TAC[el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  DISCH_THEN(LABEL_TAC "fconj" o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`L:A ring`; `H:(A->A)->bool`; `Q2:A->bool`; `l:num`]
    LT_G4_DEGD) THEN
  MP_TAC(ISPECL [`L:A ring`; `H:(A->A)->bool`; `Q1:A->bool`; `l:num`]
    LT_G4_DEGD) THEN
  MP_TAC(ISPECL [`L:A ring`; `Q1:A->bool`; `l:num`] LT_G4_FROB_IN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x1 = frobenius_element(subfield_generated L {},L) I
           (ring_of_integers L) (Q1:A->bool)` THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:A->A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:A->A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated L {}:A ring`;
                 `L:A ring`; `P0:A->bool`; `Q1:A->bool`; `Q2:A->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frobenius_element(subfield_generated L {},L) I
      (ring_of_integers L) (Q2:A->bool) =
    group_conjugation (galois_group(subfield_generated L {},L) I) f x1`
  SUBST_ALL_TAC THENL
   [LTSF_USE_TAC "fconj" [`f:A->A`] THEN
    ASM_REWRITE_TAC[group_conjugation; CONJUNCT2 GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lt_rel_deg (galois_group(subfield_generated L {},L) I) H
      (group_conjugation (galois_group(subfield_generated L {},L) I)
         f (x1:A->A)) =
    lt_rel_deg (galois_group(subfield_generated L {},L) I) H x1`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC LT_REL_DEG_CONJUGATION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (galois_group(subfield_generated L {},L) I)
      (group_conjugation (galois_group(subfield_generated L {},L) I)
         f (x1:A->A))
      (lt_rel_deg (galois_group(subfield_generated L {},L) I) H x1) =
    group_conjugation (galois_group(subfield_generated L {},L) I) f
      (group_pow (galois_group(subfield_generated L {},L) I) x1
         (lt_rel_deg (galois_group(subfield_generated L {},L) I) H x1))`
  SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(subfield_generated L {},L) (I:A->A)`;
      `galois_group(subfield_generated L {},L) (I:A->A)`;
      `group_conjugation (galois_group(subfield_generated L {},L) I)
         (f:A->A)`]
     GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = group_pow (galois_group(subfield_generated L {},L) I) (x1:A->A)
          (lt_rel_deg (galois_group(subfield_generated L {},L) I) H x1)` THEN
  SUBGOAL_THEN
   `(y:A->A) IN group_carrier(galois_group(subfield_generated L {},L) I)`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s1:A->A) IN
    group_carrier(galois_group(subfield_generated L {},L) I) /\
    (s2:A->A) IN
    group_carrier(galois_group(subfield_generated L {},L) I)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_CONJUGATION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `group_mul (galois_group(subfield_generated L {},L) I)
      (group_mul (galois_group(subfield_generated L {},L) I) s2 f)
      (group_inv (galois_group(subfield_generated L {},L) I) (s1:A->A))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_conjugation (galois_group(subfield_generated L {},L) I) s2
      (group_conjugation (galois_group(subfield_generated L {},L) I)
         f (y:A->A)) =
    group_conjugation (galois_group(subfield_generated L {},L) I)
      (group_mul (galois_group(subfield_generated L {},L) I) s2 f) y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_CONJUGATION_CONJUGATION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Outside a finite set of primes of K6 (those over the rational primes that *)
(* ramify in L: LTDG_EXCEPTIONAL_SET), the seed element at IMAGE s P,        *)
(* s in the Galois group of K6 over Q0, is a conjugate in G of the seed      *)
(* element at P: both primes contain the same unramified rational prime (s   *)
(* is a ring automorphism of K6 and maps primes of its integers to primes),  *)
(* so the key lemma applies; no lift of s to L is needed.                    *)
(* ------------------------------------------------------------------------- *)

let LTSF_SEED_FROB_CONJUGATE = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e
        ==> ?t. FINITE t /\
                !P s. prime_ideal
                       (ring_of_integers
                         (subfield_generated L
                           (fixed_field L (lt_quat_h L e)))) P /\
                      ~(P = {ring_0
                              (subfield_generated L
                                (fixed_field L (lt_quat_h L e)))}) /\
                      ~(P IN t) /\
                      s IN group_carrier
                            (galois_group
                              (subfield_generated L {},
                               subfield_generated L
                                (fixed_field L (lt_quat_h L e))) I)
                      ==> lt_seed_frob L (lt_quat_h L e) P IN
                          group_carrier
                           (galois_group(subfield_generated L {},L) I) /\
                          ?c. c IN group_carrier
                                 (galois_group
                                   (subfield_generated L {},L) I) /\
                              lt_seed_frob L (lt_quat_h L e) (IMAGE s P) =
                              group_conjugation
                               (galois_group(subfield_generated L {},L) I)
                               c (lt_seed_frob L (lt_quat_h L e) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LTDG_QUAT_H) THEN
  MP_TAC(ISPECL
   [`L:A ring`;
    `fixed_field (L:A ring) (lt_quat_h L (e:(A->A)->int^2^2))`]
   LTDG_EXCEPTIONAL_SET) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "exc")) THEN
  ASM_REWRITE_TAC[el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  MAP_EVERY X_GEN_TAC [`P:A->bool`; `s:A->A`] THEN STRIP_TAC THEN
  LTSF_USE_TAC "exc" [`P:A->bool`] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC LTSF_SEED_FROB_SAME_PRIME THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`I:A->A`; `subfield_generated (L:A ring) {}`;
      `subfield_generated (L:A ring)
         (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))`;
      `s:A->A`; `P:A->bool`]
     GALOIS_GROUP_RING_OF_INTEGERS_IDEAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_of_num (L:A ring) l` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `l:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
      MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* G1_SEED_INVARIANT: trace and determinant of lt_lift_of o e are class      *)
(* functions (LT_G4_HOM_CONJ_TRACE), so the seed takes the same values at    *)
(* conjugate primes.                                                         *)
(* ------------------------------------------------------------------------- *)

let G1_SEED_INVARIANT = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> !s N (a:(A->bool)->complex) (b:(A->bool)->complex).
                eigensystem_map lt_iota
                  (lt_lift_trace_seed L e (lt_quat_h L e)) =
                ((N:A->bool),a,b) /\
                s IN group_carrier
                      (galois_group
                        (subfield_generated L {},
                         subfield_generated L
                          (fixed_field L (lt_quat_h L e))) I)
                ==> ?t. FINITE t /\
                        !Q. prime_ideal
                             (ring_of_integers
                               (subfield_generated L
                                 (fixed_field L (lt_quat_h L e)))) Q /\
                            ~(Q = {ring_0
                                    (subfield_generated L
                                      (fixed_field L (lt_quat_h L e)))}) /\
                            ~(Q IN t)
                            ==> a(IMAGE s Q) = a Q /\ b(IMAGE s Q) = b Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`s:A->A`; `N:A->bool`; `a:(A->bool)->complex`;
    `b:(A->bool)->complex`] THEN
  REWRITE_TAC[lt_lift_trace_seed; eigensystem_map; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)))
   ASSUME_TAC) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated L {},L) I,
      general_linear_group(zsqrtd_ring(--(&2))))
     (lt_lift_of o (e:(A->A)->int^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
    ASM_REWRITE_TAC[LT_LIFT_OF_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:A ring`; `e:(A->A)->int^2^2`]
    LTSF_SEED_FROB_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "conj")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  LTSF_USE_TAC "conj" [`P:A->bool`; `s:A->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:A->A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated L {},L) (I:A->A)`;
    `zsqrtd_ring(--(&2))`;
    `lt_lift_of o (e:(A->A)->int^2^2)`;
    `c:A->A`;
    `lt_seed_frob L (lt_quat_h L e) (P:A->bool)`]
   LT_G4_HOM_CONJ_TRACE) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* PART 4. THE SEED AT A PRIME WITH FROBENIUS OF ORDER 8.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element f of order 8 of G: e f has determinant 2, so f has order 2     *)
(* modulo the quaternion group lt_quat_h L e (LTCC_REL_DEG) and modulo       *)
(* lt_det_ker L e, and e(f^2) has determinant 1 and trace 0.                 *)
(* ------------------------------------------------------------------------- *)

let LTSF_ORDER_EIGHT = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) f.
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        f IN group_carrier(galois_group(subfield_generated L {},L) I) /\
        group_element_order (galois_group(subfield_generated L {},L) I) f = 8
        ==> ring_matrix_det (integer_mod_ring 3) (e f) = &2 /\
            lt_rel_deg (galois_group(subfield_generated L {},L) I)
              (lt_quat_h L e) f = 2 /\
            lt_rel_deg (galois_group(subfield_generated L {},L) I)
              (lt_det_ker L e) f = 2 /\
            ring_matrix_det (integer_mod_ring 3)
              (e(group_pow (galois_group(subfield_generated L {},L) I)
                   f 2)) = &1 /\
            ring_matrix_trace (integer_mod_ring 3)
              (e(group_pow (galois_group(subfield_generated L {},L) I)
                   f 2)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `(e:(A->A)->int^2^2) f IN
    group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order (general_linear_group(integer_mod_ring 3))
      ((e:(A->A)->int^2^2) f) = 8`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`e:(A->A)->int^2^2`;
      `galois_group(subfield_generated L {},L) (I:A->A)`;
      `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
      `f:A->A`] GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `(e:(A->A)->int^2^2) f` GL2_MOD_3_ORDER_8_DET_TRACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(e:(A->A)->int^2^2)
      (group_pow (galois_group(subfield_generated L {},L) I) f 2) =
    group_pow (general_linear_group(integer_mod_ring 3)) (e f) 2`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`; `f:A->A`]
      LTCC_REL_DEG) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((f:A->A) IN lt_det_ker L (e:(A->A)->int^2^2)) /\
    group_pow (galois_group(subfield_generated L {},L) I) f 2 IN
    lt_det_ker L e`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[lt_det_ker; IN_ELIM_THM; INTEGER_MOD_RING] THEN
    ASM_SIMP_TAC[GROUP_POW] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated L {},L) (I:A->A)`;
    `lt_det_ker (L:A ring) (e:(A->A)->int^2^2)`; `f:A->A`]
   LT_REL_DEG) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `2` THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  ABBREV_TAC
   `d = lt_rel_deg (galois_group(subfield_generated L {},L) (I:A->A))
          (lt_det_ker L (e:(A->A)->int^2^2)) f` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `0 < d /\ ~(d = 1) /\ ~(2 < d) ==> d = 2`) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `group_pow (galois_group(subfield_generated L {},L) I) (f:A->A) 1 IN
      lt_det_ker L (e:(A->A)->int^2^2)` THEN
    ASM_SIMP_TAC[GROUP_POW_1];
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `2`) THEN
    ASM_REWRITE_TAC[ARITH]]);;

(* ------------------------------------------------------------------------- *)
(* The lift of an element of determinant 1 and trace 0 of GL2(Z/3) has trace *)
(* 0 and determinant 1 (LT_SECTION_TRACE_EXPLICIT, LTCC_LIFT_DET_ONE): the   *)
(* values (0,1) of the seed.                                                 *)
(* ------------------------------------------------------------------------- *)

let LTSF_LIFT_TRACE_ZERO = prove
 (`!z:int^2^2.
        z IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_det (integer_mod_ring 3) z = &1 /\
        ring_matrix_trace (integer_mod_ring 3) z = &0
        ==> lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2))) (lt_lift_of z)) =
            Cx(&0) /\
            lt_iota(ring_matrix_det (zsqrtd_ring(--(&2))) (lt_lift_of z)) =
            Cx(&1)`,
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC LTCC_LIFT_DET_ONE THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `~(z:int^2^2 = ring_mat2 (&1) (&0) (&0) (&1)) /\
    ~(z:int^2^2 = ring_mat2 (&2) (&0) (&0) (&2))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix_trace (integer_mod_ring 3) (z:int^2^2) = &0` THEN
    MATCH_MP_TAC(TAUT
     `(p ==> ~t) /\ (q ==> ~t) ==> t ==> ~p /\ ~q`) THEN
    CONJ_TAC THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC(DEPTH_CONV RING_MAT2_MOD_3_CONV) THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lt_lift_of`; `z:int^2^2`] LT_SECTION_TRACE_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LT_LIFT_OF_HOMOMORPHISM; LT_LIFT_OF]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[lt_iota; FST; SND; int_of_num_th; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* At the prime of K6 under a prime Q of L with trivial inertia group and    *)
(* Frobenius element fq of order 8, the seed element is a conjugate under    *)
(* the quaternion group of fq^2 (LT_G4_DEGD with relative degree 2), and     *)
(* trace and determinant of e are class functions: the seed is (0,1).        *)
(* ------------------------------------------------------------------------- *)

let LTSF_SEED_FROB_ORDER_EIGHT = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) l Q.
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        prime l /\ prime_ideal (ring_of_integers L) Q /\
        ring_of_num L l IN Q /\
        group_carrier
         (inertia_group(subfield_generated L {},L) I
            (ring_of_integers L) Q) = {I} /\
        group_element_order (galois_group(subfield_generated L {},L) I)
          (frobenius_element(subfield_generated L {},L) I
             (ring_of_integers L) Q) = 8
        ==> lt_iota
             (ring_matrix_trace (zsqrtd_ring(--(&2)))
               (lt_lift_of
                 (e(lt_seed_frob L (lt_quat_h L e)
                      {x | x IN ring_carrier
                                 (ring_of_integers
                                   (subfield_generated L
                                     (fixed_field L (lt_quat_h L e)))) /\
                           x IN Q})))) = Cx(&0) /\
            lt_iota
             (ring_matrix_det (zsqrtd_ring(--(&2)))
               (lt_lift_of
                 (e(lt_seed_frob L (lt_quat_h L e)
                      {x | x IN ring_carrier
                                 (ring_of_integers
                                   (subfield_generated L
                                     (fixed_field L (lt_quat_h L e)))) /\
                           x IN Q})))) = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_G4_QUAT_H_SUBGROUP) THEN
  SUBGOAL_THEN
   `ramification_index (integer_ring,ring_of_integers L)
      (ring_of_int L) (Q:A->bool) = 1`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`L:A ring`; `l:num`; `Q:A->bool`]
      NUMBER_FIELD_INERTIA_GROUP_TRIVIAL_Q) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:A ring`; `lt_quat_h (L:A ring) (e:(A->A)->int^2^2)`;
    `Q:A->bool`; `l:num`] LT_G4_DEGD) THEN
  MP_TAC(ISPECL [`L:A ring`; `Q:A->bool`; `l:num`] LT_G4_FROB_IN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fq = frobenius_element(subfield_generated L {},L) I
           (ring_of_integers L) (Q:A->bool)` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`L:A ring`; `e:(A->A)->int^2^2`; `fq:A->A`]
    LTSF_ORDER_EIGHT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o CONJUNCT2) THEN
  MATCH_MP_TAC LTSF_LIFT_TRACE_ZERO THEN
  SUBGOAL_THEN
   `(c:A->A) IN group_carrier(galois_group(subfield_generated L {},L) I)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (galois_group(subfield_generated L {},L) I) (fq:A->A) 2 IN
    group_carrier(galois_group(subfield_generated L {},L) I)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated L {},L) (I:A->A)`;
    `integer_mod_ring 3`; `e:(A->A)->int^2^2`; `c:A->A`;
    `group_pow (galois_group(subfield_generated L {},L) I) (fq:A->A) 2`]
   LT_G4_HOM_CONJ_TRACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC GROUP_CONJUGATION THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The number of primes over p of the fixed field of a subgroup H when p is  *)
(* unramified in L and every Frobenius element over p has the same order n   *)
(* modulo H: all ramification indices are 1 (the tower law over the          *)
(* integers) and all residue degrees are n (LT_G4_DEGD), so the fundamental  *)
(* identity sum e f = degree (NUMBER_FIELD_FUNDAMENTAL_IDENTITY_Q) reads     *)
(* (number of primes) * n = degree.                                          *)
(* ------------------------------------------------------------------------- *)

let LTSF_PRIMES_OVER_CARD = prove
 (`!(L:A ring) H p n.
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        H subgroup_of galois_group(subfield_generated L {},L) I /\
        prime p /\
        (!Q. prime_ideal (ring_of_integers L) Q /\ ring_of_num L p IN Q
             ==> ramification_index (integer_ring,ring_of_integers L)
                   (ring_of_int L) Q = 1 /\
                 lt_rel_deg (galois_group(subfield_generated L {},L) I) H
                   (frobenius_element(subfield_generated L {},L) I
                      (ring_of_integers L) Q) = n)
        ==> FINITE {P | prime_ideal
                         (ring_of_integers
                           (subfield_generated L (fixed_field L H))) P /\
                        ring_of_num L p IN P} /\
            CARD {P | prime_ideal
                       (ring_of_integers
                         (subfield_generated L (fixed_field L H))) P /\
                      ring_of_num L p IN P} * n =
            extension_degree
             (subfield_generated L {},
              subfield_generated L (fixed_field L H)) I`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "hyp" o check (is_forall o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `number_field(subfield_generated (L:A ring) (fixed_field L H))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (L:A ring) (fixed_field L H)`; `p:num`]
   NUMBER_FIELD_FUNDAMENTAL_IDENTITY_Q) THEN
  MP_TAC(ISPECL
   [`subfield_generated (L:A ring) (fixed_field L H)`; `p:num`]
   NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED;
                  RING_OF_INT_SUBFIELD_GENERATED;
                  PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `nsum {P | prime_ideal
               (ring_of_integers
                 (subfield_generated L (fixed_field L H))) P /\
              ring_of_num (L:A ring) p IN P} (\P. n)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[NSUM_CONST]] THEN
  MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  (* a prime Q of L over P; its data *)
  MP_TAC(ISPECL
   [`L:A ring`; `fixed_field (L:A ring) H`; `p:num`; `P:A->bool`]
   LTSF_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC)) THEN
  LTSF_USE_TAC "hyp" [`Q:A->bool`] THEN STRIP_TAC THEN
  (* the residue degree of P is n *)
  MP_TAC(ISPECL [`L:A ring`; `H:(A->A)->bool`; `Q:A->bool`; `p:num`]
    LT_G4_DEGD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`subfield_generated (L:A ring) (fixed_field L H)`; `P:A->bool`]
   RESIDUE_DEGREE_PRIME_SUBFIELD) THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED;
              RING_OF_INT_SUBFIELD_GENERATED;
              el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  (* the ramification index of P is 1 *)
  MP_TAC(ISPECL
   [`subfield_generated (L:A ring) (fixed_field L H)`; `L:A ring`;
    `I:A->A`; `P:A->bool`; `Q:A->bool`]
   NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) THEN
  REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED;
              el 1 (CONJUNCTS SUBFIELD_GENERATED); IMAGE_I] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[MULT_EQ_1] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* G1_SEED_AT_P. Every Frobenius element over p has order 8, so its image    *)
(* under e has determinant 2 and its order modulo the quaternion group and   *)
(* modulo lt_det_ker is 2: three primes of K6 over p (degree 6) and one of   *)
(* K (degree 2), and the seed is (0,1) at the primes of K6 over p.           *)
(* ------------------------------------------------------------------------- *)

let G1_SEED_AT_P = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> !p N a b.
                prime p /\
                eigensystem_map lt_iota
                  (lt_lift_trace_seed L e (lt_quat_h L e)) =
                ((N:A->bool),a,b) /\
                (!Q. prime_ideal (ring_of_integers (L:A ring)) Q /\
                     ring_of_num L p IN Q
                     ==> group_carrier
                          (inertia_group (subfield_generated L {},L) I
                             (ring_of_integers L) Q) =
                         {I} /\
                         group_element_order
                          (galois_group (subfield_generated L {},L) I)
                          (frobenius_element (subfield_generated L {},L) I
                             (ring_of_integers L) Q) = 8)
                ==> {P | prime_ideal
                          (ring_of_integers
                            (subfield_generated L
                              (fixed_field L (lt_quat_h L e)))) P /\
                         ring_of_num L p IN P} HAS_SIZE 3 /\
                    {P | prime_ideal
                          (ring_of_integers
                            (subfield_generated L
                              (fixed_field L (lt_det_ker L e)))) P /\
                         ring_of_num L p IN P} HAS_SIZE 1 /\
                    !P. prime_ideal
                         (ring_of_integers
                           (subfield_generated L
                             (fixed_field L (lt_quat_h L e)))) P /\
                        ring_of_num L p IN P
                        ==> a P = Cx(&0) /\ b P = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`p:num`; `N:A->bool`; `a:(A->bool)->complex`;
    `b:(A->bool)->complex`] THEN
  REWRITE_TAC[lt_lift_trace_seed; eigensystem_map; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)))
     (LABEL_TAC "hyp"))) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  (* every prime Q of L over p: unramified, relative degrees 2 *)
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers (L:A ring)) Q /\ ring_of_num L p IN Q
        ==> ramification_index (integer_ring,ring_of_integers L)
              (ring_of_int L) Q = 1 /\
            lt_rel_deg (galois_group(subfield_generated L {},L) I)
              (lt_quat_h L (e:(A->A)->int^2^2))
              (frobenius_element(subfield_generated L {},L) I
                 (ring_of_integers L) Q) = 2 /\
            lt_rel_deg (galois_group(subfield_generated L {},L) I)
              (lt_det_ker L e)
              (frobenius_element(subfield_generated L {},L) I
                 (ring_of_integers L) Q) = 2`
  (LABEL_TAC "facts") THENL
   [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    LTSF_USE_TAC "hyp" [`Q:A->bool`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`L:A ring`; `p:num`; `Q:A->bool`]
      NUMBER_FIELD_INERTIA_GROUP_TRIVIAL_Q) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`L:A ring`; `Q:A->bool`; `p:num`] LT_G4_FROB_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`L:A ring`; `e:(A->A)->int^2^2`;
      `frobenius_element(subfield_generated L {},L) I
         (ring_of_integers L) (Q:A->bool)`]
     LTSF_ORDER_EIGHT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_G4_QUAT_H_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    MATCH_MP LT_DET_KER_NORMAL_SUBGROUP) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`] LT_K6_DEGREES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`L:A ring`; `lt_quat_h (L:A ring) (e:(A->A)->int^2^2)`; `p:num`;
      `2`] LTSF_PRIMES_OVER_CARD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      LTSF_USE_TAC "facts" [`Q:A->bool`] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[HAS_SIZE; ARITH_RULE `c * 2 = 6 <=> c = 3`];
    MP_TAC(ISPECL
     [`L:A ring`; `lt_det_ker (L:A ring) (e:(A->A)->int^2^2)`; `p:num`;
      `2`] LTSF_PRIMES_OVER_CARD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      LTSF_USE_TAC "facts" [`Q:A->bool`] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[HAS_SIZE; ARITH_RULE `c * 2 = 2 <=> c = 1`];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:A ring`;
      `fixed_field (L:A ring) (lt_quat_h L (e:(A->A)->int^2^2))`;
      `p:num`; `P:A->bool`] LTSF_PRIME_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    LTSF_USE_TAC "hyp" [`Q:A->bool`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`L:A ring`; `e:(A->A)->int^2^2`; `p:num`; `Q:A->bool`]
      LTSF_SEED_FROB_ORDER_EIGHT) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := cbd_seed_frob_saved_interface;;
type_invention_error := cbd_seed_frob_saved_tie;;
