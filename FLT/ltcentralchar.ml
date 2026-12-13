(* ========================================================================= *)
(* The central character of the quadratic descent (Langlands-Tunnell).       *)
(*                                                                           *)
(* LT_CENTRAL_CHARACTER_OF_RANKIN: let L be a number field, Galois over Q,   *)
(* with e : Gal(L/Q) ~ GL2(F3) satisfying the determinant dictionary, and    *)
(* (N,a,b) a complex Hecke eigensystem over Q whose formal base change to    *)
(* the fixed field K6 of the quaternion group lt_quat_h L e agrees with the  *)
(* lifted seed of e away from a finite set (hypotheses 1 and 4 of            *)
(* LT_PINNING_OF_RESIDUAL_DS in FLT/ltresidual.ml, with the same             *)
(* let-bindings). If                                                         *)
(*  (P3) b(p) = omega(p) at almost all primes p, omega a Dirichlet           *)
(*       character (dirichlet_character of 100/dirichlet.ml), and            *)
(*  (P4) the Rankin estimate holds: for some C and finite s, the sum over    *)
(*       the primes p outside s of |a(p)|^2 p^-x is at most                  *)
(*       log(1/(x - 1)) + C for all real 1 < x < 2,                          *)
(* then b(p) = chi_-3(p) at almost all primes p: hypothesis 3 of             *)
(* LT_PINNING_OF_RESIDUAL_DS, letter for letter.                             *)
(*                                                                           *)
(* The proof:                                                                *)
(*  0. Agreement over K6 gives at almost all primes l, for every prime Q of  *)
(*     L over l with Frobenius element f and d = lt_rel_deg G H f (the order *)
(*     of f modulo H = lt_quat_h L e, the residue degree of the primes of    *)
(*     K6 over l): satake_pow d a(l) b(l) = tr M(f^d) and b(l)^d =           *)
(*     det M(f^d), M the lift (LTCC_RELATIONS, from LT_G4_AGREE_D of the     *)
(*     proof of LT_PINNING_OF_RESIDUAL_DS); and det e(f) = l mod 3. Here     *)
(*     d = 2 if det e(f) = 2, d = 1 or 3 if det e(f) = 1, and f^d lies in    *)
(*     H, where det M = 1 (LTCC_REL_DEG, LTCC_PRIME_FACTS). So b(l)^2 = 1    *)
(*     at l = 2 (mod 3) and b(l)^3 = 1 at l = 1 (mod 3).                     *)
(*  1. A Dirichlet character omega with these two properties at almost all   *)
(*     primes is chi_-3 or 1 at almost all primes, by Dirichlet's theorem    *)
(*     for the modulus 3 d (LTCC_CHARACTER_DICHOTOMY).                       *)
(*  2. If b = 1 at almost all primes: a(l) = 2 where f = 1, and a(l)^2 =     *)
(*     2 + 2 b(l) = 4 where f has order 2 and det e(f) = 2 (then d = 2 and   *)
(*     f^2 = 1); so |a(l)|^2 = 4 in both cases                               *)
(*     (LTCC_DIVISION_PRIME_VALUES).                                         *)
(*  3. By the Frobenius density theorem of the library                       *)
(*     (NUMBER_FIELD_FROBENIUS_DENSITY_LOG of ANT/frobenius_density.ml, here *)
(*     over rational primes: LTCC_FROBENIUS_DENSITY_RAT) the sums of l^-x    *)
(*     over these two sets of primes are at least (12/48) log(1/(x - 1)) - C *)
(*     and (1/48) log(1/(x - 1)) - C: the division of the preimage of        *)
(*     diag(1,2) has at least 12 elements (LTCC_REFLECTION_DIVISION_CARD)    *)
(*     and #G = 48. Hence the sum in (P4) is at least                        *)
(*     (13/12) log(1/(x - 1)) - C', against (P4) for x near 1                *)
(*     (LTCC_SECOND_MOMENT_BOUND). The elements of order 8                   *)
(*     (weight 2, total 19/12) are not needed.                               *)
(* LTCC_MAIN is the theorem with the relations of step 0 as a hypothesis.    *)
(* The conjunct hecke_eigensystem of hypothesis 1 is not used by the proof.  *)
(* For users: LTCC_RANKIN_SUM_FORMS (the sum over the primes outside s       *)
(* written with from 0 and a conditional) and LTCC_RANKIN_TRANSFER ((P4)     *)
(* from the estimate over all primes for an eigensystem that agrees with a   *)
(* outside s).                                                               *)
(*                                                                           *)
(* This file loads FLT/ltresidual.ml first, for 14 lemmas of the proof of    *)
(* LT_PINNING_OF_RESIDUAL_DS (LT_G4_AGREE_D and what it needs; top-level     *)
(* theorems of that file). So every file of the common closure is read in    *)
(* the numeral priorities that it has in a fresh load of                     *)
(* FLT/ltresidual.ml. Then come ANT/dedekind_zeta.ml,                        *)
(* ANT/frobenius_density.ml and FLT/cusprealization.ml (eigensystem_map).    *)
(* This file sets its own priorities after the needs lines and restores      *)
(* the interface at the end.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 27 theorems of this file are kept.  *)

needs "FLT/ltresidual.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/frobenius_density.ml";;
needs "FLT/eigensystem.ml";;
needs "FLT/ltgalois.ml";;
needs "FLT/ltlift.ml";;
needs "FLT/cusprealization.ml";;

let ltcentralchar_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Finite groups: the division of an involution (the elements t with <t>     *)
(* conjugate to <a>) is its conjugacy class, and that of the identity is the *)
(* identity alone.                                                           *)
(* ------------------------------------------------------------------------- *)

let LTCC_INVOLUTION_DIVISION = prove
 (`!(G:A group) a t g.
        FINITE(group_carrier G) /\
        a IN group_carrier G /\ ~(a = group_id G) /\
        group_pow G a 2 = group_id G /\
        t IN group_carrier G /\ g IN group_carrier G /\
        group_carrier(subgroup_generated G {t}) =
        IMAGE (group_conjugation G g)
              (group_carrier(subgroup_generated G {a}))
        ==> t = group_conjugation G g a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `g:A`; `a:A`]
    GROUP_CONJUGATION_SUBGROUP_GENERATED_SING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `r:A = group_conjugation G g a` THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `(r:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[GROUP_CONJUGATION]; ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order G (r:A) = 2` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `g:A`; `a:A`]
      GROUP_ELEMENT_ORDER_CONJUGATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `r:A`; `t:A`] CYCLIC_SUBGROUP_GENERATED_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `r:A`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(G:A group)` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    UNDISCH_TAC `(t:A) IN group_carrier(subgroup_generated G {r})` THEN
    REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM; ARITH_RULE `n < 2 <=> n = 0 \/ n = 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 DISJ_CASES_TAC
    SUBST_ALL_TAC)) THEN
  ASM_SIMP_TAC[GROUP_POW_1] THEN
  UNDISCH_TAC `group_element_order G (group_pow G (r:A) n) = 2` THEN
  ASM_REWRITE_TAC[group_pow; GROUP_ELEMENT_ORDER_ID] THEN ARITH_TAC);;

let LTCC_IDENTITY_DIVISION = prove
 (`!(G:A group) t g.
        t IN group_carrier G /\ g IN group_carrier G /\
        group_carrier(subgroup_generated G {t}) =
        IMAGE (group_conjugation G g)
              (group_carrier(subgroup_generated G {group_id G}))
        ==> t = group_id G`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; TRIVIAL_SUBGROUP_OF] THEN
  REWRITE_TAC[IMAGE_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `{t:A}`; `t:A`] SUBGROUP_GENERATED_INC) THEN
  ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_ID; GROUP_ID]);;

let LTCC_IDENTITY_DIVISION_CARD = prove
 (`!G:A group.
        FINITE(group_carrier G)
        ==> 1 <= CARD {t | t IN group_carrier G /\
                           ?g. g IN group_carrier G /\
                               group_carrier(subgroup_generated G {t}) =
                               IMAGE (group_conjugation G g)
                                (group_carrier
                                  (subgroup_generated G {group_id G}))}`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `CARD {group_id G:A}` THEN
  CONJ_TAC THENL [REWRITE_TAC[CARD_SING; LE_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
   [REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; GROUP_ID] THEN
    EXISTS_TAC `group_id G:A` THEN REWRITE_TAC[GROUP_ID] THEN
    MP_TAC(ISPECL [`G:A group`; `group_id G:A`; `group_id G:A`]
      GROUP_CONJUGATION_SUBGROUP_GENERATED_SING) THEN
    SIMP_TAC[GROUP_ID; GROUP_CONJUGATION_BY_ID];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(G:A group)` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GL2(F3): the 12 reflections (trace 0, determinant 2) are conjugate to     *)
(* diag(1,2), so in a group isomorphic to GL2(F3) the division of the        *)
(* preimage of diag(1,2) has at least 12 elements.                           *)
(* ------------------------------------------------------------------------- *)

let LTCC_REFL_SET =
  let pth = prove
   (`!s (x:A) n. s HAS_SIZE n /\ ~(x IN s) ==> (x INSERT s) HAS_SIZE (SUC n)`,
    SIMP_TAC[HAS_SIZE; CARD_CLAUSES; FINITE_INSERT])
  and eth = prove
   (`({}:(int^2^2)->bool) HAS_SIZE 0`,
    REWRITE_TAC[HAS_SIZE_0]) in
  let rec size_rule tm =
    if is_comb tm then
      let x = lhand tm and s = rand tm in
      let th = size_rule s in
      let nth = EQF_ELIM
       ((REWRITE_CONV[IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ] THENC
         INT_REDUCE_CONV)
        (mk_icomb(mk_icomb(`(IN):A->(A->bool)->bool`,x),s))) in
      CONV_RULE(RAND_CONV NUM_SUC_CONV) (MATCH_MP pth (CONJ th nth))
    else eth in
  prove
   (`?s:(int^2^2)->bool.
        s HAS_SIZE 12 /\
        !x. x IN s
            ==> ?m. m IN group_carrier
                          (general_linear_group(integer_mod_ring 3)) /\
                    x IN group_carrier
                          (general_linear_group(integer_mod_ring 3)) /\
                    ring_matrix_mul (integer_mod_ring 3) m
                      (ring_mat2 (&1) (&0) (&0) (&2)) =
                    ring_matrix_mul (integer_mod_ring 3) x m`,
    EXISTS_TAC
     `{ring_mat2 (&0:int) (&1) (&1) (&0), ring_mat2 (&0:int) (&2) (&2) (&0),
       ring_mat2 (&1:int) (&0) (&0) (&2), ring_mat2 (&1:int) (&0) (&1) (&2),
       ring_mat2 (&1:int) (&0) (&2) (&2), ring_mat2 (&1:int) (&1) (&0) (&2),
       ring_mat2 (&1:int) (&2) (&0) (&2), ring_mat2 (&2:int) (&0) (&0) (&1),
       ring_mat2 (&2:int) (&0) (&1) (&1), ring_mat2 (&2:int) (&0) (&2) (&1),
       ring_mat2 (&2:int) (&1) (&0) (&1), ring_mat2 (&2:int) (&2) (&0) (&1)}`
    THEN CONJ_TAC THENL
     [W(fun (_,w) -> ACCEPT_TAC(size_rule(lhand w))); ALL_TAC] THEN
    GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `ring_mat2 (&1:int) (&1) (&1) (&2)`;
      EXISTS_TAC `ring_mat2 (&1:int) (&1) (&2) (&1)`;
      EXISTS_TAC `ring_mat2 (&1:int) (&0) (&0) (&1)`;
      EXISTS_TAC `ring_mat2 (&1:int) (&0) (&2) (&1)`;
      EXISTS_TAC `ring_mat2 (&1:int) (&0) (&1) (&1)`;
      EXISTS_TAC `ring_mat2 (&1:int) (&1) (&0) (&1)`;
      EXISTS_TAC `ring_mat2 (&1:int) (&1) (&0) (&2)`;
      EXISTS_TAC `ring_mat2 (&0:int) (&1) (&1) (&0)`;
      EXISTS_TAC `ring_mat2 (&0:int) (&1) (&1) (&1)`;
      EXISTS_TAC `ring_mat2 (&0:int) (&1) (&1) (&2)`;
      EXISTS_TAC `ring_mat2 (&1:int) (&1) (&2) (&0)`;
      EXISTS_TAC `ring_mat2 (&1:int) (&1) (&1) (&0)`] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
    CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[LT_Z3_UNIT_CASES; LT_Z3_CARRIER_CASES; RING_MAT2_EQ; ring_sub;
                INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV);;

let LTCC_GL2F3_ISOMORPHIC_SIZE = prove
 (`!(G:A group) (e:A->int^2^2).
        group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e
        ==> group_carrier G HAS_SIZE 48`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CARD_EQ_GROUP_ISOMORPHIC_IMAGE) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG th; LT_GL2_F3_HAS_SIZE]));;

let LTCC_CONJUGATION_EQ = prove
 (`!G m d x:A.
        m IN group_carrier G /\ d IN group_carrier G /\
        x IN group_carrier G /\ group_mul G m d = group_mul G x m
        ==> group_conjugation G m d = x`,
  REWRITE_TAC[group_conjugation] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN GROUP_TAC);;

let LTCC_REFLECTION_DIVISION_CARD = prove
 (`!(G:A group) (e:A->int^2^2) a.
        group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e /\
        a IN group_carrier G /\ e a = ring_mat2 (&1) (&0) (&0) (&2)
        ==> 12 <= CARD {t | t IN group_carrier G /\
                            ?g. g IN group_carrier G /\
                                group_carrier(subgroup_generated G {t}) =
                                IMAGE (group_conjugation G g)
                                 (group_carrier(subgroup_generated G {a}))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP LTCC_GL2F3_ISOMORPHIC_SIZE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [GROUP_ISOMORPHISM_SUBSET]) THEN
  X_CHOOSE_THEN `s:(int^2^2)->bool` STRIP_ASSUME_TAC LTCC_REFL_SET THEN
  ABBREV_TAC
   `c = {t:A | t IN group_carrier G /\
               ?g. g IN group_carrier G /\
                   group_carrier(subgroup_generated G {t}) =
                   IMAGE (group_conjugation G g)
                         (group_carrier(subgroup_generated G {a}))}` THEN
  SUBGOAL_THEN `FINITE(c:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(G:A group)` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "c" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD(IMAGE (e:A->int^2^2) c)` THEN
  ASM_SIMP_TAC[CARD_IMAGE_LE] THEN
  UNDISCH_TAC `(s:(int^2^2)->bool) HAS_SIZE 12` THEN
  REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int^2^2` o check (fun th ->
    is_forall(concl th) && free_in `s:(int^2^2)->bool` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int^2^2` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC
   `!z. z IN group_carrier(general_linear_group(integer_mod_ring 3))
        ==> ?x:A. x IN group_carrier G /\ (e:A->int^2^2) x = z` THEN
  DISCH_THEN(MP_TAC o SPEC `m:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_conjugation G (g:A) a` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "c" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION] THEN EXISTS_TAC `g:A` THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_SUBGROUP_GENERATED_SING]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[group_conjugation; GROUP_MUL; GROUP_INV] THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM group_conjugation] THEN
  MATCH_MP_TAC LTCC_CONJUGATION_EQ THEN
  ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  ASM_SMT_TAC[]);;

(* The matrix diag(1,2), and its preimage under an isomorphism onto GL2(F3): *)
(* an involution.                                                            *)

let LTCC_DIAG = prove
 (`ring_mat2 (&1:int) (&0) (&0) (&2) IN
     group_carrier(general_linear_group(integer_mod_ring 3)) /\
   ~(ring_mat2 (&1:int) (&0) (&0) (&2) = ring_matrix_1 (integer_mod_ring 3)) /\
   group_pow (general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1:int) (&0) (&0) (&2)) 2 =
   ring_matrix_1 (integer_mod_ring 3) /\
   ring_matrix_det (integer_mod_ring 3) (ring_mat2 (&1:int) (&0) (&0) (&2)) =
   &2`,
  CONV_TAC(ONCE_DEPTH_CONV LT_GROUP_POW_CONV) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2;
              LT_GL2_F3_ID] THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
  REWRITE_TAC[LT_Z3_UNIT_CASES; LT_Z3_CARRIER_CASES; RING_MAT2_EQ; ring_sub;
              INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV);;

let LTCC_REFLECTION_EXISTS = prove
 (`!(G:A group) (e:A->int^2^2).
        group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e
        ==> ?a. a IN group_carrier G /\
                e a = ring_mat2 (&1) (&0) (&0) (&2) /\
                ~(a = group_id G) /\ group_pow G a 2 = group_id G`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GROUP_ISOMORPHISM_SUBSET] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_mat2 (&1:int) (&0) (&0) (&2)`) THEN
  REWRITE_TAC[LTCC_DIAG] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `(e:A->int^2^2) (group_id G) = ring_mat2 (&1) (&0) (&0) (&2)` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[LTCC_DIAG];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID; LTCC_DIAG]]);;

(* ------------------------------------------------------------------------- *)
(* Step 1: a Dirichlet character with omega(p)^2 = 1 at almost all primes    *)
(* p = 2 (mod 3) and omega(p)^3 = 1 at almost all primes                     *)
(* p = 1 (mod 3) agrees with chi_-3 at almost all primes or is 1 at almost   *)
(* all primes (Dirichlet's theorem for the modulus 3 d).                     *)
(* ------------------------------------------------------------------------- *)

let LTCC_PRIME_IN_CLASS = prove
 (`!d k (t:num->bool).
        1 <= d /\ coprime(k,d) /\ FINITE t
        ==> ?q. prime q /\ ~(q IN t) /\ (q == k) (mod d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `k:num`] DIRICHLET) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:num->bool` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] INFINITE_DIFF_FINITE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP INFINITE_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_DIFF; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let LTCC_CHARACTER_DICHOTOMY = prove
 (`!d (omega:num->complex) (t:num->bool).
        dirichlet_character d omega /\ FINITE t /\
        (!p. prime p /\ ~(p IN t)
             ==> (p MOD 3 = 2 ==> omega p pow 2 = Cx(&1)) /\
                 (p MOD 3 = 1 ==> omega p pow 3 = Cx(&1)))
        ==> (?s. FINITE s /\
                 !p. prime p /\ ~(p IN s)
                     ==> omega p = Cx(real_of_int(chi_neg_three p))) \/
            (?s. FINITE s /\
                 !p. prime p /\ ~(p IN s) ==> omega p = Cx(&1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p IN t) /\ (p MOD 3 = 1 \/ p MOD 3 = 2)
        ==> coprime(p,3) /\ coprime(p,d) /\ ~(omega p = Cx(&0))`
  (LABEL_TAC "cop") THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    (SUBGOAL_THEN `~((omega:num->complex) p = Cx(&0))` ASSUME_TAC THENL
      [FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
       CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
       CONV_TAC COMPLEX_RING;
       ALL_TAC] THEN
     ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
      [ONCE_REWRITE_TAC[COPRIME_SYM] THEN
       MP_TAC(SPECL [`3`; `p:num`] PRIME_COPRIME_EQ) THEN
       REWRITE_TAC[PRIME_3] THEN DISCH_THEN SUBST1_TAC THEN
       ASM_REWRITE_TAC[DIVIDES_MOD] THEN ARITH_TAC;
       FIRST_ASSUM(MP_TAC o SPEC `p:num` o MATCH_MP
         DIRICHLET_CHARACTER_EQ_0) THEN
       ASM_REWRITE_TAC[]]);
    ALL_TAC] THEN
  MP_TAC(SPECL [`3`; `2`; `t:num->bool`] LTCC_PRIME_IN_CLASS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(ONCE_DEPTH_CONV COPRIME_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:num` STRIP_ASSUME_TAC) THEN
  USE_THEN "cop" (MP_TAC o SPEC `q0:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(omega:num->complex) q0 pow 2 = Cx(&1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= 3 * d` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= 3 * d <=> ~(d = 0)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `coprime(q0,0)` THEN REWRITE_TAC[COPRIME_0] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p IN t) /\ (p MOD 3 = 1 \/ p MOD 3 = 2)
        ==> ?q. prime q /\ ~(q IN t) /\
                q MOD 3 = (p * q0) MOD 3 /\
                (omega:num->complex) q = omega p * omega q0`
  (LABEL_TAC "prod") THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    USE_THEN "cop" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`3 * d`; `p * q0:num`; `t:num->bool`]
      LTCC_PRIME_IN_CLASS) THEN
    ASM_REWRITE_TAC[COPRIME_LMUL; COPRIME_RMUL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(q == p * q0) (mod 3) /\ (q == p * q0) (mod d)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
      EXISTS_TAC `3 * d` THEN
      ASM_REWRITE_TAC[NUMBER_RULE `3 divides 3 * d /\ d divides 3 * d`];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM CONG];
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `d:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p IN t) /\ p MOD 3 = 1
        ==> (omega:num->complex) p = Cx(&1)`
  (LABEL_TAC "one") THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    USE_THEN "prod" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` MP_TAC) THEN
    ONCE_REWRITE_TAC[GSYM MOD_MULT_MOD2] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    SUBGOAL_THEN `(omega:num->complex) q pow 2 = Cx(&1) /\
                  (omega:num->complex) p pow 3 = Cx(&1)`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(omega:num->complex) q0 pow 2 = Cx(&1)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p IN t) /\ p MOD 3 = 2
        ==> (omega:num->complex) p = omega q0`
  (LABEL_TAC "two") THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    USE_THEN "prod" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` MP_TAC) THEN
    ONCE_REWRITE_TAC[GSYM MOD_MULT_MOD2] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    USE_THEN "one" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(omega:num->complex) q0 pow 2 = Cx(&1)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p IN 3 INSERT t) ==> p MOD 3 = 1 \/ p MOD 3 = 2`
  (LABEL_TAC "mod") THENL
   [REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`3`; `p:num`] DIVIDES_PRIME_PRIME) THEN
    ASM_REWRITE_TAC[PRIME_3; DIVIDES_MOD] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(COMPLEX_RING
   `!x. x pow 2 = Cx(&1) ==> x = Cx(&1) \/ x = --Cx(&1)`) THEN
  DISCH_THEN(MP_TAC o SPEC `(omega:num->complex) q0`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [DISJ2_TAC; DISJ1_TAC] THEN
  EXISTS_TAC `(3:num) INSERT t` THEN ASM_REWRITE_TAC[FINITE_INSERT] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  USE_THEN "mod" (MP_TAC o SPEC `p:num`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_INSERT; DE_MORGAN_THM]) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[chi_neg_three] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The primes of the integers of the prime subfield of a number field L and  *)
(* the rational primes: the prime lt_rat_prime L p has norm p, and a set of  *)
(* nonzero primes contains at most one prime of norm m, namely               *)
(* lt_rat_prime L m with m prime.                                            *)
(* ------------------------------------------------------------------------- *)

let LTCC_RAT_PRIME_NORM = prove
 (`!(L:B ring) p.
        number_field L /\ prime p
        ==> ideal_norm (ring_of_integers(subfield_generated L {}))
                       (lt_rat_prime L p) = p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`L:B ring`; `p:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[GSYM lt_rat_prime] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
    CONJUNCT2) THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers L) (Q:B->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Q = {ring_0(L:B ring)})` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_of_num L p IN {ring_0(L:B ring)}` THEN
    ASM_SIMP_TAC[IN_SING; NOT_IN_EMPTY; NUMBER_FIELD_RING_OF_NUM_EQ_0] THEN
    ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `Q:B->bool`; `p:num`]
    RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subfield_generated (L:B ring) {}`; `L:B ring`; `I:B->B`;
    `lt_rat_prime (L:B ring) p`; `Q:B->bool`]
   RING_OF_INTEGERS_IDEAL_NORM_PRIME) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RESIDUE_DEGREE_PRIME_SUBFIELD] THEN
  REWRITE_TAC[EXP_MONO_EQ] THEN
  MP_TAC(ISPECL [`L:B ring`; `Q:B->bool`; `p:num`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let LTCC_RAT_PRIME_FIBRE = prove
 (`!(L:B ring) s m.
        number_field L /\
        (!P. P IN s
             ==> prime_ideal
                  (ring_of_integers(subfield_generated L {})) P /\
                 ~(P = {ring_0(subfield_generated L {})}))
        ==> CARD {P | P IN s /\
                      ideal_norm
                       (ring_of_integers(subfield_generated L {}))
                       P = m} =
            if prime m /\ lt_rat_prime L m IN s then 1 else 0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!P. P IN s
        ==> ?q. prime q /\ P = lt_rat_prime (L:B ring) q /\
                ideal_norm
                 (ring_of_integers(subfield_generated L {})) P = q`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:B ring`; `P:B->bool`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED; GSYM lt_rat_prime] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LTCC_RAT_PRIME_NORM];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    SUBGOAL_THEN
     `{P | P IN s /\
           ideal_norm
            (ring_of_integers(subfield_generated (L:B ring) {}))
            P = m} =
      {lt_rat_prime (L:B ring) m}`
     (fun th -> REWRITE_TAC[th; CARD_SING]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING; NOT_IN_EMPTY] THEN
    X_GEN_TAC `P:B->bool` THEN EQ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[LTCC_RAT_PRIME_NORM];
    SUBGOAL_THEN
     `{P | P IN s /\
           ideal_norm
            (ring_of_integers(subfield_generated (L:B ring) {}))
            P = m} = {}`
     (fun th -> REWRITE_TAC[th; CARD_CLAUSES]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius density theorem (ANT/frobenius_density.ml,                  *)
(* NUMBER_FIELD_FROBENIUS_DENSITY_LOG) for L over its prime subfield, as a   *)
(* lower bound for a sum over rational primes: there is a set s of primes m  *)
(* at which some Frobenius element generates a conjugate of <a>, such that   *)
(* the sum of m^-x over s is at least (n / #G) log(1/(x - 1)) - C for        *)
(* 1 < x < 2, whenever the division of a has at least n elements.            *)
(* ------------------------------------------------------------------------- *)

let LTCC_FROBENIUS_DENSITY_RAT = prove
 (`!(L:B ring) a n.
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     a IN group_carrier(galois_group(subfield_generated L {},L) I) /\
     n <= CARD {t | t IN group_carrier
                          (galois_group(subfield_generated L {},L)
                                       I) /\
                    ?g. g IN group_carrier
                              (galois_group
                                (subfield_generated L {},L) I) /\
                        group_carrier
                         (subgroup_generated
                           (galois_group(subfield_generated L {},L) I)
                           {t}) =
                        IMAGE (group_conjugation
                                (galois_group
                                  (subfield_generated L {},L) I) g)
                              (group_carrier
                                (subgroup_generated
                                  (galois_group
                                    (subfield_generated L {},L) I)
                                  {a}))}
     ==> ?C s. (!m. m IN s
                    ==> prime m /\
                        ?Q g. prime_ideal (ring_of_integers L) Q /\
                              ring_of_num L m IN Q /\
                              g IN group_carrier
                                (galois_group
                                  (subfield_generated L {},L) I) /\
                              group_carrier
                               (subgroup_generated
                                 (galois_group
                                   (subfield_generated L {},L) I)
                                 {frobenius_element
                                   (subfield_generated L {},L) I
                                   (ring_of_integers L) Q}) =
                              IMAGE (group_conjugation
                                      (galois_group
                                        (subfield_generated L {},L) I)
                                      g)
                                    (group_carrier
                                      (subgroup_generated
                                        (galois_group
                                          (subfield_generated L {},L)
                                          I)
                                        {a}))) /\
               !x. &1 < x /\ x < &2
                   ==> ?z. ((\m. if m IN s then inv(&m rpow x) else &0)
                            real_sums z) (:num) /\
                           &n / &(CARD(group_carrier
                                   (galois_group
                                     (subfield_generated L {},L)
                                     I))) *
                           log(&1 / (x - &1)) - C <= z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `a:B->B`] NUMBER_FIELD_FROBENIUS_DENSITY_LOG) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `n <= CARD {t | t IN group_carrier
                          (galois_group(subfield_generated L {},L)
                                       I) /\
                    ?g. g IN group_carrier
                              (galois_group
                                (subfield_generated L {},L) I) /\
                        group_carrier
                         (subgroup_generated
                           (galois_group(subfield_generated L {},L) I)
                           {t}) =
                        IMAGE (group_conjugation
                                (galois_group
                                  (subfield_generated L {},L) I) g)
                              (group_carrier
                                (subgroup_generated
                                  (galois_group
                                    (subfield_generated (L:B ring)
                                       {},L) I)
                                  {a:B->B}))}` THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  ABBREV_TAC
   `c = CARD {t:B->B | t IN group_carrier G /\
                    ?g. g IN group_carrier G /\
                        group_carrier(subgroup_generated G {t}) =
                        IMAGE (group_conjugation G g)
                              (group_carrier(subgroup_generated G {a}))}` THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `FS = {p | prime_ideal
               (ring_of_integers(subfield_generated (L:B ring) {}))
               p /\
              ~(p = {ring_0(subfield_generated (L:B ring) {})}) /\
              unramified
               (ring_of_integers(subfield_generated (L:B ring) {}),
                ring_of_integers L) (I:B->B) p /\
              ?Q g. prime_ideal (ring_of_integers L) Q /\
                    IMAGE I p SUBSET Q /\
                    g IN group_carrier G /\
                    group_carrier
                     (subgroup_generated G
                       {frobenius_element
                         (subfield_generated (L:B ring) {},L) I
                         (ring_of_integers L) Q}) =
                    IMAGE (group_conjugation G g)
                          (group_carrier(subgroup_generated G {a:B->B}))}` THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MAP_EVERY EXISTS_TAC
   [`C:real`; `{m | prime m /\ lt_rat_prime (L:B ring) m IN FS}`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    EXPAND_TAC "FS" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Q:B->bool` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:B->B` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`L:B ring`; `m:num`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
    ASM_REWRITE_TAC[GSYM lt_rat_prime] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN
  ABBREV_TAC
   `z = real_infsum (from 1)
         (\m. &(CARD {p | p IN FS /\
                          ideal_norm
                           (ring_of_integers
                             (subfield_generated (L:B ring) {}))
                           p = m}) / &m rpow x)` THEN
  STRIP_TAC THEN EXISTS_TAC `z:real` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM REAL_SERIES_RESTRICT]) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
    REWRITE_TAC[IN_FROM; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`L:B ring`; `FS:(B->bool)->bool`; `m:num`]
      LTCC_RAT_PRIME_FIBRE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "FS" THEN SIMP_TAC[IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `prime m /\ lt_rat_prime (L:B ring) m IN FS` THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_LID; REAL_MUL_LZERO; COND_ID] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2 o CONJUNCT1) THEN
    SIMP_TAC[ARITH_RULE `2 <= m ==> 1 <= m`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_binary "real_le" (concl th) || is_binop `(<=):real->real->bool`
                                              (concl th))) THEN
  SUBGOAL_THEN `log(&1 / (x - &1)) = --log(x - &1) /\ &0 <= --log(x - &1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_LID] THEN
    ASM_SIMP_TAC[LOG_INV; REAL_SUB_LT] THEN
    MP_TAC(SPECL [`x - &1`; `&1`] LOG_MONO_LT_IMP) THEN
    REWRITE_TAC[LOG_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&n / &(CARD(group_carrier(G:(B->B)group))) * --log(x - &1) <=
    &c / &(CARD(group_carrier G)) * --log(x - &1)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE; REAL_LE_INV_EQ; REAL_POS];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The relative degree lt_rel_deg of an element f of Gal(L/Q) with respect   *)
(* to the quaternion group H = lt_quat_h L e (the order of f modulo H): it   *)
(* is 2 if det e(f) = 2, and 1 or 3 if det e(f) = 1.                         *)
(* ------------------------------------------------------------------------- *)

let LTCC_POW_IN_QUAT_H = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) f.
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     f IN group_carrier(galois_group(subfield_generated L {},L) I)
     ==> (ring_matrix_det (integer_mod_ring 3) (e f) = &1
          ==> group_pow (galois_group(subfield_generated L {},L) I)
                f 3 IN lt_quat_h L e) /\
         (ring_matrix_det (integer_mod_ring 3) (e f) = &2
          ==> group_pow (galois_group(subfield_generated L {},L) I)
                f 2 IN lt_quat_h L e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(e:(B->B)->int^2^2) f IN
    group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  REWRITE_TAC[lt_quat_h; lt_sylow_h; lt_det_ker; IN_INTER; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_POW] THEN
  REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPEC `(e:(B->B)->int^2^2) f` LT_G7_SL2F3B) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `group_pow (general_linear_group(integer_mod_ring 3))
      ((e:(B->B)->int^2^2) f) 3` LT_G7_Q8) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:(int#int)^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `M:(int#int)^2^2` THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC `(e:(B->B)->int^2^2) f` LT_G4_DET2_POW8) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `group_pow (general_linear_group(integer_mod_ring 3))
      ((e:(B->B)->int^2^2) f) 2` LT_G7_Q8) THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:(int#int)^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `M:(int#int)^2^2` THEN ASM_REWRITE_TAC[]]);;

let LTCC_POW_3_2 = prove
 (`!G (x:A).
        x IN group_carrier G
        ==> group_mul G (group_pow G x 3) (group_inv G (group_pow G x 2)) = x`,
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; group_pow] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RID] THEN
  SUBGOAL_THEN `group_mul G x (x:A) IN group_carrier G` MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SPEC_TAC(`group_mul G x (x:A)`,`y:A`) THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
               GROUP_MUL_RID]);;

let LTCC_REL_DEG = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) f.
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     f IN group_carrier(galois_group(subfield_generated L {},L) I)
     ==> group_pow (galois_group(subfield_generated L {},L) I) f
           (lt_rel_deg (galois_group(subfield_generated L {},L) I)
                       (lt_quat_h L e) f) IN lt_quat_h L e /\
         (ring_matrix_det (integer_mod_ring 3) (e f) = &2
          ==> lt_rel_deg (galois_group(subfield_generated L {},L) I)
                         (lt_quat_h L e) f = 2) /\
         (ring_matrix_det (integer_mod_ring 3) (e f) = &1
          ==> lt_rel_deg (galois_group(subfield_generated L {},L) I)
                         (lt_quat_h L e) f = 1 \/
              lt_rel_deg (galois_group(subfield_generated L {},L) I)
                         (lt_quat_h L e) f = 3) /\
         (f = I
          ==> lt_rel_deg (galois_group(subfield_generated L {},L) I)
                         (lt_quat_h L e) f = 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `f:B->B`]
    LTCC_POW_IN_QUAT_H) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`] LT_G4_QUAT_H_SUBGROUP) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`] LT_QUAT_H_ID) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring 3) ((e:(B->B)->int^2^2) f) = &1 \/
    ring_matrix_det (integer_mod_ring 3) ((e:(B->B)->int^2^2) f) = &2`
  MP_TAC THENL
   [SUBGOAL_THEN
     `(e:(B->B)->int^2^2) f IN
      group_carrier(general_linear_group(integer_mod_ring 3))`
    MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; LT_Z3_UNIT_CASES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B->B. x IN lt_det_ker L (e:(B->B)->int^2^2)
             ==> ring_matrix_det (integer_mod_ring 3) (e x) = &1`
  MP_TAC THENL
   [REWRITE_TAC[lt_det_ker; IN_ELIM_THM; INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  SPEC_TAC(`lt_det_ker (L:B ring) (e:(B->B)->int^2^2)`,`K:(B->B)->bool`) THEN
  SPEC_TAC(`lt_sylow_h (L:B ring) (e:(B->B)->int^2^2)`,`S:(B->B)->bool`) THEN
  ABBREV_TAC `H = lt_quat_h (L:B ring) (e:(B->B)->int^2^2)` THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(I:B->B) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP_I]; ALL_TAC] THEN
  SUBGOAL_THEN `?n. 0 < n /\ group_pow G (f:B->B) n IN H` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [EXISTS_TAC `3`; EXISTS_TAC `2`] THEN
    ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `H:(B->B)->bool`; `f:B->B`]
    LT_REL_DEG) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = lt_rel_deg (G:(B->B)group) H f` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `0 < d /\ ~(d = 1) /\ ~(2 < d) ==> d = 2`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `group_pow G (f:B->B) 1 IN H` THEN
      ASM_SIMP_TAC[GROUP_POW_1] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_det (integer_mod_ring 3) ((e:(B->B)->int^2^2) f) = &1`
      MP_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
      CONV_TAC INT_REDUCE_CONV;
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `2`) THEN
      ASM_SIMP_TAC[ARITH]];
    DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE
     `0 < d /\ ~(d = 2) /\ ~(3 < d) ==> d = 1 \/ d = 3`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
      ASM_SIMP_TAC[ARITH; GROUP_POW_1] THEN
      REWRITE_TAC[TAUT `(~p ==> F) <=> p`] THEN
      MP_TAC(ISPECL [`G:(B->B)group`; `f:B->B`] LTCC_POW_3_2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV];
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `3`) THEN
      ASM_SIMP_TAC[ARITH]];
    DISCH_THEN SUBST_ALL_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `0 < d /\ ~(1 < d) ==> d = 1`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
    ASM_SIMP_TAC[ARITH; GROUP_POW_1]]);;

(* ------------------------------------------------------------------------- *)
(* Values of the lift: determinant 1 on SL2(F3), trace 2 at the identity.    *)
(* ------------------------------------------------------------------------- *)

let LTCC_LIFT_DET_ONE = prove
 (`!y:int^2^2.
        y IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_det (integer_mod_ring 3) y = &1
        ==> lt_iota(ring_matrix_det (zsqrtd_ring(--(&2))) (lt_lift_of y)) =
            Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`lt_lift_of`; `y:int^2^2`] LT_SECTION_DET) THEN
  ASM_SIMP_TAC[LT_LIFT_OF_HOMOMORPHISM; LT_LIFT_OF] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[lt_iota; FST; SND; int_of_num_th; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_RID]);;

let LTCC_LIFT_TRACE_ID = prove
 (`lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
            (lt_lift_of(ring_matrix_1 (integer_mod_ring 3)))) = Cx(&2)`,
  MP_TAC(ISPECL [`lt_lift_of`; `ring_matrix_1 (integer_mod_ring 3):int^2^2`]
    LT_SECTION_TRACE_EXPLICIT) THEN
  SIMP_TAC[LT_LIFT_OF_HOMOMORPHISM; LT_LIFT_OF] THEN ANTS_TAC THENL
   [MESON_TAC[GROUP_ID; GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[LT_GL2_F3_ID] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[lt_iota; FST; SND; int_of_num_th; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* What the relations at one prime give (a, b the values at the prime, f the *)
(* Frobenius element, l the rational prime), in the cases that the proof     *)
(* uses.                                                                     *)
(* ------------------------------------------------------------------------- *)

let LTCC_PRIME_FACTS = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) (a:complex) (b:complex) f l.
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     f IN group_carrier(galois_group(subfield_generated L {},L) I) /\
     ring_matrix_det (integer_mod_ring 3) (e f) =
     ring_of_num (integer_mod_ring 3) l /\
     satake_pow complex_ring
       (lt_rel_deg (galois_group(subfield_generated L {},L) I)
                   (lt_quat_h L e) f) a b =
     lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
       (lt_lift_of(e(group_pow
         (galois_group(subfield_generated L {},L) I) f
         (lt_rel_deg (galois_group(subfield_generated L {},L) I)
                     (lt_quat_h L e) f))))) /\
     ring_pow complex_ring b
       (lt_rel_deg (galois_group(subfield_generated L {},L) I)
                   (lt_quat_h L e) f) =
     lt_iota(ring_matrix_det (zsqrtd_ring(--(&2)))
       (lt_lift_of(e(group_pow
         (galois_group(subfield_generated L {},L) I) f
         (lt_rel_deg (galois_group(subfield_generated L {},L) I)
                     (lt_quat_h L e) f)))))
     ==> (l MOD 3 = 2 ==> b pow 2 = Cx(&1)) /\
         (l MOD 3 = 1 ==> b pow 3 = Cx(&1)) /\
         (f = I ==> a = Cx(&2)) /\
         (group_pow (galois_group(subfield_generated L {},L) I) f 2 =
          I /\ l MOD 3 = 2
          ==> a pow 2 - Cx(&2) * b = Cx(&2))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INTEGER_MOD_RING_OF_NUM; INT_OF_NUM_REM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `f:B->B`] LTCC_REL_DEG) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  ABBREV_TAC
   `d = lt_rel_deg (G:(B->B)group) (lt_quat_h L (e:(B->B)->int^2^2)) f` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(b:complex) pow d = Cx(&1)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_pow complex_ring (b:complex) d =
      lt_iota(ring_matrix_det (zsqrtd_ring(--(&2)))
        (lt_lift_of((e:(B->B)->int^2^2) (group_pow G f d))))` THEN
    REWRITE_TAC[COMPLEX_RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC LTCC_LIFT_DET_ONE THEN
    UNDISCH_TAC
     `group_pow G (f:B->B) d IN lt_quat_h L (e:(B->B)->int^2^2)` THEN
    REWRITE_TAC[lt_quat_h; lt_det_ker; IN_INTER; IN_ELIM_THM;
                INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
      (lt_lift_of((e:(B->B)->int^2^2) (I:B->B)))) = Cx(&2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (G:(B->B)group,general_linear_group(integer_mod_ring 3))
       (e:(B->B)->int^2^2)` THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    EXPAND_TAC "G" THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
                CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LTCC_LIFT_TRACE_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(I:B->B) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP_I]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `d = 2` (fun th -> ASM_SMT_TAC[th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `d = 1 \/ d = 3` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `(b:complex) pow d = Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_1] THEN
    SIMP_TAC[COMPLEX_POW_ONE];
    DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `satake_pow complex_ring 1 (a:complex) b =
      lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
        (lt_lift_of((e:(B->B)->int^2^2) (group_pow G (I:B->B) 1))))` THEN
    ASM_SIMP_TAC[GROUP_POW_1; satake_pow];
    STRIP_TAC THEN
    SUBGOAL_THEN `d = 2` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `satake_pow complex_ring 2 (a:complex) b =
      lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
        (lt_lift_of((e:(B->B)->int^2^2) (group_pow G (f:B->B) 2))))` THEN
    ASM_REWRITE_TAC[LT_G8_SATAKE_23; COMPLEX_RING_CLAUSES; ring_sub;
                    COMPLEX_RING_OF_NUM] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The relations at almost all primes from agreement over the field of the   *)
(* quaternion group and the determinant dictionary.                          *)
(* ------------------------------------------------------------------------- *)

let LTCC_RELATIONS = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) (N:B->bool) a b.
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e /\
     agrees_away_from_finite
       (subfield_generated L (fixed_field L (lt_quat_h L e)))
       (formal_base_change
         (subfield_generated L {},
          subfield_generated L (fixed_field L (lt_quat_h L e)))
         I complex_ring (N,a,b))
       (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e)))
     ==> ?t. FINITE t /\
             !l Q. prime l /\ ~(l IN t) /\
                   prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q
                   ==> frobenius_element(subfield_generated L {},L) I
                         (ring_of_integers L) Q IN
                       group_carrier
                        (galois_group(subfield_generated L {},L) I) /\
                       ring_matrix_det (integer_mod_ring 3)
                        (e(frobenius_element
                            (subfield_generated L {},L) I
                            (ring_of_integers L) Q)) =
                       ring_of_num (integer_mod_ring 3) l /\
                       satake_pow complex_ring
                        (lt_rel_deg
                          (galois_group(subfield_generated L {},L) I)
                          (lt_quat_h L e)
                          (frobenius_element
                            (subfield_generated L {},L) I
                            (ring_of_integers L) Q))
                        (a(lt_rat_prime L l)) (b(lt_rat_prime L l)) =
                       lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
                        (lt_lift_of(e(group_pow
                          (galois_group(subfield_generated L {},L) I)
                          (frobenius_element
                            (subfield_generated L {},L) I
                            (ring_of_integers L) Q)
                          (lt_rel_deg
                            (galois_group
                              (subfield_generated L {},L) I)
                            (lt_quat_h L e)
                            (frobenius_element
                              (subfield_generated L {},L) I
                              (ring_of_integers L) Q)))))) /\
                       ring_pow complex_ring (b(lt_rat_prime L l))
                        (lt_rel_deg
                          (galois_group(subfield_generated L {},L) I)
                          (lt_quat_h L e)
                          (frobenius_element
                            (subfield_generated L {},L) I
                            (ring_of_integers L) Q)) =
                       lt_iota(ring_matrix_det (zsqrtd_ring(--(&2)))
                        (lt_lift_of(e(group_pow
                          (galois_group(subfield_generated L {},L) I)
                          (frobenius_element
                            (subfield_generated L {},L) I
                            (ring_of_integers L) Q)
                          (lt_rel_deg
                            (galois_group
                              (subfield_generated L {},L) I)
                            (lt_quat_h L e)
                            (frobenius_element
                              (subfield_generated L {},L) I
                              (ring_of_integers L) Q))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `e:(B->B)->int^2^2`;
                 `lt_quat_h L (e:(B->B)->int^2^2)`; `N:B->bool`;
                 `a:(B->bool)->complex`; `b:(B->bool)->complex`]
    LT_G4_AGREE_D) THEN
  ASM_SIMP_TAC[LT_G4_QUAT_H_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:num->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LT_G5_UNRAMIFIED_COFINITE) THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:num->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(3:num) INSERT (t1 UNION t2)` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_UNION; IN_INSERT; IN_UNION;
                  DE_MORGAN_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `Q:B->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ramification_index (integer_ring,ring_of_integers L) (ring_of_int L)
      (Q:B->bool) = 1`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `l:num` o check (fun th ->
      not(free_in `satake_pow:complex ring->num->complex->complex->complex`
                  (concl th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `Q:B->bool`] o check (fun th ->
    free_in `satake_pow:complex ring->num->complex->complex->complex`
            (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LT_G4_FROB_IN THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `lt_det_dictionary_row (L:B ring) e` THEN
  REWRITE_TAC[lt_det_dictionary_row] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_of_num L l IN {ring_0(L:B ring)}` THEN
    ASM_SIMP_TAC[IN_SING; NOT_IN_EMPTY; NUMBER_FIELD_RING_OF_NUM_EQ_0] THEN
    ASM_SMT_TAC[PRIME_0];
    MATCH_MP_TAC LT_G9_UNRAM_INERTIA THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Steps 2 and 3 as a statement of real analysis: v(p) >= 0 on the primes,   *)
(* with v = 4 on two disjoint sets of primes of lower Dirichlet densities    *)
(* 12/48 and 1/48 (up to a finite set t), cannot have the sums of v(p) p^-x  *)
(* bounded by log(1/(x - 1)) + C for all 1 < x < 2: the sums are at least    *)
(* (13/12) log(1/(x - 1)) - C'.                                              *)
(* ------------------------------------------------------------------------- *)

let LTCC_SECOND_MOMENT_BOUND = prove
 (`!(v:num->real) (s:num->bool) (t:num->bool) (dr:num->bool)
    (di:num->bool) C C1 C2.
     FINITE t /\
     (!m. m IN dr ==> prime m) /\
     (!m. m IN di ==> prime m) /\
     (!m. m IN dr /\ ~(m IN t)
          ==> ~(m IN s) /\ v m = &4 /\ ~(m IN di)) /\
     (!m. m IN di /\ ~(m IN t) ==> ~(m IN s) /\ v m = &4) /\
     (!m. &0 <= v m) /\
     (!x. &1 < x /\ x < &2
          ==> real_summable {p | prime p /\ ~(p IN s)}
                (\p. v p * &p rpow (--x)) /\
              real_infsum {p | prime p /\ ~(p IN s)}
                (\p. v p * &p rpow (--x))
              <= log(&1 / (x - &1)) + C) /\
     (!x. &1 < x /\ x < &2
          ==> ?z. ((\m. if m IN dr then inv(&m rpow x) else &0)
                   real_sums z) (:num) /\
                  &12 / &48 * log(&1 / (x - &1)) - C1 <= z) /\
     (!x. &1 < x /\ x < &2
          ==> ?z. ((\m. if m IN di then inv(&m rpow x) else &0)
                   real_sums z) (:num) /\
                  &1 / &48 * log(&1 / (x - &1)) - C2 <= z)
     ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
   (CONJUNCTS_THEN2 (LABEL_TAC "pi") (CONJUNCTS_THEN2 (LABEL_TAC "vr")
    (CONJUNCTS_THEN2 (LABEL_TAC "vi") (CONJUNCTS_THEN2 (LABEL_TAC "pos")
     (CONJUNCTS_THEN2 (LABEL_TAC "rankin") (CONJUNCTS_THEN2
       (LABEL_TAC "densr") (LABEL_TAC "densi"))))))))) THEN
  ABBREV_TAC `K = C + &(CARD(t:num->bool)) * &8 + &4 * C1 + &4 * C2` THEN
  ABBREV_TAC `y = &12 * abs K + &13` THEN
  ABBREV_TAC `x = &1 + exp(--y)` THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 < x /\ x < &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    REWRITE_TAC[REAL_ARITH `&1 < &1 + e <=> &0 < e`;
                REAL_ARITH `&1 + e < &2 <=> e < &1`; REAL_EXP_POS_LT] THEN
    REWRITE_TAC[REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_INV_LT_1 THEN
    MATCH_MP_TAC REAL_EXP_LT_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&1 / (x - &1)) = y` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    REWRITE_TAC[REAL_ARITH `(&1 + e) - &1 = e`; real_div; REAL_MUL_LID;
                REAL_EXP_NEG; REAL_INV_INV; LOG_EXP];
    ALL_TAC] THEN
  REMOVE_THEN "rankin" (MP_TAC o SPEC `x:real`) THEN
  REMOVE_THEN "densr" (MP_TAC o SPEC `x:real`) THEN
  REMOVE_THEN "densi" (MP_TAC o SPEC `x:real`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `zi:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `zr:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN
  ABBREV_TAC
   `sf = real_infsum {p | prime p /\ ~(p IN s)}
          (\p. (v:num->real) p * &p rpow (--x))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&4 * zr + &4 * zi <= sf + &(CARD(t:num->bool)) * &8`
  MP_TAC THENL
   [ALL_TAC;
    MAP_EVERY EXPAND_TAC ["y"; "K"] THEN ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_SERIES_LE THEN
  MAP_EVERY EXISTS_TAC
   [`\m. &4 * (if m IN dr then inv(&m rpow x) else &0) +
         &4 * (if m IN di then inv(&m rpow x) else &0)`;
    `\m. (if m IN {p | prime p /\ ~(p IN s)}
          then (v:num->real) m * &m rpow (--x) else &0) +
         (if m IN t then &8 else &0)`;
    `(:num)`] THEN
  REWRITE_TAC[IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SERIES_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_SERIES_ADD THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_SERIES_RESTRICT];
      REWRITE_TAC[REAL_SERIES_RESTRICT] THEN
      MP_TAC(ISPECL [`\m:num. &8`; `t:num->bool`] REAL_SERIES_FINITE) THEN
      ASM_SIMP_TAC[SUM_CONST]];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN REWRITE_TAC[IN_ELIM_THM; RPOW_NEG] THEN
  SUBGOAL_THEN
   `&0 <= inv(&m rpow x) /\ (prime m ==> inv(&m rpow x) <= &1)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC RPOW_LE_1 THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (v:num->real) m * inv(&m rpow x)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(m:num) IN t` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `(if m IN dr then inv(&m rpow x) else &0) <= &1 /\
      (if m IN di then inv(&m rpow x) else &0) <= &1`
    MP_TAC THENL
     [CONJ_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_POS];
      ALL_TAC] THEN
    REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(m:num) IN dr` THENL
   [SUBGOAL_THEN `~(m IN s) /\ (v:num->real) m = &4 /\ ~(m IN di) /\
                  prime m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(m:num) IN di` THENL
   [SUBGOAL_THEN `~(m IN s) /\ (v:num->real) m = &4 /\ prime m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The values at a prime whose Frobenius element f generates a conjugate of  *)
(* <a0> (a0 the preimage of diag(1,2)) or of <1>, when b = 1 there.          *)
(* ------------------------------------------------------------------------- *)

let LTCC_DIVISION_PRIME_VALUES = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) a0 (a:complex) (b:complex) f l g.
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     a0 IN group_carrier(galois_group(subfield_generated L {},L) I) /\
     e a0 = ring_mat2 (&1) (&0) (&0) (&2) /\
     ~(a0 = I) /\
     group_pow (galois_group(subfield_generated L {},L) I) a0 2 = I /\
     f IN group_carrier(galois_group(subfield_generated L {},L) I) /\
     g IN group_carrier(galois_group(subfield_generated L {},L) I) /\
     ring_matrix_det (integer_mod_ring 3) (e f) =
     ring_of_num (integer_mod_ring 3) l /\
     satake_pow complex_ring
       (lt_rel_deg (galois_group(subfield_generated L {},L) I)
                   (lt_quat_h L e) f) a b =
     lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
       (lt_lift_of(e(group_pow
         (galois_group(subfield_generated L {},L) I) f
         (lt_rel_deg (galois_group(subfield_generated L {},L) I)
                     (lt_quat_h L e) f))))) /\
     ring_pow complex_ring b
       (lt_rel_deg (galois_group(subfield_generated L {},L) I)
                   (lt_quat_h L e) f) =
     lt_iota(ring_matrix_det (zsqrtd_ring(--(&2)))
       (lt_lift_of(e(group_pow
         (galois_group(subfield_generated L {},L) I) f
         (lt_rel_deg (galois_group(subfield_generated L {},L) I)
                     (lt_quat_h L e) f))))) /\
     b = Cx(&1)
     ==> (group_carrier
           (subgroup_generated
             (galois_group(subfield_generated L {},L) I) {f}) =
          IMAGE (group_conjugation
                  (galois_group(subfield_generated L {},L) I) g)
                (group_carrier
                  (subgroup_generated
                    (galois_group(subfield_generated L {},L) I)
                    {a0}))
          ==> norm a pow 2 = &4 /\ l MOD 3 = 2) /\
         (group_carrier
           (subgroup_generated
             (galois_group(subfield_generated L {},L) I) {f}) =
          IMAGE (group_conjugation
                  (galois_group(subfield_generated L {},L) I) g)
                (group_carrier
                  (subgroup_generated
                    (galois_group(subfield_generated L {},L) I)
                    {I}))
          ==> norm a pow 2 = &4 /\ l MOD 3 = 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)) &&
    type_of(lhand(concl th)) = `:complex`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP LTCC_GL2F3_ISOMORPHIC_SIZE) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `a:complex`; `Cx(&1)`;
                `f:B->B`; `l:num`] LTCC_PRIME_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  UNDISCH_TAC
   `ring_matrix_det (integer_mod_ring 3) ((e:(B->B)->int^2^2) f) =
    ring_of_num (integer_mod_ring 3) l` THEN
  REWRITE_TAC[INTEGER_MOD_RING_OF_NUM; INT_OF_NUM_REM] THEN
  SUBGOAL_THEN
   `group_id(galois_group(subfield_generated (L:B ring) {},L) I) =
    (I:B->B)`
  MP_TAC THENL [REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "c3")) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`G:(B->B)group`; `a0:B->B`; `f:B->B`; `g:B->B`]
      LTCC_INVOLUTION_DIVISION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
    MP_TAC(ISPECL [`G:(B->B)group`; `integer_mod_ring 3`;
                   `e:(B->B)->int^2^2`; `g:B->B`; `a0:B->B`]
      LT_G4_HOM_CONJ_TRACE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[LTCC_DIAG; INT_OF_NUM_EQ] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_pow G (group_conjugation G g (a0:B->B)) 2 = I`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:(B->B)group`; `group_conjugation G g (a0:B->B)`]
        GROUP_ELEMENT_ORDER_EQ_2) THEN
      MP_TAC(ISPECL [`G:(B->B)group`; `a0:B->B`] GROUP_ELEMENT_ORDER_EQ_2) THEN
      ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_CONJUGATION; GROUP_CONJUGATION] THEN
      DISCH_TAC THEN SIMP_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "c3" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_RING
     `a pow 2 - Cx(&2) * Cx(&1) = Cx(&2) ==> a pow 2 = Cx(&4)`)) THEN
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`G:(B->B)group`; `f:B->B`; `g:B->B`]
      LTCC_IDENTITY_DIVISION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
    REMOVE_THEN "c2" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    UNDISCH_TAC
     `ring_matrix_det (integer_mod_ring 3)
        ((e:(B->B)->int^2^2) (group_id G)) = &(l MOD 3)` THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP); RING_MATRIX_DET_1;
                INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The central character theorem: hypotheses 1 and 4 of                      *)
(* LT_PINNING_OF_RESIDUAL_DS, (P3) and (P4) give its hypothesis 3.           *)
(* ------------------------------------------------------------------------- *)

the_interface := ltcentralchar_saved_interface;;
