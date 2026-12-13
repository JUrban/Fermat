(* ========================================================================= *)
(* Lemmas on a level L and the level L q with a prime q not dividing L, for  *)
(* the modules Hom(Gamma_H(L),V): units modulo L lift to units modulo L q    *)
(* (also congruent to 1 modulo q); the restriction to the level L q commutes *)
(* with the transfers between unit groups (the Mackey formula with one       *)
(* double coset); the diamonds commute with the degeneracy maps of degree 1; *)
(* the number of cosets of Gamma_H in Gamma_H' is the index of H in H', and  *)
(* the index of the units that are 1 modulo a prime r divides r - 1 (a unit  *)
(* of a local ring of residue characteristic p not dividing r - 1); the      *)
(* Taylor-Wiles unit groups and diamonds of the two levels; a module         *)
(* epimorphism whose kernel is a span gives an isomorphism from the          *)
(* quotient; a Frobenius element at a prime exists over an algebraic closure *)
(* of Q. The statements and proofs are those of FLT/iatwcoinv2.ml,           *)
(* letter for letter.                                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 16 theorems of this file are kept.   *)

needs "FLT/iatwcoinv1.ml";;
needs "FLT/galrep.ml";;
needs "FLT/qbarclosure.ml";;
needs "FLT/cohcarrier_commute.ml";;
needs "FLT/artinlocal.ml";;
needs "FLT/cohcarrier_base.ml";;

let cohlevelprime_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;

let COHCARRIER_UNITS_LIFT_COPRIME = prove
 (`!M q u.
    ~(M = 0) /\ ~(q = 0) /\ coprime(M,q) /\
    u IN group_carrier(unit_group(integer_mod_ring M))
    ==> ?u'. u' IN group_carrier(unit_group(integer_mod_ring (M * q))) /\
             u' rem &M = u`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
              INTEGER_MOD_RING_CARRIER_REM_EQ; num_coprime] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `coprime(&M:int,&q)` THEN REWRITE_TAC[INT_COPRIME_BEZOUT] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)) THEN
  EXISTS_TAC `(u * y * &q + x * &M:int) rem &(M * q)` THEN
  REWRITE_TAC[INT_REM_REM; GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`u * y * &q + x * &M:int`; `&M * &q:int`]
      INT_REM_MOD_SELF) THEN
    UNDISCH_TAC `coprime(u:int,&M)` THEN
    UNDISCH_TAC `&M * x + &q * y:int = &1` THEN
    CONV_TAC INTEGER_RULE;
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    UNDISCH_TAC `&M * x + &q * y:int = &1` THEN
    CONV_TAC INTEGER_RULE]);;

let COHCARRIER_I_DEG_J_DEG_ONE_MACKEY_LEVEL =
  (* local copy of COHCARRIER_CONJ_UPPER_1 (FLT/cohrungp.ml) *)
  let conj_upper_1 = prove
   (`!m:int^2^2. cohcarrier_conj_upper 1 m = m`,
    GEN_TAC THEN
    MP_TAC(SPECL [`1:num`; `m:int^2^2`] COHCARRIER_CONJ_UPPER_CONJ_LOWER) THEN
    REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM; INT_DIVIDES_1; ARITH_EQ]) in
  prove
 (`!(r:R ring) M M' (H0:int->bool) (H0':int->bool) (H1:int->bool)
    (H1':int->bool) (A:B group#(R->B->B)) x.
     ~(M = 0) /\ ~(M' = 0) /\
     H0 subgroup_of unit_group(integer_mod_ring M) /\
     H0' subgroup_of unit_group(integer_mod_ring M) /\
     H1 subgroup_of unit_group(integer_mod_ring M') /\
     H1' subgroup_of unit_group(integer_mod_ring M') /\
     cohcarrier_level_le M M H0' H0 1 /\ cohcarrier_level_le M M' H0' H1' 1 /\
     cohcarrier_level_le M M' H0 H1 1 /\ cohcarrier_level_le M' M' H1' H1 1 /\
     (!u. u IN H1' /\ u rem &M IN H0 ==> u IN H1) /\
     (!u. u IN H0'
          ==> ?h u'. h IN H0 /\ u' IN H1' /\
                     u' rem &M = ring_mul (integer_mod_ring M) u h) /\
     module r A /\ x IN group_carrier(FST(cohcarrier_h1 M H0 A))
     ==> cohcarrier_i_deg M' H1' 1 (cohcarrier_j_deg M H0' M H0 1 A x) =
         cohcarrier_j_deg M' H1' M' H1 1 A (cohcarrier_i_deg M' H1 1 x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:R ring`; `M:num`; `M':num`; `H0:int->bool`;
    `H0':int->bool`; `H1:int->bool`; `H1':int->bool`; `V:B group`;
    `e:R->B->B`; `x:int^2^2->B`] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun (m,a,m',b) ->
    MP_TAC(ISPECL [m; a; m'; b; `1:num`] COHCARRIER_J_DEG_COSETS) THEN
    MP_TAC(ISPECL [m; m'; a; b; `1:num`]
      COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX))
   [`M:num`,`H0':int->bool`,`M:num`,`H0:int->bool`;
    `M':num`,`H1':int->bool`,`M':num`,`H1:int->bool`;
    `M:num`,`H0':int->bool`,`M':num`,`H1':int->bool`;
    `M:num`,`H0:int->bool`,`M':num`,`H1:int->bool`] THEN
  ASM_REWRITE_TAC[ARITH_EQ; COHCARRIER_CONJ_LOWER_1; conj_upper_1;
                  IMAGE_I; I_THM] THEN
  MAP_EVERY (fun (m,a) ->
    MP_TAC(ISPECL [m; a] COHCARRIER_GAMMA_H_SUBGROUP))
   [`M:num`,`H0:int->bool`; `M:num`,`H0':int->bool`;
    `M':num`,`H1:int->bool`; `M':num`,`H1':int->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h M H0 SUBSET cohcarrier_gamma_h M H0' /\
    cohcarrier_gamma_h M' H1' SUBSET cohcarrier_gamma_h M H0' /\
    cohcarrier_gamma_h M' H1 SUBSET cohcarrier_gamma_h M' H1' /\
    cohcarrier_gamma_h M' H1 SUBSET cohcarrier_gamma_h M H0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:int. (z rem &M') rem &M = z rem &M` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
    MP_TAC(ISPECL [`z:int`; `&M':int`] INT_REM_MOD_SELF) THEN
    UNDISCH_TAC `cohcarrier_level_le M M' (H0:int->bool) (H1:int->bool) 1` THEN
    REWRITE_TAC[cohcarrier_level_le; num_divides] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `group_homomorphism (subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M H0),V) (x:int^2^2->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `x IN group_carrier(FST(cohcarrier_h1 M H0 (V:B group,e:R->B->B)))` THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H0:int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; IN_ELIM_THM; FST]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN cohcarrier_gamma_h M' H1' /\ z IN cohcarrier_gamma_h M H0} =
    cohcarrier_gamma_h M' H1`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:int^2^2` THEN
    EQ_TAC THENL
     [REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM; INTEGER_MOD_RING_OF_INT] THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M' H1'),
      subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H0')) (\z:int^2^2. z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IMAGE_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y0. y0 IN cohcarrier_gamma_h M H0'
         ==> ?y. y IN cohcarrier_gamma_h M' H1' /\
                 y IN left_coset
                   (subgroup_generated (special_linear_group integer_ring)
                     (cohcarrier_gamma_h M H0')) y0 (cohcarrier_gamma_h M H0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y0:int^2^2` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[cohcarrier_gamma_h; IN_ELIM_THM]) THEN
    STRIP_TAC THEN
    UNDISCH_TAC
     `!u. u IN H0'
          ==> ?h u'. h IN H0 /\ u' IN H1' /\
                     u' rem &M = ring_mul (integer_mod_ring M) u h` THEN
    DISCH_THEN(MP_TAC o
      SPEC `ring_of_int (integer_mod_ring M) ((y0:int^2^2)$2$2)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:int` (X_CHOOSE_THEN `u':int`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`M':num`; `u':int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(y:int^2^2) IN cohcarrier_gamma_h M' H1'` ASSUME_TAC THENL
     [REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `y:int^2^2` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:int^2^2) IN cohcarrier_gamma_h M H0'` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPEC `M:num` COHCARRIER_GAMMA0_UNITS) THEN
    SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             CONGRUENCE_SUBGROUP_0; UNIT_GROUP;
             el 2 (CONJUNCTS SUBGROUP_GENERATED);
             el 3 (CONJUNCTS SUBGROUP_GENERATED)] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `M:num` CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(y0:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
      (y:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[left_coset; IN_GROUP_SETMUL; IN_SING;
                el 3 (CONJUNCTS SUBGROUP_GENERATED)] THEN
    MAP_EVERY EXISTS_TAC
     [`y0:int^2^2`;
      `group_mul (special_linear_group integer_ring)
         (group_inv (special_linear_group integer_ring) y0) (y:int^2^2)`] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID] THEN
    REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_of_int (integer_mod_ring M) ((y:int^2^2)$2$2) =
      ring_mul (integer_mod_ring M)
        (ring_of_int (integer_mod_ring M) ((y0:int^2^2)$2$2)) h`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(u':int) rem &M` THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `ring_of_int (integer_mod_ring M') ((y:int^2^2)$2$2) = u'` THEN
        REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(H0:int->bool) SUBSET group_carrier(unit_group(integer_mod_ring M)) /\
      (H0':int->bool) SUBSET group_carrier(unit_group(integer_mod_ring M))`
    MP_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit (integer_mod_ring M)
        (ring_of_int (integer_mod_ring M) ((y0:int^2^2)$2$2)) /\
      ring_unit (integer_mod_ring M) h`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
                 RING_MUL_LINV; RING_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
  ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M' H1'` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cohcarrier_i_deg; cohcarrier_j_deg; RESTRICTION]] THEN
  ASM_REWRITE_TAC[cohcarrier_i_deg; RESTRICTION; COHCARRIER_CONJ_LOWER_1;
                  o_THM; I_THM; I_O_ID] THEN
  SUBGOAL_THEN `(g:int^2^2) IN cohcarrier_gamma_h M H0'` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY] THEN
  REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; conj_upper_1; IMAGE_I; FST] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M' H1')`;
    `subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M H0')`;
    `V:B group`; `\z:int^2^2. z`; `cohcarrier_gamma_h M H0`;
    `x:int^2^2->B`; `g:int^2^2`] GROUP_TRANSFER_COMAP) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_GENERATED_IDEMPOT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
  ASM_SMT_TAC[]);;

let QBAR_SETTING_FROBENIUS_AT_PRIME_EXISTS = prove
 (`!(qb:A ring) q.
     qbar_setting qb /\ prime q
     ==> ?v m f. valuation_lies_over qb (v,m) q /\
                 is_frobenius_at (subfield_generated qb {},qb) I
                   (v,m) q f`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; LEFT_IMP_EXISTS_THM]
    THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `valuation_lies_over (qb:A ring) (v,m) q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[valuation_lies_over; INT_DIVIDES_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let FINITE_CARD_OF_INJECTIVE_IMAGE = prove
 (`!(f:A->B) s n.
     (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
     FINITE(IMAGE f s) /\ CARD(IMAGE f s) = n
     ==> FINITE s /\ CARD s = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(s:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ]; ASM_SMT_TAC[CARD_IMAGE_INJ]]);;

let COHCARRIER_GAMMA_H_COSETS_CARD = prove
 (`!L (H:int->bool) (H':int->bool).
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        cohcarrier_level_le L L H' H 1
        ==> FINITE {left_coset (subgroup_generated
                                 (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h L H')) y
                      (cohcarrier_gamma_h L H) |y| y IN cohcarrier_gamma_h L
                        H'} /\
            CARD {left_coset (subgroup_generated
                                 (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h L H')) y
                      (cohcarrier_gamma_h L H) |y| y IN cohcarrier_gamma_h L
                        H'} =
            CARD H' DIV CARD H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `H':int->bool`]
    QH_COHCARRIER_DELTA_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`L:num`; t] COHCARRIER_GAMMA_H_SUBGROUP))
   [`H:int->bool`; `H':int->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_0 L subgroup_of special_linear_group integer_ring`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:num`; `group_carrier(unit_group(integer_mod_ring L))`]
      COHCARRIER_GAMMA_H_SUBGROUP) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(H:int->bool) subgroup_of
                subgroup_generated (unit_group(integer_mod_ring L)) H'`
  ASSUME_TAC THENL [ASM_MESON_TAC[normal_subgroup_of]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h L H')`;
    `subgroup_generated (unit_group(integer_mod_ring L)) H'`;
    `\m:int^2^2. ring_of_int (integer_mod_ring L) (m$2$2)`; `H:int->bool`]
   QH_GROUP_HOMOMORPHISM_COSET_BIJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `L:num` COHCARRIER_GAMMA0_UNITS) THEN
      ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN MESON_TAC[];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `u:int` THEN
      EQ_TAC THENL
       [REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN BETA_TAC THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC] THEN
      MP_TAC(SPECL [`L:num`; `u:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(SET_RULE `!s t x:int. s SUBSET t
           /\ x IN s ==> x IN t`) THEN
        EXISTS_TAC `H':int->bool` THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `s:int^2^2` THEN
      ASM_REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{s | s IN cohcarrier_gamma_h L H' /\
         ring_of_int (integer_mod_ring L) (s$2$2) IN H} =
    cohcarrier_gamma_h L H`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(H:int->bool) SUBSET H'` THEN
    REWRITE_TAC[cohcarrier_gamma_h; EXTENSION; IN_ELIM_THM; SUBSET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  UNDISCH_TAC `FINITE(group_carrier(quotient_group
    (subgroup_generated (unit_group(integer_mod_ring L)) H') (H:int->bool)))`
      THEN
  UNDISCH_TAC `CARD(group_carrier(quotient_group
    (subgroup_generated (unit_group(integer_mod_ring L)) H') (H:int->bool))) =
    CARD (H':int->bool) DIV CARD H` THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:int->bool`,`:B`] FINITE_CARD_OF_INJECTIVE_IMAGE)
    THEN
  EXISTS_TAC `\X:int^2^2->bool. right_coset
       (subgroup_generated (unit_group(integer_mod_ring L)) H') H
       (ring_of_int (integer_mod_ring L)
         ((group_inv (special_linear_group integer_ring) (@y. y IN X))$2$2))`
           THEN
  ASM_REWRITE_TAC[] THEN TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
  ASM_MESON_TAC[]);;

let SUBGROUP_INTEGER_MOD_RING_REM_ONE_INDEX_DIVIDES = prove
 (`!M r (H0:int->bool) (K:int->bool).
     ~(M = 0) /\ prime r /\ r divides M /\
     H0 subgroup_of unit_group(integer_mod_ring M) /\ K SUBSET H0 /\
     (!v. v IN H0 ==> (v IN K <=> (v:int) rem &r = &1))
     ==> (CARD H0 DIV CARD K) divides (r - 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(r = 0) /\ 1 < (r:num)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `r:num`] COHCARRIER_UNIT_GROUP_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(unit_group(integer_mod_ring M))) /\
                FINITE(group_carrier(unit_group(integer_mod_ring r)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THENL
     [EXISTS_TAC `ring_carrier(integer_mod_ring M)`;
      EXISTS_TAC `ring_carrier(integer_mod_ring r)`] THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING; UNIT_GROUP; SUBSET;
                    IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `G = unit_group(integer_mod_ring M)` THEN
  ABBREV_TAC `H = unit_group(integer_mod_ring r)` THEN
  SUBGOAL_THEN `group_id(H:int group) = &1` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING] THEN
    ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `(H0:int->bool) SUBSET group_carrier G /\ FINITE H0`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `H0 INTER group_kernel(G,H) (\u:int. u rem &r) = K`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_kernel; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(H0:int->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(H0:int->bool) DIV CARD(K:int->bool) =
    CARD(IMAGE (\u:int. u rem &r) H0)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`G:int group`; `H:int group`; `\u:int. u rem &r`;
                   `H0:int->bool`] CARD_IMAGE_SUBGROUP_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> SUBST1_TAC(SYM th) THEN ASSUME_TAC th) THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
    MATCH_MP_TAC DIV_MULT THEN ASM_MESON_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier(H:int group)) = r - 1`
   (SUBST1_TAC o SYM) THENL
   [EXPAND_TAC "H" THEN
    SUBGOAL_THEN `field(integer_mod_ring r)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_UNIT_GROUP; CARD_DIFF; FINITE_INTEGER_MOD_RING;
                 SING_SUBSET; RING_0; CARD_SING; CARD_INTEGER_MOD_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC LAGRANGE_THEOREM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `G:int group` THEN ASM_REWRITE_TAC[]);;

let MODULE_EPIMORPHISM_KERNEL_SPAN_ISOMORPHIC_QUOTIENT = prove
 (`!R (M:B group#(A->B->B)) (M':C group#(A->C->C)) f X.
     module R M /\ module R M' /\ module_epimorphism R (M,M') f /\
     (!x. x IN group_carrier(FST M)
          ==> (f x = group_id(FST M') <=> x IN module_span R M X))
     ==> isomorphic_module R (quotient_module M (module_span R M X),M')`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`R:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
    `e':A->C->C`; `f:B->C`; `X:B->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module_span R (G:B group,e:A->B->B) X =
                group_kernel (G,G':C group) f` SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN
    MP_TAC(ISPECL [`R:A ring`; `G:B group`; `e:A->B->B`; `X:B->bool`]
      MODULE_SPAN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC FIRST_MODULE_EPIMORPHISM_THEOREM THEN ASM_REWRITE_TAC[]]);;

let COHCARRIER_ML_AT_FRAC_CONST_1_SMUL = prove
 (`!(r:R ring) M (H:int->bool) (S:num->bool) (k:K ring) (alg:R->K)
    (thetabar:num+int->K) x.
     field k /\ ring_homomorphism (r,k) alg /\
     (!g. g IN cohcarrier_gens M S ==> thetabar g IN ring_carrier k) /\
     module (cohcarrier_ml_at_ring r M S k alg thetabar)
            (cohcarrier_ml_at r M H S k alg thetabar) /\
     x IN group_carrier(FST(cohcarrier_ml_at r M H S k alg thetabar))
     ==> SND(cohcarrier_ml_at r M H S k alg thetabar)
           (cohcarrier_ml_at_frac r M S k alg thetabar
              (poly_const r (ring_1 r))) x = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_ml_at_frac (r:R ring) M S (k:K ring) (alg:R->K) thetabar
      (poly_const r (ring_1 r)) =
    ring_1(cohcarrier_ml_at_ring r M S k alg thetabar)`
  SUBST1_TAC THENL
   [REWRITE_TAC[cohcarrier_ml_at_frac; cohcarrier_ml_at_ring] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_LOCALIZATION_1 o rand o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
      MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ring_fractionate] THEN
      BETA_TAC THEN REWRITE_TAC[POLY_CONST_1; POLY_RING_CLAUSES]];
    ASM_MESON_TAC[MODULE_1_SMUL_GEN]]);;

the_interface := cohlevelprime_saved_interface;;
