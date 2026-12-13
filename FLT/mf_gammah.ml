(* ========================================================================= *)
(* Gamma_H(N): for a subgroup H of the units mod N                           *)
(* (zmod_unit_subgroup N H, given by representatives), gammaH N H consists   *)
(* of the matrices in Gamma0(N) whose lower right entry is in H mod N.       *)
(*                                                                           *)
(*   GAMMAH_SUBGROUP: Gamma_H(N) is a subgroup of SL2(Z), between Gamma1(N)  *)
(*   and Gamma0(N) (GAMMA1_SUBSET_GAMMAH, GAMMAH_SUBSET_GAMMA0), and         *)
(*   Gamma_H(N) = Gamma1(N) for H = {1} (GAMMAH_TRIVIAL).                    *)
(*                                                                           *)
(*   GAMMAH_SL2Z_ARITHMETIC: it has finite index, so the Sturm bound         *)
(*   (STURM_GAMMAH, of width 1 since T is in Gamma_H(N)) and finite bases    *)
(*   for its modular and cusp forms (GAMMAH_MODULAR_FORMS_FINITE_DIM,        *)
(*   GAMMAH_CUSP_FORMS_FINITE_DIM) follow from mf_arith.ml.                  *)
(*                                                                           *)
(* Proofs. The subgroup conditions on the entry d follow from those of H,    *)
(* since c is divisible by N and a d = 1 mod N; a subgroup containing one of *)
(* finite index has finite index (SL2Z_COSETS_FINITE_SUPERGROUP), and        *)
(* Gamma1(N) has finite index (FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1).   *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 16 theorems of this file are kept.  *)

needs "FLT/mf_arith.ml";;

(* ------------------------------------------------------------------------- *)
(* Gamma_H(N): the matrices of Gamma0(N) whose lower right entry is in a     *)
(* subgroup H of the units mod N, as a subgroup of SL2(Z).                   *)
(* ------------------------------------------------------------------------- *)

let zmod_unit_subgroup = new_definition
 `zmod_unit_subgroup N (H:num->bool) <=>
    1 IN H /\
    (!a b. a IN H /\ b IN H
           ==> ?c. c IN H /\ (&c:int == &a * &b) (mod &N)) /\
    (!a. a IN H ==> ?b. b IN H /\ (&a * &b:int == &1) (mod &N))`;;

let gammaH = new_definition
 `gammaH N (H:num->bool) =
    {A | A IN congruence_subgroup_0 N /\ ?h. h IN H /\
     (A$2$2 == &h) (mod &N)}`;;

let IN_GAMMAH = prove
 (`!N H a b c d.
        ring_mat2 a b c d IN gammaH N H <=>
        a * d - b * c = &1 /\ &N divides c /\
        ?h. h IN H /\ (d == &h) (mod &N)`,
  REWRITE_TAC[gammaH; IN_ELIM_THM; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT;
              CONJ_ASSOC]);;

let GAMMAH_SUBSET_GAMMA0 = prove
 (`!N H. gammaH N H SUBSET congruence_subgroup_0 N`,
  SIMP_TAC[gammaH; SUBSET; IN_ELIM_THM]);;

let GAMMAH_SUBSET_SL2Z = prove
 (`!N H. gammaH N H SUBSET group_carrier modular_group`,
  MESON_TAC[GAMMAH_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS]);;

let GAMMA1_SUBSET_GAMMAH = prove
 (`!N H. 1 IN H ==> congruence_subgroup_1 N SUBSET gammaH N H`,
  REWRITE_TAC[SUBSET; FORALL_MAT2; IN_GAMMA1; IN_GAMMAH] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `1` THEN ASM_REWRITE_TAC[]);;

let MAT2_TPOW_IN_GAMMAH = prove
 (`!N H n. 1 IN H ==> ring_mat2 (&1) n (&0) (&1) IN gammaH N H`,
  MESON_TAC[GAMMA1_SUBSET_GAMMAH; CONGRUENCE_SUBGROUP_1_TRANSLATION; SUBSET]);;

let GAMMAH_SUBGROUP = prove
 (`!N H. zmod_unit_subgroup N H ==> gammaH N H subgroup_of modular_group`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zmod_unit_subgroup] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "mul") (LABEL_TAC "inv"))) THEN
  REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; GAMMAH_SUBSET_SL2Z] THEN
  REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_1_MAT2; mat2_adj;
              INTEGER_MATRIX_MUL_MAT2; IN_GAMMAH] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [INTEGER_TAC; ALL_TAC] THEN
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[] THEN INTEGER_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC))) THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING;
      UNDISCH_TAC `(&N:int) divides c` THEN INTEGER_TAC;
      REMOVE_THEN "inv" (MP_TAC o SPEC `h:num`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h':num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `a * d - b * c:int = &1` THEN
      UNDISCH_TAC `(&N:int) divides c` THEN
      UNDISCH_TAC `(d:int == &h) (mod &N)` THEN
      UNDISCH_TAC `((&h:int) * &h' == &1) (mod &N)` THEN INTEGER_TAC];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `h':num` STRIP_ASSUME_TAC)))) THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `a * d - b * c:int = &1` THEN
      UNDISCH_TAC `a' * d' - b' * c':int = &1` THEN CONV_TAC INT_RING;
      UNDISCH_TAC `(&N:int) divides c` THEN
      UNDISCH_TAC `(&N:int) divides c'` THEN INTEGER_TAC;
      REMOVE_THEN "mul" (MP_TAC o SPECL [`h:num`; `h':num`]) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h'':num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(&N:int) divides c` THEN
      UNDISCH_TAC `(d:int == &h) (mod &N)` THEN
      UNDISCH_TAC `(d':int == &h') (mod &N)` THEN
      UNDISCH_TAC `((&h'':int) == &h * &h') (mod &N)` THEN INTEGER_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Gamma_H(N) is arithmetic: the Sturm bound and finite dimension.           *)
(* ------------------------------------------------------------------------- *)

let SL2Z_COSETS_FINITE_SUPERGROUP = prove
 (`!G1 G2. G1 subgroup_of modular_group /\ G2 subgroup_of modular_group /\
           G1 SUBSET G2 /\ FINITE(group_cosets modular_group G1)
           ==> FINITE(group_cosets modular_group G2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\x. right_coset modular_group G2 (sl2z_coset_rep G1 x))
                    (group_cosets modular_group G1)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:mat2->bool` THEN
  REWRITE_TAC[IN_GROUP_COSETS] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `right_coset modular_group G1 g` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`G1:mat2->bool`; `g:mat2`] SL2Z_COSET_REP_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`sl2z_coset_rep G1 (right_coset modular_group G1 g)`,`r:mat2`) THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[SL2Z_COSET_EQ] THEN
  ONCE_ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[SL2Z_DET; MAT2_MUL_ADJ_RIGHT; INTEGER_MATRIX_MUL_RID] THEN
  ASM SET_TAC[]);;

let GAMMAH_SL2Z_ARITHMETIC = prove
 (`!N H. ~(N = 0) /\ zmod_unit_subgroup N H
         ==> (gammaH N H) subgroup_of modular_group /\
             FINITE (group_cosets modular_group (gammaH N H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GAMMAH_SUBGROUP] THEN
  MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
  EXISTS_TAC `congruence_subgroup_1 N` THEN
  ASM_SIMP_TAC[GAMMAH_SUBGROUP; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
  MATCH_MP_TAC GAMMA1_SUBSET_GAMMAH THEN
  ASM_MESON_TAC[zmod_unit_subgroup]);;

let ZMOD_UNIT_SUBGROUP_TRIVIAL = prove
 (`!N. zmod_unit_subgroup N {1}`,
  REWRITE_TAC[zmod_unit_subgroup; IN_SING] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `1` THEN ASM_REWRITE_TAC[] THEN INTEGER_TAC);;

let GAMMAH_TRIVIAL = prove
 (`!N. gammaH N {1} = congruence_subgroup_1 N`,
  REWRITE_TAC[EXTENSION; FORALL_MAT2; IN_GAMMAH; IN_GAMMA1; IN_SING] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[UNWIND_THM2] THEN EQ_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN
  UNDISCH_TAC `(&N:int) divides c` THEN
  UNDISCH_TAC `(d:int == &1) (mod &N)` THEN INTEGER_TAC);;

let CUSP_FORM_GAMMAH_GAMMA1 = prove
 (`!k N H f. 1 IN H /\ cusp_form k (gammaH N H) f
            ==> cusp_form k (congruence_subgroup_1 N) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `cusp_form k (gammaH N H) f` THEN REWRITE_TAC[CUSP_FORM_ALT] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] CUSP_FORM_MULT_SUBSET) THEN
  MATCH_MP_TAC GAMMA1_SUBSET_GAMMAH THEN ASM_REWRITE_TAC[]);;
