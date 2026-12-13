(* ========================================================================= *)
(* The degree of the q-expansion function field of Gamma_H(M) over k(j) in   *)
(* characteristic l not dividing M is at least the index of Gamma_H(M).{+-1} *)
(* in SL_2(Z).                                                               *)
(*                                                                           *)
(* Over Z/l the group Gamma_0(M) acts on the field of Gamma_H(M) by diamond  *)
(* pullbacks; the kernel of the action is Gamma_H(M).{+-1}, the fixed field  *)
(* is the field of X_0(M), which has degree psi(M) over (Z/l)(j). So the     *)
(* degree over (Z/l)(j) is psi(M) times the order of the image, at least    *)
(* the index of the kernel; and the degree does not drop when the field of  *)
(* constants grows.                                                          *)
(*                                                                           *)
(*   EXTENSION_DEGREE_GE_MUL_CARD_GALOIS_GROUP   for fields J in X in F      *)
(*       inside one field with F finite over J: [X:J] times the order of     *)
(*       the group of automorphisms of F over X is at most [F:J].            *)
(*   GAMMAH_PLUS_MINUS_EQ   Gamma_H(M) for the residues +-h, h in H.         *)
(*   DIAMOND_PULLBACK_KERNEL_INDEX_LE_DEGREE   the index of the kernel of a  *)
(*       diamond pullback is at most the degree over k(j).                   *)
(*   INDEX_GAMMAH_LE_DEGREE_JQ_QEXP_FIELD_CHAR_L   the bound over every      *)
(*       field of characteristic l.                                          *)
(*   INDEX_GAMMAH_LE_FINRANK_ADJOIN_JQ_QEXP_FIELD_RESIDUE_FIELD   the main   *)
(*       statement: the bound over the residue field of a valuation ring     *)
(*       over l.                                                             *)
(* ========================================================================= *)

let mg_ram_degree_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_mod_descent.ml";;
type_invention_error := false;;
needs "FLT/mg_dia_field.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/jonefinite_alg.ml";;
needs "FLT/jonefinite.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_joins.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "100/perfect.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_cusps.ml";;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/modcurve_jfibres.ml";;
needs "FLT/modcurve_x0degree.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_fieldgen.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/mg_ffk_deg.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_bc.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/powserspansat.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_alg.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_red.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_finrank.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/curveintmodel.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/freebasischarpoly_state.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/dvrclosure.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/valuationsuptop.ml";;
needs "FLT/valuationroots_state.ml";;
needs "FLT/dvrcharpolyslope.ml";;
needs "FLT/modcurve_jinvadjoin.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/mg_ffk_index.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/xhdrdiamondfrob.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := true;;

let mg_ram_degree_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A tower J in X in F of subfields of one field with F finite over J; the   *)
(* automorphisms of F over X are at most [F:X] many, so [X:J] times their    *)
(* number is at most [F:J].                                                  *)
(* ------------------------------------------------------------------------- *)

let EXTENSION_DEGREE_GE_MUL_CARD_GALOIS_GROUP = prove
 (`!(L:A ring) sJ sX sF p0.
     field L /\
     sJ SUBSET ring_carrier(subfield_generated L sX) /\
     ring_carrier(subfield_generated L sX) SUBSET
     ring_carrier(subfield_generated L sF) /\
     finite_extension
      (subfield_generated (subfield_generated L sF) sJ,
       subfield_generated L sF) I /\
     extension_degree
      (subfield_generated (subfield_generated L sX) sJ,
       subfield_generated L sX) I = p0
     ==> p0 * CARD(group_carrier
                    (galois_group
                      (subfield_generated (subfield_generated L sF)
                         (ring_carrier(subfield_generated L sX)),
                       subfield_generated L sF) I)) <=
         extension_degree
          (subfield_generated (subfield_generated L sF) sJ,
           subfield_generated L sF) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(sJ:A->bool) SUBSET ring_carrier(subfield_generated L sF)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated (L:A ring) sF) sJ =
    subfield_generated L sJ`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated (L:A ring) sX) sJ =
    subfield_generated L sJ`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated (L:A ring) sF)
      (ring_carrier(subfield_generated L sX)) =
    subfield_generated L sX`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`L:A ring`; `ring_carrier(subfield_generated (L:A ring) sX)`;
      `sF:A->bool`] SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (L:A ring) sJ) SUBSET
    ring_carrier(subfield_generated L sX)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `sJ:A->bool`; `sX:A->bool`; `sF:A->bool`]
    EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_extension
     (subfield_generated (L:A ring) sJ,subfield_generated L sF) I /\
    field_extension
     (subfield_generated (L:A ring) sX,subfield_generated L sF) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) sJ`;
    `subfield_generated (L:A ring) sF`] EXTENSION_DEGREE_EQ_0) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) sX`;
    `subfield_generated (L:A ring) sF`] EXTENSION_DEGREE_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) sX`;
    `subfield_generated (L:A ring) sF`] CARD_GALOIS_GROUP_LE) THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Gamma_H(M) for the set of the residues +-h, h in H: the matrices of       *)
(* Gamma_0(M) whose lower right entry is +-h modulo M for some h in H.       *)
(* ------------------------------------------------------------------------- *)

let GAMMAH_PLUS_MINUS_EQ = prove
 (`!M (H:num->bool).
     ~(M = 0)
     ==> gammaH M {u | ?t. t IN H /\
                          ((&u:int == &t) (mod &M) \/
                           (&u:int == -- &t) (mod &M))} =
         {gm | gm IN congruence_subgroup_0 M /\
               ?h. h IN H /\
                   ((gm$2$2 == &h) (mod &M) \/
                    (gm$2$2 == -- &h) (mod &M))}`,
  let lemma1 = INTEGER_RULE
   `!m d u t:int. (u == t) (mod m) /\ (d == u) (mod m) ==> (d == t) (mod m)`
  and lemma2 = INTEGER_RULE
   `!m d u t:int. (d == t) (mod m) /\ (t == u) (mod m)
                  ==> (u == t) (mod m) /\ (d == u) (mod m)` in
  REPEAT STRIP_TAC THEN REWRITE_TAC[gammaH; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `gm:mat2` THEN
  ASM_CASES_TAC `gm IN congruence_subgroup_0 M` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:num` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t:num` (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC))
     ASSUME_TAC)) THEN
    EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[] THENL
     [DISJ1_TAC; DISJ2_TAC] THEN
    MATCH_MP_TAC lemma1 THEN EXISTS_TAC `&u:int` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `h:num` (CONJUNCTS_THEN2 ASSUME_TAC
      DISJ_CASES_TAC)) THENL
     [EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[INT_CONG_REFL];
      MP_TAC(SPECL [`M:num`; `-- &h:int`] INT_CONG_RNUM_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `u:num`) THEN EXISTS_TAC `u:num` THEN
      MP_TAC(SPECL [`&M:int`; `(gm:mat2)$2$2`; `&u:int`; `-- &h:int`] lemma2)
      THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The index of the kernel of a diamond pullback is at most the degree of    *)
(* the field of Gamma_H(M) over k(j): the image of the pullback is the group *)
(* of the field over the field of X_0(M), and the latter has degree psi(M),  *)
(* the index of Gamma_0(M), over k(j).                                       *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULLBACK_KERNEL_INDEX_LE_DEGREE = prove
 (`!(k:A ring) M (H:num->bool) rho.
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H /\
     (!gm. gm IN congruence_subgroup_0 M
           ==> rho gm IN group_carrier
                 (galois_group (k,qexp_function_field_c k (gammaH M H))
                               (laurent_const k))) /\
     (!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
               ==> rho (ring_matrix_mul integer_ring gm gm') =
                   rho gm o rho gm') /\
     is_diamond_pullback_mod_l k M H rho /\
     finite_extension
      (subfield_generated (qexp_function_field_c k (gammaH M H))
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       qexp_function_field_c k (gammaH M H)) I
     ==> CARD
         (group_cosets modular_group
          {gm | gm IN congruence_subgroup_0 M /\ rho gm = I}) <=
         extension_degree
          (subfield_generated (qexp_function_field_c k (gammaH M H))
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           qexp_function_field_c k (gammaH M H)) I`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gal") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "pb") (LABEL_TAC "fin")))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `H:num->bool`]
    DIAMOND_FIELD_TOWER_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:num->bool`;
    `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`]
   DIAMOND_PULLBACK_FIXED_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fix")
    (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC)) THEN
  USE_THEN "fix" SUBST1_TAC THEN DISCH_THEN(LABEL_TAC "grp") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:num->bool`;
    `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`] DIAMOND_PULLBACK_KERNEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "sepk") (LABEL_TAC "cst")))))) THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `M:num` GAMMA0_SL2Z_ARITHMETIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "ind")) THEN
  SUBGOAL_THEN
   `FINITE(group_cosets modular_group
      {gm | gm IN congruence_subgroup_0 M /\
            (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)) gm = I})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
    EXISTS_TAC `gammaH M H` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                      (((1->num)->A)#((1->num)->A)->bool))
                          (congruence_subgroup_0 M))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE_OF_SL2Z_COSETS THEN
    EXISTS_TAC
     `{gm | gm IN congruence_subgroup_0 M /\
            (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)) gm = I}` THEN
    ASM_REWRITE_TAC[SUBSET; GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated (x0_function_field_full (k:A ring) M)
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      x0_function_field_full k M) I =
          CARD (group_cosets modular_group (congruence_subgroup_0 M))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `M:num`]
      FINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELD_FULLC_DEDEKIND_PSI) THEN
    ASM_SIMP_TAC[DEDEKIND_PSI_GAMMA0_INDEX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`;
    `modular_jq (k:A ring) INSERT IMAGE (laurent_const k) (ring_carrier k)`;
    `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
     {x | ?d. ~(d = 0) /\ d divides M /\
              x = laurent_qexpand k d (modular_jq k)}`;
    `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
     int_form_ratios_c k (gammaH M H)`;
    `CARD (group_cosets modular_group (congruence_subgroup_0 M))`]
   EXTENSION_DEGREE_GE_MUL_CARD_GALOIS_GROUP) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; GSYM x0_function_field_full] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "grp" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_0 M`;
    `{gm | gm IN congruence_subgroup_0 M /\
           (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                (((1->num)->A)#((1->num)->A)->bool)) gm = I}`;
    `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`]
   SL2Z_INDEX_LE_INDEX_MUL_CARD_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "ind" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  TRANS_TAC LE_TRANS
   `CARD (group_cosets modular_group (congruence_subgroup_0 M)) *
    CARD(IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool))
                        (congruence_subgroup_0 M))` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bound over every field kb of characteristic l, l prime not dividing   *)
(* M: over Z/l by the diamond pullbacks, whose kernel is Gamma_H(M).{+-1};   *)
(* then the degree over (Z/l)(j) is at most the degree over kb(j).           *)
(* ------------------------------------------------------------------------- *)

let INDEX_GAMMAH_LE_DEGREE_JQ_QEXP_FIELD_CHAR_L = prove
 (`!(kb:A ring) M (H:num->bool) l.
     field kb /\ ring_char kb = l /\ prime l /\ ~(l divides M) /\
     ~(M = 0) /\ zmod_unit_subgroup M H
     ==> CARD (group_cosets modular_group (gammaH M {u | ?t. t IN H /\
                                                 ((&u:int == &t) (mod &M) \/
                                                  (&u:int == -- &t)
                                                      (mod &M))})) <=
         extension_degree
          (subfield_generated (qexp_function_field_c kb (gammaH M H))
             (modular_jq kb INSERT
              IMAGE (laurent_const kb) (ring_carrier kb)),
           qexp_function_field_c kb (gammaH M H)) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring l)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (integer_mod_ring l,kb) (ring_of_int (kb:A ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (integer_mod_ring l) M = ring_0 (integer_mod_ring l))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; INTEGER_MOD_RING_CHAR]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `gammaH M H SUBSET group_carrier modular_group` ASSUME_TAC THENL
   [MESON_TAC[GAMMAH_SUBSET_GAMMA0; GAMMA0_IN_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `sl2_t IN gammaH M H` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MAT2_TPOW_1] THEN MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN
    ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kb:A ring`; `gammaH M H`; `gammaH M H`]
    FINITE_AND_FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET_REFL; FFK_JQ_IN_QEXP_FUNCTION_FIELD_C];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring l`; `kb:A ring`; `ring_of_int (kb:A ring)`;
    `gammaH M H`; `modular_jq (integer_mod_ring l)`]
   FINITE_DIMENSIONAL_AND_FINRANK_ADJOIN_LE_OF_EQ_COEFFMAP) THEN
  ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; QEXP_FIELD_MODULAR_JQ_TRANSCENDENTAL;
               FFK_JQ_IN_QEXP_FUNCTION_FIELD_C] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `M:num`; `H:num->bool`]
    EXISTS_MONOIDHOM_GAMMA0_ALGEQUIV_QEXP_FIELD_ZMOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
        (((1->num)->int)#((1->num)->int)->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "gal") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "pb")
       (K ALL_TAC)))))) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring l`; `M:num`; `H:num->bool`;
    `rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
         (((1->num)->int)#((1->num)->int)->bool)`]
   DIAMOND_PULLBACK_KERNEL_INDEX_LE_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{gm | gm IN congruence_subgroup_0 M /\
          (rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
               (((1->num)->int)#((1->num)->int)->bool)) gm = I} =
    gammaH M {u | ?t. t IN H /\
                      ((&u:int == &t) (mod &M) \/
                       (&u:int == -- &t) (mod &M))}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GAMMAH_PLUS_MINUS_EQ] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `gm:mat2` THEN
    ASM_CASES_TAC `gm IN congruence_subgroup_0 M` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`integer_mod_ring l`; `M:num`; `H:num->bool`;
      `rho:mat2->(((1->num)->int)#((1->num)->int)->bool)->
           (((1->num)->int)#((1->num)->int)->bool)`; `gm:mat2`]
     DIAMOND_PULLBACK_APPLY_EQ_ONE_IFF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  TRANS_TAC LE_TRANS
   `extension_degree
     (subfield_generated
        (qexp_function_field_c (integer_mod_ring l) (gammaH M H))
        (modular_jq (integer_mod_ring l) INSERT
         IMAGE (laurent_const (integer_mod_ring l))
               (ring_carrier (integer_mod_ring l))),
      qexp_function_field_c (integer_mod_ring l) (gammaH M H)) I` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main statement: the residue field of a valuation ring of the          *)
(* algebraic numbers over l is a field of characteristic l.                  *)
(* ------------------------------------------------------------------------- *)

let INDEX_GAMMAH_LE_FINRANK_ADJOIN_JQ_QEXP_FIELD_RESIDUE_FIELD =
 prove
 (`!(k:B ring) (h:real->B) M (H:num->bool) l v m.
       algebraically_closed_field k /\
       algebraic_extension (rational_field,k) h /\
       ~(M = 0) /\ zmod_unit_subgroup M H /\ prime l /\ ~(l divides M) /\
       valuation_lies_over k (v,m) l /\
       modular_jq (quotient_ring (subring_generated k v) m) IN
       ring_carrier(qexp_function_field_c
                      (quotient_ring (subring_generated k v) m) (gammaH M H))
       ==> CARD (group_cosets modular_group (gammaH M {u | ?t. t IN H /\
                                                 ((&u:int == &t) (mod &M) \/
                                                  (&u:int == -- &t)
                                                      (mod &M))})) <=
           extension_degree
            (subfield_generated
               (qexp_function_field_c
                  (quotient_ring (subring_generated k v) m) (gammaH M H))
               (modular_jq (quotient_ring (subring_generated k v) m) INSERT
                IMAGE
                 (laurent_const (quotient_ring (subring_generated k v) m))
                 (ring_carrier (quotient_ring (subring_generated k v) m))),
             qexp_function_field_c
               (quotient_ring (subring_generated k v) m) (gammaH M H)) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (k:B ring) v) m`; `M:num`;
    `H:num->bool`; `l:num`] INDEX_GAMMAH_LE_DEGREE_JQ_QEXP_FIELD_CHAR_L) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL];
    MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_CHAR THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_ram_degree_saved_interface;;
type_invention_error := mg_ram_degree_saved_tie;;
