(* ========================================================================= *)
(* The degree of the function field of X_1(M) over k(j) is the index of      *)
(* +-Gamma_1(M) in SL2(Z): three theorems on the q-expansion function fields *)
(* of the groups between Gamma_1(M) and Gamma_0(M).                          *)
(*                                                                           *)
(*   DEDEKIND_PSI_LE_FINRANK_ADJOIN_JQ_QEXP_FIELD_GAMMA0                     *)
(*       psi(M) <= [F_0 : k(j)] for the field F_0 of Gamma_0(M) over a field *)
(*       k in which M is not zero: k(j) lies in the full function field of   *)
(*       X_0(M), of degree psi(M), which lies in F_0; the tower law.         *)
(*   INDEX_LE_RELFINRANK_QEXP_FIELD_GAMMA0_GAMMAH_OF_CHAR_ZERO               *)
(*       over a field of characteristic 0, for a subgroup H of the units     *)
(*       modulo M (a set of residues below M): the index of H.{+-1} in the   *)
(*       units modulo M is at most [F_H : F_0]. Gamma_0(M) acts on F_H by    *)
(*       automorphisms that fix F_0, an element acts trivially only if its   *)
(*       lower right entry is in H.{+-1}, and a field has at most as many    *)
(*       automorphisms over a subfield as its degree. The matrix form        *)
(*       INDEX_GAMMAH_SUP_NEG_LE_DEGREE_QEXP_FIELD counts the cosets of      *)
(*       Gamma_H'(M), H' = H.{+-1}, in Gamma_0(M); the two counts are equal  *)
(*       (CARD_EQ_COSETS_GAMMAH_IN_GAMMA0).                                  *)
(*   FINRANK_ADJOIN_JQ_LBC_GAMMA1_EQ_INDEX                                   *)
(*       over an algebraically closed field of characteristic 0 the degree   *)
(*       of the field of Gamma_1(M) over k(j) is the index of +-Gamma_1(M):  *)
(*       at most the index by the general bound, at least psi(M) times the   *)
(*       number of cosets of +-Gamma_1(M) in Gamma_0(M) by the two theorems  *)
(*       above, and that product is the index.                               *)
(*                                                                           *)
(* The first section holds general lemmas (towers of subfields generated in  *)
(* one field, congruences up to sign).                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 28 theorems of this file are kept.  *)

let mg_ig_index_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := false;;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
needs "FLT/mf_dazlevel.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
needs "FLT/qexpresfield_int.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
needs "FLT/qexpresfield_gauss.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/qexpresfield_fin.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/jonehecke_opcomm.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/modcurve_j1728places.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvedifftrace.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
needs "FLT/restrictscalars.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/jonehyp.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvecovers.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
needs "FLT/modcurve_jorderstab.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
prioritize_num();;
prioritize_int();;
prioritize_complex();;
needs "FLT/modcurve_periodparabolic.ml";;
(* Priorities and flag as the file mg_ig_needs.ml set them at this place. *)
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_g1_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ffk_x0full.ml";;
type_invention_error := false;;
needs "FLT/mg_ffk_deg.ml";;
type_invention_error := false;;
needs "FLT/mg_cpx_galois.ml";;
type_invention_error := false;;
needs "FLT/mg_cpx_places.ml";;
type_invention_error := false;;
needs "FLT/mg_cpx_forms.ml";;
type_invention_error := false;;
needs "FLT/mg_ram_qbar.ml";;
type_invention_error := false;;
needs "FLT/mg_good_hurwitz.ml";;

let mg_ig_index_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* Expansion of an abbreviation by the label of its defining equation (the   *)
(* equation t = v of ABBREV_TAC, labelled when it is made).                  *)

let mg_ig_expand (lab:string) : tactic = USE_THEN lab (SUBST1_TAC o SYM);;

(* The labelled assumption lab, an implication under quantifiers, is         *)
(* specialized to the terms tms; its antecedent is proved by rewriting with  *)
(* the assumptions and its conclusion is added to the goal as an antecedent. *)
(* (The assumption stays, so the instance must not be rewritten with the     *)
(* assumptions as a whole: that would give T.)                               *)

let mg_ig_use (lab:string) (tms:term list) : tactic =
  USE_THEN lab (fun th ->
    MP_TAC(SPECL tms th) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The tower law for l(s) inside two nested subfields of l that contain      *)
(* s.                                                                        *)
(* ------------------------------------------------------------------------- *)

let EXTENSION_DEGREE_SUBFIELD_GENERATED_TOWER = prove
 (`!(l:A ring) s t u.
        field l /\ s SUBSET ring_carrier(subfield_generated l t) /\
        ring_carrier(subfield_generated l t) SUBSET
        ring_carrier(subfield_generated l u)
        ==> extension_degree
             (subfield_generated (subfield_generated l u) s,
              subfield_generated l u) I =
            extension_degree
             (subfield_generated (subfield_generated l t) s,
              subfield_generated l t) I *
            extension_degree
             (subfield_generated l t,subfield_generated l u) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated l t) (s:A->bool) =
    subfield_generated l s /\
    subfield_generated (subfield_generated l u) (s:A->bool) =
    subfield_generated l s`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM SET_TAC[];
    MATCH_MP_TAC EXTENSION_DEGREE_SUBFIELD_TOWER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED]]);;

let FINITE_EXTENSION_SUBFIELD_GENERATED_TOWER = prove
 (`!(l:A ring) s t u.
        field l /\ s SUBSET ring_carrier(subfield_generated l t) /\
        ring_carrier(subfield_generated l t) SUBSET
        ring_carrier(subfield_generated l u) /\
        finite_extension
         (subfield_generated (subfield_generated l u) s,
          subfield_generated l u) I
        ==> finite_extension
             (subfield_generated (subfield_generated l t) s,
              subfield_generated l t) I /\
            finite_extension
             (subfield_generated l t,subfield_generated l u) I`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated l t) (s:A->bool) =
    subfield_generated l s /\
    subfield_generated (subfield_generated l u) (s:A->bool) =
    subfield_generated l s`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `I:A->A`; `subfield_generated l (s:A->bool)`;
    `subfield_generated l (t:A->bool)`; `subfield_generated l (u:A->bool)`]
   FINITE_EXTENSION_TRANS_EQ) THEN
  REWRITE_TAC[I_O_ID] THEN ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let EXTENSION_DEGREE_SUBFIELD_GENERATED_TOWER_LE = prove
 (`!(l:A ring) s t u.
        field l /\ s SUBSET ring_carrier(subfield_generated l t) /\
        ring_carrier(subfield_generated l t) SUBSET
        ring_carrier(subfield_generated l u) /\
        finite_extension
         (subfield_generated (subfield_generated l u) s,
          subfield_generated l u) I
        ==> extension_degree
             (subfield_generated (subfield_generated l t) s,
              subfield_generated l t) I <=
            extension_degree
             (subfield_generated (subfield_generated l u) s,
              subfield_generated l u) I`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EXTENSION_DEGREE_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:A ring`; `s:A->bool`; `t:A->bool`; `u:A->bool`]
    EXTENSION_DEGREE_SUBFIELD_GENERATED_TOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = a * 1`] THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL; ARITH_RULE `1 <= b <=> ~(b = 0)`]);;

(* ------------------------------------------------------------------------- *)
(* Products of congruences up to sign.                                       *)
(* ------------------------------------------------------------------------- *)

let INT_CONG_MUL_SIGNS = INTEGER_RULE
 `!m a b s t c:int.
    ((a == s) (mod m) /\ (b == t) (mod m) /\ (c == s * t) (mod m)
     ==> (a * b == c) (mod m)) /\
    ((a == s) (mod m) /\ (b == --t) (mod m) /\ (c == s * t) (mod m)
     ==> (a * b == --c) (mod m)) /\
    ((a == --s) (mod m) /\ (b == t) (mod m) /\ (c == s * t) (mod m)
     ==> (a * b == --c) (mod m)) /\
    ((a == --s) (mod m) /\ (b == --t) (mod m) /\ (c == s * t) (mod m)
     ==> (a * b == c) (mod m))`;;

(* ------------------------------------------------------------------------- *)
(* psi(M) is at most the degree of the field of Gamma_0(M) over k(j).        *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_PSI_LE_FINRANK_ADJOIN_JQ_QEXP_FIELD_GAMMA0 = prove
 (`!(k:A ring) M.
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     modular_jq k IN
         ring_carrier(qexp_function_field_c k (congruence_subgroup_0 M)) /\
     finite_extension
      (subfield_generated (qexp_function_field_c k (congruence_subgroup_0 M))
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       qexp_function_field_c k (congruence_subgroup_0 M)) I
     ==> dedekind_psi M <=
         extension_degree
          (subfield_generated
           (qexp_function_field_c k (congruence_subgroup_0 M))
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           qexp_function_field_c k (congruence_subgroup_0 M)) I`,
  REPEAT GEN_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[x0_function_field_full; QEXP_FUNCTION_FIELD_C]
   (ISPECL [`k:A ring`; `M:num`]
     FINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELD_FULLC_DEDEKIND_PSI)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(REWRITE_RULE[x0_function_field_full; QEXP_FUNCTION_FIELD_C]
   (ISPECL [`k:A ring`; `M:num`] X0_FULL_SUBSET_QEXP_FIELD_GAMMA0)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC EXTENSION_DEGREE_SUBFIELD_GENERATED_TOWER_LE THEN
  ASM_SIMP_TAC[LAURENT_FIELD] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULAR_JQ) THEN
  REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL [ALL_TAC; X_GEN_TAC `c:A` THEN DISCH_TAC] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
  ASM_SIMP_TAC[MC_X0_FULL_GENS; IN_UNION; FUN_IN_IMAGE] THEN
  DISJ2_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `1` THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_1; DIVIDES_1; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The subgroup H.{+-1} of the units modulo M, for a subgroup H given by a   *)
(* set of natural numbers: the residues u with u = t or u = -t modulo M for  *)
(* some t in H. It is a subgroup, and a matrix of Gamma_0(M) lies in its     *)
(* group Gamma_H exactly when its lower right entry is +-t for some t in H.  *)
(* ------------------------------------------------------------------------- *)

let ZMOD_UNIT_SUBGROUP_SUP_NEG = prove
 (`!M (H:num->bool).
        ~(M = 0) /\ zmod_unit_subgroup M H
        ==> zmod_unit_subgroup M
             {u | ?t. t IN H /\
                      ((&u:int == &t) (mod &M) \/
                       (&u:int == -- &t) (mod &M))}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zmod_unit_subgroup; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "inv")))) THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC)) THEN
    mg_ig_use "mul" [`s:num`; `t:num`] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a * b:num` THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    (CONJ_TAC THENL [ALL_TAC; CONV_TAC INTEGER_RULE]) THEN
    EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[INT_CONG_MUL_SIGNS];
    X_GEN_TAC `a:num` THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` (CONJUNCTS_THEN2 ASSUME_TAC
     (DISJ_CASES_THEN ASSUME_TAC))) THEN
    mg_ig_use "inv" [`s:num`] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `t:num` THEN CONJ_TAC THENL
       [EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
        CONV_TAC INTEGER_RULE;
        UNDISCH_TAC `(&s * &t:int == &1) (mod &M)` THEN
        UNDISCH_TAC `(&a:int == &s) (mod &M)` THEN
        CONV_TAC INTEGER_RULE];
      MP_TAC(SPECL [`-- &t:int`; `&M:int`] INT_CONG_NUM_EXISTS) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `b:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `(&b:int == -- &t) (mod &M)` THEN
        UNDISCH_TAC `(&s * &t:int == &1) (mod &M)` THEN
        UNDISCH_TAC `(&a:int == -- &s) (mod &M)` THEN
        CONV_TAC INTEGER_RULE]]]);;

let IN_GAMMAH_SUP_NEG = prove
 (`!M (H:num->bool) x.
        ~(M = 0)
        ==> (x IN gammaH M
                   {u | ?t. t IN H /\
                            ((&u:int == &t) (mod &M) \/
                             (&u:int == -- &t) (mod &M))} <=>
             x IN congruence_subgroup_0 M /\
             ?t. t IN H /\
                 ((x$2$2 == &t) (mod &M) \/
                  (x$2$2 == -- &t) (mod &M)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gammaH; IN_ELIM_THM] THEN
  AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `h:num` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
    EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[INTEGER_RULE
     `!m x y z:int. (x == y) (mod m) /\ (y == z) (mod m)
                   ==> (x == z) (mod m)`];
    DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`(x:mat2)$2$2`; `&M:int`] INT_CONG_NUM_EXISTS) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `h:num` THEN DISCH_TAC THEN
    (CONJ_TAC THENL
      [EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    ASM_MESON_TAC[INTEGER_RULE
     `!m x y z:int.
        ((x == y) (mod m) /\ (y == z) (mod m) ==> (x == z) (mod m)) /\
        ((x == y) (mod m) ==> (y == x) (mod m))`]]);;

(* ------------------------------------------------------------------------- *)
(* The field k(j) lies in the q-expansion function field of every subgroup   *)
(* of SL2(Z), and for a subgroup of finite index that contains T the field   *)
(* is finite over k(j) when k has characteristic 0 (from the same statement  *)
(* on base changes from the rationals).                                      *)
(* ------------------------------------------------------------------------- *)

let ADJOIN_JQ_SUBSET_QEXP_FUNCTION_FIELD_C = prove
 (`!(k:A ring) G.
        field k /\ G SUBSET group_carrier modular_group
        ==> (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))
            SUBSET ring_carrier(qexp_function_field_c k G)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_CONST_HOM] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`]
    QEXP_FUNCTION_FIELD_C_MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_SIMP_TAC[transcendental_over]);;

let FINITE_EXTENSION_ADJOIN_JQ_QEXP_FIELD = prove
 (`!(k:A ring) G.
        field k /\ ring_char k = 0 /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G
        ==> finite_extension
             (subfield_generated (qexp_function_field_c k G)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              qexp_function_field_c k G) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?h:real->A. ring_homomorphism(rational_field,k) h`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
    MATCH_MP_TAC PRIME_SUBFIELD_HOMOMORPHISM_EXISTS THEN
    ASM_REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `G:mat2->bool`]
    FINITE_EXTENSION_ADJOIN_MODULAR_JQ_LAURENT_BASE_CHANGE) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SL2Z_COSET_REPS_OF_FINITE_COSETS THEN ASM_REWRITE_TAC[]);;

(* The same over a subfield: a q-expansion field that contains another is    *)
(* finite over it.                                                           *)

let FINITE_EXTENSION_QEXP_FIELD_SUBSET = prove
 (`!(k:A ring) G G'.
        field k /\ ring_char k = 0 /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G /\
        G' SUBSET group_carrier modular_group /\
        ring_carrier(qexp_function_field_c k G') SUBSET
        ring_carrier(qexp_function_field_c k G)
        ==> finite_extension
             (subfield_generated (qexp_function_field_c k G')
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              qexp_function_field_c k G') I /\
            finite_extension
             (qexp_function_field_c k G',qexp_function_field_c k G) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`]
    FINITE_EXTENSION_ADJOIN_JQ_QEXP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `G':mat2->bool`]
    ADJOIN_JQ_SUBSET_QEXP_FUNCTION_FIELD_C) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_carrier(qexp_function_field_c (k:A ring) G') SUBSET
    ring_carrier(qexp_function_field_c k G)` THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITE_EXTENSION_SUBFIELD_GENERATED_TOWER THEN
  ASM_SIMP_TAC[LAURENT_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Equal quotients in a field have equal cross products.                     *)
(* ------------------------------------------------------------------------- *)

let FIELD_DIV_EQ_DIV_IMP_CROSS = prove
 (`!f a b c d:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(d = ring_0 f) /\
        ring_div f a b = ring_div f c d
        ==> ring_mul f a d = ring_mul f b c`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The matrix form of the index theorem: the cosets of Gamma_H'(M), H' =     *)
(* H.{+-1}, in Gamma_0(M) are at most [F_H : F_0] in number, and F_H is      *)
(* finite over F_0.                                                          *)
(* ------------------------------------------------------------------------- *)

let INDEX_GAMMAH_SUP_NEG_LE_DEGREE_QEXP_FIELD = prove
 (`!(k:A ring) M (H:num->bool).
     field k /\ ring_char k = 0 /\ ~(M = 0) /\ zmod_unit_subgroup M H /\
     (!j. j IN H ==> j < M)
     ==> finite_extension
          (qexp_function_field_c k (congruence_subgroup_0 M),
           qexp_function_field_c k (gammaH M H)) I /\
         FINITE {right_coset modular_group
                  (gammaH M {u | ?t. t IN H /\
                                     ((&u:int == &t) (mod &M) \/
                                      (&u:int == -- &t) (mod &M))}) x |
                 x | x IN congruence_subgroup_0 M} /\
         CARD {right_coset modular_group
                (gammaH M {u | ?t. t IN H /\
                                   ((&u:int == &t) (mod &M) \/
                                    (&u:int == -- &t) (mod &M))}) x |
               x | x IN congruence_subgroup_0 M} <=
         extension_degree
          (qexp_function_field_c k (congruence_subgroup_0 M),
           qexp_function_field_c k (gammaH M H)) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `hs = {u | ?t. t IN (H:num->bool) /\
                  ((&u:int == &t) (mod &M) \/
                   (&u:int == -- &t) (mod &M))}` THEN
  SUBGOAL_THEN `1 IN (H:num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  SUBGOAL_THEN
   `gammaH M H subgroup_of modular_group /\
       gammaH M hs subgroup_of modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GAMMAH_SUBGROUP] THEN EXPAND_TAC "hs" THEN
    MATCH_MP_TAC GAMMAH_SUBGROUP THEN
    MATCH_MP_TAC ZMOD_UNIT_SUBGROUP_SUP_NEG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:A ring) (congruence_subgroup_0 M))
       SUBSET
    ring_carrier(qexp_function_field_c k (gammaH M H))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN
    REWRITE_TAC[GAMMAH_SUBSET_GAMMA0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gammaH M H`; `congruence_subgroup_0 M`]
    FINITE_EXTENSION_QEXP_FIELD_SUBSET) THEN
  ASM_REWRITE_TAC[GAMMA0_SUBSET_SL2Z] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[GSYM MAT2_TPOW_1] THEN
      MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CARD_GALOIS_GROUP_LE) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `H:num->bool`]
  EXISTS_MONOID_HOM_GAMMA0_ALG_EQUIV_QEXP_FUNCTION_FIELD_C_GAMMAH_OF_CHAR_ZERO)
  THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`
   (fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
     (zip ["r1"; "r2"; "r3"; "r4"; "r5"; "r6"] (CONJUNCTS th)))) THEN
  SUBGOAL_THEN
   `IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                (((1->num)->A)#((1->num)->A)->bool)) (congruence_subgroup_0 M)
                    SUBSET
    group_carrier
     (galois_group (qexp_function_field_c (k:A ring) (congruence_subgroup_0 M),
                    qexp_function_field_c k (gammaH M H)) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_GALOIS_GROUP; I_THM] THEN
    X_GEN_TAC `a:mat2` THEN DISCH_TAC THEN
    mg_ig_use "r1" [`a:mat2`] THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    USE_THEN "r5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (\x. right_coset modular_group (gammaH M hs) x)
           (congruence_subgroup_0 M)) /\
    CARD(IMAGE (\x. right_coset modular_group (gammaH M hs) x)
         (congruence_subgroup_0 M)) <=
    CARD(IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool))
                        (congruence_subgroup_0 M))`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD(IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                      (((1->num)->A)#((1->num)->A)->bool))
                          (congruence_subgroup_0 M))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD(group_carrier
       (galois_group
        (qexp_function_field_c (k:A ring) (congruence_subgroup_0 M),
                      qexp_function_field_c k (gammaH M H)) I))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC CARD_IMAGE_LE_FACTOR THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `group_carrier
       (galois_group
        (qexp_function_field_c (k:A ring) (congruence_subgroup_0 M),
                      qexp_function_field_c k (gammaH M H)) I)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:mat2`; `b:mat2`] THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `a IN group_carrier modular_group /\ b IN group_carrier modular_group /\
       mat2_adj b IN congruence_subgroup_0 M /\
    ring_matrix_mul integer_ring a (mat2_adj b) IN congruence_subgroup_0 M /\
        ring_matrix_1 integer_ring IN gammaH M H`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
    UNDISCH_TAC `gammaH M H subgroup_of modular_group` THEN
    REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; SUBSET] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring b (mat2_adj b) =
      ring_matrix_1 integer_ring` ASSUME_TAC THENL
   [MATCH_MP_TAC MAT2_MUL_ADJ_RIGHT THEN
    UNDISCH_TAC `b IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`gammaH M hs`; `a:mat2`; `b:mat2`] SL2Z_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
         [`M:num`; `H:num->bool`; `ring_matrix_mul integer_ring (a:mat2)
          (mat2_adj b)`]
    IN_GAMMAH_SUP_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:num->bool`; `ring_matrix_mul integer_ring (a:mat2)
    (mat2_adj b)`]
   EXISTS_INT_SERIES_C_MUL_NE_OF_GAMMA0_UNITS_NOT_MEM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `wt:num` (X_CHOOSE_THEN `f1:complex->complex`
   (X_CHOOSE_THEN `f2:complex->complex` (X_CHOOSE_THEN `f3:complex->complex`
   (X_CHOOSE_THEN `f4:complex->complex` (X_CHOOSE_THEN `p1:(1->num)->int`
   (X_CHOOSE_THEN `p2:(1->num)->int` (X_CHOOSE_THEN `p3:(1->num)->int`
   (X_CHOOSE_THEN `p4:(1->num)->int` (X_CHOOSE_THEN `c0:complex`
     STRIP_ASSUME_TAC)))))))))) THEN
  REMOVE_THEN "r6" (MP_TAC o SPECL
   [`ring_matrix_mul integer_ring (a:mat2) (mat2_adj b)`; `wt:num`;
    `f1:complex->complex`;
    `f2:complex->complex`; `f3:complex->complex`; `f4:complex->complex`;
    `p1:(1->num)->int`; `p2:(1->num)->int`; `p3:(1->num)->int`;
    `p4:(1->num)->int`; `c0:complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field k) (int_series_c (k:A ring) p1)
             (int_series_c k p2) IN
    ring_carrier(qexp_function_field_c k (gammaH M H))`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET] THEN
      ASM_SIMP_TAC[INT_FORM_RATIOS_C_SUBSET_LAURENT] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[LAURENT_CONST];
      REWRITE_TAC[IN_UNION; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
      DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`wt:num`; `f1:complex->complex`; `f2:complex->complex`;
        `p1:(1->num)->int`; `p2:(1->num)->int`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "r2" (fun th ->
    MP_TAC(SPECL
     [`a:mat2`; `mat2_adj b`;
      `ring_div (laurent_field k) (int_series_c (k:A ring) p1)
                (int_series_c k p2)`] th) THEN
    MP_TAC(SPECL
     [`b:mat2`; `mat2_adj b`;
      `ring_div (laurent_field k) (int_series_c (k:A ring) p1)
                (int_series_c k p2)`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "r3" (MP_TAC o SPECL
   [`(ring_matrix_1 integer_ring:mat2)`;
    `ring_div (laurent_field k) (int_series_c (k:A ring) p1)
              (int_series_c k p2)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `int_series_c (k:A ring) p1`;
    `int_series_c (k:A ring) p2`; `int_series_c (k:A ring) p3`;
    `int_series_c (k:A ring) p4`] FIELD_DIV_EQ_DIV_IMP_CROSS) THEN
  ASM_SIMP_TAC[LAURENT_FIELD; INT_SERIES_C_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts for the field of Gamma_1(M): characteristic 0 from the    *)
(* rationals, the group +-G, the index in a tower of subgroups of SL2(Z),    *)
(* the degrees in a tower of q-expansion fields.                             *)
(* ------------------------------------------------------------------------- *)

let RING_CHAR_OF_RATIONAL_HOMOMORPHISM = prove
 (`!(k:A ring) h.
        field k /\ ring_homomorphism(rational_field,k) h
        ==> ring_char k = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
    RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
              REAL_OF_NUM_EQ]);;

let SL2Z_SUP_NEG_EQ = prove
 (`!G. G subgroup_of modular_group
       ==> {x | x IN G \/ mat2_neg x IN G} =
           group_carrier
            (subgroup_generated modular_group
             (G UNION {mat2_neg (ring_matrix_1 integer_ring)}))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:mat2` THEN
  ASM_CASES_TAC `x IN group_carrier modular_group` THEN
  ASM_SIMP_TAC[MEM_SUP_ZPOWERS_NEG_ONE_IFF] THEN
  MP_TAC(ISPECL
         [`modular_group`; `G UNION {mat2_neg (ring_matrix_1 integer_ring)}`]
    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[SL2Z_GROUP; SUBSET] THEN ASM_MESON_TAC[MAT2_NEG_IN_SL2Z]);;

let SL2Z_SUP_NEG_SUBGROUP = prove
 (`!G. G subgroup_of modular_group
       ==> {x | x IN G \/ mat2_neg x IN G} subgroup_of modular_group`,
  SIMP_TAC[SL2Z_SUP_NEG_EQ; SUBGROUP_SUBGROUP_GENERATED]);;

let SL2Z_INDEX_TOWER = prove
 (`!G0 G1. G0 subgroup_of modular_group /\ G1 subgroup_of modular_group /\
           G1 SUBSET G0 /\ FINITE(group_cosets modular_group G1)
           ==> CARD (group_cosets modular_group G1) =
               CARD {right_coset modular_group G1 x | x IN G0} *
               CARD (group_cosets modular_group G0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_cosets] THEN
  MP_TAC(ISPECL [`modular_group`; `G0:mat2->bool`; `G1:mat2->bool`]
    CARD_GROUP_COSETS_TOWER) THEN
  ASM_SIMP_TAC[group_cosets; RIGHT_COSET_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP; SL2Z_GROUP] THEN
  REWRITE_TAC[] THEN
  UNDISCH_TAC `FINITE(group_cosets modular_group G1)` THEN
  REWRITE_TAC[group_cosets] THEN
  SIMP_TAC[]);;

let QEXP_FIELD_DEGREE_TOWER = prove
 (`!(k:A ring) G G'.
        field k /\ G' SUBSET group_carrier modular_group /\
        ring_carrier(qexp_function_field_c k G') SUBSET
        ring_carrier(qexp_function_field_c k G)
        ==> extension_degree
             (subfield_generated (qexp_function_field_c k G)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              qexp_function_field_c k G) I =
            extension_degree
             (subfield_generated (qexp_function_field_c k G')
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              qexp_function_field_c k G') I *
            extension_degree
             (qexp_function_field_c k G',qexp_function_field_c k G) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G':mat2->bool`]
    ADJOIN_JQ_SUBSET_QEXP_FUNCTION_FIELD_C) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_carrier(qexp_function_field_c (k:A ring) G') SUBSET
    ring_carrier(qexp_function_field_c k G)` THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC EXTENSION_DEGREE_SUBFIELD_GENERATED_TOWER THEN
  ASM_SIMP_TAC[LAURENT_FIELD]);;

let GAMMAH_SUP_NEG_TRIVIAL = prove
 (`!M. ~(M = 0)
       ==> gammaH M {u | ?t. t IN {1} /\
                           ((&u:int == &t) (mod &M) \/
                            (&u:int == -- &t) (mod &M))} =
           {x | x IN congruence_subgroup_1 M \/
            mat2_neg x IN congruence_subgroup_1 M}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION] THEN
  ASM_SIMP_TAC[IN_GAMMAH_SUP_NEG] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING; UNWIND_THM2; FORALL_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_GAMMA1; mat2_neg; RING_MAT2_COMPONENT; INT_MUL_LNEG;
              INT_MUL_RNEG;
              INT_NEG_NEG; INT_DIVIDES_RNEG] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  ASM_CASES_TAC `a * d - b * c:int = &1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(&M:int) divides c` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[INTEGER_RULE
   `!m a b c d:int.
      a * d - b * c = &1 /\ m divides c
      ==> ((d == &1) (mod m) ==> (a == &1) (mod m)) /\
          ((d == -- &1) (mod m)
           ==> (--a == &1) (mod m) /\ (--d == &1) (mod m)) /\
          ((--d == &1) (mod m) ==> (d == -- &1) (mod m))`]);;

(* ------------------------------------------------------------------------- *)
(* The degree of the field of Gamma_1(M) over k(j) is the index of           *)
(* +-Gamma_1(M), over an algebraically closed field of characteristic 0.     *)
(* ------------------------------------------------------------------------- *)

let INDEX_SUP_NEG_GAMMA1_LE_FINRANK_ADJOIN_JQ = prove
 (`!(k:A ring) M.
     field k /\ ring_char k = 0 /\ ~(M = 0)
     ==> CARD
         (group_cosets modular_group
          {x | x IN congruence_subgroup_1 M \/
           mat2_neg x IN congruence_subgroup_1 M}) <=
         extension_degree
          (subfield_generated
           (qexp_function_field_c k (congruence_subgroup_1 M))
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           qexp_function_field_c k (congruence_subgroup_1 M)) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 M subgroup_of modular_group /\
       FINITE(group_cosets modular_group(congruence_subgroup_1 M)) /\
    sl2_t IN congruence_subgroup_1 M /\
    {x | x IN congruence_subgroup_1 M \/ mat2_neg x IN congruence_subgroup_1 M}
        subgroup_of modular_group`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`M:num`; `{1}:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
      ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL] THEN
      SIMP_TAC[];
      REWRITE_TAC[GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_1_TRANSLATION];
      SIMP_TAC[SL2Z_SUP_NEG_SUBGROUP; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `congruence_subgroup_1 M`]
    FINITE_EXTENSION_ADJOIN_JQ_QEXP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `M = 1` THENL
   [UNDISCH_THEN `M = 1` SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `{x | x IN congruence_subgroup_1 1 \/
       mat2_neg x IN congruence_subgroup_1 1} = congruence_subgroup_0 1`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; FORALL_MAT2; IN_GAMMA1;
                  IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  mat2_neg; INT_CONG_MOD_1; INT_DIVIDES_1; INT_MUL_LNEG;
                  INT_MUL_RNEG; INT_NEG_NEG];
      ALL_TAC] THEN
    SIMP_TAC[GAMMA0_SL2Z_ARITHMETIC; ARITH_EQ; GAMMA0_INDEX_1] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `{1}:num->bool`]
    INDEX_GAMMAH_SUP_NEG_LE_DEGREE_QEXP_FIELD) THEN
  ASM_SIMP_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL;
               GAMMAH_SUP_NEG_TRIVIAL] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
    UNDISCH_TAC `~(M = 1)` THEN UNDISCH_TAC `~(M = 0)` THEN ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:A ring) (congruence_subgroup_0 M))
       SUBSET
    ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN
    REWRITE_TAC[GAMMA1_SUBSET_GAMMA0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`]
    DEDEKIND_PSI_LE_FINRANK_ADJOIN_JQ_QEXP_FIELD_GAMMA0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ring_char(k:A ring) = 0` THEN
      REWRITE_TAC[RING_CHAR_EQ_0] THEN DISCH_THEN(fun th ->
        ASM_REWRITE_TAC[th]);
      MP_TAC(ISPECL [`k:A ring`; `congruence_subgroup_0 M`]
        ADJOIN_JQ_SUBSET_QEXP_FUNCTION_FIELD_C) THEN
      ASM_REWRITE_TAC[GAMMA0_SUBSET_SL2Z; INSERT_SUBSET] THEN SIMP_TAC[];
      MP_TAC(ISPECL
             [`k:A ring`; `congruence_subgroup_1 M`; `congruence_subgroup_0 M`]
        FINITE_EXTENSION_QEXP_FIELD_SUBSET) THEN
      ASM_REWRITE_TAC[GAMMA0_SUBSET_SL2Z] THEN SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
         [`congruence_subgroup_0 M`;
          `{x | x IN congruence_subgroup_1 M \/
            mat2_neg x IN congruence_subgroup_1 M}`]
    SL2Z_INDEX_TOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_MAT2; IN_GAMMA1;
                  IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  mat2_neg; INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG;
                  INT_DIVIDES_RNEG] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
      EXISTS_TAC `congruence_subgroup_1 M` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
         [`k:A ring`; `congruence_subgroup_1 M`; `congruence_subgroup_0 M`]
    QEXP_FIELD_DEGREE_TOWER) THEN
  ASM_REWRITE_TAC[GAMMA0_SUBSET_SL2Z] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
  MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GAMMA0_SL2Z_ARITHMETIC] THEN
  MP_TAC(SPEC `M:num` DEDEKIND_PSI_GAMMA0_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

let FINRANK_ADJOIN_JQ_LBC_GAMMA1_EQ_INDEX = prove
 (`!(k:B ring) (h:real->B) M.
     algebraically_closed_field k /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0)
     ==> let fb = laurent_base_change (rational_field,k) h
                   (qexp_function_field_c rational_field
                    (congruence_subgroup_1 M)) in
         modular_jq k IN ring_carrier fb
         ==> extension_degree
              (subfield_generated fb
                 (modular_jq k INSERT IMAGE (laurent_const k)
                                            (ring_carrier k)),fb) I =
             CARD
                 (group_cosets modular_group
                  {x | x IN congruence_subgroup_1 M \/
                   mat2_neg x IN congruence_subgroup_1 M})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M`;
      `{x | x IN congruence_subgroup_1 M \/
        mat2_neg x IN congruence_subgroup_1 M}`]
     FINRANK_ADJOIN_JQ_LBC_QEXP_FIELD_LE_INDEX) THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GSYM MAT2_TPOW_1;
                    CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[SL2Z_SUP_NEG_SUBGROUP; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    MP_TAC(SPECL [`M:num`; `{1}:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
    ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL] THEN
    SIMP_TAC[];
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
    MP_TAC(ISPECL [`k:B ring`; `M:num`]
      INDEX_SUP_NEG_GAMMA1_LE_FINRANK_ADJOIN_JQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_CHAR_OF_RATIONAL_HOMOMORPHISM THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion field of a subgroup of finite index that contains T, over *)
(* an algebraically closed field of characteristic 0, as a curve over k with *)
(* the function j: the facts that the theorems on its places use.            *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_CURVE_SETTING = prove
 (`!(k:A ring) G.
        algebraically_closed_field k /\ ring_char k = 0 /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G
        ==> field_extension (k,qexp_function_field_c k G) (laurent_const k) /\
            modular_jq k IN ring_carrier(qexp_function_field_c k G) /\
            transcendental_over (k,qexp_function_field_c k G)
              (laurent_const k) (modular_jq k) /\
            finite_extension
             (subfield_generated (qexp_function_field_c k G)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              qexp_function_field_c k G) I /\
            separable_extension
             (subfield_generated (qexp_function_field_c k G)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              qexp_function_field_c k G) I /\
            curve_over (k,qexp_function_field_c k G) (laurent_const k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(G:mat2->bool) SUBSET
      group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `G subgroup_of modular_group` THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,qexp_function_field_c (k:A ring) G) (laurent_const k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `field(qexp_function_field_c (k:A ring) G)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C; FIELD_SUBFIELD_GENERATED;
                   LAURENT_FIELD];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; QEXP_FUNCTION_FIELD_C_CONST_HOM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`]
    QEXP_FUNCTION_FIELD_C_MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`]
    FINITE_EXTENSION_ADJOIN_JQ_QEXP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `transcendental_over (k,qexp_function_field_c (k:A ring) G)
        (laurent_const k) (modular_jq k)` THEN
    SIMP_TAC[transcendental_over];
    MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                 RING_CHAR_SUBFIELD_GENERATED] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
      CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [field_extension]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `modular_jq (k:A ring)` THEN
    ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]]);;

(* Gamma_1(M) and the groups above it: finite index, and they contain T.     *)

let GAMMA1_SUPERGROUP_FACTS = prove
 (`!M G. ~(M = 0) /\ G subgroup_of modular_group /\
  congruence_subgroup_1 M SUBSET G
         ==> FINITE(group_cosets modular_group G) /\ sl2_t IN G`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
    EXISTS_TAC `congruence_subgroup_1 M` THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
    MP_TAC(SPECL [`M:num`; `{1}:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
    ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL] THEN
    SIMP_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_1_TRANSLATION]]);;

the_interface := mg_ig_index_saved_interface;;
type_invention_error := mg_ig_index_saved_tie;;
