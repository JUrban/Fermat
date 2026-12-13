(* ========================================================================= *)
(* The exclusion modulo 3: the type of the newform of weight one of a        *)
(* semistable curve with irreducible 3-torsion, at an odd prime q other than *)
(* 3 of its level, has no line reduction with the quadratic twist in residue *)
(* characteristic 3.                                                         *)
(*                                                                           *)
(* MG_S_EXCL_3: under mgs_lt_data, for an odd prime q other than 3 that      *)
(* divides N and a discrete valuation ring os inside the complex numbers     *)
(* with residue field kf of characteristic 3 on which iota followed by the   *)
(* residue map is lt_red: no mgs_line_reduction_tw q os kf pl of             *)
(* mgs_w1 q N1 f1.                                                           *)
(*                                                                           *)
(* The proof. Assume such a reduction onto a subquotient sa/sb of the        *)
(* functions on the projective line over Z/q, equivariant for the action     *)
(* twisted by the quadratic character eps of the determinant.                *)
(* (1) Lemma AN (MG_S_LEMMA_AN) for the form mgs_f0 m h of weight two,       *)
(*     whose type at q lies in mgs_w1 q N1 f1 and which is an eigenform      *)
(*     modulo 6 with the eigenvalues iota(b l): the system of the curve      *)
(*     occurs in H^1(Gamma_0(N / q^2), sa/sb) for the twisted action.        *)
(* (2) ML_COEFF_TWIST: the system eps(l) a_l(w) occurs for the action        *)
(*     without twist; MG_S_COEFF_SUBQUOTIENT (the right exactness            *)
(*     ML_COEFF_QUOT, with the auxiliary prime of the curve, then            *)
(*     ML_COEFF_SUB, the system not being Eisenstein): it occurs with        *)
(*     coefficients in all functions on the projective line; Shapiro's lemma *)
(*     and ML_AUT_DICT_DOWN give an eigenform of weight two on               *)
(*     Gamma_0((N / q^2) q) with the eigenvalues eps(l) a_l(w) modulo a      *)
(*     prime over 3.                                                         *)
(* (3) MG_S_RES_MODULAR_INERTIA_TRACE, for every prime p: a residual         *)
(*     representation over Z/p with the Frobenius traces c l and             *)
(*     determinants l, for a system c of an eigenform modulo p of level M,   *)
(*     has trace 2 on inertia at every prime q other than p that divides M   *)
(*     exactly once (the adic representation of the eigenform, unipotent on  *)
(*     inertia at q; the reductions agree by the density of the Frobenius    *)
(*     elements, GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS_UNCOND).               *)
(* (4) The twist of the 3-torsion representation by eps of the cyclotomic    *)
(*     character modulo q has these traces; on inertia at q the 3-torsion    *)
(*     has trace 2 and eps is -1 somewhere: 2 = -2 modulo 3, which is false. *)
(*                                                                           *)
(* The theorems of sections 3 and 4 use the Galois representations of the    *)
(* eigenforms of weight two (ML_RESREP_EIGENFORM_ADIC) and their unipotence  *)
(* on inertia (MG_ES4_UNIPOTENT_ON_INERTIA_AT_ALL_PRIMES), at the types of   *)
(* this file.                                                                *)
(*                                                                           *)
(* Loading. The needs lines bring Lemma AN with the definitions, the form of *)
(* weight two and the Galois side of the data, the two theorems, and the     *)
(* theorems on H^1 with coefficients, on the dictionary between classes and  *)
(* forms and on the representations of eigenforms; the last one brings the   *)
(* multiplicativity of the squares in a finite field. The calls of           *)
(* prioritize                                                                *)
(* between them and the lines for single files are there so that in a fresh  *)
(* load every file starts under the order of the numeral priorities under    *)
(* which a fresh load of the first of the main lines that reads it starts    *)
(* it. type_invention_error is off for the needs lines and on for the text   *)
(* of this file, which is read under prioritize_num with every numeral       *)
(* typed; the interface and the flag are restored at the end.                *)
(* ========================================================================= *)

let mg_s_excl3_saved_invention = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvemultidegree.ml";;
type_invention_error := false;;
needs "FLT/mg_top_g1.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
prioritize_real();;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_es4_unipotent.ml";;
type_invention_error := false;;
needs "FLT/mg_s_an.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "FLT/mg_s_f0.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/localfield_absval.ml";;
type_invention_error := false;;
needs "FLT/localfield_qbarp.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_cyclo.ml";;
type_invention_error := false;;
needs "FLT/mg_s_galois2.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_s_defs.ml";;
prioritize_real();;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/fundomain.ml";;
prioritize_real();;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/localfield_absgal.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_linormsq.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/idele_content.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "ANT/local_fields.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/zbar.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_s_ltjoin.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/psl2zpresent.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_coeffquot.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/heckedatapoly.ml";;
type_invention_error := false;;
needs "FLT/cohh1torsspan.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "Algebra/cohenmacaulay.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_dict.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/mf_ratslash.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_ext.ml";;
type_invention_error := false;;
needs "FLT/dssemisimplerep.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_resrep.ml";;
type_invention_error := false;;
needs "FLT/ml_p_ecfrob.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Library/mat2_algebra.ml";;
type_invention_error := false;;
needs "FLT/mg_s_propd.ml";;

let mg_s_excl3_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* The instance inst of the assumption labelled lab is put on the goal, and  *)
(* the tactic tac runs while that assumption is set aside (so that it cannot *)
(* rewrite its own instance to T).                                           *)

let mgs3_use lab inst tac =
  REMOVE_THEN lab (fun th ->
    MP_TAC(inst th) THEN tac THEN LABEL_TAC lab th);;

(* ========================================================================= *)
(* Systems of eigenvalues in H^1 with coefficients in a subquotient of a     *)
(* module of GL2(Z/m).                                                       *)
(* ========================================================================= *)

(* The occurrence of a system depends only on its values at the primes that  *)
(* are used.                                                                 *)

let MGS3_COEFF_EIGEN_EQ = prove
 (`!N (H:int->bool) m (vm:B group#(A->B->B)) rho sp (th:num+int->A) th'.
        (!l. prime l /\ ~(l IN sp) /\ ~(l divides N * m)
             ==> th'(INL l) = th(INL l)) /\
        ml_coeff_eigen N H m vm rho sp th
        ==> ml_coeff_eigen N H m vm rho sp th'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_coeff_eigen] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

(* A submodule s of a group module over a field with a finite basis: the     *)
(* submodule and the quotient are group modules with finite bases, and the   *)
(* inclusion and the quotient map form a short exact sequence of group       *)
(* modules.                                                                  *)

let MGS3_QUOTIENT_DATA = prove
 (`!(k:A ring) (G:K group) (W:B group) (e:A->B->B) act s.
        field k /\ group_module k G (W,e) act /\
        (?b. FINITE b /\ module_basis k (W,e) b) /\
        group_submodule k G (W,e) act s
        ==> group_module k G (subgroup_generated W s,e) act /\
            group_module k G (quotient_module (W,e) s)
              (group_quotient_module_action (W,e) s act) /\
            (?b. FINITE b /\ module_basis k (subgroup_generated W s,e) b) /\
            (?b. FINITE b /\ module_basis k (quotient_module (W,e) s) b) /\
            group_module_homomorphism k G ((subgroup_generated W s,e),(W,e))
              (act,act) (\x. x) /\
            group_module_homomorphism k G ((W,e),quotient_module (W,e) s)
              (act,group_quotient_module_action (W,e) s act)
              (right_coset W s) /\
            short_exact_module_sequence k
              ((subgroup_generated W s,e),(W,e),quotient_module (W,e) s)
              ((\x. x),right_coset W s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b0:B->bool` ASSUME_TAC) ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `(W:B group,e:A->B->B)`; `act:K->B->B`;
    `s:B->bool`] GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_submodule]) THEN
  SUBGOAL_THEN `module k (W:B group,e:A->B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `group_module k (G:K group) (W:B group,e:A->B->B) act` THEN
    SIMP_TAC[group_module];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_FINITELY_GENERATED) THEN
  SUBGOAL_THEN `module_span k (W:B group,e:A->B->B) s = s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC FINITELY_GENERATED_MODULE_FINITE_BASIS_GEN THEN
  ASM_REWRITE_TAC[] THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `group_module k (G:K group) (subgroup_generated W s,e:A->B->B) act` THEN
      SIMP_TAC[group_module];
      MP_TAC(ISPECL [`k:A ring`; `(W:B group,e:A->B->B)`; `s:B->bool`]
        FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
      ASM_REWRITE_TAC[submodule_generated]];
    CONJ_TAC THENL
     [UNDISCH_TAC
       `group_module k (G:K group) (quotient_module (W:B group,e:A->B->B) s)
          (group_quotient_module_action (W,e) s act)` THEN
      SIMP_TAC[group_module];
      MATCH_MP_TAC FINITELY_GENERATED_QUOTIENT_MODULE THEN
      ASM_REWRITE_TAC[]]]);;

(* A system with an auxiliary prime that is not Eisenstein and occurs in     *)
(* H^1 with coefficients in a subquotient sa/sb of a module of GL2(Z/m)      *)
(* occurs in H^1 with coefficients in the module itself: by the right        *)
(* exactness ML_COEFF_QUOT for sb -> sa -> sa/sb, then ML_COEFF_SUB for      *)
(* sa -> the module -> the quotient by sa.                                   *)

let MG_S_COEFF_SUBQUOTIENT = prove
 (`!N (H:int->bool) m p (k:A ring) (mm:B group#(A->B->B)) act sa sb
    (sp:num->bool) (th:num+int->A).
     ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
     ~(m = 0) /\ coprime(N,m) /\ field k /\ ring_char k = p /\
     ml_coeff_module k m mm act /\
     (?b. FINITE b /\ module_basis k mm b) /\
     group_submodule k (general_linear_group (integer_mod_ring m)) mm act
       sa /\
     group_submodule k (general_linear_group (integer_mod_ring m)) mm act
       sb /\
     sb SUBSET sa /\
     (!l. prime l ==> th(INL l) IN ring_carrier k) /\
     (!q. prime q /\ q divides N * m ==> q IN sp) /\
     ml_aux_prime p k sp th /\ ml_non_eisenstein k sp th /\
     ml_coeff_eigen N H m (mgs_sq_module mm sa sb)
       (mgs_sq_act mm sa sb act) sp th
     ==> ml_coeff_eigen N H m mm act sp th`,
  REWRITE_TAC[FORALL_PAIR_THM; mgs_sq_module; mgs_sq_act; ml_coeff_module;
              FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`N:num`; `H:int->bool`; `m:num`; `p:num`; `k:A ring`; `W:B group`;
    `e:A->B->B`; `act:int^2^2->B->B`; `sa:B->bool`; `sb:B->bool`;
    `sp:num->bool`; `th:num+int->A`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `W:B group`; `e:A->B->B`; `act:int^2^2->B->B`; `sa:B->bool`]
   MGS3_QUOTIENT_DATA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `subgroup_generated (W:B group) sa`; `e:A->B->B`; `act:int^2^2->B->B`;
    `sb:B->bool`] MGS3_QUOTIENT_DATA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_SUBMODULE_OF_SUBMODULE];
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))] THEN
  MATCH_MP_TAC(ISPECL
   [`N:num`; `H:int->bool`; `m:num`; `k:A ring`;
    `(subgroup_generated (W:B group) sa,e:A->B->B)`; `(W:B group,e:A->B->B)`;
    `quotient_module (W:B group,e:A->B->B) sa`;
    `act:int^2^2->B->B`; `act:int^2^2->B->B`;
    `group_quotient_module_action (W:B group,e:A->B->B) sa
       (act:int^2^2->B->B)`;
    `\x:B. x`; `right_coset (W:B group) sa`; `sp:num->bool`;
    `th:num+int->A`] ML_COEFF_SUB) THEN
  ASM_REWRITE_TAC[ml_coeff_module] THEN
  MATCH_MP_TAC(ISPECL
   [`N:num`; `H:int->bool`; `m:num`; `p:num`; `k:A ring`;
    `(subgroup_generated (subgroup_generated (W:B group) sa) sb,
      e:A->B->B)`;
    `(subgroup_generated (W:B group) sa,e:A->B->B)`;
    `quotient_module (subgroup_generated (W:B group) sa,e:A->B->B) sb`;
    `act:int^2^2->B->B`; `act:int^2^2->B->B`;
    `group_quotient_module_action
       (subgroup_generated (W:B group) sa,e:A->B->B) sb
       (act:int^2^2->B->B)`;
    `\x:B. x`; `right_coset (subgroup_generated (W:B group) sa) sb`;
    `sp:num->bool`; `th:num+int->A`] ML_COEFF_QUOT) THEN
  ASM_REWRITE_TAC[ml_coeff_module]);;

(* ========================================================================= *)
(* The quadratic character mgs_quad q kf of the units modulo a prime q with  *)
(* values in a ring kf: its values, the homomorphism, its integer form       *)
(* mgs_quad q integer_ring, and the character of the Galois group that it    *)
(* gives with the cyclotomic character modulo q.                             *)
(* ========================================================================= *)

let MGS3_QUAD_VALUES = prove
 (`!q (kf:K ring) d.
        mgs_quad q kf d = ring_1 kf \/
        mgs_quad q kf d = ring_neg kf (ring_1 kf)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_quad] THEN COND_CASES_TAC THEN
  REWRITE_TAC[]);;

let MGS3_QUAD_INT = prove
 (`!q (kf:K ring) d.
        ring_of_int kf (mgs_quad q integer_ring d) = mgs_quad q kf d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_quad] THEN COND_CASES_TAC THEN
  REWRITE_TAC[INTEGER_RING; RING_OF_INT_NEG; RING_OF_INT_1]);;

let MGS3_QUAD_HOMOMORPHISM = prove
 (`!q (kf:K ring).
        prime q
        ==> group_homomorphism
             (unit_group(integer_mod_ring q),unit_group kf) (mgs_quad q kf)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    DISJ_CASES_TAC(ISPECL [`q:num`; `kf:K ring`; `u:int`]
      MGS3_QUAD_VALUES) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_UNIT_NEG];
    MAP_EVERY X_GEN_TAC [`u:int`; `u':int`] THEN STRIP_TAC THEN
    REWRITE_TAC[mgs_quad] THEN
    MP_TAC(ISPECL [`integer_mod_ring q`; `u:int`; `u':int`]
      FINITE_FIELD_SQUARE_MUL) THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                 PRIME_IMP_NZ] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC
     `?y. y IN ring_carrier(integer_mod_ring q) /\
          ring_mul (integer_mod_ring q) y y = u` THEN
    ASM_CASES_TAC
     `?y. y IN ring_carrier(integer_mod_ring q) /\
          ring_mul (integer_mod_ring q) y y = u'` THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_1; RING_NEG; RING_MUL_LNEG;
             RING_MUL_RNEG; RING_NEG_NEG]]);;

let MGS3_QUAD_GALOIS = prove
 (`!(k:A ring) q (kf:K ring).
        qbar_setting k /\ prime q
        ==> group_homomorphism
             (galois_group(subfield_generated k {},k) I,unit_group kf)
             (\sg. mgs_quad q kf (cyclotomic_character k q sg)) /\
            galois_rep_finite_level (subfield_generated k {},k) I
             (unit_group kf)
             (\sg. mgs_quad q kf (cyclotomic_character k q sg))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`q:num`; `kf:K ring`] MGS3_QUAD_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:A ring) {},k) I`;
      `unit_group(integer_mod_ring q)`; `unit_group (kf:K ring)`;
      `cyclotomic_character (k:A ring) q`; `mgs_quad q (kf:K ring)`]
     GROUP_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [QBAR_SETTING_ALGEBRAIC]) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`] QBAR_CYCLOTOMIC_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[group_epimorphism];
    REWRITE_TAC[galois_rep_finite_level] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `zq:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `{zq:A}` THEN
    ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_SING; FORALL_UNWIND_THM2;
                    UNIT_GROUP] THEN
    X_GEN_TAC `ga:A->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `1`; `zq:A`; `ga:A->A`]
      CYCLOTOMIC_CHARACTER_FIXER_ROOT_OF_UNITY) THEN
    ASM_SIMP_TAC[EXP_1; ARITH_EQ; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `&1:int = ring_1 (integer_mod_ring q)` SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC INT_REM_LT THEN REWRITE_TAC[INT_POS; INT_OF_NUM_LT] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[UNIT_GROUP]]);;

(* ========================================================================= *)
(* The residual representation of an eigenform modulo p on inertia. Let c be *)
(* a system of integers that is, outside sp, the system of an eigenform of   *)
(* weight two on Gamma_0(M) modulo a prime over p (ml_res_modular p M sp c), *)
(* and rb a residual representation over Z/p with trace c l and determinant  *)
(* l at the Frobenius elements of the primes l outside a finite set. Then rb *)
(* has trace 2 on inertia at every prime q other than p that divides M       *)
(* exactly once. (The adic representation rho of the eigenform is unipotent  *)
(* on inertia at q; its reduction and the base change of rb to the residue   *)
(* field have the same traces at the Frobenius elements outside a finite     *)
(* set, hence everywhere.) The two theorems of the header are used.          *)
(* ========================================================================= *)

let MG_S_RES_MODULAR_INERTIA_TRACE = prove
 (`!(k:A ring) p M (sp:num->bool) (c:num->int) (rb:(A->A)->int^2^2) sx q.
     qbar_setting k /\ prime p /\ ~(M = 0) /\ FINITE sp /\
     ml_res_modular p M sp c /\
     residual_galois_rep (subfield_generated k {},k) I
       (integer_mod_ring p) rb /\
     FINITE sx /\
     (!l v m sg.
         prime l /\ ~(l IN sx) /\ valuation_lies_over k (v,m) l /\
         is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
         ==> ring_matrix_trace (integer_mod_ring p) (rb sg) =
             ring_of_int (integer_mod_ring p) (c l) /\
             ring_matrix_det (integer_mod_ring p) (rb sg) =
             ring_of_num (integer_mod_ring p) l) /\
     prime q /\ q divides M /\ ~(q EXP 2 divides M) /\ ~(q = p)
     ==> !v m sg.
           valuation_lies_over k (v,m) q /\
           sg IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                    (subring_generated k v) m)
           ==> ring_matrix_trace (integer_mod_ring p) (rb sg) =
               ring_of_num (integer_mod_ring p) 2`,
 (let fq = `quotient_ring (O:(num->num->complex->bool) ring) j`
  and r1 =
   `\t:A->A. ring_matrix_map
       (ring_coset (O:(num->num->complex->bool) ring) j)
       ((rho:(A->A)->(num->num->complex->bool)^2^2) t)`
  and r2 =
   `\t:A->A. ring_matrix_map
       (ring_of_int (quotient_ring (O:(num->num->complex->bool) ring) j))
       ((rb:(A->A)->int^2^2) t)`
  and gg = `galois_group(subfield_generated (k:A ring) {},k) I` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(SPEC `p:num` PRIME_IMP_NZ) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ml_res_modular]) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `mi:complex->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cong")))))) THEN
  (* the adic representation of the eigenform *)
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `f:complex->complex`; `mi:complex->bool`; `p:num`]
   ML_RESREP_EIGENFORM_ADIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:complex->bool`
   (X_CHOOSE_THEN `O:(num->num->complex->bool) ring`
     (X_CHOOSE_THEN `j:(num->num->complex->bool)->bool`
       (X_CHOOSE_THEN `iota:complex->num->num->complex->bool`
         (X_CHOOSE_THEN `rho:(A->A)->(num->num->complex->bool)^2^2`
           (fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
             (zip ["s0sub"; "s0int"; "coef"; "dvr"; "max"; "compl"; "finq";
                   "char0"; "pj"; "mono"; "iotaj"; "adic"; "unr"; "rhotr"]
                  (CONJUNCTS th)))))))) THEN
  USE_THEN "mono" (ASSUME_TAC o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "adic" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  SUBGOAL_THEN `FINITE {l:num | l divides M}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DIVISORS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the point of the Hecke algebra and the unipotence on inertia at q *)
  ABBREV_TAC `sp1 = p INSERT (sp UNION {l:num | l divides M})` THEN
  SUBGOAL_THEN
   `FINITE(sp1:num->bool) /\ p IN sp1 /\
    (!l. prime l /\ l divides M ==> l IN sp1) /\
    (!l. ~(l IN sp1) ==> ~(l = p) /\ ~(l IN sp) /\ ~(l divides M))`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sp1out")))) THENL
   [EXPAND_TAC "sp1" THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_UNION; IN_INSERT; IN_UNION;
                IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN CONV_TAC TAUT;
      GEN_TAC THEN CONV_TAC TAUT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `M:num`; `sp1:num->bool`; `O:(num->num->complex->bool) ring`;
    `f:complex->complex`; `iota:complex->num->num->complex->bool`]
   MLPT_POINT_OF_NEWFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_REFL] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT THEN
    EXISTS_TAC `s0:complex->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `xh:((complex->complex)->(complex->complex))->num->num->complex->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xhv"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] (INST_TYPE
    [`:A`,`:B`; `:num->num->complex->bool`,`:P`]
    MG_ES4_UNIPOTENT_ON_INERTIA_AT_ALL_PRIMES)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`M:num`; `sp1:num->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`O:(num->num->complex->bool) ring`;
    `j:(num->num->complex->bool)->bool`;
    `\l:num. (xh:((complex->complex)->(complex->complex))->
                 num->num->complex->bool) (heckerest M (hecke l 2))`;
    `xh:((complex->complex)->(complex->complex))->
        num->num->complex->bool`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `rho:(A->A)->(num->num->complex->bool)^2^2`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
    STRIP_TAC THEN
    mgs3_use "xhv" (SPEC `l:num`) (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "rhotr" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    mgs3_use "sp1out" (SPEC `l:num`)
    (ASM_REWRITE_TAC[]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "unip") THEN
  (* the reduction of rho modulo j *)
  MP_TAC(ISPECL
   [`k:A ring`; `O:(num->num->complex->bool) ring`;
    `j:(num->num->complex->bool)->bool`; `s0:complex->bool`;
    `iota:complex->num->num->complex->bool`;
    `rho:(A->A)->(num->num->complex->bool)^2^2`;
    `qcoefficient (&1) (f:complex->complex)`; `M:num`; `p:num`]
   ML_RESREP_ADIC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["fF"; "chF"; "homc"; "kerc"; "res1"; "tr1"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   (mk_forall(`l:num`,mk_imp(
      `prime l /\ ~(l IN sp) /\ ~(l divides M)`,
      mk_eq(`ring_coset (O:(num->num->complex->bool) ring) j
               (iota (qcoefficient (&1) (f:complex->complex) l))`,
            mk_comb(mk_comb(
              `ring_of_int:((num->num->complex->bool)->bool)ring->
                           int->(num->num->complex->bool)->bool`,fq),
              `(c:num->int) l`)))))
  (LABEL_TAC "cl") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [fq; `s0:complex->bool`;
      `\x:complex. ring_coset (O:(num->num->complex->bool) ring) j
                     (iota x)`;
      `mi:complex->bool`; `qcoefficient (&1) (f:complex->complex) l`;
      `(c:num->int) l`] ML_RESREP_CONGRUENCE_HOM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "kerc" (fun k1 -> USE_THEN "iotaj" (fun k2 ->
        MESON_TAC[k1; k2]));
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      mgs3_use "cong" (SPEC `l:num`) (ASM_REWRITE_TAC[]) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* the base change of rb to the residue field *)
  SUBGOAL_THEN
   (mk_comb(mk_comb(
      `ring_homomorphism:int ring#((num->num->complex->bool)->bool)ring->
        (int->(num->num->complex->bool)->bool)->bool`,
      mk_pair(`integer_mod_ring p`,fq)),
      mk_comb(`ring_of_int:((num->num->complex->bool)->bool)ring->
                           int->(num->num->complex->bool)->bool`,fq)))
  (LABEL_TAC "emb") THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring p`; fq;
    mk_comb(`ring_of_int:((num->num->complex->bool)->bool)ring->
                         int->(num->num->complex->bool)->bool`,fq);
    `rb:(A->A)->int^2^2`] RESIDUAL_GALOIS_REP_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "res2") THEN
  USE_THEN "res1" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  USE_THEN "res2" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ring_matrix (integer_mod_ring p) ((rb:(A->A)->int^2^2) t)`
  (LABEL_TAC "rbm") THENL
   [UNDISCH_TAC
     `residual_galois_rep (subfield_generated (k:A ring) {},k) I
        (integer_mod_ring p) (rb:(A->A)->int^2^2)` THEN
    REWRITE_TAC[residual_galois_rep; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE; IN_GENERAL_LINEAR_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* the two reductions have the same traces: density *)
  MP_TAC(ISPECL
   [`k:A ring`; fq; r1; r2;
    `sx UNION sp UNION {l:num | l divides M} UNION {p:num}`]
   GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS_UNCOND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; FINITE_SING] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_SING; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN (mk_comb(mk_comb(
      `(IN):(A->A)->((A->A)->bool)->bool`,`t:A->A`),
      mk_comb(`group_carrier:((A->A)group)->(A->A)->bool`,gg)))
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated (k:A ring) {},k) I
          (v,m) l (t:A->A)` THEN
      REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
      MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    mgs3_use "tr1" (SPECL
      [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`])
    (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    mgs3_use "cl" (SPEC `l:num`) (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "emb" (fun th ->
      MP_TAC(ISPEC `(rb:(A->A)->int^2^2) t`
        (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_MATRIX_TRACE_MAP) th)) THEN
      MP_TAC(ISPEC `(rb:(A->A)->int^2^2) t`
        (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_MATRIX_DET_MAP) th))) THEN
    mgs3_use "rbm" (SPEC `t:A->A`) (ASM_REWRITE_TAC[]) THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] o check (fun th ->
        can (find_term (fun u -> u = `sx:num->bool`)) (concl th) &&
        is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    USE_THEN "emb" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th;
                  MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dens") THEN
  (* an element of inertia at q *)
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN (mk_comb(mk_comb(
    `(IN):(A->A)->((A->A)->bool)->bool`,`sg:A->A`),
    mk_comb(`group_carrier:((A->A)group)->(A->A)->bool`,gg)))
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(sg:A->A) IN group_carrier
        (inertia_group (subfield_generated (k:A ring) {},k) I
          (subring_generated k v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (O:(num->num->complex->bool) ring)
      ((rho:(A->A)->(num->num->complex->bool)^2^2) sg)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (galois_group(subfield_generated (k:A ring) {},k) I,
        general_linear_group (O:(num->num->complex->bool) ring))
       (rho:(A->A)->(num->num->complex->bool)^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                IN_GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `sg:A->A` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "unip" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `sg:A->A`] o
    GEN_REWRITE_RULE I [galois_rep_unipotent_on_inertia_at]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`O:(num->num->complex->bool) ring`;
    `(rho:(A->A)->(num->num->complex->bool)^2^2) sg`;
    `ring_matrix_1 (O:(num->num->complex->bool) ring):
     (num->num->complex->bool)^2^2`] RING_MATRIX_CHARPOLY_EQ_2) THEN
  ASM_REWRITE_TAC[RING_MATRIX_1] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_MATRIX_TRACE_1_2] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(
      `ring_homomorphism:(num->num->complex->bool)ring#
        ((num->num->complex->bool)->bool)ring->
        ((num->num->complex->bool)->(num->num->complex->bool)->bool)->bool`,
      mk_pair(`O:(num->num->complex->bool) ring`,fq)),
      `ring_coset (O:(num->num->complex->bool) ring) j`))
  (LABEL_TAC "cos") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
    MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  mgs3_use "dens" (SPEC `sg:A->A`) (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  USE_THEN "cos" (fun th ->
    MP_TAC(ISPEC `(rho:(A->A)->(num->num->complex->bool)^2^2) sg`
      (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_MATRIX_TRACE_MAP) th))) THEN
  USE_THEN "emb" (fun th ->
    MP_TAC(ISPEC `(rb:(A->A)->int^2^2) sg`
      (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_MATRIX_TRACE_MAP) th))) THEN
  mgs3_use "rbm" (SPEC `sg:A->A`) (ASM_REWRITE_TAC[]) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_add (O:(num->num->complex->bool) ring) (ring_1 O) (ring_1 O) =
    ring_of_num O 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; RING_OF_NUM_ADD; RING_OF_NUM_1];
    ALL_TAC] THEN
  USE_THEN "cos" (fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_EQ] THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; GSYM INT_REM_EQ] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `(rb:(A->A)->int^2^2) sg`]
    RING_MATRIX_TRACE_IN_CARRIER) THEN
  ASM_REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
  SPEC_TAC(`ring_matrix_trace (integer_mod_ring p)
              ((rb:(A->A)->int^2^2) sg)`,`tr:int`) THEN
  GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN ASM_REWRITE_TAC[]));;

(* ========================================================================= *)
(* The exclusion. First the pieces: the level away from q, six times an      *)
(* element in a ring of residue characteristic 3, the congruence of the      *)
(* eigenvalues b l with the traces of the curve, the cyclotomic character at *)
(* a Frobenius element, and the subquotient as a module of coefficients.     *)
(* ========================================================================= *)

(* The clauses of mgs_lt_data, in the order of the definition (from 0).      *)

let mgs3_data th = CONJUNCTS(GEN_REWRITE_RULE I [mgs_lt_data] th);;

let MGS3_LEVEL = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h q.
        mgs_lt_data k w rb psi iota N1 f1 N b h /\
        prime q /\ ~(q = 3) /\ q divides N
        ==> ~(N DIV q EXP 2 = 0) /\ ~(q divides N DIV q EXP 2) /\
            N = N DIV q EXP 2 * q EXP 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> let d = mgs3_data th in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i d))
     ["n1d",12; "ram",16; "nnz",17; "n1n",18; "nq3",19]) THEN
  MP_TAC(SPECL [`N1:num`; `N:num`; `q:num`] MGSF_LEVEL_AT_Q) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ram" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN `d:num`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  MP_TAC(SPECL [`q:num`; `n1:num`; `d:num`] PRIME_DIVPROD_EQ) THEN
  MP_TAC(SPECL [`q:num`; `d:num`] PRIME_COPRIME_EQ) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[MULT_AC]);;

let MGS3_RES_RING_SIX = prove
 (`!os (kf:K ring) pl y.
        mgs_res_ring os kf pl /\ ring_char kf = 3 /\ y IN os
        ==> Cx(&6) * y IN os /\ pl(Cx(&6) * y) = ring_0 kf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_res_ring; residue_map] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `Cx(&6) = ring_of_num (subring_generated complex_ring os) 6`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED; COMPLEX_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (subring_generated complex_ring os) 6 * y =
    ring_mul (subring_generated complex_ring os)
      (ring_of_num (subring_generated complex_ring os) 6) y`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `y IN ring_carrier(subring_generated complex_ring os)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th] THEN
      ASSUME_TAC th) THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[RING_OF_NUM];
    FIRST_ASSUM(fun th -> MP_TAC(SPECL
     [`ring_of_num (subring_generated complex_ring os) 6`; `y:complex`]
     (MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th] THEN
      MP_TAC(ISPEC `y:complex`
       (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
                 th))) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `ring_of_num (kf:K ring) 6 = ring_0 kf` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; divides] THEN EXISTS_TAC `2` THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_SIMP_TAC[RING_MUL_LZERO]]]);;

let MGS3_FROBENIUS_IN_GALOIS = prove
 (`!(k:A ring) v m l sg.
        is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
        ==> sg IN group_carrier(galois_group(subfield_generated k {},k) I)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
  MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let MGS3_CYCLOTOMIC_FROBENIUS = prove
 (`!(k:A ring) n l v m sg.
        qbar_setting k /\ prime n /\ prime l /\ ~(l = n) /\
        valuation_lies_over k (v,m) l /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
        ==> cyclotomic_character k n sg = &l rem &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `zq:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MGS3_FROBENIUS_IN_GALOIS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`; `l:num`;
                 `sg:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`; `n:num`;
                 `zq:A`; `sg:A->A`] QBAR_CYCLOTOMIC_FROBENIUS) THEN
  ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]);;

let MGS3_B_CONGRUENCE = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h l.
        mgs_lt_data k w rb psi iota N1 f1 N b h /\
        prime l /\ ~(l divides 3 * N) /\ ec_good_prime_for w l
        ==> lt_red (b l) = ring_of_int (integer_mod_ring 3) (ec_ap w l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> let d = mgs3_data th in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i d))
     ["qb",0; "res",4; "trb",7; "ltp",9; "bp",24]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`] LT_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
   (X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MGS3_FROBENIUS_IN_GALOIS) THEN
  SUBGOAL_THEN
   `(rb:(A->A)->int^2^2) s IN
    group_carrier(general_linear_group (integer_mod_ring 3))`
  ASSUME_TAC THENL
   [USE_THEN "res" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [residual_galois_rep]) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 3)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(3 divides 3 * N)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  mgs3_use "bp" (SPECL
    [`l:num`; `v:A->bool`; `m:A->bool`; `s:A->A`])
  (ASM_REWRITE_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM LT_RED_TRACE] THEN
  mgs3_use "ltp" (SPEC `(rb:(A->A)->int^2^2) s`)
  (ASM_REWRITE_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "trb" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[]);;

(* The subquotient of a module of coefficients with a finite basis over a    *)
(* field is a module of coefficients, and so are the functions on the        *)
(* projective line, with a finite basis.                                     *)

let MGS3_SQ_MODULE = prove
 (`!m (k:A ring) (mm:B group#(A->B->B)) act sa sb.
        field k /\ ml_coeff_module k m mm act /\
        (?b. FINITE b /\ module_basis k mm b) /\
        group_submodule k (general_linear_group (integer_mod_ring m)) mm act
          sa /\
        group_submodule k (general_linear_group (integer_mod_ring m)) mm act
          sb /\
        sb SUBSET sa
        ==> ml_coeff_module k m (mgs_sq_module mm sa sb)
              (mgs_sq_act mm sa sb act)`,
  REWRITE_TAC[FORALL_PAIR_THM; mgs_sq_module; mgs_sq_act; ml_coeff_module;
              FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`m:num`; `k:A ring`; `W:B group`; `e:A->B->B`; `act:int^2^2->B->B`;
    `sa:B->bool`; `sb:B->bool`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `W:B group`; `e:A->B->B`; `act:int^2^2->B->B`; `sa:B->bool`]
   MGS3_QUOTIENT_DATA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `subgroup_generated (W:B group) sa`; `e:A->B->B`; `act:int^2^2->B->B`;
    `sb:B->bool`] MGS3_QUOTIENT_DATA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_SUBMODULE_OF_SUBMODULE];
    SIMP_TAC[]]);;

let MGS3_PROJLINE_MODULE = prove
 (`!q (kf:K ring).
        prime q
        ==> ml_coeff_module kf q
              (product_module (cuspidal_projline q)
                 (\L:int^2->bool. ring_module kf))
              (cuspidal_ind q kf) /\
            (?b. FINITE b /\
                 module_basis kf
                  (product_module (cuspidal_projline q)
                     (\L:int^2->bool. ring_module kf)) b)`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ml_coeff_module] THEN
    MATCH_MP_TAC(ISPECL
     [`kf:K ring`; `general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `cuspidal_projline q`;
      `\m:int^2^2. IMAGE (ring_matrix_vector_mul (integer_mod_ring q) m)`;
      `cuspidal_ind q (kf:K ring)`]
     GROUP_MODULE_PERMUTATION_FUNCTIONS) THEN
    REWRITE_TAC[GROUP_ACTION_CUSPIDAL_PROJLINE] THEN
    REWRITE_TAC[cuspidal_ind; el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CUSPIDAL_PROJLINE_FINITE) THEN
    ASM_SIMP_TAC[PERMUTATION_MODULE_FREE] THEN
    EXISTS_TAC
     `IMAGE (free_module_basis (kf:K ring) (cuspidal_projline q))
            (cuspidal_projline q)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; MODULE_BASIS_FREE_MODULE]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma AN for the form of weight two of the data: a lattice of the type of *)
(* f1 at q with a reduction onto a module vm with the action ra gives the    *)
(* system of the curve in H^1(Gamma_0(N / q^2), vm), for every ring of       *)
(* residue characteristic 3 on which iota followed by the residue map is     *)
(* lt_red.                                                                   *)
(* ------------------------------------------------------------------------- *)

let MGS3_AN_REDUCTION = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h q os (kf:K ring) pl
    (vm:B group#(K->B->B)) ra.
     mgs_lt_data k w rb psi iota N1 f1 N b h /\
     prime q /\ ~(q = 3) /\ q divides N /\
     mgs_res_ring os kf pl /\ ring_char kf = 3 /\
     (!x. iota x IN os /\ pl(iota x) = ring_of_int kf (lt_red x)) /\
     mgs_lattice_reduction q (ml_line_pairs q) (mgs_pairs_act q) os kf pl
       (mgs_w1 q N1 f1) vm ra
     ==> ml_coeff_eigen (N DIV q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N DIV q EXP 2)))) q
           vm ra
           {l | prime l /\ (l divides 6 * N \/ ~ec_good_prime_for w l)}
           (ml_theta_int kf (ec_ap w))`,
  let m0 = `nproduct {q | prime q /\ ~(q = 3) /\ q divides N} (\r. r)` in
  let f0 = mk_comb(mk_comb(`mgs_f0`,m0),`h:complex->complex`) in
  let data = [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
              `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`;
              `N1:num`; `f1:complex->complex`; `N:num`; `b:num->int#int`;
              `h:complex->complex`] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL (data @ [`q:num`]) MGS3_LEVEL) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = N DIV q EXP 2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o SYM))) THEN
  MP_TAC(ISPECL (data @ [m0]) MG_S_F0_FORM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["f0c"; "f01"; "f0i"; "f0h"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL (data @ [m0; `q:num`]) MG_S_F0_TYPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "f0t") THEN
  SUBGOAL_THEN
   `ring_homomorphism (integer_mod_ring 3,kf:K ring) (ring_of_int kf)`
  (LABEL_TAC "emb3") THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    DIVIDES_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:(int^2->bool)#(int^2->bool)`,`:P`]
    MG_S_LEMMA_AN) THEN
  MAP_EVERY EXISTS_TAC
   [`ml_line_pairs q`; `mgs_pairs_act q`; `ml_line_pairs_base q`;
    `os:complex->bool`; `kf:K ring`; `pl:complex->K`; `mgs_w1 q N1 f1`; f0;
    `\l:num. (iota:int#int->complex) (b l)`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MG_S_PAIRS_TORUS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`q:num`; `n:num`] PRIME_COPRIME_EQ) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[mgs_w1] THEN MATCH_MP_TAC MGSA_TYPE_SUBMODULE THEN
    MATCH_MP_TAC MG_S_PAIRS_TORUS THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN
    USE_THEN "f0i" (X_CHOOSE_THEN `x:int#int` SUBST1_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (MP_TAC o REWRITE_RULE[DE_MORGAN_THM]) ASSUME_TAC)) THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (fun th -> MP_TAC th THEN ASM_REWRITE_TAC[]) STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(l divides 3 * N)` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `2` o MATCH_MP DIVIDES_LMUL) THEN
      ASM_REWRITE_TAC[ARITH_RULE `2 * 3 * N = 6 * N`];
      ALL_TAC] THEN
    MP_TAC(ISPECL (data @ [`l:num`]) MGS3_B_CONGRUENCE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[MLDICT_THETA_INT_INL] THEN
      USE_THEN "emb3" (fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]);
      X_GEN_TAC `j:num` THEN
      mgs3_use "f0h" (SPECL [`l:num`; `j:num`])
      (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:int#int` SUBST1_TAC) THEN
      MATCH_MP_TAC MGS3_RES_RING_SIX THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* From the system of the curve in H^1 with coefficients in a subquotient of *)
(* the functions on the projective line, for the action twisted by the       *)
(* quadratic character of the determinant, to an eigenform of weight two on  *)
(* Gamma_0(n q) with the eigenvalues eps(l) a_l(w) modulo a prime over 3.    *)
(* ------------------------------------------------------------------------- *)

let MGS3_QUAD_SQUARE = prove
 (`!q (kf:K ring) d x.
        x IN ring_carrier kf
        ==> ring_mul kf (mgs_quad q kf d) (ring_mul kf (mgs_quad q kf d) x) =
            x`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN SUBST1_TAC
   (ISPECL [`q:num`; `kf:K ring`; `d:int`] MGS3_QUAD_VALUES) THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LNEG; RING_1; RING_NEG; RING_NEG_NEG]);;

let MGS3_QUAD_ONE = prove
 (`!q (kf:K ring) l.
        prime q /\ (l == 1) (mod q)
        ==> mgs_quad q kf (ring_of_num (integer_mod_ring q) l) = ring_1 kf`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (integer_mod_ring q) l = ring_1 (integer_mod_ring q)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `kf:K ring`] MGS3_QUAD_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[group_homomorphism; UNIT_GROUP] THEN SIMP_TAC[]);;

let MGS3_QUAD_NOT_DIVIDES = prove
 (`!q d a. ~(&3 divides a)
           ==> ~(&3 divides mgs_quad q integer_ring d * a)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN SUBST1_TAC
   (ISPECL [`q:num`; `integer_ring`; `d:int`] MGS3_QUAD_VALUES) THEN
  REWRITE_TAC[INTEGER_RING; INT_MUL_LNEG; INT_MUL_LID; INT_DIVIDES_RNEG]);;

let MGS3_TWIST_MODULAR = prove
 (`!(k:A ring) w q n (sp:num->bool) (kf:K ring) sa sb.
     qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
     ec_semistable_model w /\ ec_mod_rep_irreducible k w 3 /\
     prime q /\ ~(n = 0) /\ ~(q divides n) /\ FINITE sp /\
     (!l. prime l /\ l divides n * q ==> l IN sp) /\
     field kf /\ ring_char kf = 3 /\
     group_submodule kf (general_linear_group (integer_mod_ring q))
       (product_module (cuspidal_projline q)
          (\L:int^2->bool. ring_module kf))
       (cuspidal_ind q kf) sa /\
     group_submodule kf (general_linear_group (integer_mod_ring q))
       (product_module (cuspidal_projline q)
          (\L:int^2->bool. ring_module kf))
       (cuspidal_ind q kf) sb /\
     sb SUBSET sa /\
     ml_coeff_eigen n (group_carrier(unit_group(integer_mod_ring n))) q
       (mgs_sq_module
         (product_module (cuspidal_projline q)
            (\L:int^2->bool. ring_module kf)) sa sb)
       (\s y. SND(mgs_sq_module
                   (product_module (cuspidal_projline q)
                      (\L:int^2->bool. ring_module kf)) sa sb)
                 (mgs_quad q kf (ring_matrix_det (integer_mod_ring q) s))
                 (mgs_sq_act
                   (product_module (cuspidal_projline q)
                      (\L:int^2->bool. ring_module kf)) sa sb
                   (cuspidal_ind q kf) s y))
       sp (ml_theta_int kf (ec_ap w))
     ==> ml_res_modular 3 (n * q) sp
           (\l. mgs_quad q integer_ring (ring_of_num (integer_mod_ring q) l) *
                ec_ap w l)`,
  let pmk =
   `product_module (cuspidal_projline q) (\L:int^2->bool. ring_module kf):
    ((int^2->bool)->K)group#(K->((int^2->bool)->K)->((int^2->bool)->K))`
  and c1 =
   `\l. mgs_quad q integer_ring (ring_of_num (integer_mod_ring q) l) *
        ec_ap w l`
  and un = `group_carrier(unit_group(integer_mod_ring n))` in
  let th1 = mk_comb(mk_comb(`ml_theta_int:K ring->(num->int)->num+int->K`,
                            `kf:K ring`),c1) in
  let vm = list_mk_icomb "mgs_sq_module"
            [pmk; `sa:((int^2->bool)->K)->bool`; `sb:((int^2->bool)->K)->bool`]
  and ra = list_mk_icomb "mgs_sq_act"
            [pmk; `sa:((int^2->bool)->K)->bool`; `sb:((int^2->bool)->K)->bool`;
             `cuspidal_ind q (kf:K ring)`] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`q:num`; `kf:K ring`] MGS3_PROJLINE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_carrier(unit_group(integer_mod_ring n)) subgroup_of
    unit_group(integer_mod_ring n) /\ coprime(n:num,q) /\ ~(n * q = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_EQ_0] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    MP_TAC(SPECL [`q:num`; `n:num`] PRIME_COPRIME_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the twisted system has an auxiliary prime and is not Eisenstein *)
  SUBGOAL_THEN
   (list_mk_icomb "ml_aux_prime" [`3`; `kf:K ring`; `sp:num->bool`; th1])
  ASSUME_TAC THENL
   [REWRITE_TAC[ml_aux_prime] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:int#int#int#int#int`; `2 INSERT (sp:num->bool)`]
     EC_EXISTS_PRIME_TWO_MOD_THREE_TRACE_NONZERO) THEN
    ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT; DE_MORGAN_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[MLDICT_THETA_INT_INL; RING_OF_INT_EQ_0] THEN
    ASM_SIMP_TAC[MGS3_QUAD_NOT_DIVIDES] THEN
    UNDISCH_TAC `(r == 2) (mod 3)` THEN UNDISCH_TAC `~(r = 2)` THEN
    REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(SPECL [`r:num`; `3`] DIVISION) THEN
    ASM_CASES_TAC `r DIV 3 = 0` THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_icomb "ml_non_eisenstein" [`kf:K ring`; `sp:num->bool`; th1])
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `w:int#int#int#int#int`; `3`; `kf:K ring`;
      `sp:num->bool`] ML_AUT_NE) THEN
    ASM_REWRITE_TAC[PRIME_3; ARITH_EQ] THEN
    REWRITE_TAC[ml_non_eisenstein] THEN DISCH_TAC THEN
    X_GEN_TAC `m0:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m0 * q:num`) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(l == 1) (mod m0) /\ (l == 1) (mod q)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(l == 1) (mod (m0 * q))` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~(ml_theta_int (kf:K ring) (ec_ap w) (INL l) =
        ring_of_num kf (l + 1))` THEN
    REWRITE_TAC[MLDICT_THETA_INT_INL] THEN
    ASM_SIMP_TAC[MGS3_QUAD_ONE; INTEGER_RING; INT_MUL_LID];
    ALL_TAC] THEN
  (* the twist, the subquotient, Shapiro's lemma, the dictionary *)
  MP_TAC(ISPECL [`q:num`; `kf:K ring`] MGS3_QUAD_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `kf:K ring`; pmk; `cuspidal_ind q (kf:K ring)`;
    `sa:((int^2->bool)->K)->bool`; `sb:((int^2->bool)->K)->bool`]
   MGS3_SQ_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   (list_mk_icomb "ml_coeff_eigen" [`n:num`; un; `q:num`; vm; ra;
                                    `sp:num->bool`; th1])
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`n:num`; un; `q:num`; `kf:K ring`; vm; ra; `mgs_quad q (kf:K ring)`;
      `sp:num->bool`; th1] ML_COEFF_TWIST) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MLDICT_THETA_INT_CARRIER]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MGS3_COEFF_EIGEN_EQ THEN
    EXISTS_TAC `ml_theta_int (kf:K ring) (ec_ap w)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    REWRITE_TAC[OUTL; MLDICT_THETA_INT_INL; RING_OF_INT_MUL;
                MGS3_QUAD_INT] THEN
    MATCH_MP_TAC MGS3_QUAD_SQUARE THEN REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:num`; un; `q:num`; `3`; `kf:K ring`; pmk;
    `cuspidal_ind q (kf:K ring)`; `sa:((int^2->bool)->K)->bool`;
    `sb:((int^2->bool)->K)->bool`; `sp:num->bool`; th1]
   MG_S_COEFF_SUBQUOTIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MLDICT_THETA_INT_CARRIER]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `q:num`; `kf:K ring`; `sp:num->bool`; th1]
    MLSHAP_COEFF_SHAPIRO_P1_TOP) THEN
  ASM_REWRITE_TAC[MLDICT_THETA_INT_CARRIER] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`3`; `n * q:num`; `sp:num->bool`; c1; `kf:K ring`]
    ML_AUT_DICT_DOWN) THEN
  ASM_REWRITE_TAC[PRIME_3]);;

(* ------------------------------------------------------------------------- *)
(* The twist of the 3-torsion representation by the quadratic character of   *)
(* the cyclotomic character modulo q: a residual representation over Z/3     *)
(* with trace eps(l) a_l(w) and determinant l at the Frobenius elements of   *)
(* the good primes l other than 3 and q.                                     *)
(* ------------------------------------------------------------------------- *)

let MGS3_TWIST_REP = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h q.
     mgs_lt_data k w rb psi iota N1 f1 N b h /\
     prime q /\ ~(q = 2) /\ ~(q = 3)
     ==> ?rt:(A->A)->int^2^2.
           residual_galois_rep (subfield_generated k {},k) I
             (integer_mod_ring 3) rt /\
           (!sg. sg IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                 ==> ring_matrix_trace (integer_mod_ring 3) (rt sg) =
                     ring_mul (integer_mod_ring 3)
                       (mgs_quad q (integer_mod_ring 3)
                          (cyclotomic_character k q sg))
                       (ring_matrix_trace (integer_mod_ring 3) (rb sg))) /\
           (!l v m sg.
               prime l /\ ~(l = 3) /\ ~(l = q) /\ ec_good_prime_for w l /\
               valuation_lies_over k (v,m) l /\
               is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
               ==> ring_matrix_trace (integer_mod_ring 3) (rt sg) =
                   ring_of_int (integer_mod_ring 3)
                     (mgs_quad q integer_ring
                        (ring_of_num (integer_mod_ring q) l) * ec_ap w l) /\
                   ring_matrix_det (integer_mod_ring 3) (rt sg) =
                   ring_of_num (integer_mod_ring 3) l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> let d = mgs3_data th in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i d))
     ["qb",0; "res",4; "detc",6; "trb",7]) THEN
  USE_THEN "res" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `integer_mod_ring 3`]
    MGS3_QUAD_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring 3`; `{ring_0 (integer_mod_ring 3)}`;
    `rb:(A->A)->int^2^2`;
    `\sg:A->A. mgs_quad q (integer_mod_ring 3)
                 (cyclotomic_character (k:A ring) q sg)`]
   GALOIS_REP_ADIC_TWIST_CHARPOLY_2) THEN
  ASM_REWRITE_TAC[GALOIS_REP_ADIC_ZERO_IDEAL] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rt:(A->A)->int^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "tw")) THEN
  ASM_REWRITE_TAC[residual_galois_rep] THEN CONJ_TAC THENL
   [X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
    mgs3_use "tw" (SPEC `sg:A->A`) (ASM_REWRITE_TAC[]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MGS3_FROBENIUS_IN_GALOIS) THEN
  mgs3_use "tw" (SPEC `sg:A->A`) (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
  mgs3_use "trb" (SPECL [`l:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`])
    (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN SUBST1_TAC THEN
  mgs3_use "detc" (SPEC `sg:A->A`) (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `integer_mod_ring 3`]
    MG_S_EPS_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`l:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `3`; `l:num`; `v:A->bool`; `m:A->bool`;
                 `sg:A->A`] MGS3_CYCLOTOMIC_FROBENIUS) THEN
  ASM_REWRITE_TAC[PRIME_3] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_OF_INT_MUL; MGS3_QUAD_INT];
    DISJ_CASES_THEN SUBST1_TAC
     (ISPECL [`q:num`; `integer_mod_ring 3`;
              `ring_of_num (integer_mod_ring q) l`] MGS3_QUAD_VALUES) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[INT_MUL_LID; INT_REM_REM]]);;

(* ========================================================================= *)
(* THE THEOREM.                                                              *)
(* ========================================================================= *)

let MG_S_EXCL_3 = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h q os (kf:K ring) pl.
     mgs_lt_data k w rb psi iota N1 f1 N b h /\ prime q /\ ~(q = 2) /\
     ~(q = 3) /\ q divides N /\
     mgs_res_ring os kf pl /\ ring_char kf = 3 /\
     (!x. iota x IN os /\ pl(iota x) = ring_of_int kf (lt_red x))
     ==> ~(mgs_line_reduction_tw q os kf pl (mgs_w1 q N1 f1))`,
 (let data = [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
              `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`;
              `N1:num`; `f1:complex->complex`; `N:num`; `b:num->int#int`;
              `h:complex->complex`]
  and c1 =
   `\l. mgs_quad q integer_ring (ring_of_num (integer_mod_ring q) l) *
        ec_ap w l`
  and sx = `q INSERT {l:num | ~ec_good_prime_for w l \/ l = 3}`
  and gg = `galois_group(subfield_generated (k:A ring) {},k) I` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[mgs_line_reduction_tw] THEN
  DISCH_THEN(X_CHOOSE_THEN `sa:((int^2->bool)->K)->bool`
   (X_CHOOSE_THEN `sb:((int^2->bool)->K)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
         (LABEL_TAC "red"))))))) THEN
  FIRST_ASSUM(fun th -> let d = mgs3_data th in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i d))
     ["qb",0; "disc",1; "semi",2; "irr",3; "nnz",17]) THEN
  FIRST_ASSUM(ASSUME_TAC o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [mgs_res_ring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL (data @ [`q:num`]) MGS3_LEVEL) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = N DIV q EXP 2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o SYM))) THEN
  ABBREV_TAC
   `sp0 = {l | prime l /\ (l divides 6 * N \/ ~ec_good_prime_for w l)}` THEN
  SUBGOAL_THEN `FINITE(sp0:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "sp0" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{d:num | d divides 6 * N} UNION
      {l | ~ec_good_prime_for w l \/ l = 3}` THEN
    REWRITE_TAC[FINITE_UNION] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN
      ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ];
      MATCH_MP_TAC MLDICT_FINITE_BAD_PRIMES THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!l. prime l /\ l divides n * q ==> l IN (sp0:num->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN EXPAND_TAC "sp0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISJ1_TAC] THEN
    SUBGOAL_THEN `N = (n * q) * q` SUBST1_TAC THENL
     [UNDISCH_TAC `n * q EXP 2 = N` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EXP_2; MULT_ASSOC];
      ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_LMUL THEN MATCH_MP_TAC DIVIDES_RMUL THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* (1) Lemma AN: the system of the curve for the twisted action *)
  USE_THEN "red" (fun th ->
    MP_TAC(ISPECL (data @ [`q:num`; `os:complex->bool`; `kf:K ring`;
                           `pl:complex->K`; rand(rator(concl th));
                           rand(concl th)]) MGS3_AN_REDUCTION)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  (* (2) the eigenform with the twisted eigenvalues *)
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `q:num`; `n:num`; `sp0:num->bool`;
    `kf:K ring`; `sa:((int^2->bool)->K)->bool`;
    `sb:((int^2->bool)->K)->bool`] MGS3_TWIST_MODULAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* (3) the twisted representation and its trace on inertia at q *)
  MP_TAC(ISPECL (data @ [`q:num`]) MGS3_TWIST_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rt:(A->A)->int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rtt")
     (LABEL_TAC "rtf")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `3`; `n * q:num`; `sp0:num->bool`; c1;
    `rt:(A->A)->int^2^2`; sx; `q:num`] MG_S_RES_MODULAR_INERTIA_TRACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRIME_3; MULT_EQ_0; FINITE_INSERT] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MLDICT_FINITE_BAD_PRIMES THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
      REWRITE_TAC[IN_INSERT; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
      USE_THEN "rtf" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[DIVIDES_REFL];
      MP_TAC(SPECL [`q:num`; `n:num`; `q:num`] DIVIDES_RMUL2_EQ) THEN
      ASM_REWRITE_TAC[EXP_2]];
    DISCH_THEN(LABEL_TAC "in2")] THEN
  (* (4) an element of inertia at q where the quadratic character is -1 *)
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `integer_mod_ring 3`]
    MG_S_EPS_GALOIS) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_3] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
   (X_CHOOSE_THEN `sg:A->A` STRIP_ASSUME_TAC)) o CONJUNCT2) THEN
  MP_TAC(ISPECL (data @ [`q:num`]) MG_S_INERTIA_Q) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `sg:A->A`] o
    CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN (mk_comb(mk_comb(
    `(IN):(A->A)->((A->A)->bool)->bool`,`sg:A->A`),
    mk_comb(`group_carrier:((A->A)group)->(A->A)->bool`,gg)))
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(sg:A->A) IN group_carrier
        (inertia_group (subfield_generated (k:A ring) {},k) I
          (subring_generated k v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  mgs3_use "in2" (SPECL [`v:A->bool`; `m:A->bool`; `sg:A->A`])
    (ASM_REWRITE_TAC[]) THEN
  mgs3_use "rtt" (SPEC `sg:A->A`) (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN CONV_TAC INT_REDUCE_CONV));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_s_excl3_saved_interface;;
type_invention_error := mg_s_excl3_saved_invention;;
