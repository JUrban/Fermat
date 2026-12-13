(* ========================================================================= *)
(* The field F' of Gamma_1(M) INTER Gamma_0(M q) over the field F of X_1(M)  *)
(* along the inclusion, for a base (k,w) at q with q exactly once in M: the  *)
(* setting of the norm from F' to F at the Gauss rings.                      *)
(*                                                                           *)
(* G6T_NORM_SETTING: with v = the Gauss ring of F, p = the constant q and    *)
(* w1 = the Gauss ring of F', the antecedents of the theorems on the norm at *)
(* a split place (FLT/mg_valnorm_split.ml, mg_valnorm_integral.ml,           *)
(* mg_valnorm_residues.ml) hold for the inclusion I : F -> F': the extension *)
(* is finite, v is a DVR (QEXP_FUNCTION_FIELD_C_GAUSS_RING_DVR), its         *)
(* integral closure in F' is finite over it (characteristic 0), the nonunits *)
(* of v are p v, w1 lies over v (G6T_GAUSS_ALPHA) and is split               *)
(* (G6T_ALPHA_SPLIT).                                                        *)
(*                                                                           *)
(* The ring operations of F and F' are those of k((t)) (G6T_FIELD_OPS); the  *)
(* statements are written with the operations of laurent_field k.            *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_g6_tq_normbase_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_valnorm_residues.ml";;
needs "FLT/mg_g6_tq_vert.ml";;
needs "FLT/mg_g6_tq_alpha.ml";;
needs "FLT/mg_g6_gauss_dgb1.ml";;
needs "FLT/mg_ops_inputs.ml";;
needs "FLT/curvefundid.ml";;
type_invention_error := mg_g6_tq_normbase_saved_tie;;

let mg_g6_tq_normbase_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* In the proofs f1, f2 abbreviate the two fields, w0, wa their Gauss rings  *)
(* and pq the constant q. The type of the elements of k((t)) is abbreviated  *)
(* for the quotations of this file (the abbreviation is removed at the end). *)
new_type_abbrev("g6nser",`:((1->num)->A)#((1->num)->A)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The setting: the antecedents of the theorems on the norm at a split place *)
(* at (I, F, F', the Gauss ring of F, the constant q, the Gauss ring of F'). *)
(* ------------------------------------------------------------------------- *)

let G6T_NORM_SETTING = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) M q.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q
     ==> let f1 = qexp_function_field_c k (congruence_subgroup_1 M)
         and f2 =
             qexp_function_field_c k
                 (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))
         and pq = laurent_const k (ring_of_num k q) in
         let w0 = laurent_gauss_ring (k,w) f1
         and wa = laurent_gauss_ring (k,w) f2 in
         finite_extension (f1,f2) I /\
         valuation_subring f1 w0 /\
         DVR (subring_generated f1 w0) /\
         finite_algebra
          (subring_generated f1 w0,
           subring_generated f2
            {y | integral_element (subring_generated f1 w0,f2) I y}) I /\
         pq IN w0 /\
         ~(ring_inv f1 pq IN w0) /\
         (!c. c IN w0 /\ ~(ring_inv f1 c IN w0)
              ==> ?d. d IN w0 /\ c = ring_mul (laurent_field k) pq d) /\
         valuation_subring f2 wa /\
         (!c. c IN ring_carrier f1 ==> (c IN wa <=> c IN w0)) /\
         (!z. z IN wa
              ==> ?z0 z1. z0 IN w0 /\ z1 IN wa /\
                          z = ring_add (laurent_field k) z0
                               (ring_mul (laurent_field k) pq z1))`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hh m0 pq qm q2 n5" THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "qb" (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [gauss_q_base]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
   [gauss_base]) THEN
  MP_TAC(ISPECL [`k:A ring`; `congruence_subgroup_1 M`]
         QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION)
  THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `f1 =
      qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)` THEN
  ABBREV_TAC
   `f2 =
       qexp_function_field_c (k:A ring)
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`
  THEN
  MP_TAC(ISPECL [`k:A ring`; `congruence_subgroup_1 M`] G6T_FIELD_OPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `finite_extension ((f1:g6nser ring),f2) I` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["f1"; "f2"] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_FINITE_INCLUSION THEN
    MAP_EVERY EXISTS_TAC [`h:real->A`; `M:num`; `M * q:num`] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 GAMMAN_SUBSET_GAMMA1; GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0;
                 MULT_EQ_0; IN_INTER; GSYM MAT2_TPOW_1;
                 CONGRUENCE_SUBGROUP_1_TRANSLATION;
                 CONGRUENCE_SUBGROUP_0_TRANSLATION; INTER_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)`]
                 G6T_GV) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M`] G6T_GV) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M`; `ring_of_num (k:A ring) q`]
                 G6T_CONST_GAUSS) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `ring_of_num (k:A ring) q`;
                 `congruence_subgroup_1 M`]
                 QEXP_FUNCTION_FIELD_C_GAUSS_RING_DVR) THEN
  ASM_SIMP_TAC[GAMMA1_SUBSET_SL2Z;
    SET_RULE `!s t u:mat2->bool. s SUBSET t ==> (s INTER u) SUBSET t`] THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (k:A ring,w) f1` THEN
  ABBREV_TAC `wa = laurent_gauss_ring (k:A ring,w) f2` THEN
  ABBREV_TAC `pq = laurent_const (k:A ring) (ring_of_num k q)` THEN
  DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pnu")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "nu0" o SYM o CONJUNCT1)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `field_extension (k:A ring,f1) (laurent_const k)` THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(pq = ring_0 (laurent_field (k:A ring)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `f1:g6nser ring`; `laurent_const (k:A ring)`;
                   `ring_of_num (k:A ring) q`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_CHAR_EQ_0) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv (f1:g6nser ring) pq IN w0)` ASSUME_TAC THENL
   [USE_THEN "pnu" MP_TAC THEN
    REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_CLOSURE_FINITE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `f1:g6nser ring`; `laurent_const (k:A ring)`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 FIELD_IMP_NONTRIVIAL_RING];
    X_GEN_TAC `c:g6nser` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:g6nser) IN valuation_nonunits f1 w0` MP_TAC THENL
     [REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "nu0" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    X_GEN_TAC `c:g6nser` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `M:num`; `q:num`;
                   `c:g6nser`] G6T_GAUSS_ALPHA) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:g6nser` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`;
                   `pr:A->C`; `M:num`; `q:num`;
                   `z:g6nser`] G6T_ALPHA_SPLIT) THEN
    ASM_REWRITE_TAC[]]);;

remove_type_abbrev "g6nser";;
the_interface := mg_g6_tq_normbase_saved_interface;;
type_invention_error := mg_g6_tq_normbase_saved_tie;;
