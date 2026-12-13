(* ========================================================================= *)
(* The genus formula of X_1(M), M >= 5, over an algebraically closed field   *)
(* k of characteristic 0: with F the q-expansion function field of           *)
(* Gamma_1(M) over k,                                                        *)
(*                                                                           *)
(*     12 g(F) + 6 c = d + 12,                                               *)
(*                                                                           *)
(* d the index of +-Gamma_1(M) in SL2(Z) and c the number of double cosets   *)
(* Gamma_1(M) x <+-T> (the cusps).                                           *)
(*                                                                           *)
(*   CURVE_DEGREE_ADD_TWO_LE_GENUS_ADD_FIBRES   the Hurwitz bound for a      *)
(*       function x on a curve and a constant c <> 0: [l : k(x)] + 2 is at   *)
(*       most 2 g plus the numbers of zeros of x, of zeros of x - c and of   *)
(*       poles of x (CURVE_SUM_ORD_SUB_ONE_LE of FLT/curvehurwitz.ml with    *)
(*       the fibre sums of FLT/curvezeros.ml).                               *)
(*   TWO_MUL_GENUS_ADD_CARD_FIBRES_EQ_FINRANK_ADD_TWO_OF_GAMMA1_LE   for a   *)
(*       group G that contains Gamma_1(M), over an algebraic closure of the  *)
(*       rationals: 2 g + (poles of j) + (zeros of j) + (zeros of j - 1728)  *)
(*       = [F_G : k(j)] + 2: the Hurwitz bound against the bound of the      *)
(*       other direction.                                                    *)
(*   TWELVE_MUL_GENUS_LBC_GAMMA1   the genus formula over an algebraic       *)
(*       closure of the rationals: every zero of j has order 3 and every     *)
(*       zero of j - 1728 order 2, so they number d/3 and d/2; the poles of  *)
(*       j are counted by the double cosets; d is the index.                 *)
(*   GENUS_QEXP_FIELD_BASE_CHANGE   the genus of the q-expansion field of G  *)
(*       does not change along a homomorphism of algebraically closed        *)
(*       fields of characteristic 0 (CURVE_BASE_CHANGE_GENUS_EQ).            *)
(*   TWELVE_MUL_GENUS_LBC_GAMMA1_OF_ALGCLOSED   the genus formula over every *)
(*       algebraically closed field of characteristic 0.                     *)
(* ========================================================================= *)

let mg_ig_genus_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_ord32.ml";;
needs "FLT/mg_ig_cusps.ml";;

let mg_ig_genus_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Hurwitz bound with three fibres. The proof is that of the local       *)
(* lemma of X0_FULL_GENUS_GE_FORMULA_OF_PLACES                               *)
(* (FLT/modcurve_x0genuslb.ml).                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_DEGREE_ADD_TWO_LE_GENUS_ADD_FIBRES = prove
 (`!k l (h:A->B) x c s0 s1 si.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        (!w. w IN s0 <=> curve_place (k,l) h w /\ &0 < curve_ord l w x) /\
        (!w. w IN s1 <=>
             curve_place (k,l) h w /\
             &0 < curve_ord l w (ring_sub l x (h c))) /\
        (!w. w IN si <=> curve_place (k,l) h w /\ curve_ord l w x < &0)
        ==> FINITE s0 /\ FINITE s1 /\ FINITE si /\
            extension_degree
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
             I + 2 <=
            2 * curve_genus (k,l) h + CARD s0 + CARD s1 + CARD si`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  SUBGOAL_THEN `DISJOINT (s0:(B->bool)->bool) s1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                   `c:A`] CURVE_ORD_POS_CONST) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `ring_0 k:A`]
    CURVE_ZEROS_SUM_ALGCLOSED) THEN
  ASM_SIMP_TAC[RING_0; RING_HOMOMORPHISM_0; RING_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `t0:(B->bool)->bool = s0` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `c:A`]
    CURVE_ZEROS_SUM_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `t1:(B->bool)->bool = s1` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_POLES_SUM_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ti:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ti:(B->bool)->bool = si` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                 `(s0:(B->bool)->bool) UNION s1`;
                 `\w:B->bool. if w IN s0 then ring_0 k else c:A`;
                 `si:(B->bool)->bool`] CURVE_SUM_ORD_SUB_ONE_LE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_UNION; IN_UNION] THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN X_GEN_TAC `w:B->bool` THEN
    BETA_TAC THEN TRY COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_SUB_RZERO] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  BETA_TAC THEN
  SIMP_TAC[ISUM_UNION; ASSUME `FINITE(s0:(B->bool)->bool)`;
           ASSUME `FINITE(s1:(B->bool)->bool)`;
           ASSUME `DISJOINT (s0:(B->bool)->bool) s1`] THEN
  SUBGOAL_THEN
   `isum s0 (\w. curve_ord l w
                  (ring_sub l x (h(if w IN s0 then ring_0 k else c))) - &1) =
    isum s0 (\w. curve_ord l w x - &1) /\
    isum s1 (\w. curve_ord l w
                  (ring_sub l x (h(if w IN s0 then ring_0 k else c))) - &1) =
    isum s1 (\w. curve_ord l w (ring_sub l x ((h:A->B) c)) - &1)`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THEN
    ASM_SMT_TAC[IN_DISJOINT];
    ALL_TAC] THEN
  SIMP_TAC[ISUM_SUB; ISUM_CONST; INT_MUL_RID;
           ASSUME `FINITE(s0:(B->bool)->bool)`;
           ASSUME `FINITE(s1:(B->bool)->bool)`;
           ASSUME `FINITE(si:(B->bool)->bool)`] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The three fibres of j for a group above Gamma_1(M).                       *)
(* ------------------------------------------------------------------------- *)

let TWO_MUL_GENUS_ADD_CARD_FIBRES_EQ_FINRANK_ADD_TWO_OF_GAMMA1_LE =
 prove
 (`!(k:B ring) (h:real->B) M G.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     G subgroup_of modular_group /\ congruence_subgroup_1 M SUBSET G
     ==> let fb = laurent_base_change (rational_field,k) h
                   (qexp_function_field_c rational_field G)
         and jq = modular_jq k in
         let j1 = ring_sub (laurent_field k) jq
                    (ring_of_num (laurent_field k) 1728) in
         jq IN ring_carrier fb
         ==> FINITE {w | curve_place (k,fb) (laurent_const k) w /\
                         curve_ord fb w jq < &0} /\
             FINITE {w | curve_place (k,fb) (laurent_const k) w /\
                         &0 < curve_ord fb w jq} /\
             FINITE {w | curve_place (k,fb) (laurent_const k) w /\
                         &0 < curve_ord fb w j1} /\
             2 * curve_genus (k,fb) (laurent_const k) +
             CARD {w | curve_place (k,fb) (laurent_const k) w /\
                       curve_ord fb w jq < &0} +
             CARD {w | curve_place (k,fb) (laurent_const k) w /\
                       &0 < curve_ord fb w jq} +
             CARD {w | curve_place (k,fb) (laurent_const k) w /\
                       &0 < curve_ord fb w j1} =
             extension_degree
              (subfield_generated fb
                 (jq INSERT IMAGE (laurent_const k) (ring_carrier k)),fb) I +
             2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k:B ring) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_CHAR_OF_RATIONAL_HOMOMORPHISM THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `G:mat2->bool`] GAMMA1_SUPERGROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `G:mat2->bool`] QEXP_FIELD_CURVE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `G:mat2->bool`]
    TWO_MUL_GENUS_ADD_CARD_FIBRES_LE_FINRANK_ADD_TWO_OF_GAMMA1_LE) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
   `a <= b ==> b <= a ==> a = b`)) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `laurent_const (k:B ring)`; `modular_jq (k:B ring)`;
    `ring_of_num (k:B ring) 1728`;
    `{w | curve_place (k,qexp_function_field_c (k:B ring) G)
                      (laurent_const k) w /\
          &0 < curve_ord (qexp_function_field_c k G) w (modular_jq k)}`;
    `{w | curve_place (k,qexp_function_field_c (k:B ring) G)
                      (laurent_const k) w /\
          &0 < curve_ord (qexp_function_field_c k G) w
                 (ring_sub (laurent_field k) (modular_jq k)
                    (ring_of_num (laurent_field k) 1728))}`;
    `{w | curve_place (k,qexp_function_field_c (k:B ring) G)
                      (laurent_const k) w /\
          curve_ord (qexp_function_field_c k G) w (modular_jq k) < &0}`]
   CURVE_DEGREE_ADD_TWO_LE_GENUS_ADD_FIBRES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM; IN_ELIM_THM] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_char (k:B ring) = 0` THEN
      REWRITE_TAC[RING_CHAR_EQ_0] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC NUM_REDUCE_CONV;
      MP_TAC(ISPEC `k:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `1728` o
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o CONJUNCT1) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ring_sub; QEXP_FUNCTION_FIELD_C;
                  CONJUNCT2 SUBFIELD_GENERATED]];
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* If every zero of x - a has the same order e, the zeros number [l : k(x)]  *)
(* / e.                                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_ZEROS_CARD_OF_CONSTANT_ORD = prove
 (`!k l (h:A->B) x a e.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        a IN ring_carrier k /\
        (!w. curve_place (k,l) h w /\
             &0 < curve_ord l w (ring_sub l x (h a))
             ==> curve_ord l w (ring_sub l x (h a)) = &e)
        ==> FINITE {w | curve_place (k,l) h w /\
                        &0 < curve_ord l w (ring_sub l x (h a))} /\
            e * CARD {w | curve_place (k,l) h w /\
                          &0 < curve_ord l w (ring_sub l x (h a))} =
            extension_degree
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`]
    CURVE_ZEROS_SUM_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{w | curve_place (k,l) (h:A->B) w /\
         &0 < curve_ord l w (ring_sub l x (h a))} = s`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  TRANS_TAC EQ_TRANS `isum (s:(B->bool)->bool) (\w. &e)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ISUM_CONST] THEN INT_ARITH_TAC;
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

(* The genus formula over an algebraic closure of the rationals.             *)
(* ------------------------------------------------------------------------- *)

let TWELVE_MUL_GENUS_LBC_GAMMA1 = prove
 (`!(k:B ring) (h:real->B) M.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ 5 <= M
     ==> 12 * curve_genus
                (k,laurent_base_change (rational_field,k) h
                     (qexp_function_field_c rational_field
                      (congruence_subgroup_1 M)))
                (laurent_const k) +
         6 * CARD {group_setmul modular_group
                     (right_coset modular_group (congruence_subgroup_1 M) x)
                     {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                              y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
                   x IN group_carrier modular_group} =
         CARD
             (group_cosets modular_group
              {x | x IN congruence_subgroup_1 M \/
               mat2_neg x IN congruence_subgroup_1 M}) + 12`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k:B ring) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_CHAR_OF_RATIONAL_HOMOMORPHISM THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `congruence_subgroup_1 M`] GAMMA1_SUPERGROUP_FACTS)
  THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_CURVE_SETTING) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `congruence_subgroup_1 M`]
    TWO_MUL_GENUS_ADD_CARD_FIBRES_EQ_FINRANK_ADD_TWO_OF_GAMMA1_LE) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    FINRANK_ADJOIN_JQ_LBC_GAMMA1_EQ_INDEX) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    NATCARD_PLACE_ORD_NEG_LBC_GAMMA1) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    ORD_EQ_THREE_TWO_LBC_GAMMA1) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `5 <= M` THEN ARITH_TAC; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `laurent_const (k:B ring)`; `modular_jq (k:B ring)`;
    `ring_0 (k:B ring)`; `3`] CURVE_ZEROS_CARD_OF_CONSTANT_ORD) THEN
  ASM_SIMP_TAC[QEXP_FIELD_JQ_SUB_CONST; RING_0] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `laurent_const (k:B ring)`; `modular_jq (k:B ring)`;
    `ring_of_num (k:B ring) 1728`; `2`]
   CURVE_ZEROS_CARD_OF_CONSTANT_ORD) THEN
  ASM_SIMP_TAC[QEXP_FIELD_JQ_SUB_CONST; RING_OF_NUM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The genus of a q-expansion field does not depend on the algebraically     *)
(* closed field of constants, in characteristic 0.                           *)
(* ------------------------------------------------------------------------- *)

let GENUS_QEXP_FIELD_BASE_CHANGE = prove
 (`!(k:A ring) (k':B ring) (io:A->B) G.
        algebraically_closed_field k /\ algebraically_closed_field k' /\
        ring_char k = 0 /\ ring_homomorphism (k,k') io /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G
        ==> curve_genus (k',qexp_function_field_c k' G) (laurent_const k') =
            curve_genus (k,qexp_function_field_c k G) (laurent_const k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (k':B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k':B ring) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_CHAR_EQ_0_FIELD_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `io:A->B`] THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`] QEXP_FIELD_CURVE_SETTING) THEN
  MP_TAC(ISPECL [`k':B ring`; `G:mat2->bool`] QEXP_FIELD_CURVE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (k:A ring,k':B ring) io` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `io:A->B`; `G:mat2->bool`]
    QEXP_FUNCTION_FIELD_C_LAURENT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun bc ->
    MATCH_MP_TAC CURVE_BASE_CHANGE_GENUS_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`io:A->B`; `laurent_coeffmap (k:A ring,k':B ring) io`] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[bc; laurent_base_change] THEN
      MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      REWRITE_TAC[SUBSET_UNION] THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC FIELD_EXTENSION_FROM_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[field_extension; LAURENT_FIELD] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[LAURENT_FIELD; FIELD_IMP_NONTRIVIAL_RING;
                   RING_HOMOMORPHISM_LAURENT_COEFFMAP];
      EXISTS_TAC `modular_jq (k:A ring)` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `modular_jq (k':B ring)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[bc; laurent_base_change; SUBFIELD_GENERATED_IDEMPOT]]));;

(* ------------------------------------------------------------------------- *)
(* The genus formula over every algebraically closed field of                *)
(* characteristic 0.                                                         *)
(* ------------------------------------------------------------------------- *)

let TWELVE_MUL_GENUS_LBC_GAMMA1_OF_ALGCLOSED = prove
 (`!(k:B ring) (h:real->B) M.
     algebraically_closed_field k /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\ 5 <= M
     ==> 12 * curve_genus
                (k,laurent_base_change (rational_field,k) h
                     (qexp_function_field_c rational_field
                      (congruence_subgroup_1 M)))
                (laurent_const k) +
         6 * CARD {group_setmul modular_group
                     (right_coset modular_group (congruence_subgroup_1 M) x)
                     {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                              y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
                   x IN group_carrier modular_group} =
         CARD
             (group_cosets modular_group
              {x | x IN congruence_subgroup_1 M \/
               mat2_neg x IN congruence_subgroup_1 M}) + 12`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  MP_TAC(ISPEC `rational_field` EXISTS_ALGEBRAIC_CLOSURE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; algebraic_closure;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:(real#num)ring`; `j:real->real#num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field (c:(real#num)ring) /\
    ring_homomorphism (rational_field,c) (j:real->real#num)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rational_field`; `c:(real#num)ring`; `k:B ring`;
    `j:real->real#num`; `h:real->B`]
   ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `io:real#num->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:(real#num)ring`; `j:real->real#num`; `M:num`]
    TWELVE_MUL_GENUS_LBC_GAMMA1) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GENUS_QEXP_FIELD_BASE_CHANGE THEN
  EXISTS_TAC `io:real#num->B` THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_CHAR_OF_RATIONAL_HOMOMORPHISM THEN
    EXISTS_TAC `j:real->real#num` THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`M:num`; `congruence_subgroup_1 M`] GAMMA1_SUPERGROUP_FACTS)
    THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL]]);;

the_interface := mg_ig_genus_saved_interface;;
type_invention_error := mg_ig_genus_saved_tie;;
