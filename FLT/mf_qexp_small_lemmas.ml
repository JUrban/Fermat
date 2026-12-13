(* ========================================================================= *)
(* Small lemmas for q-expansions of modular forms.                           *)
(*                                                                           *)
(*   UHP_VSUM_SPAN_TRANS, FBASIS_SUBSET_OF_SPANNING  spans of functions on   *)
(*       the upper half plane are transitive, and a finite spanning subset   *)
(*       of a set of functions contains a basis of it;                       *)
(*   SUBFIELD_COMPLEX_INTEGER_IN, SUBFIELD_COMPLEX_FIXED_BY_AUTOMORPHISMS    *)
(*       a subfield of the complex numbers holds the integers, and it holds  *)
(*       every number that is fixed by all automorphisms of the complex      *)
(*       field that fix the subfield;                                        *)
(*   QCOEFF_ZERO_FUNCTION  the q-coefficients of the zero function;          *)
(*   E4E6_EIS_BOUND, EISNORM_4_6_JINV_IDENTITIES, EISNORM_4_6_POW_JINV_DELTA *)
(*       E4^3 = j Delta and E6^2 = (j - 1728) Delta, with points where E4,   *)
(*       E6, j and j - 1728 do not vanish and lower bounds for E4 and E6     *)
(*       near infinity;                                                      *)
(*   GAMMA1_WEIGHT3_EISENSTEIN_ANCHOR  for 3 <= N a modular form of weight 3 *)
(*       on Gamma_1(N) with integer q-coefficients that begin 0, 1.          *)
(* ========================================================================= *)

let mf_qexp_small_lemmas_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mf_leancore.ml";;
type_invention_error := false;;
needs "FLT/modcurve_qparam.ml";;
type_invention_error := false;;
needs "FLT/algclosedautomorphism.ml";;
type_invention_error := false;;
needs "FLT/mf_etaunit.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma1eisint.ml";;

let mf_qexp_small_lemmas_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Spans of functions on the upper half plane: transitivity, and a basis     *)
(* inside a finite spanning set.                                             *)
(* ------------------------------------------------------------------------- *)

let UHP_VSUM_SPAN_TRANS = prove
   (`!(A:(complex->complex)->bool) (U:(complex->complex)->bool)
      (f:complex->complex) (c:(complex->complex)->complex).
       FINITE A /\ FINITE U /\
       (!a. a IN A ==> ?d. !z. z IN upper_halfplane
        ==> a z = vsum U (\b. d b * b z)) /\
       (!z. z IN upper_halfplane ==> f z = vsum A (\a. c a * a z))
       ==> ?d. !z. z IN upper_halfplane ==> f z = vsum U (\b. d b * b z)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "aT") (LABEL_TAC "fc")))) THEN
    MP_TAC(ISPECL
     [`{f:complex->complex | ?c. !z. z IN upper_halfplane
                                     ==> f z = vsum U (\b. c b * b z)}`;
      `A:(complex->complex)->bool`; `c:(complex->complex)->complex`]
     FSPACE_VSUM_SET) THEN
    ASM_SIMP_TAC[FSPACE_FSPAN] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN USE_THEN "aT" ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
 DISCH_THEN(X_CHOOSE_THEN `d:(complex->complex)->complex` (LABEL_TAC "dd"))
   THEN
    EXISTS_TAC `d:(complex->complex)->complex` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "fc" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `z:complex IN upper_halfplane`)]) THEN
  USE_THEN "dd"
  (fun th -> MP_TAC(MATCH_MP th (ASSUME `z:complex IN upper_halfplane`)))
    THEN
    REWRITE_TAC[]);;

let FBASIS_SUBSET_OF_SPANNING = prove
   (`!(S:(complex->complex)->bool) (U:(complex->complex)->bool).
       FINITE U /\ U SUBSET S /\
       (!f. f IN S ==> ?c. !z. z IN upper_halfplane
        ==> f z = vsum U (\b. c b * b z))
       ==> ?B. B SUBSET U /\ fbasis S B`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "sp"))) THEN
    MP_TAC(ISPEC `\n. ?B. B SUBSET U /\ findep B /\ CARD B = n` num_MAX) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [EXISTS_TAC `0` THEN EXISTS_TAC `{}:(complex->complex)->bool` THEN
        REWRITE_TAC[EMPTY_SUBSET; CARD_CLAUSES; findep; FINITE_EMPTY;
                    NOT_IN_EMPTY];
        EXISTS_TAC `CARD(U:(complex->complex)->bool)` THEN
        ASM_MESON_TAC[CARD_SUBSET]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `B:(complex->complex)->bool` STRIP_ASSUME_TAC)
      (LABEL_TAC "max"))) THEN
    SUBGOAL_THEN `FINITE(B:(complex->complex)->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[findep]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t IN U
          ==> ?c. !z. z IN upper_halfplane ==> (t:complex->complex) z =
                                   vsum B (\b. c b * b z)`
     (LABEL_TAC "tB") THENL
     [X_GEN_TAC `t:complex->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      SUBGOAL_THEN `~((t:complex->complex) IN B)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL [`B:(complex->complex)->bool`; `t:complex->complex`]
               VSUM_SPAN_MEMBER) THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
    REMOVE_THEN "max" (MP_TAC o SPEC `CARD((t:complex->complex) INSERT B)`)
      THEN
      REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
       [EXISTS_TAC `(t:complex->complex) INSERT B` THEN
        ASM_REWRITE_TAC[INSERT_SUBSET] THEN
        MATCH_MP_TAC FINDEP_INSERT_OUTSIDE_SPAN THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[CARD_CLAUSES] THEN ARITH_TAC];
      ALL_TAC] THEN
    EXISTS_TAC `B:(complex->complex)->bool` THEN ASM_REWRITE_TAC[fbasis] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "sp" (fun th -> MP_TAC(MP (SPEC `f:complex->complex` th)
      (ASSUME `(f:complex->complex) IN S`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(complex->complex)->complex` ASSUME_TAC) THEN
    MATCH_MP_TAC UHP_VSUM_SPAN_TRANS THEN
    MAP_EVERY EXISTS_TAC [`U:(complex->complex)->bool`;
                          `c:(complex->complex)->complex`] THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Subfields of the complex numbers: they hold the integers, and a number    *)
(* fixed by every automorphism of the complex field that fixes a subfield    *)
(* lies in it.                                                               *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_COMPLEX_INTEGER_IN = prove
 (`!K x. K subfield_of complex_ring /\ integer x ==> Cx x IN K`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP LIQ_CSUBFIELD)
    MP_TAC) THEN
  SUBGOAL_THEN `!n. Cx(&n) IN K` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_CASES] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CX_NEG]);;

let SUBFIELD_COMPLEX_FIXED_BY_AUTOMORPHISMS = prove
 (`!(K:complex->bool) (c:complex).
        K subfield_of complex_ring /\
        (!sg. ring_automorphism complex_ring sg /\ (!x. x IN K ==> sg x = x)
              ==> sg c = c)
        ==> c IN K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p <=> ~ ~ p`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated complex_ring (K:complex->bool)`;
                 `complex_ring`; `\x:complex. x`; `c:complex`]
    ALGCLOSED_EXISTS_AUTOMORPHISM_MOVES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  ASM_SIMP_TAC[field_extension; ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
               RING_CHAR_SUBRING_GENERATED; RING_CHAR_COMPLEX_RING;
               RING_MONOMORPHISM_INCLUSION; CARRIER_SUBRING_GENERATED_SUBRING;
               FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
               IMAGE_ID; ETA_AX] THEN
  ASM_MESON_TAC[subfield_of]);;

(* ------------------------------------------------------------------------- *)
(* The q-coefficients of the zero function.                                  *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_ZERO_FUNCTION = prove
 (`!h. &0 < h ==> qcoefficient h (\z. Cx(&0)) = \n. Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0]);;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein series of weights 4 and 6 against j and Delta.             *)
(* ------------------------------------------------------------------------- *)

let E4E6_EIS_BOUND = prove
 (`?c. &0 < c /\
       !z. c <= Im z
           ==> &1 / &2 <= norm(eisenstein_e 4 z) /\
               &1 / &2 <= norm(eisenstein_e 6 z)`,
  SUBGOAL_THEN
   `!k. 4 <= k /\ EVEN k
        ==> ?c. &0 < c /\
                !z. c <= Im z
                    ==>
                    norm(eisenstein_e k z -
                         qcoefficient (&1) (eisenstein_e k) 0) <
                        &1 / &2`
  ASSUME_TAC THENL
  [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
   MP_TAC(ISPECL
          [`&1:real`; `eisenstein_e k`; `qcoefficient (&1) (eisenstein_e k)`]
     QEXPANSION_LIMIT) THEN
   ANTS_TAC THENL
   [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:num`; `eisenstein_e k`]
     MODULAR_FORM_LEVEL_ONE_QEXPANSION) THEN
    ASM_SIMP_TAC[EISNORM_MODULAR_FORM];
    DISCH_THEN(MP_TAC o SPEC `&1 / &2:real`) THEN REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]];
   ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `4:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `6:num`) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[ARITH_EVEN; QCOEFF_E4_SIGMA; QCOEFF_E6_SIGMA] THEN
  DISCH_THEN(X_CHOOSE_THEN `c6:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c4:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max (c4:real) c6` THEN
  ASM_REWRITE_TAC[REAL_LT_MAX; REAL_MAX_LE] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:complex. norm(x - Cx(&1)) < &1 / &2 ==> &1 / &2 <= norm x`
  (fun th -> ASM_MESON_TAC[th]) THEN
  GEN_TAC THEN MP_TAC(SPEC `&1:real` COMPLEX_NORM_CX) THEN
  REWRITE_TAC[REAL_ABS_NUM] THEN CONV_TAC NORM_ARITH);;

let EISNORM_4_6_JINV_IDENTITIES = prove
 (`(!z. eisenstein_e 4 z pow 3 = klein_j z * modular_discriminant z) /\
   (!z. z IN upper_halfplane
        ==> eisenstein_e 6 z pow 2 =
            (klein_j z - Cx(&1728)) * modular_discriminant z) /\
   (?z. z IN upper_halfplane /\ ~(eisenstein_e 4 z = Cx(&0)) /\
    ~(eisenstein_e 6 z = Cx(&0))) /\
   (?z. z IN upper_halfplane /\ ~(klein_j z = Cx(&0))) /\
   (?z. z IN upper_halfplane /\ ~(klein_j z - Cx(&1728) = Cx(&0))) /\
   (?y0. !z. y0 <= Im z ==> &1 / &2 <= norm(eisenstein_e 4 z)) /\
   (?y0. !z. y0 <= Im z ==> &1 / &2 <= norm(eisenstein_e 6 z))`,
  SUBGOAL_THEN `!z. eisenstein_e 4 z pow 3 =
      klein_j z * modular_discriminant z`
   (LABEL_TAC "j4") THENL
   [GEN_TAC THEN REWRITE_TAC[klein_j] THEN
    MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
                    ==> eisenstein_e 6 z pow 2 =
                        (klein_j z - Cx(&1728)) * modular_discriminant z`
   (LABEL_TAC "j6") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC E4E6_EIS_BOUND THEN
  SUBGOAL_THEN `Cx c * ii IN upper_halfplane /\
      ~(eisenstein_e 4 (Cx c * ii) = Cx(&0)) /\
                ~(eisenstein_e 6 (Cx c * ii) = Cx(&0))` STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_II; RE_CX] THEN
   ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Cx c * ii`) THEN
    REWRITE_TAC[IM_MUL_II; RE_CX; REAL_LE_REFL] THEN
    MESON_TAC[COMPLEX_NORM_0; REAL_ARITH `~(&1 / &2 <= &0)`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "j4" ACCEPT_TAC;
    USE_THEN "j6" ACCEPT_TAC;
    EXISTS_TAC `Cx c * ii` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `Cx c * ii` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> USE_THEN "j4" (MP_TAC o SPEC `Cx c * ii`) THEN
      REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_POW_EQ_0; ARITH_EQ]) THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `Cx c * ii` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> USE_THEN "j6" (MP_TAC o SPEC `Cx c * ii`) THEN
      REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_POW_EQ_0; ARITH_EQ]) THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `c:real` THEN ASM_SIMP_TAC[];
    EXISTS_TAC `c:real` THEN ASM_SIMP_TAC[]]);;

let EISNORM_4_6_POW_JINV_DELTA = prove
   (`!z. z IN upper_halfplane
         ==> eisenstein_e 4 z pow 3 = klein_j z * modular_discriminant z /\
             eisenstein_e 6 z pow 2 =
                 (klein_j z - Cx(&1728)) * modular_discriminant z`,
    SIMP_TAC[EISNORM_4_6_JINV_IDENTITIES]);;

(* ------------------------------------------------------------------------- *)
(* A form of weight 3 on Gamma_1(N), 3 <= N, with integer q-coefficients     *)
(* that begin 0, 1.                                                          *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_WEIGHT3_EISENSTEIN_ANCHOR = prove
 (`!N. 3 <= N
       ==> ?E. modular_form 3 (congruence_subgroup_1 N) E /\
               (!n. ?x. integer x /\ qcoefficient (&1) E n = Cx x) /\
               qcoefficient (&1) E 0 = Cx(&0) /\
                   qcoefficient (&1) E 1 = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `3`] GAMMA1_EISENSTEIN_INTEGRAL_QEXP_SLASH) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Gs:int->complex->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "mf") (CONJUNCTS_THEN2 (LABEL_TAC "cg")
     (CONJUNCTS_THEN2 (LABEL_TAC "ig") (LABEL_TAC "sl"))))) THEN
  EXISTS_TAC `(Gs:int->complex->complex) (&1)` THEN
  REMOVE_THEN "mf" (fun th -> REWRITE_TAC[SPEC `&1:int` th]) THEN
  REMOVE_THEN "ig" (MP_TAC o SPEC `&1:int`) THEN
  REWRITE_TAC[INTEGER_RULE `(x:int == &0) (mod n) <=> n divides x`] THEN
  REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IS_INTEGRAL_QEXP] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL [MESON_TAC[INTEGER_REAL_OF_INT]; ALL_TAC] THEN
  REWRITE_TAC[CX_INJ; DIVIDES_ONE; ARITH_EQ] THEN
  SUBGOAL_THEN `!P. {m:num | m = 1 /\ P m} = if P 1 then {1} else {}`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[DIV_1; INT_CONG_REFL] THEN
  SUBGOAL_THEN `~((&1:int == -- &1) (mod &N))` (fun th -> REWRITE_TAC[th])
    THENL
   [REWRITE_TAC[INTEGER_RULE `(&1:int == -- &1) (mod n) <=> n divides &2`] THEN
    REWRITE_TAC[GSYM num_divides] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_EMPTY; NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[int_of_num_th]);;
the_interface := mf_qexp_small_lemmas_saved_interface;;
type_invention_error := mf_qexp_small_lemmas_saved_tie;;
