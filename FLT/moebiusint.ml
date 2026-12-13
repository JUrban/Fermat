(* ========================================================================= *)
(* Moebius and quadrant substitutions in Lebesgue integrals.                 *)
(*                                                                           *)
(* Integrability: the integral of a non-integrable function is unspecified,  *)
(* so each theorem here assumes the integrand absolutely integrable. The two *)
(* Moebius theorems also state that absolute integrability                   *)
(* transfers across the substitution (an iff), so users need not prove it.   *)
(*                                                                           *)
(* Contents:                                                                 *)
(*   - INTEGRAL_MOEBIUS_SUBSTITUTION_REAL: x |-> (b + x d) / (a + x c) on    *)
(*     the real line, Jacobian |ad - bc| / (a + x c)^2.                      *)
(*   - INTEGRAL_MOEBIUS_SUBSTITUTION_COMPLEX: z |-> (b + z d) / (a + z c) on *)
(*     the complex plane, Jacobian |ad - bc|^2 / |a + z c|^4.                *)
(*   - INTEGRAL_QUADRANT_NEG_DIV_DIV_SUBSTITUTION: the iterated integral     *)
(*     over y1 < 0, y2 > 0 under y1 = -u/t, y2 = u/v, Jacobian u/(t v^2).    *)
(*   - ABSOLUTELY_INTEGRABLE_OCTANT_NEG_DIV_DIV_SUBSTITUTION: absolute       *)
(*     integrability on the octant under (a,b,c) |-> (a, -b/a, b/c),         *)
(*     Jacobian b/(a c^2).                                                   *)
(*   - INTEGRAL_QUADRANT_WEDGE_SUBSTITUTION: the iterated integral over the  *)
(*     quadrant equals one over the wedge 0 < s, v/s < w, Jacobian v^2/w^3.  *)
(*   - INTEGRAL_INV_SQUARE_QUADFORM_SHELL: for c < 0 the integral of Q^-2    *)
(*     over the shell 1 <= Q <= e^2 in R^4 is 2 pi^2 / |c|, where            *)
(*     Q = a1^2 + a2^2 - c(a3^2 + a4^2).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 6 theorems of this file is kept.     *)

needs "Multivariate/realanalysis.ml";;

(* ------------------------------------------------------------------------- *)
(* The complex Moebius substitution.                                         *)
(* ------------------------------------------------------------------------- *)

(* INTEGRAL_MOEBIUS_SUBSTITUTION_COMPLEX. The complex analogue of
   INTEGRAL_MOEBIUS_SUBSTITUTION_REAL: the real Jacobian of
   z |-> (b + z d) / (a + z c) is |ad - bc|^2 / |a + z c|^4. Same
   integrability convention. *)

let INTEGRAL_MOEBIUS_SUBSTITUTION_COMPLEX =
  let mi_det_cmul = prove
   (`!c. det(matrix(\h:complex. c * h)) = norm c pow 2`,
    (* Multivariate/complexes.ml *)
    ACCEPT_TAC DET_MATRIX_COMPLEX_MUL) in
  let mi_l104_deriv = prove
   (`!a b c d z:complex.
       ~(a + z * c = Cx(&0))
       ==> ((\z. (b + z * d) / (a + z * c)) has_complex_derivative
            ((a * d - b * c) / (a + z * c) pow 2)) (at z)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(a * d - b * c) / (a + z * c) pow 2 =
                  ((Cx(&0) + Cx(&1) * d) * (a + z * c) -
                   (b + z * d) * (Cx(&0) + Cx(&1) * c)) /
                  (a + z * c) pow 2` SUBST1_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MP_TAC(COMPLEX_DIFF_CONV
     `((\z. (b + z * d) / (a + z * c)) has_complex_derivative f') (at z)`) THEN
    ASM_REWRITE_TAC[]) in
  let mi_l104_image = prove
   (`!a b c d:complex.
       ~(a * d - b * c = Cx(&0))
       ==> IMAGE (\z. (b + z * d) / (a + z * c)) {z | ~(a + z * c = Cx(&0))} =
           {u | ~(c * u = d)}`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `u:complex` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:complex` STRIP_ASSUME_TAC) THEN
      REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD;
      DISCH_TAC THEN EXISTS_TAC `(b - u * a) / (u * c - d):complex` THEN
      REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD]) in
  let mi_l104_negl = prove
   (`!a b c d:complex.
       ~(a * d - b * c = Cx(&0))
       ==> negligible {z | a + z * c = Cx(&0)} /\ negligible {u | c * u = d}`,
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{--(a / c):complex}`;
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{d / c:complex}`] THEN
    REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:complex` THEN REPEAT(POP_ASSUM MP_TAC) THEN
    CONV_TAC COMPLEX_FIELD) in
  prove
   (`!a b c d:complex G:complex->complex.
      ~(a * d - b * c = Cx(&0))
      ==> ((\z. Cx(norm(a * d - b * c) pow 2 / norm(a + z * c) pow 4) *
                G((b + z * d) / (a + z * c)))
           absolutely_integrable_on (:complex) <=>
           G absolutely_integrable_on (:complex)) /\
          (G absolutely_integrable_on (:complex)
           ==> integral (:complex)
                (\z. Cx(norm(a * d - b * c) pow 2 / norm(a + z * c) pow 4) *
                     G((b + z * d) / (a + z * c))) =
               integral (:complex) G)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP mi_l104_negl) THEN
    MP_TAC(REWRITE_RULE[RIGHT_FORALL_IMP_THM]
     (ISPECL [`G:complex->complex`;
              `\z. (b + z * d) / (a + z * c):complex`;
              `\z h. (a * d - b * c) / (a + z * c) pow 2 * h:complex`;
              `{z:complex | ~(a + z * c = Cx(&0))}`]
          HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[SET_RULE `{x | ~P x} = (:complex) DIFF {x | P x}`] THEN
        REWRITE_TAC[LEBESGUE_MEASURABLE_COMPL] THEN
        MATCH_MP_TAC NEGLIGIBLE_IMP_LEBESGUE_MEASURABLE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
        REWRITE_TAC[GSYM has_complex_derivative] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
        ASM_SIMP_TAC[mi_l104_deriv];
        REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN REPEAT GEN_TAC THEN
        MP_TAC(ASSUME `~(a * d - b * c = Cx(&0))`) THEN
        CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[mi_l104_image; mi_det_cmul; COMPLEX_CMUL; REAL_ABS_POW;
                 REAL_ABS_NORM; COMPLEX_NORM_DIV; COMPLEX_NORM_POW;
                 REAL_POW_DIV; REAL_POW_POW; ARITH; REAL_ABS_DIV] THEN
    SUBGOAL_THEN
     `!s t f:complex->complex.
        negligible t /\ s = (:complex) DIFF t
        ==> (f absolutely_integrable_on s <=>
             f absolutely_integrable_on (:complex)) /\
            integral s f = integral (:complex) f`
     ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_SPIKE_SET_EQ;
        MATCH_MP_TAC INTEGRAL_SPIKE_SET] THEN
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `t:complex->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{z:complex | ~(a + z * c = Cx(&0))} =
      (:complex) DIFF {z | a + z * c = Cx(&0)} /\
      {u:complex | ~(c * u = d)} = (:complex) DIFF {u | c * u = d}`
     STRIP_ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
     MP_TAC(ISPECL [`{z:complex | ~(a + z * c = Cx(&0))}`;
                    `{z:complex | a + z * c = Cx(&0)}`] th) THEN
     MP_TAC(ISPECL [`{u:complex | ~(c * u = d)}`;
                    `{u:complex | c * u = d}`] th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]);;
