(* ========================================================================= *)
(* The number of the supersingular places of the modular curve X_0(N) over   *)
(* an algebraically closed field k of prime characteristic q not dividing N: *)
(*                                                                           *)
(*   (q - 1) psi(N) / 12 + (2 - nu2(q)) nu2(N) / 4 + (2 - nu3(q)) nu3(N) / 3 *)
(*                                                                           *)
(* with psi(N) the index of Gamma_0(N) and nu2, nu3 the numbers of the       *)
(* roots of x^2 + 1 and x^2 + x + 1 modulo the argument (Eichler, Deuring).  *)
(*                                                                           *)
(* The number is the sum over the supersingular j-invariants a of the        *)
(* numbers of the zeros of j - a (CARD_SS_PLACES_NSUM_FIBRES of              *)
(* FLT/mg_genus_ssplaces.ml). These are the index for a other than 0         *)
(* and 1728, and the numbers of the orbits of the automorphisms of the curve *)
(* with invariant a on the cyclic subgroups of order N at a = 0 and          *)
(* a = 1728 (X0_FUNCTION_FIELD_FIBRE_CARD, by FIBRE_CARD_QEXP_GAMMA0 on      *)
(* the q-expansion function field of Gamma_0(N), which is                    *)
(* x0_function_field). For q >= 5 the number of the supersingular invariants *)
(* and the congruences that make 0 and 1728 supersingular give the formula   *)
(* (SS_COUNT_ARITH, by the residues of q modulo 12); for q = 2, 3 the only   *)
(* supersingular invariant is 0 (SS_PLACES_CARD_LT_5).                       *)
(*                                                                           *)
(* General lemmas: GAMMA0_NU_SMALL, the values of nu2 and nu3 at 2 and 3;    *)
(* PRIME_MOD_12_CASES, a prime                                               *)
(* q >= 5 is 1, 5, 7 or 11 modulo 12.                                        *)
(* ========================================================================= *)

let mg_genus_sscount_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_genus_fibres.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_qexp_gamma0.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_field_l.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0counts.ml";;
type_invention_error := false;;
needs "FLT/mf_fldefs.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_ssplaces.ml";;

let mg_genus_sscount_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The numbers nu2 and nu3 at 2 and 3, and the residues of a prime q >= 5    *)
(* modulo 12.                                                                *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_NU_SMALL = prove
 (`gamma0_nu2 2 = 1 /\ gamma0_nu3 2 = 0 /\
   gamma0_nu2 3 = 0 /\ gamma0_nu3 3 = 1`,
  REWRITE_TAC[gamma0_nu2; gamma0_nu3] THEN
  SUBGOAL_THEN
   `{x | x < 2 /\ 2 divides x EXP 2 + 1} = {1} /\
    {x | x < 2 /\ 2 divides x EXP 2 + x + 1} = {} /\
    {x | x < 3 /\ 3 divides x EXP 2 + 1} = {} /\
    {x | x < 3 /\ 3 divides x EXP 2 + x + 1} = {1}`
  (fun th -> REWRITE_TAC[th; CARD_SING; CARD_CLAUSES]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY] THEN
  SIMP_TAC[DIVIDES_MOD; ARITH_EQ] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `x:num` THEN
  MAP_EVERY (fun t ->
    ASM_CASES_TAC t THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
      ALL_TAC])
   [`x = 0`; `x = 1`; `x = 2`] THEN
  (SUBGOAL_THEN `~(x < 2) /\ ~(x < 3)` STRIP_ASSUME_TAC THENL
    [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]));;

let PRIME_MOD_12_CASES = prove
 (`!q. prime q /\ 5 <= q
       ==> q MOD 12 = 1 \/ q MOD 12 = 5 \/ q MOD 12 = 7 \/ q MOD 12 = 11`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(2 divides q) /\ ~(3 divides q)` MP_TAC THENL
   [ASM_MESON_TAC[prime; ARITH_RULE `5 <= q ==> ~(2 = q) /\ ~(3 = q)`;
                  ARITH_RULE `~(2 = 1) /\ ~(3 = 1)`];
    ALL_TAC] THEN
  SIMP_TAC[DIVIDES_MOD; ARITH_EQ] THEN
  MP_TAC(SPECL [`q:num`; `2`; `6`] MOD_MOD) THEN
  MP_TAC(SPECL [`q:num`; `3`; `4`] MOD_MOD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MP_TAC(ARITH_RULE `q MOD 12 < 12`) THEN
  SPEC_TAC(`q MOD 12`,`r:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The count for q >= 5 in terms of the number of the supersingular          *)
(* invariants, by the residues of q modulo 12.                               *)
(* ------------------------------------------------------------------------- *)

let SS_COUNT_ARITH = prove
 (`!q d c0 c1 n2 n3.
      prime q /\ 5 <= q /\
      3 * c0 = d + 2 * n3 /\ 2 * c1 = d + n2
      ==> &(q DIV 12 + (if q MOD 3 = 2 then 1 else 0) +
            (if q MOD 4 = 3 then 1 else 0)) * &d +
          (if q MOD 3 = 2 then &c0 - &d else &0) +
          (if q MOD 4 = 3 then &c1 - &d else &0):real =
          (&q - &1) * &d / &12 +
          (&2 - &(if q MOD 4 = 1 then 2 else 0)) * &n2 / &4 +
          (&2 - &(if q MOD 3 = 1 then 2 else 0)) * &n3 / &3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&q:real = &(q DIV 12) * &12 + &(q MOD 12)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `q:num` PRIME_MOD_12_CASES) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`q:num`; `3`; `4`] MOD_MOD) THEN
  MP_TAC(SPECL [`q:num`; `4`; `3`] MOD_MOD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  UNDISCH_TAC `3 * c0 = d + 2 * n3` THEN UNDISCH_TAC `2 * c1 = d + n2` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The number of the zeros of j - a on the function field of X_0(N) in       *)
(* characteristic q not dividing N: FIBRE_CARD_QEXP_GAMMA0 for the           *)
(* q-expansion function field of Gamma_0(N), which is x0_function_field      *)
(* (X0_FUNCTION_FIELD_EQ_FULL_RING_CHAR and CB1_QEXP_GAMMA0_OF_NONZERO).     *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_RING_SUB = prove
 (`!(k:A ring) N.
        ring_sub (x0_function_field k N) = ring_sub (laurent_field k)`,
  REWRITE_TAC[x0_function_field; RING_SUB_SUBFIELD_GENERATED]);;

let X0_FUNCTION_FIELD_FIBRE_CARD = prove
 (`!(k:A ring) q N a s.
    algebraically_closed_field k /\ prime q /\ ring_char k = q /\
    ~(N = 0) /\ ~(q divides N) /\ a IN ring_carrier k /\
    (!w. w IN s <=>
         curve_place (k,x0_function_field k N) (laurent_const k) w /\
         &0 < curve_ord (x0_function_field k N) w
                (ring_sub (x0_function_field k N) (modular_jq k)
                          (laurent_const k a)))
    ==> FINITE s /\
        (5 <= q /\ ~(a = ring_0 k) /\ ~(a = ring_of_num k 1728)
         ==> CARD s =
             CARD (group_cosets modular_group (congruence_subgroup_0 N))) /\
        (5 <= q /\ a = ring_0 k
         ==> 3 * CARD s =
             CARD (group_cosets modular_group (congruence_subgroup_0 N)) +
                 2 * gamma0_nu3 N) /\
        (5 <= q /\ a = ring_of_num k 1728
         ==> 2 * CARD s =
             CARD (group_cosets modular_group (congruence_subgroup_0 N)) +
                 gamma0_nu2 N) /\
        (q = 2 /\ a = ring_0 k
         ==> 12 * CARD s =
             CARD (group_cosets modular_group (congruence_subgroup_0 N)) +
                 3 * gamma0_nu2 N + 8 * gamma0_nu3 N) /\
        (q = 3 /\ a = ring_0 k
         ==> 6 * CARD s =
             CARD (group_cosets modular_group (congruence_subgroup_0 N)) +
                 3 * gamma0_nu2 N + 2 * gamma0_nu3 N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `qexp_function_field_c k (congruence_subgroup_0 N) =
       x0_function_field (k:A ring) N`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `N:num`] CB1_QEXP_GAMMA0_OF_NONZERO) THEN
    MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`]
      X0_FUNCTION_FIELD_EQ_FULL_RING_CHAR) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FIBRE_CARD_QEXP_GAMMA0 THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[X0_FUNCTION_FIELD_RING_SUB]);;

(* ------------------------------------------------------------------------- *)
(* The number of the supersingular places for q >= 5: the fibres over the    *)
(* supersingular invariants other than 0 and 1728 have index many places.    *)
(* ------------------------------------------------------------------------- *)

let SS_PLACES_CARD_GE_5 = prove
 (`!(k:A ring) q N.
    algebraically_closed_field k /\ prime q /\ 5 <= q /\ ring_char k = q /\
    ~(N = 0) /\ ~(q divides N)
    ==> &(CARD(ss_places q N k)):real =
        (&q - &1) *
            &(CARD (group_cosets modular_group (congruence_subgroup_0 N))) /
                &12 +
        (&2 - &(gamma0_nu2 q)) * &(gamma0_nu2 N) / &4 +
        (&2 - &(gamma0_nu3 q)) * &(gamma0_nu3 N) / &3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`] CARD_SS_PLACES_NSUM_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `cz = \a:A. CARD {w | curve_place (k,x0_function_field k N)
                                     (laurent_const k) w /\
                         &0 < curve_ord (x0_function_field k N) w
                                (ring_sub (x0_function_field k N)
                                   (modular_jq k) (laurent_const k a))}` THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> (~(a = ring_0 k) /\ ~(a = ring_of_num k 1728)
               ==> cz a =
                   CARD (group_cosets modular_group (congruence_subgroup_0 N)))
                       /\
              (a = ring_0 k
               ==> 3 * cz a =
                   CARD (group_cosets modular_group (congruence_subgroup_0 N))
                       + 2 * gamma0_nu3 N) /\
              (a = ring_of_num k 1728
               ==> 2 * cz a =
                   CARD (group_cosets modular_group (congruence_subgroup_0 N))
                       + gamma0_nu2 N)`
  (LABEL_TAC "fib") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`k:A ring`; `q:num`; `N:num`; `a:A`;
      `{w | curve_place (k:A ring,x0_function_field k N)
                        (laurent_const k) w /\
            &0 < curve_ord (x0_function_field k N) w
                   (ring_sub (x0_function_field k N)
                      (modular_jq k) (laurent_const k (a:A)))}`]
     X0_FUNCTION_FIELD_FIBRE_CARD) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    EXPAND_TAC "cz" THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k:A ring) 1728 = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    SUBST1_TAC(ARITH_RULE `1728 = 12 EXP 3`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`3`; `q:num`; `12`] PRIME_DIVEXP) THEN
    ASM_REWRITE_TAC[] THEN
    SUBST1_TAC(ARITH_RULE `12 = 2 * 2 * 3`) THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (MP_TAC o MATCH_MP DIVIDES_LE)) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_0 k = ring_of_num (k:A ring) 1728)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ec_ssjset q (k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_EC_SSJSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN ec_ssjset q k ==> a IN ring_carrier k`
  (LABEL_TAC "sub") THENL
   [SMT_TAC[IN_EC_SSJSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_SUM] THEN
  SUBGOAL_THEN
   `sum (ec_ssjset q (k:A ring)) (\a. &(cz a)) =
    sum (ec_ssjset q k)
        (\a. &(CARD (group_cosets modular_group (congruence_subgroup_0 N))) +
             (if a = ring_0 k
              then &(cz(ring_0 k)) -
                  &(CARD
                    (group_cosets modular_group (congruence_subgroup_0 N)))
                        else &0) +
             (if a = ring_of_num k 1728
              then &(cz(ring_of_num k 1728)) -
                  &(CARD
                    (group_cosets modular_group (congruence_subgroup_0 N)))
              else &0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `a:A = ring_0 k` THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `a:A = ring_of_num k 1728` THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ADD_RID; REAL_OF_NUM_EQ] THEN
    REMOVE_THEN "fib" (MP_TAC o SPEC `a:A`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_CONST; SUM_DELTA] THEN
  ASM_SIMP_TAC[EC_SSJSET_ZERO; EC_SSJSET_1728; EC_SSJSET_CARD] THEN
  SUBGOAL_THEN `~(q = 2) /\ ~(q = 3)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GAMMA0_NU2_PRIME; GAMMA0_NU3_PRIME] THEN
  MATCH_MP_TAC SS_COUNT_ARITH THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "fib" (fun th ->
    MP_TAC(SPEC `ring_0 (k:A ring)` th) THEN
    MP_TAC(SPEC `ring_of_num (k:A ring) 1728` th)) THEN
  ASM_REWRITE_TAC[RING_0; RING_OF_NUM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The number of the supersingular places for q = 2, 3: the one fibre, over  *)
(* the supersingular invariant 0.                                            *)
(* ------------------------------------------------------------------------- *)

let SS_PLACES_CARD_LT_5 = prove
 (`!(k:A ring) q N.
    algebraically_closed_field k /\ prime q /\ q < 5 /\ ring_char k = q /\
    ~(N = 0) /\ ~(q divides N)
    ==> &(CARD(ss_places q N k)):real =
        (&q - &1) *
            &(CARD (group_cosets modular_group (congruence_subgroup_0 N))) /
                &12 +
        (&2 - &(gamma0_nu2 q)) * &(gamma0_nu2 N) / &4 +
        (&2 - &(gamma0_nu3 q)) * &(gamma0_nu3 N) / &3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`] CARD_SS_PLACES_NSUM_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`] EC_SSJSET_SMALL_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NSUM_SING] THEN
  MP_TAC(SPECL
   [`k:A ring`; `q:num`; `N:num`; `ring_0 (k:A ring)`;
    `{w | curve_place (k:A ring,x0_function_field k N)
                      (laurent_const k) w /\
          &0 < curve_ord (x0_function_field k N) w
                 (ring_sub (x0_function_field k N)
                    (modular_jq k) (laurent_const k (ring_0 k)))}`]
   X0_FUNCTION_FIELD_FIBRE_CARD) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RING_0] THEN
  MP_TAC(SPEC `q:num` PRIME_LT_5_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[GAMMA0_NU_SMALL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  W(fun (asl,w) ->
      SPEC_TAC(find_term (can (term_match [] `CARD(s:Z->bool)`)) w,
               `c:num`)) THEN
  GEN_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The number of the supersingular places of X_0(N) in characteristic q.     *)
(* ------------------------------------------------------------------------- *)

let SS_PLACES_CARD = prove
 (`!(k:A ring) q N.
    field k /\ algebraically_closed_field k /\ prime q /\ ring_char k = q /\
    ~(N = 0) /\ ~(q divides N)
    ==> &(CARD(ss_places q N k)):real =
        (&q - &1) *
            &(CARD (group_cosets modular_group (congruence_subgroup_0 N))) /
                &12 +
        (&2 - &(gamma0_nu2 q)) * &(gamma0_nu2 N) / &4 +
        (&2 - &(gamma0_nu3 q)) * &(gamma0_nu3 N) / &3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `5 <= q` THENL
   [MATCH_MP_TAC SS_PLACES_CARD_GE_5 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SS_PLACES_CARD_LT_5 THEN
    ASM_REWRITE_TAC[GSYM NOT_LE]]);;

the_interface := mg_genus_sscount_saved_interface;;
type_invention_error := mg_genus_sscount_saved_tie;;
