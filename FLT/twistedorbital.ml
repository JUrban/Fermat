(* ========================================================================= *)
(* Twisted orbital integrals (for a generic group): for a group G with a     *)
(* topology top, a twist s : G -> G, d in G, a measure nu (meant to be a     *)
(* Haar measure on the twisted centralizer {x | x^-1 d s(x) = d}) and a test *)
(* function psi : G -> real^N, twisted section functions w and the twisted   *)
(* orbital integrals v of psi (the integrals over a measure mu of x |-> w(x) *)
(* psi(x^-1 d s(x))); the zero cases; and, for an involutive ring            *)
(* endomorphism sg of a field l and d in GL_2(l) whose norm string d sg(d)   *)
(* is regular semisimple, the twisted centralizer of d is abelian.           *)
(* Finally, twisted section functions exist for a closed abelian subgroup H  *)
(* with a Haar measure when psi(x^-1 d s(x)) is nonzero only for x in H W    *)
(* with W compact (G has a compact open subgroup); hence, for [l:k] = 2 with *)
(* l nonarchimedean with a compact closed unit ball and d sg(d) regular      *)
(* semisimple, every psi with compact support has a twisted orbital          *)
(* integral.                                                                 *)
(* Twisted orbital integrals are unique: for a locally compact second        *)
(* countable Hausdorff topological group G, a continuous endomorphism s and  *)
(* d in G with an abelian twisted centralizer, Haar measures mu and nu and a *)
(* bounded Borel psi, any two twisted orbital integrals of psi agree; hence  *)
(* so they do for [l:k] = 2 Galois as above with d sg(d) regular semisimple  *)
(* (the metric topology of l is locally compact and second countable).       *)
(* Untwisted orbital integrals over GL_2 of a field (sec. 4): for a          *)
(* Hausdorff, locally compact, second countable topological field r and d in *)
(* GL_2(r) whose discriminant is a unit,                                     *)
(* SECTION_FN_ON_CONTINUOUS_ORBITAL_INTEGRAL_FIELD_REGULAR_SEMISIMPLE gives, *)
(* for Haar measures mu and nu and a bounded Borel psi whose support has     *)
(* compact closure, a continuous section function, and v is an orbital       *)
(* integral of psi at d iff v is the mu-integral of w(x) psi(x^-1 d x) for   *)
(* any section function w (by                                                *)
(* SECTION_FN_ON_EXISTS_CONTINUOUS_LOCALLY_COMPACT,                          *)
(* GENERAL_LINEAR_GROUP_2_CONJ_COMPACT_PREIMAGE_FIELD and the lemmas         *)
(* GROUP_CONJ_COMPACT_PREIMAGE_CLOSED_ORBIT,                                 *)
(* GENERAL_LINEAR_GROUP_2_TRACE_DET_FIBRE_CLOSED,                            *)
(* GENERAL_LINEAR_GROUP_2_CONJ_ORBIT_TRACE_DET and                           *)
(* LOCAL_RING_DISCRIMINANT_UNIT_CYCLIC_CASES);                               *)
(* SECTION_FN_ON_CONTINUOUS_ORBITAL_INTEGRAL_REAL_REGULAR_SEMISIMPLE and     *)
(* SECTION_FN_ON_CONTINUOUS_ORBITAL_INTEGRAL_COMPLEX_REGULAR_SEMISIMPLE are  *)
(* its cases for R and C. Hence                                              *)
(* ORBITAL_INTEGRAL_ON_EXISTS_UNIQUE_CONTINUOUS_REAL_REGULAR_SEMISIMPLE and  *)
(* ORBITAL_INTEGRAL_ON_EXISTS_UNIQUE_CONTINUOUS_COMPLEX_REGULAR_SEMISIMPLE:  *)
(* over R and over C, the orbital integral of a continuous psi whose support *)
(* has compact closure in GL_2 exists and is unique.                         *)
(* FLT/measureintegral.ml is loaded for MEASURE_INTEGRAL_0 and (by its       *)
(* needs line) FLT/measurespace.ml for measure_real_integral and             *)
(* measure_integral, FLT/lattice_twisted_count.ml for sigma_norm_pow         *)
(* (SIGMA_NORM_POW_IN_CARRIER, SIGMA_NORM_POW_SIGMA_CONJ) and                *)
(* Library/matrix_groups.ml for the 2x2 matrix lemmas.                       *)
(* FLT/haarmeasure.ml is loaded for the Haar measure lemmas                  *)
(* (HAAR_MEASURE_RIGHT_SECTION_POS,                                          *)
(* COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION,                               *)
(* LEFT_INVARIANT_MEASURE_TRANSLATE), FLT/twistedtopology.ml for             *)
(* CLOSED_IN_GENERAL_LINEAR_TWISTED_CENTRALIZER and                          *)
(* GENERAL_LINEAR_GROUP_2_TWISTED_CONJ_COMPACT_PREIMAGE (and by its needs    *)
(* lines FLT/adele_gltopology.ml for                                         *)
(* GENERAL_LINEAR_ABSOLUTE_VALUE_BALL_COMPACT_OPEN_SUBGROUP).                *)
(* FLT/fundomain.ml is loaded for                                            *)
(* INTEGRAL_MUL_EQ_INTEGRAL_MUL_OF_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE (and   *)
(* by its needs lines FLT/haarquotient.ml for                                *)
(* HAAR_MEASURE_PUSHFORWARD_INV).                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 42 theorems of this file are kept.  *)

needs "FLT/measureintegral.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/lattice_twisted_count.ml";;
needs "FLT/haarmeasure.ml";;
needs "FLT/twistedtopology.ml";;
needs "FLT/fundomain.ml";;

(* ------------------------------------------------------------------------- *)
(* Twisted section functions and twisted orbital integrals.                  *)
(* ------------------------------------------------------------------------- *)

(* A twisted section function w for (G,top,s,d,nu,psi): w is nonnegative,    *)
(* Borel measurable and has compact support, and for each x in G with        *)
(* psi(x^-1 d s(x)) nonzero the integral over nu of t |-> w(t x) is 1.       *)
let twisted_section_fn_on = new_definition
 `twisted_section_fn_on (G:A group) (top:A topology) (s:A->A) (d:A)
    (nu:A measure_space) (psi:A->real^N) (w:A->real) <=>
    (!x. &0 <= w x) /\
    borel_measurable_map (top,euclideanreal) w /\
    compact_in top (top closure_of {x | ~(w x = &0)}) /\
    (!x. x IN group_carrier G /\
         ~(psi(group_mul G (group_inv G x) (group_mul G d (s x))) = vec 0)
         ==> measure_real_integral nu (\t. w(group_mul G t x)) = &1)`;;

(* v is a twisted orbital integral of psi: v is the integral over mu of x    *)
(* |-> w(x) psi(x^-1 d s(x)) for some twisted section function w (the        *)
(* Bochner integral, with no integrability side condition).                  *)
let is_twisted_orbital_integral_on = new_definition
 `is_twisted_orbital_integral_on (G:A group) (top:A topology) (s:A->A) (d:A)
    (mu:A measure_space) (nu:A measure_space) (psi:A->real^N) (v:real^N) <=>
    ?w. twisted_section_fn_on G top s d nu psi w /\
        v = measure_integral mu
              (\x. w x %
                   psi(group_mul G (group_inv G x) (group_mul G d (s x))))`;;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of twisted orbital integrals.                                  *)
(* ------------------------------------------------------------------------- *)

(* Weights on the cosets of a subgroup: for a group G with a left invariant  *)
(* sigma-finite measure mu, a subgroup h with a sigma-finite measure mh     *)
(* invariant under inversion (the maps (x,t) |-> t x and (x,t) |-> t^-1 x    *)
(* measurable into prod_measure mu mh), F : G -> complex measurable and     *)
(* left h-invariant, and measurable weights w, w' >= 0 whose mh-integrals   *)
(* of t |-> w(t x), t |-> w'(t x) are 1 wherever F x is nonzero, the         *)
(* integrals of F w and F w' over mu agree (Tonelli on prod_measure mu mh,  *)
(* the substitution x -> t^-1 x and the inversion t -> t^-1).                *)
(* The form with sigma-finite mu and mh.                                     *)
let MEASURE_INTEGRAL_MUL_EQ_OF_SUBGROUP_WEIGHTS =
  let u12_mrm = prove
   (`!(m:A measure_space) (f:A->real) (g:A->real).
        measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
        ==> measure_measurable m (lift o (\x. f x * g x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\x:A. pastecart ((lift o (f:A->real)) x) ((lift o (g:A->real)) x)`;
      `\v:real^(1,1)finite_sum. lift(drop(fstcart v) * drop(sndcart v))`]
      MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN
        ASM_REWRITE_TAC[ETA_AX];
        GEN_TAC THEN REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
        MATCH_MP_TAC CONTINUOUS_MUL THEN
        REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
        SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]];
      REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]) in
  let u12_mcomp = prove
   (`!(m:A measure_space) (rho:B measure_space) (f:B->A) (g:A->real^N).
        measure_measurable m g /\
        (!z. z IN measure_carrier rho ==> f z IN measure_carrier m) /\
        (!s. s IN measure_sets m
             ==> {z | z IN measure_carrier rho /\ f z IN s} IN measure_sets rho)
        ==> measure_measurable rho (g o f)`,
    REWRITE_TAC[measure_measurable] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `{x | x IN measure_carrier (m:A measure_space) /\
           (g:A->real^N) x IN u}`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM] THEN ASM_MESON_TAC[]) in
  let u12_fibre = prove
   (`!(mu:A measure_space) (mh:B measure_space) (a:A->real) (b:A->B->real).
        sigma_finite_measure mu /\ sigma_finite_measure mh /\
        measure_measurable (prod_measure mu mh)
          (lift o (\z. a(FST z) * b (FST z) (SND z))) /\
        (!x y. x IN measure_carrier mu /\ y IN measure_carrier mh
               ==> &0 <= a x * b x y) /\
        (!x. x IN measure_carrier mu /\ ~(a x = &0)
             ==> measure_real_integral mh (b x) = &1)
        ==> (measure_real_integrable (prod_measure mu mh)
               (\z. a(FST z) * b (FST z) (SND z)) <=>
             measure_real_integrable mu a) /\
            (measure_real_integrable mu a
             ==> measure_real_integral (prod_measure mu mh)
                   (\z. a(FST z) * b (FST z) (SND z)) =
                 measure_real_integral mu a)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN measure_carrier (mu:A measure_space)
          ==> measure_real_integrable (mh:B measure_space)
                (\y. (a:A->real) x * (b:A->B->real) x y) /\
              measure_real_integral mh (\y. a x * b x y) = a x`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(a:A->real) x = &0` THENL
       [ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_ZERO_ON THEN REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `measure_real_integrable (mh:B measure_space)
                      ((b:A->B->real) x)` ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
        ASM_REWRITE_TAC[measure_real_integral] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`mh:B measure_space`; `(b:A->B->real) x`;
                     `(a:A->real) x`] MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `mh:B measure_space`;
                   `\z:A#B. (a:A->real)(FST z) *
                            (b:A->B->real) (FST z) (SND z)`]
      PROD_TONELLI_IFF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS;
                      FST; SND] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) ASSUME_TAC) THEN
    SUBGOAL_THEN
     `measure_ae (mu:A measure_space)
       (\x. measure_real_integrable (mh:B measure_space)
              (\y. (a:A->real) x * (b:A->B->real) x y))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`mu:A measure_space`;
                   `\x. measure_real_integral (mh:B measure_space)
                          (\y. (a:A->real) x * (b:A->B->real) x y)`;
                   `a:A->real`] MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SMT_TAC[]) in
  let u12_swap = prove
   (`!(mu:A measure_space) (mh:B measure_space) (k1:A#B->real) (k2:A#B->real).
        sigma_finite_measure mu /\ sigma_finite_measure mh /\
        measure_measurable (prod_measure mu mh) (lift o k1) /\
        measure_measurable (prod_measure mu mh) (lift o k2) /\
        (!z. z IN measure_carrier (prod_measure mu mh) ==> &0 <= k1 z) /\
        (!z. z IN measure_carrier (prod_measure mu mh) ==> &0 <= k2 z) /\
        (!y. y IN measure_carrier mh
             ==> (measure_real_integrable mu (\x. k1(x,y)) <=>
                  measure_real_integrable mu (\x. k2(x,y))) /\
                 measure_real_integral mu (\x. k1(x,y)) =
                 measure_real_integral mu (\x. k2(x,y)))
        ==> (measure_real_integrable (prod_measure mu mh) k1 <=>
             measure_real_integrable (prod_measure mu mh) k2) /\
            measure_real_integral (prod_measure mu mh) k1 =
            measure_real_integral (prod_measure mu mh) k2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `mh:B measure_space`;
                   `k1:A#B->real`] PROD_TONELLI_IFF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT2)
     (ASSUME_TAC o MATCH_MP (TAUT `(p ==> q /\ r) ==> p ==> r`))) THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `mh:B measure_space`;
                   `k2:A#B->real`] PROD_TONELLI_IFF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT2)
     (ASSUME_TAC o MATCH_MP (TAUT `(p ==> q /\ r) ==> p ==> r`))) THEN
    SUBGOAL_THEN
     `measure_ae (mh:B measure_space)
       (\y. measure_real_integrable (mu:A measure_space)
              (\x. (k1:A#B->real)(x,y))) <=>
      measure_ae mh
       (\y. measure_real_integrable mu (\x. (k2:A#B->real)(x,y)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_ae] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`mh:B measure_space`;
      `\y. measure_real_integral (mu:A measure_space)
              (\x. (k1:A#B->real)(x,y))`;
      `\y. measure_real_integral (mu:A measure_space)
              (\x. (k2:A#B->real)(x,y))`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable (prod_measure (mu:A measure_space)
        (mh:B measure_space)) (k1:A#B->real) <=>
      measure_real_integrable (prod_measure mu mh) (k2:A#B->real)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`prod_measure (mu:A measure_space) (mh:B measure_space)`;
                   `k1:A#B->real`]
     (prove(`!m (f:A#B->real). ~measure_real_integrable m f
                               ==> measure_real_integral m f = &0`,
            SIMP_TAC[measure_real_integral]))) THEN
    MP_TAC(ISPECL [`prod_measure (mu:A measure_space) (mh:B measure_space)`;
                   `k2:A#B->real`]
     (prove(`!m (f:A#B->real). ~measure_real_integrable m f
                               ==> measure_real_integral m f = &0`,
            SIMP_TAC[measure_real_integral]))) THEN
    ASM_SMT_TAC[]) in
  let u12_meas = prove
   (`!(G:A group) (mu:A measure_space) (h:A->bool) (mh:A measure_space)
      (g:A->real).
        left_invariant_measure G mu /\ sigma_finite_measure mu /\
        h subgroup_of G /\ measure_carrier mh = h /\
        sigma_finite_measure mh /\
        (!s. s IN measure_sets mu
             ==> {z | z IN group_carrier G CROSS h /\
                      group_mul G (SND z) (FST z) IN s} IN
                 measure_sets (prod_measure mu mh)) /\
        (!s. s IN measure_sets mu
             ==> {z | z IN group_carrier G CROSS h /\
                      group_mul G (group_inv G (SND z)) (FST z) IN s} IN
                 measure_sets (prod_measure mu mh)) /\
        measure_measurable mu (lift o g)
        ==> measure_measurable (prod_measure mu mh) (lift o (\z. g(FST z))) /\
            measure_measurable (prod_measure mu mh)
              (lift o (\z. g(group_mul G (SND z) (FST z)))) /\
            measure_measurable (prod_measure mu mh)
              (lift o (\z. g(group_mul G (group_inv G (SND z)) (FST z))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G`
    ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:A#A->A.
        (!z. z IN group_carrier G CROSS h ==> f z IN group_carrier G) /\
        (!s. s IN measure_sets mu
             ==> {z | z IN group_carrier G CROSS h /\ f z IN s} IN
                 measure_sets (prod_measure mu mh))
        ==> measure_measurable (prod_measure mu mh)
              (lift o (\z. (g:A->real)(f z)))`
    (fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th) THENL
     [X_GEN_TAC `f:A#A->A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `lift o (\z. (g:A->real)((f:A#A->A) z)) = (lift o g) o f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC u12_mcomp THEN EXISTS_TAC `mu:A measure_space` THEN
      ASM_REWRITE_TAC[PROD_MEASURE_CARRIER];
      CONJ_TAC THENL
       [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST] THEN MESON_TAC[];
        X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `{z | z IN group_carrier G CROSS h /\ FST z IN s} =
          (s:A->bool) CROSS (h:A->bool)`
        SUBST1_TAC THENL
         [MP_TAC(ISPECL [`mu:A measure_space`; `s:A->bool`]
            MEASURE_SETS_SUBSET_CARRIER) THEN
          ASM_REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                          SUBSET; FST] THEN MESON_TAC[];
          MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
          ASM_SMT_TAC[MEASURE_SETS_CARRIER]]];
      CONJ_TAC THENL
       [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
        ASM_SMT_TAC[GROUP_MUL; SUBSET];
        ASM_REWRITE_TAC[]];
      CONJ_TAC THENL
       [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
        ASM_SMT_TAC[GROUP_MUL; GROUP_INV; SUBSET];
        ASM_REWRITE_TAC[]]]) in
  let u12_section = prove
   (`!(G:A group) (mu:A measure_space) (h:A->bool) (P:A->real) (u:A->real)
      (u':A->real) (t:A).
        left_invariant_measure G mu /\ h subgroup_of G /\ t IN h /\
        (!t x. t IN h /\ x IN group_carrier G ==> P(group_mul G t x) = P x)
        ==> (measure_real_integrable mu
               (\x. (P x * u x) * u'(group_mul G t x)) <=>
             measure_real_integrable mu
               (\x. (P x * u' x) * u(group_mul G (group_inv G t) x))) /\
            measure_real_integral mu (\x. (P x * u x) * u'(group_mul G t x)) =
            measure_real_integral mu
              (\x. (P x * u' x) * u(group_mul G (group_inv G t) x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G`
    ASSUME_TAC THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `(t:A) IN group_carrier G /\ group_inv G t IN h`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `t:A`;
      `\y:A. ((P:A->real) y * (u':A->real) y) *
             (u:A->real)(group_mul G (group_inv G t) y)`]
      LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`mu:A measure_space`;
      `\x:A. ((P:A->real) x * (u:A->real) x) * (u':A->real)(group_mul G t x)`;
      `\x:A. ((P:A->real)(group_mul G t x) * (u':A->real)(group_mul G t x)) *
             (u:A->real)(group_mul G (group_inv G t) (group_mul G t x))`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                    GROUP_MUL_LID] THEN
      CONV_TAC REAL_RING;
      STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
  let u12_core = prove
   (`!(G:A group) (mu:A measure_space) (h:A->bool) (mh:A measure_space)
      (P:A->real) (u:A->real) (u':A->real).
        left_invariant_measure G mu /\ sigma_finite_measure mu /\
        h subgroup_of G /\ measure_carrier mh = h /\
        sigma_finite_measure mh /\
        pushforward_measure (group_inv G) h mh = mh /\
        (!s. s IN measure_sets mu
             ==> {z | z IN group_carrier G CROSS h /\
                      group_mul G (SND z) (FST z) IN s} IN
                 measure_sets (prod_measure mu mh)) /\
        (!s. s IN measure_sets mu
             ==> {z | z IN group_carrier G CROSS h /\
                      group_mul G (group_inv G (SND z)) (FST z) IN s} IN
                 measure_sets (prod_measure mu mh)) /\
        measure_measurable mu (lift o P) /\
        (!t x. t IN h /\ x IN group_carrier G ==> P(group_mul G t x) = P x) /\
        (!x. x IN group_carrier G ==> &0 <= P x /\ &0 <= u x /\ &0 <= u' x) /\
        measure_measurable mu (lift o u) /\ measure_measurable mu (lift o u') /\
        (!x. x IN group_carrier G /\ ~(P x = &0)
             ==> measure_real_integral mh (\t. u(group_mul G t x)) = &1 /\
                 measure_real_integral mh (\t. u'(group_mul G t x)) = &1)
        ==> (measure_real_integrable mu (\x. P x * u x) <=>
             measure_real_integrable mu (\x. P x * u' x)) /\
            measure_real_integral mu (\x. P x * u x) =
            measure_real_integral mu (\x. P x * u' x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G`
    ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    MAP_EVERY (fun g -> MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`;
      `h:A->bool`; `mh:A measure_space`; g] u12_meas))
     [`P:A->real`; `u:A->real`; `u':A->real`] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `measure_measurable
       (prod_measure (mu:A measure_space) (mh:A measure_space))
       (lift o (\z. ((P:A->real)(FST z) * (u:A->real)(FST z)) *
                    (u':A->real)(group_mul G (SND z) (FST z)))) /\
      measure_measurable (prod_measure mu mh)
       (lift o (\z. (P(FST z) * u'(FST z)) *
                    u(group_mul G (group_inv G (SND z)) (FST z))))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC u12_mrm THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC u12_mrm THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!z. z IN measure_carrier (prod_measure (mu:A measure_space)
                                              (mh:A measure_space))
           ==> &0 <= ((P:A->real)(FST z) * (u:A->real)(FST z)) *
                     (u':A->real)(group_mul G (SND z) (FST z))) /\
      (!z. z IN measure_carrier (prod_measure mu mh)
           ==> &0 <= (P(FST z) * u'(FST z)) *
                     u(group_mul G (group_inv G (SND z)) (FST z)))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS;
                      FST; SND] THEN
      REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SMT_TAC[GROUP_MUL; GROUP_INV; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `mh:A measure_space`;
      `\z:A#A. ((P:A->real)(FST z) * (u:A->real)(FST z)) *
               (u':A->real)(group_mul G (SND z) (FST z))`;
      `\z:A#A. ((P:A->real)(FST z) * (u':A->real)(FST z)) *
               (u:A->real)(group_mul G (group_inv G (SND z)) (FST z))`]
      u12_swap) THEN
    REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `y:A` THEN DISCH_TAC THEN MATCH_MP_TAC u12_section THEN
      EXISTS_TAC `h:A->bool` THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `mh:A measure_space`;
      `\x:A. (P:A->real) x * (u:A->real) x`;
      `\x:A t:A. (u':A->real)(group_mul G t x)`] u12_fibre) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN
         REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_SMT_TAC[GROUP_MUL; SUBSET];
        ASM_SMT_TAC[REAL_ENTIRE]];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `mh:A measure_space`;
      `\x:A. (P:A->real) x * (u':A->real) x`;
      `\x:A t:A. (u:A->real)(group_mul G (group_inv G t) x)`] u12_fibre) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN
         REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_SMT_TAC[GROUP_MUL; GROUP_INV; SUBSET];
        X_GEN_TAC `x:A` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`group_inv G:A->A`; `h:A->bool`; `mh:A measure_space`;
                       `\t:A. (u:A->real)(group_mul G t x)`]
          MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
        ASM_REWRITE_TAC[o_DEF] THEN
        ANTS_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
        ASM_SMT_TAC[REAL_ENTIRE]];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `\x:A. (P:A->real) x * (u:A->real) x`]
     (prove(`!m (f:A->real). ~measure_real_integrable m f
                             ==> measure_real_integral m f = &0`,
            SIMP_TAC[measure_real_integral]))) THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `\x:A. (P:A->real) x * (u':A->real) x`]
     (prove(`!m (f:A->real). ~measure_real_integrable m f
                             ==> measure_real_integral m f = &0`,
            SIMP_TAC[measure_real_integral]))) THEN
    ASM_SMT_TAC[]) in
  let u12_signed = prove
   (`!(G:A group) (mu:A measure_space) (h:A->bool) (mh:A measure_space)
      (g:A->real) (w:A->real) (w':A->real).
        left_invariant_measure G mu /\ sigma_finite_measure mu /\
        h subgroup_of G /\ measure_carrier mh = h /\
        sigma_finite_measure mh /\
        pushforward_measure (group_inv G) h mh = mh /\
        (!s. s IN measure_sets mu
             ==> {z | z IN group_carrier G CROSS h /\
                      group_mul G (SND z) (FST z) IN s} IN
                 measure_sets (prod_measure mu mh)) /\
        (!s. s IN measure_sets mu
             ==> {z | z IN group_carrier G CROSS h /\
                      group_mul G (group_inv G (SND z)) (FST z) IN s} IN
                 measure_sets (prod_measure mu mh)) /\
        measure_measurable mu (lift o g) /\
        (!t x. t IN h /\ x IN group_carrier G ==> g(group_mul G t x) = g x) /\
        (!x. x IN group_carrier G ==> &0 <= w x /\ &0 <= w' x) /\
        measure_measurable mu (lift o w) /\ measure_measurable mu (lift o w') /\
        (!x. x IN group_carrier G /\ ~(g x = &0)
             ==> measure_real_integral mh (\t. w(group_mul G t x)) = &1 /\
                 measure_real_integral mh (\t. w'(group_mul G t x)) = &1)
        ==> (measure_real_integrable mu (\x. g x * w x) <=>
             measure_real_integrable mu (\x. g x * w' x)) /\
            measure_real_integral mu (\x. g x * w x) =
            measure_real_integral mu (\x. g x * w' x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G`
    ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:A->real.
        (!x. x IN group_carrier G ==> &0 <= v x)
        ==> ((measure_real_integrable mu (\x. (g:A->real) x * v x) <=>
              measure_real_integrable mu (\x. max (g x) (&0) * v x) /\
              measure_real_integrable mu (\x. max (--(g x)) (&0) * v x)) /\
             (measure_real_integrable mu (\x. g x * v x)
              ==> measure_real_integral mu (\x. g x * v x) =
                  measure_real_integral mu (\x. max (g x) (&0) * v x) -
                  measure_real_integral mu (\x. max (--(g x)) (&0) * v x)))`
    (fun th -> MP_TAC(SPEC `w:A->real` th) THEN
               MP_TAC(SPEC `w':A->real` th)) THENL
     [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!x. x IN measure_carrier (mu:A measure_space)
            ==> max ((g:A->real) x * v x) (&0) = max (g x) (&0) * v x /\
                max (--(g x * v x)) (&0) = max (--(g x)) (&0) * v x /\
                g x * v x = max (g x) (&0) * v x - max (--(g x)) (&0) * v x`
      ASSUME_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `&0 <= (v:A->real) x` MP_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        SPEC_TAC(`(v:A->real) x`,`b:real`) THEN
        SPEC_TAC(`(g:A->real) x`,`a:real`) THEN
        REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `&0 <= a` THENL
         [SUBGOAL_THEN `&0 <= a * b` ASSUME_TAC THENL
           [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
          ASM_SIMP_TAC[REAL_ARITH
           `&0 <= x ==> max x (&0) = x /\ max (--x) (&0) = &0`] THEN
          REAL_ARITH_TAC;
          SUBGOAL_THEN `&0 <= --a` ASSUME_TAC THENL
           [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `&0 <= --(a * b)` ASSUME_TAC THENL
           [REWRITE_TAC[GSYM REAL_MUL_LNEG] THEN ASM_SIMP_TAC[REAL_LE_MUL];
            ALL_TAC] THEN
          ASM_SIMP_TAC[REAL_ARITH
           `&0 <= --x ==> max x (&0) = &0 /\ max (--x) (&0) = --x`] THEN
          REAL_ARITH_TAC];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `\x:A. (g:A->real) x * v x`;
        `\x:A. max ((g:A->real) x) (&0) * v x -
               max (--((g:A->real) x)) (&0) * v x`]
        MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      ANTS_TAC THENL [REWRITE_TAC[] THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`mu:A measure_space`;
        `\x:A. max ((g:A->real) x * v x) (&0)`;
        `\x:A. max ((g:A->real) x) (&0) * v x`]
        MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      ANTS_TAC THENL [REWRITE_TAC[] THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`mu:A measure_space`;
        `\x:A. max (--((g:A->real) x * v x)) (&0)`;
        `\x:A. max (--((g:A->real) x)) (&0) * v x`]
        MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      ANTS_TAC THENL [REWRITE_TAC[] THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`mu:A measure_space`;
        `\x:A. max ((g:A->real) x) (&0) * v x`;
        `\x:A. max (--((g:A->real) x)) (&0) * v x`]
        MEASURE_REAL_INTEGRAL_SUB) THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `\x:A. (g:A->real) x * v x`]
        MEASURE_REAL_INTEGRAL_POSNEG) THEN
      REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `h:A->bool`;
      `mh:A measure_space`; `\x:A. max ((g:A->real) x) (&0)`;
      `w:A->real`; `w':A->real`] u12_core) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_MAX THEN
        ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_NEG;
                      MEASURE_MEASURABLE_REAL_CONST];
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[REAL_ARITH `&0 <= max x (&0)`];
        ASM_SMT_TAC[REAL_ARITH `~(max x (&0) = &0) ==> ~(x = &0)`]];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `h:A->bool`;
      `mh:A measure_space`; `\x:A. max (--((g:A->real) x)) (&0)`;
      `w:A->real`; `w':A->real`] u12_core) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_MAX THEN
        ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_NEG;
                      MEASURE_MEASURABLE_REAL_CONST];
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[REAL_ARITH `&0 <= max x (&0)`];
        ASM_SMT_TAC[REAL_ARITH `~(max (--x) (&0) = &0) ==> ~(x = &0)`]];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `\x:A. (g:A->real) x * w x`]
     (prove(`!m (f:A->real). ~measure_real_integrable m f
                             ==> measure_real_integral m f = &0`,
            SIMP_TAC[measure_real_integral]))) THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `\x:A. (g:A->real) x * w' x`]
     (prove(`!m (f:A->real). ~measure_real_integrable m f
                             ==> measure_real_integral m f = &0`,
            SIMP_TAC[measure_real_integral]))) THEN
    ASM_SMT_TAC[]) in
  prove
   (`!(G:A group) (mu:A measure_space) (h:A->bool) (mh:A measure_space)
     (F:A->complex) (w:A->real) (w':A->real).
          left_invariant_measure G mu /\ sigma_finite_measure mu /\
          h subgroup_of G /\ measure_carrier mh = h /\
          sigma_finite_measure mh /\
          pushforward_measure (group_inv G) h mh = mh /\
          (!s. s IN measure_sets mu
               ==> {z | z IN group_carrier G CROSS h /\
                        group_mul G (SND z) (FST z) IN s} IN
                   measure_sets (prod_measure mu mh)) /\
          (!s. s IN measure_sets mu
               ==> {z | z IN group_carrier G CROSS h /\
                        group_mul G (group_inv G (SND z)) (FST z) IN s} IN
                   measure_sets (prod_measure mu mh)) /\
          measure_measurable mu F /\
          (!t x. t IN h /\ x IN group_carrier G
                 ==> F(group_mul G t x) = F x) /\
          (!x. x IN group_carrier G ==> &0 <= w x) /\
          (!x. x IN group_carrier G ==> &0 <= w' x) /\
          measure_measurable mu (lift o w) /\
          measure_measurable mu (lift o w') /\
          (!x. x IN group_carrier G /\ ~(F x = Cx(&0))
               ==> measure_real_integral mh (\t. w(group_mul G t x)) = &1) /\
          (!x. x IN group_carrier G /\ ~(F x = Cx(&0))
               ==> measure_real_integral mh (\t. w'(group_mul G t x)) = &1)
          ==> measure_integral mu (\x. F x * Cx(w x)) =
              measure_integral mu (\x. F x * Cx(w' x))`,
    MAP_EVERY X_GEN_TAC [`G:A group`; `mu:A measure_space`; `h:A->bool`;
      `mh:A measure_space`; `f:A->complex`; `w:A->real`; `w':A->real`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `f:A->complex`]
      MEASURE_MEASURABLE_COMPONENTWISE) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 2
          ==> (measure_real_integrable mu
                 (\x. ((f:A->complex) x * Cx(w x))$i) <=>
               measure_real_integrable mu (\x. (f x * Cx(w' x))$i)) /\
              measure_real_integral mu (\x. (f x * Cx(w x))$i) =
              measure_real_integral mu (\x. (f x * Cx(w' x))$i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!v:A->real. (\x. ((f:A->complex) x * Cx(v x))$i) = (\x. f x$i * v x)`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
        ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
        REWRITE_TAC[GSYM COMPLEX_CMUL; VECTOR_MUL_COMPONENT] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC(BETA_RULE(ISPECL
       [`G:A group`; `mu:A measure_space`; `h:A->bool`; `mh:A measure_space`;
        `\x:A. (f:A->complex) x$i`; `w:A->real`; `w':A->real`] u12_signed)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        X_GEN_TAC `x:A` THEN STRIP_TAC THEN
        SUBGOAL_THEN `~((f:A->complex) x = Cx(&0))` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `~((f:A->complex) x$i = &0)` THEN
          ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT];
          ASM_SMT_TAC[]]];
      ALL_TAC] THEN
    REWRITE_TAC[measure_integral; measure_integrable; DIMINDEX_2] THEN
    SUBGOAL_THEN
     `(!i. 1 <= i /\ i <= 2
           ==> measure_real_integrable mu
                 (\x. ((f:A->complex) x * Cx(w x))$i)) <=>
      (!i. 1 <= i /\ i <= 2
           ==> measure_real_integrable mu (\x. (f x * Cx(w' x))$i))`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2]);;

(* Uniqueness for a generic group: for a locally compact second countable    *)
(* Hausdorff topological group G, a continuous endomorphism s, d in G whose  *)
(* twisted centralizer {x | x^-1 d s(x) = d} is abelian, Haar measures mu on *)
(* G and nu on the twisted centralizer and a bounded Borel measurable psi :  *)
(* G -> real^2, any two twisted orbital integrals of psi are equal (by       *)
(* INTEGRAL_MUL_EQ_INTEGRAL_MUL_OF_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE with F *)
(* x = psi(x^-1 d s(x))).                                                    *)
let IS_TWISTED_ORBITAL_INTEGRAL_ON_UNIQUE = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (mu:A measure_space)
    (nu:A measure_space) (psi:A->real^2) (v1:real^2) (v2:real^2).
    topological_group G top /\ hausdorff_space top /\
    locally_compact_space top /\ second_countable top /\
    group_homomorphism(G,G) s /\ continuous_map (top,top) s /\
    d IN group_carrier G /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G /\
           group_mul G (group_mul G (group_inv G x) d) (s x) = d /\
           group_mul G (group_mul G (group_inv G y) d) (s y) = d
           ==> group_mul G x y = group_mul G y x) /\
    haar_measure G top mu /\
    haar_measure
     (subgroup_generated G
       {x | x IN group_carrier G /\
            group_mul G (group_mul G (group_inv G x) d) (s x) = d})
     (subtopology top
       {x | x IN group_carrier G /\
            group_mul G (group_mul G (group_inv G x) d) (s x) = d})
     nu /\
    borel_measurable_map (top,euclidean) psi /\
    (?C. !x. x IN group_carrier G ==> norm(psi x) <= C) /\
    is_twisted_orbital_integral_on G top s d mu nu psi v1 /\
    is_twisted_orbital_integral_on G top s d mu nu psi v2
    ==> v1 = v2`,
  let u1_sub = prove
   (`!(G:A group) (s:A->A) (d:A).
       group_homomorphism(G,G) s /\ d IN group_carrier G
       ==> {x | x IN group_carrier G /\
                group_mul G (group_mul G (group_inv G x) d) (s x) = d}
           subgroup_of G`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REWRITE_TAC[GROUP_ID];
      ASM_REWRITE_TAC[] THEN GROUP_TAC;
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      UNDISCH_TAC
       `group_mul G (group_mul G (group_inv G x) d) ((s:A->A) x) = d` THEN
      GROUP_TAC;
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(s:A->A) x IN group_carrier G /\ s y IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      TRANS_TAC EQ_TRANS
       `group_mul G (group_mul G (group_inv G y)
          (group_mul G (group_mul G (group_inv G x) d) ((s:A->A) x))) (s y)`
              THEN
      CONJ_TAC THENL [GROUP_TAC; ASM_REWRITE_TAC[]]]) in
  let u1_supp = prove
   (`!(G:A group) (top:A topology) (w:A->real).
       topspace top = group_carrier G /\
       compact_in top (top closure_of {x | ~(w x = &0)})
       ==> ?k. compact_in top k /\
               !x. x IN group_carrier G /\ ~(x IN k) ==> w x = &0`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `top closure_of {x:A | ~((w:A->real) x = &0)}` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
    MP_TAC(ISPECL [`top:A topology`; `{x:A | ~((w:A->real) x = &0)}`]
      CLOSURE_OF_SUBSET_INTER) THEN
    ASM_REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[]) in
  let u1_sgen = CONJUNCT2 SUBGROUP_GENERATED in
  let u1_ctac =
    REPEAT(FIRST [CONJ_TAC; MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL;
                  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV]) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; ETA_AX] in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `tz = {x | x IN group_carrier G /\
              group_mul G (group_mul G (group_inv G x) d) ((s:A->A) x) = d}`
                  THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (s:A->A) x IN group_carrier G) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> s(group_mul G x y) = group_mul G (s x) (s y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,G) (s:A->A)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(tz:A->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "tz" THEN MATCH_MP_TAC u1_sub THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `!x:A. x IN tz <=>
     x IN group_carrier G /\
     group_mul G (group_mul G (group_inv G x) d) ((s:A->A) x) = d`
  (LABEL_TAC "intz") THENL
   [EXPAND_TAC "tz" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `closed_in top (tz:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `continuous_map (top,top)
        (\x. group_mul G (group_mul G (group_inv G x) d) ((s:A->A) x))`
    MP_TAC THENL [u1_ctac; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `{d:A}` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] CLOSED_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
    ASM_SIMP_TAC[IN_SING] THEN
    MATCH_MP_TAC(TAUT `p ==> (p ==> q) ==> q`) THEN
    ASM_SMT_TAC[T1_SPACE_CLOSED_IN_SING; HAUSDORFF_IMP_T1_SPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN `pushforward_measure (group_inv G) (tz:A->bool) nu = nu`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (tz:A->bool)`;
                   `subtopology top (tz:A->bool)`; `nu:A measure_space`]
      HAAR_MEASURE_PUSHFORWARD_INV) THEN
    ASM_SIMP_TAC[u1_sgen; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SECOND_COUNTABLE_SUBTOPOLOGY] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_RIGHT_INVARIANT_CENTRAL_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`subtopology top (tz:A->bool)`; `tz:A->bool`;
                          `{group_id G:A}`] THEN
    ASM_SIMP_TAC[u1_sgen; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SECOND_COUNTABLE_SUBTOPOLOGY; SUBSET_REFL; COMPACT_IN_SING;
                 TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_SING; GROUP_ID] THEN
    REPEAT CONJ_TAC THEN REMOVE_THEN "intz" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `borel_measurable_map (top,euclidean)
     (\x. (psi:A->real^2)
            (group_mul G (group_inv G x) (group_mul G d ((s:A->A) x))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\x. (psi:A->real^2)
            (group_mul G (group_inv G x) (group_mul G d ((s:A->A) x)))) =
      psi o (\x. group_mul G (group_inv G x) (group_mul G d (s x)))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN u1_ctac;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?C. !x. x IN group_carrier G
            ==> norm((psi:A->real^2)
                  (group_mul G (group_inv G x)
                    (group_mul G d ((s:A->A) x)))) <= C`
  ASSUME_TAC THENL
   [EXISTS_TAC `C:real` THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN tz /\ x IN group_carrier G
          ==> (psi:A->real^2)
                (group_mul G (group_inv G (group_mul G t x))
                  (group_mul G d ((s:A->A) (group_mul G t x)))) =
              psi(group_mul G (group_inv G x) (group_mul G d (s x)))`
  ASSUME_TAC THENL
   [REMOVE_THEN "intz" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(s:A->A) t IN group_carrier G /\ s x IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `group_mul G (group_mul G (group_inv G t) d) ((s:A->A) t) = d` THEN
    GROUP_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `is_twisted_orbital_integral_on G top (s:A->A) d mu nu (psi:A->real^2) v2`
       THEN
  UNDISCH_TAC
   `is_twisted_orbital_integral_on G top (s:A->A) d mu nu (psi:A->real^2) v1`
       THEN
  REWRITE_TAC[is_twisted_orbital_integral_on; twisted_section_fn_on] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:A->real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:A->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(?k. compact_in top k /\
         !x. x IN group_carrier G /\ ~(x IN k) ==> (w1:A->real) x = &0) /\
    (?k. compact_in top k /\
         !x. x IN group_carrier G /\ ~(x IN k) ==> (w2:A->real) x = &0)`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC u1_supp THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL] THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  MATCH_MP_TAC
    INTEGRAL_MUL_EQ_INTEGRAL_MUL_OF_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE THEN
  MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`; `tz:A->bool`;
                        `nu:A measure_space`] THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0]);;

(* For a field l with a nonarchimedean absolute value f whose closed unit    *)
(* ball is compact, the metric topology of f is locally compact.             *)
let LOCALLY_COMPACT_SPACE_ABSOLUTE_VALUE_COMPACT_UNIT_BALL = prove
 (`!(l:B ring) (f:B->real).
     field l /\ nonarchimedean_absolute_value l f /\
     compact_in (mtopology(absolute_value_metric l f))
       (mcball (absolute_value_metric l f) (ring_0 l,&1))
     ==> locally_compact_space (mtopology(absolute_value_metric l f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  REWRITE_TAC[locally_compact_space; TOPSPACE_MTOPOLOGY] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  EXISTS_TAC `mcball (absolute_value_metric l f) (y:B,&1)` THEN
  EXISTS_TAC `mcball (absolute_value_metric l f) (y:B,&1)` THEN
  ASM_SIMP_TAC[OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD; REAL_LT_01; SUBSET_REFL;
               CENTRE_IN_MCBALL; ABSOLUTE_VALUE_METRIC_FIELD; REAL_POS] THEN
  SUBGOAL_THEN
   `mcball (absolute_value_metric l f) (y:B,&1) =
    IMAGE (\z. ring_add l y z)
          (mcball (absolute_value_metric l (f:B->real)) (ring_0 l,&1))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:B` THEN
    REWRITE_TAC[IN_IMAGE; IN_MCBALL] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_0] THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `ring_sub l z (y:B)` THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_LZERO; ABSOLUTE_VALUE_NEG] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE `z:B = ring_add l y (ring_sub l z y)`) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`l:B ring`; `f:B->real`; `ring_sub l (y:B) z`]
          ABSOLUTE_VALUE_NEG) THEN
        ASM_SIMP_TAC[RING_SUB; RING_NEG_SUB]];
      DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      SUBGOAL_THEN `ring_sub l y (ring_add l y w):B = ring_neg l w`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub l y (ring_add l y w):B = ring_neg l w`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `(f:B->real)(ring_sub l (ring_0 l) (w:B)) <= &1` THEN
      ASM_SIMP_TAC[RING_SUB_LZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `mtopology(absolute_value_metric l (f:B->real))` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[METRIC_CONTINUOUS_MAP] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_ADD] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `e:real`] THEN STRIP_TAC THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub l (ring_add l y a) (ring_add l y z):B = ring_sub l a z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub l (ring_add l y a) (ring_add l y z):B = ring_sub l a z`) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* In the same setting, the metric topology of f is second countable (it is  *)
(* separable and metrizable).                                                *)
let SECOND_COUNTABLE_ABSOLUTE_VALUE_COMPACT_UNIT_BALL = prove
 (`!(l:B ring) (f:B->real).
     field l /\ nonarchimedean_absolute_value l f /\
     compact_in (mtopology(absolute_value_metric l f))
       (mcball (absolute_value_metric l f) (ring_0 l,&1))
     ==> second_countable (mtopology(absolute_value_metric l f))`,
  let h2_lindsep = prove
   (`!m:A metric. lindelof_space (mtopology m) ==> separable_space (mtopology
       m)`,
    GEN_TAC THEN REWRITE_TAC[lindelof_space; separable_space;
        TOPSPACE_MTOPOLOGY] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!n. ?t. COUNTABLE t /\ t SUBSET mspace m /\
              UNIONS (IMAGE (\x:A. mball m (x,inv(&n + &1))) t) = mspace m`
    MP_TAC THENL
     [X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
        `IMAGE (\x:A. mball m (x,inv(&n + &1))) (mspace m)`) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FORALL_IN_IMAGE; OPEN_IN_MBALL] THEN
        REWRITE_TAC[UNIONS_IMAGE; EXTENSION; IN_ELIM_THM] THEN
        X_GEN_TAC `y:A` THEN EQ_TAC THENL
         [MESON_TAC[MBALL_SUBSET_MSPACE; SUBSET];
          DISCH_TAC THEN EXISTS_TAC `y:A` THEN
          ASM_SIMP_TAC[CENTRE_IN_MBALL; REAL_LT_INV_EQ;
                       REAL_ARITH `&0 < &n + (&1:real)`]];
        REWRITE_TAC[CONJ_ASSOC; COUNTABLE_SUBSET_IMAGE] THEN MESON_TAC[]];
      REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:num->A->bool` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `UNIONS (IMAGE (t:num->A->bool) (:num))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_UNIONS THEN
      ASM_SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; FORALL_IN_IMAGE];
      ASM_REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    REWRITE_TAC[METRIC_CLOSURE_OF; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_ARCH_INV]) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[EXTENSION; UNIONS_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:A` THEN CONJ_TAC THENL
     [REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM; IN_UNIV] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MBALL]) THEN REWRITE_TAC[IN_MBALL] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `inv(&n + &1) < r` MP_TAC THENL
     [TRANS_TAC REAL_LET_TRANS `inv(&n)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1] THEN
      REAL_ARITH_TAC;
      ASM_MESON_TAC[MDIST_SYM; REAL_LT_TRANS]]) in
  let h2_lind = prove
   (`!(l:B ring) (f:B->real).
       field l /\ nonarchimedean_absolute_value l f /\
       compact_in (mtopology(absolute_value_metric l f))
         (mcball (absolute_value_metric l f) (ring_0 l,&1))
       ==> lindelof_space (mtopology(absolute_value_metric l f))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
    SUBGOAL_THEN
     `?a:B. a IN ring_carrier l /\ &1 <= (f:B->real) a /\
            !x. x IN ring_carrier l ==> ?n. f x <= f a pow n`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `?b:B. b IN ring_carrier l /\ &1 < (f:B->real) b` THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `b:B` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        ASM_MESON_TAC[REAL_ARCH_POW; REAL_LT_IMP_LE];
        EXISTS_TAC `ring_1 l:B` THEN
        ASM_SIMP_TAC[RING_1; ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL; REAL_POW_ONE;
                     REAL_LE_REFL] THEN
        ASM_MESON_TAC[REAL_NOT_LT]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `f:B->real`] TOPOLOGICAL_RING_ABSOLUTE_VALUE)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`mtopology(absolute_value_metric (l:B ring) (f:B->real))`;
      `IMAGE (\n. IMAGE (\y. ring_mul l (ring_pow l (a:B) n) y)
                    (mcball (absolute_value_metric l (f:B->real)) (ring_0
                        l,&1)))
             (:num)`] LINDELOF_SPACE_UNIONS) THEN
    ANTS_TAC THENL
     [SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; FORALL_IN_IMAGE; IN_UNIV] THEN
      X_GEN_TAC `n:num` THEN
      MATCH_MP_TAC COMPACT_IMP_LINDELOF_SPACE THEN
      MATCH_MP_TAC COMPACT_SPACE_SUBTOPOLOGY THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `mtopology(absolute_value_metric (l:B ring) (f:B->real))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID] THEN
      REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_MTOPOLOGY] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_POW];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM SUBTOPOLOGY_TOPSPACE] THEN AP_TERM_TAC THEN
    REWRITE_TAC[TOPSPACE_MTOPOLOGY] THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD]
        THEN
    REWRITE_TAC[EXTENSION; UNIONS_IMAGE; IN_ELIM_THM; IN_UNIV; IN_IMAGE] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [REWRITE_TAC[IN_MCBALL] THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_POW];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
    ABBREV_TAC `c = ring_pow l (a:B) n` THEN
    SUBGOAL_THEN `(c:B) IN ring_carrier l /\ (f:B->real) c = f a pow n /\ &1 <=
        f c`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL;
                   REAL_POW_LE_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->real)(ring_0 l) = &0` ASSUME_TAC THENL
     [ASM_SMT_TAC[absolute_value; RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN `~(c:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `&1 <= (f:B->real) c` THEN
      UNDISCH_TAC `(c:B) = ring_0 l` THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l c (ring_mul l (ring_inv l c) x):B = x`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV; RING_MUL_LID];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul l (ring_inv l c) x:B` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_MCBALL] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_0; RING_MUL; RING_INV] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_SIMP_TAC[RING_SUB_LZERO; RING_MUL; RING_INV; ABSOLUTE_VALUE_NEG] THEN
    MP_TAC(ISPECL [`l:B ring`; `f:B->real`; `c:B`;
                   `ring_mul l (ring_inv l c) x:B`] ABSOLUTE_VALUE_MUL) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (f:B->real) c` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC I [GSYM(MATCH_MP REAL_LE_LMUL_EQ th)]) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SEPARABLE_METRIZABLE_IMP_SECOND_COUNTABLE THEN
  ASM_SIMP_TAC[h2_lindsep; h2_lind; METRIZABLE_SPACE_MTOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* Untwisted orbital integrals.                                              *)
(* ------------------------------------------------------------------------- *)

(* A section function for d, nu and psi is a nonnegative Borel measurable w  *)
(* with compact support whose nu-integral of t -> w(t x) is 1 whenever       *)
(* psi(x^-1 d x) is nonzero.                                                 *)
let section_fn_on = new_definition
 `section_fn_on (G:A group) (top:A topology) (d:A)
    (nu:A measure_space) (psi:A->real^N) (w:A->real) <=>
    (!x. &0 <= w x) /\
    borel_measurable_map (top,euclideanreal) w /\
    compact_in top (top closure_of {x | ~(w x = &0)}) /\
    (!x. x IN group_carrier G /\
         ~(psi(group_mul G (group_inv G x) (group_mul G d x)) = vec 0)
         ==> measure_real_integral nu (\t. w(group_mul G t x)) = &1)`;;

(* An orbital integral of psi at d is the mu-integral of w(x) psi(x^-1 d x)  *)
(* for a section function w for d, nu and psi.                               *)
let is_orbital_integral_on = new_definition
 `is_orbital_integral_on (G:A group) (top:A topology) (d:A)
    (mu:A measure_space) (nu:A measure_space) (psi:A->real^N) (v:real^N) <=>
    ?w. section_fn_on G top d nu psi w /\
        v = measure_integral mu
              (\x. w x %
                   psi(group_mul G (group_inv G x) (group_mul G d x)))`;;

(* A section function is a twisted section function for the identity map.    *)
let SECTION_FN_ON_TWISTED = prove
 (`!(G:A group) (top:A topology) (d:A) (nu:A measure_space) (psi:A->real^N)
    (w:A->real).
    section_fn_on G top d nu psi w <=>
    twisted_section_fn_on G top (\x. x) d nu psi w`,
  REWRITE_TAC[section_fn_on; twisted_section_fn_on]);;

(* An orbital integral is a twisted orbital integral for the identity map.   *)
let IS_ORBITAL_INTEGRAL_ON_TWISTED = prove
 (`!(G:A group) (top:A topology) (d:A) (mu:A measure_space)
    (nu:A measure_space) (psi:A->real^N) (v:real^N).
    is_orbital_integral_on G top d mu nu psi v <=>
    is_twisted_orbital_integral_on G top (\x. x) d mu nu psi v`,
  REWRITE_TAC[is_orbital_integral_on; is_twisted_orbital_integral_on;
              SECTION_FN_ON_TWISTED]);;

(* Over any ring, the centralizer of d in GL_2 is abelian when the           *)
(* discriminant tr(d)^2 - 4 det(d) of d is a unit.                           *)
let GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN = prove
 (`!(r:A ring) (d:A^2^2) (x:A^2^2) (y:A^2^2).
    d IN group_carrier(general_linear_group r) /\
    ring_unit r
     (ring_sub r (ring_pow r (ring_matrix_trace r d) 2)
       (ring_mul r (ring_of_num r 4) (ring_matrix_det r d))) /\
    x IN group_centralizer (general_linear_group r) {d} /\
    y IN group_centralizer (general_linear_group r) {d}
    ==> group_mul (general_linear_group r) x y =
        group_mul (general_linear_group r) y x`,
  let FA = prove
   (`!P. (!m:A^2^2. P m) <=> (!a b c d. P(ring_mat2 a b c d))`,
    MESON_TAC[RING_MAT2_EXPAND]) in
  let COMM2U = prove
   (`!(r:A ring) (N:A^2^2) (X:A^2^2) (Y:A^2^2) (i:A).
       ring_matrix r N /\ ring_matrix r X /\ ring_matrix r Y /\
       i IN ring_carrier r /\
       ring_mul r
        (ring_sub r (ring_pow r (ring_matrix_trace r N) 2)
          (ring_mul r (ring_of_num r 4) (ring_matrix_det r N))) i =
       ring_1 r /\
       ring_matrix_mul r X N = ring_matrix_mul r N X /\
       ring_matrix_mul r Y N = ring_matrix_mul r N Y
       ==> ring_matrix_mul r X Y = ring_matrix_mul r Y X`,
    REWRITE_TAC[FA; RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; RING_MATRIX_TRACE_MAT2;
                 RING_MATRIX_DET_MAT2] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[IMP_IMP] THEN
    W(fun (_,w) -> let fvs = frees w in
      ACCEPT_TAC(SPECL fvs (RING_RULE(list_mk_forall(fvs,w)))))) in
  REPEAT GEN_TAC THEN REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN MATCH_MP_TAC COMM2U THEN
  MAP_EVERY EXISTS_TAC [`d:A^2^2`; `i:A`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
  ASM_SMT_TAC[]);;

(* For a Hausdorff, locally compact, second countable topological group G, d *)
(* in G with abelian centralizer, Haar measures mu on G and nu on the        *)
(* centralizer of d and a bounded Borel measurable psi, any two orbital      *)
(* integrals of psi are equal.                                               *)
let IS_ORBITAL_INTEGRAL_ON_UNIQUE = prove
 (`!(G:A group) (top:A topology) (d:A) (mu:A measure_space)
    (nu:A measure_space) (psi:A->real^2) (v1:real^2) (v2:real^2).
    topological_group G top /\ hausdorff_space top /\
    locally_compact_space top /\ second_countable top /\
    d IN group_carrier G /\
    (!x y. x IN group_centralizer G {d} /\ y IN group_centralizer G {d}
           ==> group_mul G x y = group_mul G y x) /\
    haar_measure G top mu /\
    haar_measure (subgroup_generated G (group_centralizer G {d}))
                 (subtopology top (group_centralizer G {d})) nu /\
    borel_measurable_map (top,euclidean) psi /\
    (?C. !x. x IN group_carrier G ==> norm(psi x) <= C) /\
    is_orbital_integral_on G top d mu nu psi v1 /\
    is_orbital_integral_on G top d mu nu psi v2
    ==> v1 = v2`,
  let CEQ = prove
   (`!(G:A group) (d:A).
       d IN group_carrier G
       ==> {x | x IN group_carrier G /\
                group_mul G (group_mul G (group_inv G x) d) x = d} =
           group_centralizer G {d}`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[group_centralizer; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
    ASM_REWRITE_TAC[MESON[]
       `(!y:A. P y /\ y = d ==> Q y) <=> (P d ==> Q d)`] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`;
      `group_mul G (group_mul G (group_inv G x) d) (x:A)`; `d:A`]
      GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID] THEN
    MESON_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier (G:A group) /\ y IN group_carrier G /\
          group_mul G (group_mul G (group_inv G x) d) x = d /\
          group_mul G (group_mul G (group_inv G y) d) y = d
          ==> group_mul G x y = group_mul G y x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `d:A`] CEQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `d:A`] CEQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun ceq ->
    MATCH_MP_TAC(ISPECL [`G:A group`; `top:A topology`; `(\x. x):A->A`]
      IS_TWISTED_ORBITAL_INTEGRAL_ON_UNIQUE) THEN
    MAP_EVERY EXISTS_TAC
     [`d:A`; `mu:A measure_space`; `nu:A measure_space`; `psi:A->real^2`] THEN
    BETA_TAC THEN
    REWRITE_TAC[ceq; GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
                GSYM IS_ORBITAL_INTEGRAL_ON_TWISTED]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* For a Hausdorff, locally compact, second countable topological ring r, d  *)
(* in GL_2(r) regular semisimple (unit discriminant), Haar measures mu on    *)
(* GL_2(r) and nu on the centralizer of d and a bounded Borel measurable     *)
(* psi, any two orbital integrals of psi are equal.                          *)
let IS_ORBITAL_INTEGRAL_ON_UNIQUE_REGULAR_SEMISIMPLE = prove
 (`!(r:A ring) (top:A topology) (d:A^2^2) (mu:(A^2^2)measure_space)
    (nu:(A^2^2)measure_space) (psi:A^2^2->real^2) (v1:real^2) (v2:real^2).
    topological_ring r top /\ hausdorff_space top /\
    locally_compact_space top /\ second_countable top /\
    d IN group_carrier(general_linear_group r) /\
    ring_unit r
     (ring_sub r (ring_pow r (ring_matrix_trace r d) 2)
       (ring_mul r (ring_of_num r 4) (ring_matrix_det r d))) /\
    haar_measure (general_linear_group r) (general_linear_topology r top) mu /\
    haar_measure
     (subgroup_generated (general_linear_group r)
       (group_centralizer (general_linear_group r) {d}))
     (subtopology (general_linear_topology r top)
       (group_centralizer (general_linear_group r) {d}))
     nu /\
    borel_measurable_map (general_linear_topology r top,euclidean) psi /\
    (?C. !x. x IN group_carrier(general_linear_group r)
             ==> norm(psi x) <= C) /\
    is_orbital_integral_on (general_linear_group r)
      (general_linear_topology r top) d mu nu psi v1 /\
    is_orbital_integral_on (general_linear_group r)
      (general_linear_topology r top) d mu nu psi v2
    ==> v1 = v2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  MP_TAC(ISPECL
   [`general_linear_group (r:A ring):(A^2^2)group`;
    `general_linear_topology (r:A ring) (top:A topology):(A^2^2)topology`;
    `d:A^2^2`; `mu:(A^2^2)measure_space`; `nu:(A^2^2)measure_space`;
    `psi:A^2^2->real^2`; `v1:real^2`; `v2:real^2`]
   IS_ORBITAL_INTEGRAL_ON_UNIQUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `d:A^2^2`]
      GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN) THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[]]);;

(* For c > 0, the real integral of f against the measure m scaled by c is c  *)
(* times its real integral against m.                                        *)
let MEASURE_REAL_INTEGRAL_MEASURE_SCALE = prove
 (`!(m:A measure_space) (f:A->real) (c:real).
    &0 < c
    ==> measure_real_integral (measure_scale c m) f =
        c * measure_real_integral m f`,
  let RIC = prove
   (`!(g:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
        MATCH_MP REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in
  let INT = prove
   (`!(m:A measure_space) (c:real) (g:A->real).
       &0 < c
       ==> (measure_real_integrable (measure_scale c m) g <=>
            measure_real_integrable m g)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~((c:real) = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[measure_real_integrable; measure_measurable;
                 MEASURE_SCALE_COMPONENTS; RIC]) in
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `measure_real_integrable (m:A measure_space) (f:A->real)`
  THENL [ALL_TAC; ASM_SIMP_TAC[measure_real_integral; INT; REAL_MUL_RZERO]] THEN
  SUBGOAL_THEN
   `!g:A->real.
      (!x:A. x IN measure_carrier (m:A measure_space) ==> &0 <= g x) /\
      measure_real_integrable m g
      ==> measure_real_integral (measure_scale (c:real) m) g =
          c * measure_real_integral m g`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_real_integrable (measure_scale (c:real) (m:A measure_space))
        (g:A->real) /\
      (!x:A. x IN measure_carrier(measure_scale c m) ==> &0 <= g x)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[INT; MEASURE_SCALE_COMPONENTS]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS] THEN
    MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
    MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
      MEASURE_REAL_INTEGRABLE_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (measure_scale (c:real) (m:A measure_space))
      (f:A->real)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[INT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  MP_TAC(ISPECL [`measure_scale (c:real) (m:A measure_space)`; `f:A->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_SUB_LDISTRIB; REAL_LE_MAX; REAL_LE_REFL]);;

(* For a topological group G with a compact open subgroup k0, d in G, a      *)
(* closed subgroup H of G that is abelian with a Haar measure nu, and a      *)
(* compact D such that x is in H D whenever psi(x^-1 d x) is nonzero, there  *)
(* is a locally constant section function for d, nu and psi.                 *)
let SECTION_FN_ON_EXISTS_LOCALLY_CONSTANT = prove
 (`!(G:A group) (top:A topology) (k0:A->bool) (d:A) (nu:A measure_space)
    (psi:A->real^N) (H:A->bool) (D:A->bool).
     topological_group G top /\
     k0 subgroup_of G /\ compact_in top k0 /\ open_in top k0 /\
     H subgroup_of G /\ closed_in top H /\
     (!s t. s IN H /\ t IN H ==> group_mul G s t = group_mul G t s) /\
     haar_measure (subgroup_generated G H) (subtopology top H) nu /\
     compact_in top D /\
     (!x. x IN group_carrier G /\
          ~(psi(group_mul G (group_inv G x) (group_mul G d x)) = vec 0)
          ==> ?t y. t IN H /\ y IN D /\ x = group_mul G t y)
     ==> ?w. section_fn_on G top d nu psi w /\
             (!x. x IN topspace top
                  ==> ?u. open_in top u /\ x IN u /\
                          !y. y IN u ==> w y = w x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `k0:A->bool`; `H:A->bool`;
                 `nu:A measure_space`; `D:A->bool`]
         EXISTS_IS_LOCALLY_CONSTANT_INTEGRAL_SUBGROUP_MUL_EQ_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real`
   (CONJUNCTS_THEN2 (LABEL_TAC "nn") (CONJUNCTS_THEN2 (LABEL_TAC "lc")
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:A->bool` (LABEL_TAC "sp"))
      (LABEL_TAC "int"))))) THEN
  EXISTS_TAC `w:A->real` THEN CONJ_TAC THENL
    [ALL_TAC; USE_THEN "lc" ACCEPT_TAC] THEN
  REWRITE_TAC[section_fn_on] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "nn" ACCEPT_TAC;
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN USE_THEN "lc" ACCEPT_TAC;
    USE_THEN "sp" (STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `k:A->bool` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    ONCE_REWRITE_TAC[CLOSURE_OF_RESTRICT] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `topspace top INTER {x:A | ~((w:A->real) x = &0)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN REWRITE_TAC[SUBSET_REFL] THEN
      REWRITE_TAC[closed_in; INTER_SUBSET] THEN
      ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
      REWRITE_TAC[IN_DIFF; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      REMOVE_THEN "lc" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[SUBSET; IN_DIFF; IN_INTER; IN_ELIM_THM] THEN
      ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    REPEAT STRIP_TAC THEN USE_THEN "int" MATCH_MP_TAC THEN ASM_SMT_TAC[]]);;

(* For a Hausdorff, locally compact, second countable topological group G, d *)
(* in G with a closed conjugacy class and a compact S, there is a compact W  *)
(* such that every x in G with x^-1 d x in S is t w with t in the            *)
(* centralizer of d and w in W.                                              *)
let GROUP_CONJ_COMPACT_PREIMAGE_CLOSED_ORBIT =
  let t5_sigc, t5_open, t5_grp, t5_abs =
    let t5_sigc = prove
     (`!(top:A topology).
            hausdorff_space top /\ locally_compact_space top /\
            second_countable top
            ==> ?c. COUNTABLE c /\ (!k. k IN c ==> compact_in top k) /\
                    UNIONS c = topspace top`,
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `b:(A->bool)->bool` STRIP_ASSUME_TAC o
        GEN_REWRITE_RULE I [second_countable]) THEN
      EXISTS_TAC `IMAGE (\v. top closure_of v)
        {v:A->bool | v IN b /\ compact_in top (top closure_of v)}` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
        EXISTS_TAC `b:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
        REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE; CLOSURE_OF_SUBSET_TOPSPACE];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o
        GEN_REWRITE_RULE I [locally_compact_space]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
       (X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`u:A->bool`; `x:A`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `top closure_of (v:A->bool) SUBSET k` ASSUME_TAC THENL
       [MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
        ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `k:A->bool` THEN
        ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF];
        ASM_MESON_TAC[CLOSURE_OF_SUBSET; OPEN_IN_SUBSET; SUBSET]]) in
    let t5_open = prove
     (`!(G:A group) (tg:A topology) (s:A->A) (d:A).
            topological_group G tg /\ hausdorff_space tg /\
            locally_compact_space tg /\ second_countable tg /\
            group_homomorphism(G,G) s /\ continuous_map (tg,tg) s /\
            d IN group_carrier G /\
            closed_in tg (IMAGE (\x. group_mul G (group_mul G (group_inv G x) d)
                (s x))
                           (group_carrier G))
            ==> open_map
                 (tg,subtopology tg
                       (IMAGE (\x. group_mul G (group_mul G (group_inv G x) d)
                         (s
                           x))
                             (group_carrier G)))
                 (\g. group_mul G (group_mul G g d) (group_inv G (s g)))`,
      REPEAT GEN_TAC THEN
      ABBREV_TAC `orb = IMAGE (\x. group_mul G (group_mul G (group_inv G x) d)
          ((s:A->A) x))
                         (group_carrier G)` THEN
      STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
          [topological_group]) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism])
        THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
      SUBGOAL_THEN `(d:A) IN orb` ASSUME_TAC THENL
       [EXPAND_TAC "orb" THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `group_id G:A` THEN
        ASM_SIMP_TAC[GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `continuous_map (prod_topology tg (subtopology tg orb),subtopology tg
         orb)
          (\z. group_mul G (group_mul G (FST z) (SND z))
                           (group_inv G ((s:A->A) (FST z))))`
      ASSUME_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
            ASM_REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
            MP_TAC(ISPECL [`tg:A topology`; `subtopology tg (orb:A->bool)`]
              CONTINUOUS_MAP_SND) THEN
            SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY];
            MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `(\z:A#A. (s:A->A) (FST z)) = s o FST` SUBST1_TAC THENL
             [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
            MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
            EXISTS_TAC `tg:A topology` THEN
            ASM_REWRITE_TAC[CONTINUOUS_MAP_FST]];
          REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY; SUBSET;
                      FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_INTER;
                      FST; SND] THEN
          ASM_REWRITE_TAC[] THEN
          MAP_EVERY X_GEN_TAC [`g:A`; `e:A`] THEN STRIP_TAC THEN
          UNDISCH_TAC `(e:A) IN orb` THEN EXPAND_TAC "orb" THEN
          REWRITE_TAC[IN_IMAGE] THEN
          DISCH_THEN(X_CHOOSE_THEN `x:A`
            (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
          EXISTS_TAC `group_mul G x (group_inv G g):A` THEN
          ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_MUL; GROUP_INV_INV;
                       GROUP_MUL_ASSOC] THEN
          MATCH_MP_TAC(GSYM GROUP_MUL_ASSOC) THEN
          ASM_SMT_TAC[GROUP_MUL; GROUP_INV]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!y. y IN topspace (subtopology tg orb)
            ==> ?g. g IN group_carrier G /\
                    group_mul G (group_mul G g d) (group_inv G ((s:A->A) g)) =
                      y`
      ASSUME_TAC THENL
       [X_GEN_TAC `y:A` THEN REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
        EXPAND_TAC "orb" THEN REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
        EXISTS_TAC `group_inv G x:A` THEN
        ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!g h e. g IN group_carrier G /\ h IN group_carrier G /\
                e IN topspace (subtopology tg orb)
                ==> group_mul G (group_mul G (group_mul G g h) e)
                      (group_inv G ((s:A->A) (group_mul G g h))) =
                    group_mul G
                      (group_mul G g
                        (group_mul G (group_mul G h e) (group_inv G (s h))))
                      (group_inv G (s g))`
      ASSUME_TAC THENL
       [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(s:A->A) g IN group_carrier G /\ s h IN group_carrier G`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `group_inv G ((s:A->A) g) IN group_carrier G /\
                      group_inv G (s h) IN group_carrier G`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_INV_MUL] THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `subtopology tg
        (orb:A->bool)`;
        `\g e:A. group_mul G (group_mul G g e) (group_inv G ((s:A->A) g))`;
          `d:A`]
        OPEN_MAP_TRANSITIVE_GROUP_ACTION) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(MATCH_MP_TAC t5_sigc THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      ASM_SIMP_TAC[HAUSDORFF_SPACE_SUBTOPOLOGY;
          LOCALLY_COMPACT_SPACE_CLOSED_SUBSET;
        TOPSPACE_SUBTOPOLOGY; IN_INTER; GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID;
        GROUP_MUL_RID]) in
    let t5_grp = prove
     (`!(G:A group) a b c e f.
            a IN group_carrier G /\ b IN group_carrier G /\
            c IN group_carrier G /\ e IN group_carrier G /\
            f IN group_carrier G /\
            group_mul G (group_mul G (group_inv G a) b) c =
            group_mul G (group_mul G e b) (group_inv G f)
            ==> group_mul G (group_mul G (group_inv G (group_mul G a e)) b)
                  (group_mul G c f) = b`,
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
      GROUP_TAC) in
    let t5_abs = prove
     (`!(G:A group) (tg:A topology) (s:A->A) (d:A) (S:A->bool).
            topological_group G tg /\ hausdorff_space tg /\
            locally_compact_space tg /\ second_countable tg /\
            group_homomorphism(G,G) s /\ continuous_map (tg,tg) s /\
            d IN group_carrier G /\
            closed_in tg
             (IMAGE (\x. group_mul G (group_mul G (group_inv G x) d) (s x))
                    (group_carrier G)) /\
            compact_in tg S
            ==> ?W. compact_in tg W /\
                    !x. x IN group_carrier G /\
                        group_mul G (group_mul G (group_inv G x) d) (s x) IN S
                        ==> ?t w. t IN group_carrier G /\
                                  group_mul G (group_mul G (group_inv G t) d)
                                    (s t) = d /\
                                  w IN W /\ x = group_mul G t w`,
      REPEAT GEN_TAC THEN
      ABBREV_TAC `orb = IMAGE (\x. group_mul G (group_mul G (group_inv G x) d)
                                     ((s:A->A) x)) (group_carrier G)` THEN
      STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
          [topological_group]) THEN
      MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `s:A->A`; `d:A`] t5_open)
        THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism])
        THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
      FIRST_ASSUM(MP_TAC o SPEC `group_id G:A` o
        GEN_REWRITE_RULE I [locally_compact_space]) THEN
      ASM_REWRITE_TAC[GROUP_ID] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
       (X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `compact_in (subtopology tg orb) (S INTER orb:A->bool)`
      MP_TAC THENL
       [ASM_SIMP_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET;
           COMPACT_INTER_CLOSED_IN];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC
       `IMAGE (\g. IMAGE (\y. group_mul G (group_mul G y d)
                                (group_inv G ((s:A->A) y)))
                         (left_coset G g u)) (group_carrier G)` o
        CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
          FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[open_map]) THEN
          MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `g:A`; `u:A->bool`]
            OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[SUBSET; IN_INTER; UNIONS_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `y:A` THEN STRIP_TAC THEN
        UNDISCH_TAC `(y:A) IN orb` THEN EXPAND_TAC "orb" THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `x:A`
          (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
        EXISTS_TAC `group_inv G x:A` THEN ASM_SIMP_TAC[GROUP_INV] THEN
        REWRITE_TAC[IN_IMAGE; LEFT_COSET_AS_IMAGE] THEN
        EXISTS_TAC `group_inv G x:A` THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
          EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_RID;
            GROUP_INV]];
        ALL_TAC] THEN
      REWRITE_TAC[EXISTS_FINITE_SUBSET_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `fs:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cov")))) THEN
      EXISTS_TAC `UNIONS (IMAGE (\g. IMAGE (\z. group_inv G (group_mul G g z))
        k)
                         (fs:A->bool))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC COMPACT_IN_UNIONS THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
        REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
        MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `tg:A topology` THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
        ASM SET_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      REMOVE_THEN "cov" (MP_TAC o SPEC
        `group_mul G (group_mul G (group_inv G x) d) ((s:A->A) x)` o
        REWRITE_RULE[SUBSET]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_INTER] THEN EXPAND_TAC "orb" THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM; IN_IMAGE; LEFT_COSET_AS_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))))
              THEN
      SUBGOAL_THEN `(g:A) IN group_carrier G /\ (z:A) IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ASM SET_TAC[]; ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`group_mul G x (group_mul G g z):A`;
                            `group_inv G (group_mul G g z):A`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL];
        SUBGOAL_THEN
         `(s:A->A) (group_mul G x (group_mul G g z)) =
          group_mul G (s x) (s (group_mul G g z))`
        SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
        MATCH_MP_TAC t5_grp THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[GROUP_MUL];
        REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM; IN_IMAGE] THEN
        EXISTS_TAC `g:A` THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        GROUP_TAC]) in
    t5_sigc, t5_open, t5_grp, t5_abs in
  prove
   (`!(G:A group) (tg:A topology) (d:A) (S:A->bool).
          topological_group G tg /\ hausdorff_space tg /\
          locally_compact_space tg /\ second_countable tg /\
          d IN group_carrier G /\
          closed_in tg
           (IMAGE (\x. group_mul G (group_mul G (group_inv G x) d) x)
                  (group_carrier G)) /\
          compact_in tg S
          ==> ?W. compact_in tg W /\
                  !x. x IN group_carrier G /\
                      group_mul G (group_inv G x) (group_mul G d x) IN S
                      ==> ?t w. t IN group_centralizer G {d} /\
                                w IN W /\ x = group_mul G t w`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `\x:A. x`; `d:A`; `S:A->bool`]
      t5_abs) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `W:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
    SUBGOAL_THEN `group_mul G (group_mul G (group_inv G x) d) (x:A) IN S`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV]; ALL_TAC]
      THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `group_mul G t (d:A) =
                  group_mul G t (group_mul G (group_mul G (group_inv G t) d) t)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[];
      SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_RINV;
               GROUP_MUL_LID; ASSUME `(t:A) IN group_carrier G`;
               ASSUME `(d:A) IN group_carrier G`]]);;

(* For a Hausdorff topological ring l and d in GL_2(l), the e in GL_2(l)     *)
(* with the trace and the determinant of d form a closed set.                *)
let GENERAL_LINEAR_GROUP_2_TRACE_DET_FIBRE_CLOSED = prove
 (`!(l:B ring) (top:B topology) (d:B^2^2).
      topological_ring l top /\ hausdorff_space top /\
      d IN group_carrier(general_linear_group l)
      ==> closed_in (general_linear_topology l top)
           {e:B^2^2 | e IN group_carrier(general_linear_group l) /\
                      ring_matrix_trace l e = ring_matrix_trace l d /\
                      ring_matrix_det l e = ring_matrix_det l d}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
    SUBGOAL_THEN
     `continuous_map (general_linear_topology (l:B ring) (top:B topology),top)
        (\m:B^2^2. ring_matrix_trace l m) /\
      continuous_map (general_linear_topology (l:B ring) (top:B topology),top)
        (\m:B^2^2. ring_matrix_det l m)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THENL
       [EXISTS_TAC `\m:B^2^2. ring_add l (m$1$1) (m$2$2)`;
        EXISTS_TAC `\m:B^2^2. ring_sub l (ring_mul l (m$1$1) (m$2$2))
                                         (ring_mul l (m$1$2) (m$2$1))`] THEN
      SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GENERAL_LINEAR_GROUP;
               IN_ELIM_THM; RING_MATRIX_TRACE_DET_2] THEN
      REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD ORELSE
              MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB ORELSE
              MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL) THEN
             ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; DIMINDEX_2; ARITH];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `!s t. closed_in (tp:(B^2^2)topology) (s INTER t) /\ s INTER t = u ==>
         closed_in tp u`) THEN
    MAP_EVERY EXISTS_TAC
     [`{e | e IN topspace(general_linear_topology (l:B ring) (top:B topology))
            /\ (\e:B^2^2. ring_matrix_trace l e) e IN
               {ring_matrix_trace l (d:B^2^2)}}`;
      `{e | e IN topspace(general_linear_topology (l:B ring) (top:B topology))
            /\ (\e:B^2^2. ring_matrix_det l e) e IN
               {ring_matrix_det l (d:B^2^2)}}`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THEN
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `top:B topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CLOSED_IN_HAUSDORFF_SING THEN ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[ring_matrix_trace; RING_SUM; RING_MATRIX_DET];
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_SING;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      GEN_TAC THEN CONV_TAC TAUT]);;

(* If d is in GL_2(R) and every g in GL_2(R) with the trace and the          *)
(* determinant of d has a vector (p,q) such that (p,q) and g(p,q) form an    *)
(* invertible matrix, then the conjugacy class of d is the set of e in       *)
(* GL_2(R) with the trace and the determinant of d.                          *)
let GENERAL_LINEAR_GROUP_2_CONJ_ORBIT_TRACE_DET =
  let cyc =
    let grp1 = prove
     (`!G (P:B) d C.
          P IN group_carrier G /\ d IN group_carrier G /\ C IN group_carrier G
            /\
          group_mul G d P = group_mul G P C
          ==> P IN group_carrier G /\
              group_mul G (group_inv G P) (group_mul G d P) = C`,
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_RULE
       `group_mul G (group_inv G (P:B)) (group_mul G P C) = C`])
    and detc = RING_RULE
     `ring_sub (R:A ring) (ring_mul R (ring_0 R) y)
        (ring_mul R (ring_neg R x) (ring_1 R)) = x`
    and glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
    prove
    (`!(R:A ring) a b c e p q.
        ring_mat2 a b c e IN group_carrier(general_linear_group R) /\
        p IN ring_carrier R /\ q IN ring_carrier R /\
        ring_unit R (ring_matrix_det R
          (ring_mat2 p (ring_add R (ring_mul R a p) (ring_mul R b q))
                     q (ring_add R (ring_mul R c p) (ring_mul R e q)):A^2^2))
        ==> ?P. P IN group_carrier(general_linear_group R) /\
                group_mul (general_linear_group R)
                  (group_inv (general_linear_group R) P)
                  (group_mul (general_linear_group R) (ring_mat2 a b c e) P) =
                ring_mat2 (ring_0 R)
                  (ring_neg R (ring_matrix_det R (ring_mat2 a b c e)))
                  (ring_1 R) (ring_matrix_trace R (ring_mat2 a b c e))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `p:A` (concl th) && free_in `a:A` (concl th))) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2; RING_ADD;
      RING_MUL] THEN
    DISCH_TAC THEN
    EXISTS_TAC `ring_mat2 p (ring_add R (ring_mul R a p) (ring_mul R b q))
                  q (ring_add R (ring_mul R c p) (ring_mul R e q)):A^2^2` THEN
    MATCH_MP_TAC grp1 THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; glmul; RING_MATRIX_MUL_MAT2;
                 RING_MAT2_EQ; RING_ADD; RING_MUL; RING_SUB; RING_NEG; RING_0;
                 RING_1; detc] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_MATRIX_MUL_MAT2 (rand
      w))) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_SUB; RING_MUL; RING_ADD] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN RING_TAC) in
  let conj =
    let grp2 = prove
     (`!G (d:B) g P Q.
          d IN group_carrier G /\ g IN group_carrier G /\
          P IN group_carrier G /\ Q IN group_carrier G /\
          group_mul G (group_inv G P) (group_mul G d P) =
          group_mul G (group_inv G Q) (group_mul G g Q)
          ==> ?x. x IN group_carrier G /\
                  g = group_mul G (group_inv G x) (group_mul G d x)`,
      REPEAT STRIP_TAC THEN EXISTS_TAC `group_mul G P (group_inv G Q):B` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_RULE
       `group_mul G (group_inv G (group_mul G P (group_inv G Q)))
          (group_mul G d (group_mul G P (group_inv G Q))) =
        group_mul G Q (group_mul G (group_mul G (group_inv G P)
          (group_mul G d P)) (group_inv G (Q:B)))`] THEN
      ASM_SIMP_TAC[GROUP_RULE
       `group_mul G Q (group_mul G (group_mul G (group_inv G Q)
          (group_mul G g Q)) (group_inv G Q)) = (g:B)`]) in
    prove
    (`!(R:A ring) (d:A^2^2) g p q p' q'.
        d IN group_carrier(general_linear_group R) /\
        g IN group_carrier(general_linear_group R) /\
        ring_matrix_trace R g = ring_matrix_trace R d /\
        ring_matrix_det R g = ring_matrix_det R d /\
        p IN ring_carrier R /\ q IN ring_carrier R /\
        p' IN ring_carrier R /\ q' IN ring_carrier R /\
        ring_unit R (ring_matrix_det R
          (ring_mat2 p (ring_add R (ring_mul R (d$1$1) p) (ring_mul R (d$1$2)
            q))
                     q (ring_add R (ring_mul R (d$2$1) p) (ring_mul R (d$2$2)
                       q)))) /\
        ring_unit R (ring_matrix_det R
          (ring_mat2 p' (ring_add R (ring_mul R (g$1$1) p') (ring_mul R (g$1$2)
            q'))
                     q' (ring_add R (ring_mul R (g$2$1) p') (ring_mul R (g$2$2)
                       q'))))
        ==> ?x. x IN group_carrier(general_linear_group R) /\
                g = group_mul (general_linear_group R)
                      (group_inv (general_linear_group R) x)
                      (group_mul (general_linear_group R) d x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:A ring`; `(d:A^2^2)$1$1`; `(d:A^2^2)$1$2`;
      `(d:A^2^2)$2$1`;
                   `(d:A^2^2)$2$2`; `p:A`; `q:A`] cyc) THEN
    MP_TAC(ISPECL [`R:A ring`; `(g:A^2^2)$1$1`; `(g:A^2^2)$1$2`;
      `(g:A^2^2)$2$1`;
                   `(g:A^2^2)$2$2`; `p':A`; `q':A`] cyc) THEN
    REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:A^2^2` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `P:A^2^2` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC grp2 THEN
    MAP_EVERY EXISTS_TAC [`P:A^2^2`; `Q:A^2^2`] THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(R:A ring) (d:A^2^2).
        d IN group_carrier(general_linear_group R) /\
        (!g:A^2^2. g IN group_carrier(general_linear_group R) /\
             ring_matrix_trace R g = ring_matrix_trace R d /\
             ring_matrix_det R g = ring_matrix_det R d
             ==> ?p q. p IN ring_carrier R /\ q IN ring_carrier R /\
                       ring_unit R (ring_matrix_det R
                         (ring_mat2 p (ring_add R (ring_mul R (g$1$1) p)
                                                  (ring_mul R (g$1$2) q))
                                    q (ring_add R (ring_mul R (g$2$1) p)
                                                  (ring_mul R (g$2$2) q)))))
        ==> IMAGE (\x. group_mul (general_linear_group R)
                         (group_mul (general_linear_group R)
                           (group_inv (general_linear_group R) x) d) x)
                  (group_carrier(general_linear_group R)) =
            {e:A^2^2 | e IN group_carrier(general_linear_group R) /\
                       ring_matrix_trace R e = ring_matrix_trace R d /\
                       ring_matrix_det R e = ring_matrix_det R d}`,
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `g:A^2^2` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:A^2^2` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      CONJ_TAC THENL [ASM_MESON_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_RULE
       `group_mul G (group_mul G (group_inv G x) d) x =
        group_mul G (group_inv G x)
          (group_mul G d (group_inv G (group_inv G (x:A^2^2))))`] THEN
      MP_TAC(ISPECL [`general_linear_group(R:A ring):(A^2^2)group`; `x:A^2^2`]
        GROUP_INV) THEN ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`group_inv (general_linear_group R) (x:A^2^2)`,`z:A^2^2`) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_CONJUGATE; RING_MATRIX_TRACE_CONJUGATE];
      STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `d:A^2^2`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:A^2^2`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `p':A` (X_CHOOSE_THEN `q':A` STRIP_ASSUME_TAC))
        THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC))
        THEN
      MP_TAC(ISPECL [`R:A ring`; `d:A^2^2`; `g:A^2^2`; `p:A`; `q:A`; `p':A`;
        `q':A`]
        conj) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A^2^2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `x:A^2^2` THEN ASM_SIMP_TAC[GROUP_RULE
       `group_mul G (group_mul G (group_inv G x) d) x =
        group_mul G (group_inv G x) (group_mul G d (x:A^2^2))`]]);;

(* In a local ring R, if the discriminant (a + e)^2 - 4 (a e - b c) is a     *)
(* unit, then one of c, -b and (c + e) - (a + b) is a unit.                  *)
let LOCAL_RING_DISCRIMINANT_UNIT_CYCLIC_CASES =
  let addnu = prove
   (`!R x y:A. local_ring R /\ x IN ring_carrier R /\ y IN ring_carrier R /\
              ~ring_unit R x /\ ~ring_unit R y
              ==> ~ring_unit R (ring_add R x y)`,
    REWRITE_TAC[LOCAL_RING_IDEAL_NONUNITS; ring_ideal; SUBSET; IN_ELIM_THM]
      THEN
    MESON_TAC[]) in
  let unitadd = prove
   (`!R u n:A. local_ring R /\ u IN ring_carrier R /\ n IN ring_carrier R /\
              ring_unit R u /\ ~ring_unit R n
              ==> ring_unit R (ring_add R u n)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:A ring`; `ring_add R u n:A`; `ring_neg R n:A`] addnu)
      THEN
    ASM_SIMP_TAC[RING_ADD; RING_NEG; RING_UNIT_NEG_EQ] THEN
    SUBGOAL_THEN `ring_add R (ring_add R u n) (ring_neg R n) = u:A`
    SUBST1_TAC THENL [RING_TAC; ASM_MESON_TAC[]]) in
  prove
 (`!R a b c e:A.
     local_ring R /\ a IN ring_carrier R /\ b IN ring_carrier R /\
     c IN ring_carrier R /\ e IN ring_carrier R /\
     ring_unit R
      (ring_sub R (ring_pow R (ring_add R a e) 2)
        (ring_mul R (ring_of_num R 4)
          (ring_sub R (ring_mul R a e) (ring_mul R b c))))
     ==> ring_unit R c \/ ring_unit R (ring_neg R b) \/
         ring_unit R (ring_sub R (ring_add R c e) (ring_add R a b))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `ring_unit R (c:A)` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_UNIT_NEG_EQ] THEN
  ASM_CASES_TAC `ring_unit R (b:A)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_unit R (ring_sub R e a:A)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_unit R (ring_pow R (ring_sub R e a) 2:A)` MP_TAC THENL
     [SUBGOAL_THEN
       `ring_pow R (ring_sub R e a) 2 =
        ring_add R
        (ring_sub R (ring_pow R (ring_add R a e) 2)
         (ring_mul R (ring_of_num R 4)
           (ring_sub R (ring_mul R a e) (ring_mul R b c))))
        (ring_neg R (ring_mul R (ring_of_num R 4) (ring_mul R b c))):A`
      SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
      MATCH_MP_TAC unitadd THEN
      ASM_SIMP_TAC[RING_SUB; RING_POW; RING_MUL; RING_ADD; RING_OF_NUM;
                   RING_NEG; RING_UNIT_NEG_EQ; RING_UNIT_MUL_EQ] THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ASM_SIMP_TAC[RING_UNIT_POW_EQ; RING_SUB; ARITH_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub R (ring_add R c e) (ring_add R a b) =
    ring_add R (ring_sub R e a) (ring_add R c (ring_neg R b)):A`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC unitadd THEN ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_NEG] THEN
  MATCH_MP_TAC addnu THEN ASM_SIMP_TAC[RING_NEG; RING_UNIT_NEG_EQ]);;

(* For a number field k, d in GL_2(A_k) whose discriminant tr(d)^2 - 4       *)
(* det(d) is a unit and a compact C, there is a compact D such that every x  *)
(* in GL_2(A_k) with x^-1 d x in C is t y with t in the centralizer of d and *)
(* y in D.                                                                   *)
let GENERAL_LINEAR_GROUP_2_CONJ_COMPACT_PREIMAGE_ADELE =
  let red1 = prove
   (`!(k:A ring)
     (d:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     (C:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool).
      number_field k /\
      d IN group_carrier(general_linear_group(adele_ring k)) /\
      closed_in (general_linear_topology (adele_ring k) (adele_topology k))
       (IMAGE (\x. group_mul (general_linear_group(adele_ring k))
                    (group_mul (general_linear_group(adele_ring k))
                      (group_inv (general_linear_group(adele_ring k)) x) d) x)
              (group_carrier(general_linear_group(adele_ring k)))) /\
      compact_in (general_linear_topology (adele_ring k) (adele_topology k)) C
      ==> ?D. compact_in
               (general_linear_topology (adele_ring k) (adele_topology k)) D /\
              !x. x IN group_carrier(general_linear_group(adele_ring k)) /\
                  group_mul (general_linear_group(adele_ring k))
                   (group_inv (general_linear_group(adele_ring k)) x)
                   (group_mul (general_linear_group(adele_ring k)) d x) IN C
                  ==> ?t y. t IN group_centralizer
                                  (general_linear_group(adele_ring k)) {d} /\
                            y IN D /\
                            x = group_mul (general_linear_group(adele_ring k))
                                  t y`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_CONJ_COMPACT_PREIMAGE_CLOSED_ORBIT THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY;
                 HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
                 LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY] THEN
    MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[]) in
  let cycprod =
    let unitprod = prove
     (`!(r:A ring) (s:B ring) x y.
          ring_unit (prod_ring r s) (x,y) <=> ring_unit r x /\ ring_unit s y`,
      REWRITE_TAC[ring_unit; PROD_RING; IN_CROSS; EXISTS_PAIR_THM] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
      MESON_TAC[]) in
    let subprod = prove
     (`!(r:A ring) (s:B ring) x y x' y'.
          ring_sub (prod_ring r s) (x,y) (x',y') =
          (ring_sub r x x',ring_sub s y y')`,
      REWRITE_TAC[ring_sub; PROD_RING] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]) in
    prove
   (`!(R1:A ring) (R2:B ring).
       (!a b c e:A.
         a IN ring_carrier R1 /\ b IN ring_carrier R1 /\
         c IN ring_carrier R1 /\ e IN ring_carrier R1 /\
         ring_unit R1
          (ring_sub R1 (ring_pow R1 (ring_add R1 a e) 2)
            (ring_mul R1 (ring_of_num R1 4)
              (ring_sub R1 (ring_mul R1 a e) (ring_mul R1 b c))))
         ==> ?p q. p IN ring_carrier R1 /\ q IN ring_carrier R1 /\
                   ring_unit R1
                    (ring_sub R1
                      (ring_mul R1 p (ring_add R1 (ring_mul R1 c p)
                                                (ring_mul R1 e q)))
                      (ring_mul R1 (ring_add R1 (ring_mul R1 a p)
                                              (ring_mul R1 b q)) q))) /\
       (!a b c e:B.
         a IN ring_carrier R2 /\ b IN ring_carrier R2 /\
         c IN ring_carrier R2 /\ e IN ring_carrier R2 /\
         ring_unit R2
          (ring_sub R2 (ring_pow R2 (ring_add R2 a e) 2)
            (ring_mul R2 (ring_of_num R2 4)
              (ring_sub R2 (ring_mul R2 a e) (ring_mul R2 b c))))
         ==> ?p q. p IN ring_carrier R2 /\ q IN ring_carrier R2 /\
                   ring_unit R2
                    (ring_sub R2
                      (ring_mul R2 p (ring_add R2 (ring_mul R2 c p)
                                                (ring_mul R2 e q)))
                      (ring_mul R2 (ring_add R2 (ring_mul R2 a p)
                                              (ring_mul R2 b q)) q)))
       ==> (!a b c e:A#B.
         a IN ring_carrier (prod_ring R1 R2) /\ b IN ring_carrier (prod_ring R1
           R2) /\
         c IN ring_carrier (prod_ring R1 R2) /\ e IN ring_carrier (prod_ring R1
           R2) /\
         ring_unit (prod_ring R1 R2)
          (ring_sub (prod_ring R1 R2) (ring_pow (prod_ring R1 R2) (ring_add
            (prod_ring R1 R2) a e) 2)
            (ring_mul (prod_ring R1 R2) (ring_of_num (prod_ring R1 R2) 4)
              (ring_sub (prod_ring R1 R2) (ring_mul (prod_ring R1 R2) a e)
                (ring_mul (prod_ring R1 R2) b c))))
         ==> ?p q. p IN ring_carrier (prod_ring R1 R2) /\ q IN ring_carrier
           (prod_ring R1 R2) /\
                   ring_unit (prod_ring R1 R2)
                    (ring_sub (prod_ring R1 R2)
                      (ring_mul (prod_ring R1 R2) p (ring_add (prod_ring R1 R2)
                        (ring_mul (prod_ring R1 R2) c p)
                                                (ring_mul (prod_ring R1 R2) e
                                                  q)))
                      (ring_mul (prod_ring R1 R2) (ring_add (prod_ring R1 R2)
                        (ring_mul (prod_ring R1 R2) a p)
                                              (ring_mul (prod_ring R1 R2) b q))
                                                q)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a1:A`; `a2:B`; `b1:A`; `b2:B`; `c1:A`; `c2:B`;
                         `e1:A`; `e2:B`] THEN
    REPLICATE_TAC 3 (REWRITE_TAC[PROD_RING; IN_CROSS; RING_POW_PROD_RING;
      RING_OF_NUM_PROD_RING;
                   subprod; unitprod] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV)) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a2:B`; `b2:B`; `c2:B`; `e2:B`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a1:A`; `b1:A`; `c1:A`; `e1:A`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    REPLICATE_TAC 3 (REWRITE_TAC[PROD_RING; IN_CROSS; RING_POW_PROD_RING;
      RING_OF_NUM_PROD_RING;
                   subprod; unitprod] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV)) THEN
    ASM_MESON_TAC[]) in
  let cycsel = prove
   (`!K s a b c e:A.
       field K /\ s subring_of K /\ local_ring (subring_generated K s) /\
       a IN ring_carrier K /\ b IN ring_carrier K /\
       c IN ring_carrier K /\ e IN ring_carrier K /\
       ring_unit K
        (ring_sub K (ring_pow K (ring_add K a e) 2)
          (ring_mul K (ring_of_num K 4)
            (ring_sub K (ring_mul K a e) (ring_mul K b c))))
       ==> ?p q. p IN {ring_0 K, ring_1 K} /\ q IN {ring_0 K, ring_1 K} /\
                 ring_unit K
                  (ring_sub K (ring_mul K p (ring_add K (ring_mul K c p)
                    (ring_mul K e q)))
          (ring_mul K (ring_add K (ring_mul K a p) (ring_mul K b q)) q)) /\
                 (a IN s /\ b IN s /\ c IN s /\ e IN s /\
       ring_unit (subring_generated K s)
        (ring_sub K (ring_pow K (ring_add K a e) 2)
          (ring_mul K (ring_of_num K 4)
            (ring_sub K (ring_mul K a e) (ring_mul K b c))))
                  ==> ring_unit (subring_generated K s)
                       (ring_sub K (ring_mul K p (ring_add K (ring_mul K c p)
                         (ring_mul K e q)))
          (ring_mul K (ring_add K (ring_mul K a p) (ring_mul K b q)) q)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!x:A. ring_unit (subring_generated K s) x ==> ring_unit K x`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
      REWRITE_TAC[ring_unit] THEN ASM_MESON_TAC[subring_of; SUBSET];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `(a:A) IN s /\ b IN s /\ c IN s /\ e IN s /\
       ring_unit (subring_generated K s)
        (ring_sub K (ring_pow K (ring_add K a e) 2)
          (ring_mul K (ring_of_num K 4)
            (ring_sub K (ring_mul K a e) (ring_mul K b c))))` THENL
     [MP_TAC(ISPECL [`subring_generated K s:A ring`; `a:A`; `b:A`; `c:A`; `e:A`]
        LOCAL_RING_DISCRIMINANT_UNIT_CYCLIC_CASES) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED]
                    THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [(MAP_EVERY EXISTS_TAC [`ring_1 K:A`; `ring_0 K:A`] THEN
        REWRITE_TAC[IN_INSERT] THEN
        SUBGOAL_THEN `ring_sub K (ring_mul K (ring_1 K) (ring_add K (ring_mul K
          c (ring_1 K)) (ring_mul K e (ring_0 K))))
          (ring_mul K (ring_add K (ring_mul K a (ring_1 K)) (ring_mul K b
            (ring_0 K))) (ring_0 K)) = c:A` SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_0; RING_1] THEN RING_TAC;
          ASM_MESON_TAC[]]);
        (MAP_EVERY EXISTS_TAC [`ring_0 K:A`; `ring_1 K:A`] THEN
        REWRITE_TAC[IN_INSERT] THEN
        SUBGOAL_THEN `ring_sub K (ring_mul K (ring_0 K) (ring_add K (ring_mul K
          c (ring_0 K)) (ring_mul K e (ring_1 K))))
          (ring_mul K (ring_add K (ring_mul K a (ring_0 K)) (ring_mul K b
            (ring_1 K))) (ring_1 K)) = ring_neg K b:A` SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_0; RING_1] THEN RING_TAC;
          ASM_MESON_TAC[]]);
        (MAP_EVERY EXISTS_TAC [`ring_1 K:A`; `ring_1 K:A`] THEN
        REWRITE_TAC[IN_INSERT] THEN
        SUBGOAL_THEN `ring_sub K (ring_mul K (ring_1 K) (ring_add K (ring_mul K
          c (ring_1 K)) (ring_mul K e (ring_1 K))))
          (ring_mul K (ring_add K (ring_mul K a (ring_1 K)) (ring_mul K b
            (ring_1 K))) (ring_1 K)) = ring_sub K (ring_add K c e) (ring_add K a
              b):A` SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_0; RING_1] THEN RING_TAC;
          ASM_MESON_TAC[]])];
      MP_TAC(ISPECL [`K:A ring`; `a:A`; `b:A`; `c:A`; `e:A`]
        LOCAL_RING_DISCRIMINANT_UNIT_CYCLIC_CASES) THEN
      ASM_SIMP_TAC[FIELD_IMP_LOCAL_RING] THEN STRIP_TAC THENL
       [(MAP_EVERY EXISTS_TAC [`ring_1 K:A`; `ring_0 K:A`] THEN
        REWRITE_TAC[IN_INSERT] THEN
        SUBGOAL_THEN `ring_sub K (ring_mul K (ring_1 K) (ring_add K (ring_mul K
          c (ring_1 K)) (ring_mul K e (ring_0 K))))
          (ring_mul K (ring_add K (ring_mul K a (ring_1 K)) (ring_mul K b
            (ring_0 K))) (ring_0 K)) = c:A` SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_0; RING_1] THEN RING_TAC;
          ASM_MESON_TAC[]]);
        (MAP_EVERY EXISTS_TAC [`ring_0 K:A`; `ring_1 K:A`] THEN
        REWRITE_TAC[IN_INSERT] THEN
        SUBGOAL_THEN `ring_sub K (ring_mul K (ring_0 K) (ring_add K (ring_mul K
          c (ring_0 K)) (ring_mul K e (ring_1 K))))
          (ring_mul K (ring_add K (ring_mul K a (ring_0 K)) (ring_mul K b
            (ring_1 K))) (ring_1 K)) = ring_neg K b:A` SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_0; RING_1] THEN RING_TAC;
          ASM_MESON_TAC[]]);
        (MAP_EVERY EXISTS_TAC [`ring_1 K:A`; `ring_1 K:A`] THEN
        REWRITE_TAC[IN_INSERT] THEN
        SUBGOAL_THEN `ring_sub K (ring_mul K (ring_1 K) (ring_add K (ring_mul K
          c (ring_1 K)) (ring_mul K e (ring_1 K))))
          (ring_mul K (ring_add K (ring_mul K a (ring_1 K)) (ring_mul K b
            (ring_1 K))) (ring_1 K)) = ring_sub K (ring_add K c e) (ring_add K a
              b):A` SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_0; RING_1] THEN RING_TAC;
          ASM_MESON_TAC[]])]]) in
  let cycres =
    let rsub = prove
     (`!k (r:K->A ring) s x y.
          ring_sub (restricted_product_ring k r s) x y =
          RESTRICTION k (\i. ring_sub (r i) (x i) (y i))`,
      REWRITE_TAC[ring_sub; RESTRICTED_PRODUCT_RING; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION]) in
    let rpow = prove
     (`!k (r:K->A ring) s x n.
          ring_pow (restricted_product_ring k r s) x n =
          RESTRICTION k (\i. ring_pow (r i) (x i) n)`,
      GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ring_pow; RESTRICTED_PRODUCT_RING; RESTRICTION_EXTENSION]
        THEN
      SIMP_TAC[RESTRICTION]) in
    let rnum = prove
     (`!k (r:K->A ring) s n.
          ring_of_num (restricted_product_ring k r s) n =
          RESTRICTION k (\i. ring_of_num (r i) n)`,
      GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ring_of_num; RESTRICTED_PRODUCT_RING;
        RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION]) in
    let cs = ISPECL [`(r:K->A ring) i`; `(s:K->A->bool) i`; `(a:K->A) i`;
      `(b:K->A) i`;
                     `(c:K->A) i`; `(e:K->A) i`] cycsel in
    let pp = mk_forall(`i:K`, mk_imp(`(i:K) IN k`, rand(concl cs))) in
    let ev = [rsub; rpow; rnum; RESTRICTED_PRODUCT_RING; RESTRICTION] in
    prove
   (`!k (r:K->A ring) s. (!i. i IN k ==> field(r i) /\ s i subring_of r i /\
     local_ring(subring_generated (r i) (s i))) ==> !a b c e. a IN ring_carrier
     (restricted_product_ring k r s) /\ b IN ring_carrier
       (restricted_product_ring k r s) /\ c IN
     ring_carrier (restricted_product_ring k r s) /\ e IN ring_carrier
       (restricted_product_ring k r s)
     /\ ring_unit (restricted_product_ring k r s) (ring_sub
       (restricted_product_ring k r s) (ring_pow
     (restricted_product_ring k r s) (ring_add (restricted_product_ring k r s) a
       e) 2) (ring_mul
     (restricted_product_ring k r s) (ring_of_num (restricted_product_ring k r
       s) 4) (ring_sub
     (restricted_product_ring k r s) (ring_mul (restricted_product_ring k r s) a
       e) (ring_mul
     (restricted_product_ring k r s) b c)))) ==> ?p q. p IN ring_carrier
       (restricted_product_ring k r
     s) /\ q IN ring_carrier (restricted_product_ring k r s) /\ ring_unit
       (restricted_product_ring k r
     s) (ring_sub (restricted_product_ring k r s) (ring_mul
       (restricted_product_ring k r s) p
     (ring_add (restricted_product_ring k r s) (ring_mul
       (restricted_product_ring k r s) c p)
     (ring_mul (restricted_product_ring k r s) e q))) (ring_mul
       (restricted_product_ring k r s)
     (ring_add (restricted_product_ring k r s) (ring_mul
       (restricted_product_ring k r s) a p)
     (ring_mul (restricted_product_ring k r s) b q)) q))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `!i. i IN k ==> (s:K->A->bool) i subring_of r i` ASSUME_TAC
      THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:K->A`; `b:K->A`; `c:K->A`; `e:K->A`] THEN
    ASM_SIMP_TAC[CONJUNCT1 RESTRICTED_PRODUCT_RING;
      RING_UNIT_RESTRICTED_PRODUCT_RING; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!i:K. i IN k ==> ring_unit ((r:K->A ring) i) (ring_sub
      ((r:K->A ring) i) (ring_pow ((r:K->A ring) i) (ring_add ((r:K->A ring) i)
        (a i) (e
        i)) 2) (ring_mul ((r:K->A ring) i) (ring_of_num ((r:K->A ring) i) 4)
          (ring_sub ((r:K->A ring)
        i) (ring_mul ((r:K->A ring) i) (a i) (e i)) (ring_mul ((r:K->A ring) i)
          (b i) (c i)))))` ASSUME_TAC THENL
     [UNDISCH_TAC `(ring_sub (restricted_product_ring k r s) (ring_pow
       (restricted_product_ring k r s) (ring_add
        (restricted_product_ring k r s) a e) 2) (ring_mul
          (restricted_product_ring k r s) (ring_of_num
        (restricted_product_ring k r s) 4) (ring_sub (restricted_product_ring k
          r s) (ring_mul
        (restricted_product_ring k r s) a e) (ring_mul (restricted_product_ring
          k r s) b c)))) IN cartesian_product k (\i. {y | ring_unit ((r:K->A
            ring) i) y})` THEN
      SIMP_TAC(ev @ [RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM]); ALL_TAC]
        THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; IN_ELIM_THM]) THEN
    SUBGOAL_THEN pp (X_CHOOSE_THEN `p:K->A` (X_CHOOSE_TAC `q:K->A`) o
                     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN MATCH_MP_TAC cycsel THEN
       ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `RESTRICTION k (p:K->A)` THEN EXISTS_TAC `RESTRICTION k (q:K->A)`
      THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN X_GEN_TAC `i:K` THEN
       DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[IN_INSERT;
        NOT_IN_EMPTY] THEN
      SMT_TAC[RING_0; RING_1];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:K->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; SUBSET; IN_ELIM_THM; NOT_IN_EMPTY; RESTRICTION]
        THEN
      X_GEN_TAC `i:K` THEN ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[]
        THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(s:K->A->bool) i subring_of r i` MP_TAC THENL
        [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[subring_of; IN_INSERT; NOT_IN_EMPTY] THEN SMT_TAC[];
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN X_GEN_TAC `i:K` THEN
        DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[IN_INSERT;
        NOT_IN_EMPTY] THEN
      SMT_TAC[RING_0; RING_1];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:K->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; SUBSET; IN_ELIM_THM; NOT_IN_EMPTY; RESTRICTION]
        THEN
      X_GEN_TAC `i:K` THEN ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[]
        THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(s:K->A->bool) i subring_of r i` MP_TAC THENL
        [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[subring_of; IN_INSERT; NOT_IN_EMPTY] THEN SMT_TAC[];
      ONCE_REWRITE_TAC[rsub] THEN REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT;
        IN_ELIM_THM] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN SIMP_TAC(ASSUME `(i:K) IN k` :: ev)
        THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[] THEN
        SMT_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{i | i IN k /\ ~(((a:K->A) i) IN s i)} UNION {i | i IN k /\
        ~(((b:K->A) i) IN s i)} UNION {i |
        i IN k /\ ~(((c:K->A) i) IN s i)} UNION {i | i IN k /\ ~(((e:K->A) i) IN
          s i)} UNION {i | i IN
        k /\ ~ring_unit (subring_generated (r i) (s i)) ((ring_sub
          (restricted_product_ring k r s)
        (ring_pow (restricted_product_ring k r s) (ring_add
          (restricted_product_ring k r s) a e) 2)
        (ring_mul (restricted_product_ring k r s) (ring_of_num
          (restricted_product_ring k r s) 4)
        (ring_sub (restricted_product_ring k r s) (ring_mul
          (restricted_product_ring k r s) a e)
        (ring_mul (restricted_product_ring k r s) b c)))) i)}` THEN
      ASM_REWRITE_TAC[FINITE_UNION] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IMP_CONJ] THEN SIMP_TAC ev THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:K`)
        THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT]) in
  let cycfin = prove
   (`!r:A ring. dedekind_domain r ==> !a b c e. a IN ring_carrier
     (finite_adele_ring r) /\ b IN
     ring_carrier (finite_adele_ring r) /\ c IN ring_carrier (finite_adele_ring
       r) /\ e IN
     ring_carrier (finite_adele_ring r) /\ ring_unit (finite_adele_ring r)
       (ring_sub
     (finite_adele_ring r) (ring_pow (finite_adele_ring r) (ring_add
       (finite_adele_ring r) a e) 2)
     (ring_mul (finite_adele_ring r) (ring_of_num (finite_adele_ring r) 4)
       (ring_sub
     (finite_adele_ring r) (ring_mul (finite_adele_ring r) a e) (ring_mul
       (finite_adele_ring r) b
     c)))) ==> ?p q. p IN ring_carrier (finite_adele_ring r) /\ q IN
       ring_carrier (finite_adele_ring
     r) /\ ring_unit (finite_adele_ring r) (ring_sub (finite_adele_ring r)
       (ring_mul
     (finite_adele_ring r) p (ring_add (finite_adele_ring r) (ring_mul
       (finite_adele_ring r) c p)
     (ring_mul (finite_adele_ring r) e q))) (ring_mul (finite_adele_ring r)
       (ring_add
     (finite_adele_ring r) (ring_mul (finite_adele_ring r) a p) (ring_mul
       (finite_adele_ring r) b q))
     q))`,
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[finite_adele_ring] THEN
    MATCH_MP_TAC cycres THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `integral_domain(adic_completion_ring r (P:A->bool))`
      ASSUME_TAC THENL
     [ASM_MESON_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN]; ALL_TAC]
       THEN
    MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
      FIELD_OF_FRACTIONS_FRACTION_RING) THEN
    ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
    SUBGOAL_THEN `local_ring(adic_completion_ring r (P:A->bool))` ASSUME_TAC
      THENL
     [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] LOCAL_ADIC_COMPLETION_RING) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[DEDEKIND_IMP_NOETHERIAN;
         DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL]; SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS] THEN
    MP_TAC(ISPECL [`adic_completion_ring r (P:A->bool)`; `subring_generated
      (fraction_ring(adic_completion_ring r (P:A->bool))) (IMAGE
        (ring_fractionate
        (adic_completion_ring r (P:A->bool)) {a | ring_regular
          (adic_completion_ring r (P:A->bool))
        a}) (ring_carrier(adic_completion_ring r (P:A->bool))))`]
          ISOMORPHIC_RING_LOCALITY) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[isomorphic_ring] THEN EXISTS_TAC `ring_fractionate
       (adic_completion_ring r (P:A->bool)) {a | ring_regular
         (adic_completion_ring r (P:A->bool)) a}` THEN
      MP_TAC(ISPECL [`ring_fractionate (adic_completion_ring r (P:A->bool)) {a |
        ring_regular (adic_completion_ring r (P:A->bool)) a}`;
          `adic_completion_ring r (P:A->bool)`;
            `fraction_ring(adic_completion_ring r (P:A->bool))`]
              RING_ISOMORPHISM_ONTO_IMAGE) THEN
      ASM_REWRITE_TAC[ring_image];
      ASM_SMT_TAC[]]) in
  let cycinf =
    let rpow = prove
     (`!(k:A ring) z n. ring_pow (infinite_adele_ring k) z n =
                        RESTRICTION (complex_embeddings k) (\g. z g pow n)`,
      GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ring_pow; INFINITE_ADELE_RING; complex_pow; BETA_THM] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION])
    and rnum = prove
     (`!(k:A ring) n. ring_of_num (infinite_adele_ring k) n =
                      RESTRICTION (complex_embeddings k) (\g. Cx(&n))`,
      GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ring_of_num; INFINITE_ADELE_RING; BETA_THM] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; ADD1; GSYM REAL_OF_NUM_ADD; CX_ADD])
    and uni = prove
     (`!(k:A ring) z. ring_unit (infinite_adele_ring k) z <=>
         z IN ring_carrier(infinite_adele_ring k) /\
         !s. s IN complex_embeddings k ==> ~(z s = Cx(&0))`,
      REPEAT GEN_TAC THEN REWRITE_TAC[ring_unit] THEN
      ASM_CASES_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
      ASM_REWRITE_TAC[] THEN EQ_TAC THENL
       [REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING] THEN
        DISCH_THEN(X_CHOOSE_THEN `w:(A->complex)->complex` STRIP_ASSUME_TAC)
          THEN
        X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o C AP_THM `s:A->complex`) THEN
        ASM_SIMP_TAC[RESTRICTION] THEN CONV_TAC COMPLEX_RING;
        DISCH_TAC THEN
        EXISTS_TAC `RESTRICTION (complex_embeddings k)
                     (\s:A->complex. inv((z:(A->complex)->complex) s))` THEN
        CONJ_TAC THENL
         [UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
          SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
            RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
          REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION;
            COMPLEX_EMBEDDINGS_CNJ; CNJ_INV];
          REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
          ASM_SIMP_TAC[RESTRICTION; COMPLEX_MUL_RINV]]]) in
    prove
    (`!k:A ring. !a b c e. a IN ring_carrier (infinite_adele_ring k) /\ b IN
      ring_carrier
     (infinite_adele_ring k) /\ c IN ring_carrier (infinite_adele_ring k) /\ e
       IN ring_carrier
     (infinite_adele_ring k) /\ ring_unit (infinite_adele_ring k) (ring_sub
       (infinite_adele_ring k)
     (ring_pow (infinite_adele_ring k) (ring_add (infinite_adele_ring k) a e) 2)
       (ring_mul
     (infinite_adele_ring k) (ring_of_num (infinite_adele_ring k) 4) (ring_sub
       (infinite_adele_ring k)
     (ring_mul (infinite_adele_ring k) a e) (ring_mul (infinite_adele_ring k) b
       c)))) ==> ?p q. p IN
     ring_carrier (infinite_adele_ring k) /\ q IN ring_carrier
       (infinite_adele_ring k) /\ ring_unit
     (infinite_adele_ring k) (ring_sub (infinite_adele_ring k) (ring_mul
       (infinite_adele_ring k) p
     (ring_add (infinite_adele_ring k) (ring_mul (infinite_adele_ring k) c p)
       (ring_mul
     (infinite_adele_ring k) e q))) (ring_mul (infinite_adele_ring k) (ring_add
       (infinite_adele_ring k)
     (ring_mul (infinite_adele_ring k) a p) (ring_mul (infinite_adele_ring k) b
       q)) q))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[uni] THEN STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION (complex_embeddings k) (\g. if
      (c:(A->complex)->complex) g = Cx(&0) then
       (if (b:(A->complex)->complex) g = Cx(&0) then Cx(&1) else Cx(&0)) else
         Cx(&1))` THEN
    EXISTS_TAC `RESTRICTION (complex_embeddings k) (\g. if
      (c:(A->complex)->complex) g = Cx(&0) then Cx(&1) else Cx(&0))` THEN
    MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
      CONJ_TAC THENL
     [SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
       RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      CONJ_TAC THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
      (SUBGOAL_THEN `(b:(A->complex)->complex) (RESTRICTION (ring_carrier k)
        (cnj o g)) = cnj((b:(A->complex)->complex) g) /\
                    (c:(A->complex)->complex) (RESTRICTION (ring_carrier k) (cnj
                      o g)) = cnj((c:(A->complex)->complex) g)`
       (fun th -> REWRITE_TAC[th; CNJ_EQ_0]) THENL
       [UNDISCH_TAC `(b:(A->complex)->complex) IN
         ring_carrier(infinite_adele_ring k)` THEN
        UNDISCH_TAC `(c:(A->complex)->complex) IN
          ring_carrier(infinite_adele_ring k)` THEN
        REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
          ASM_SIMP_TAC[];
        MAP_EVERY (fun t -> ASM_CASES_TAC t THEN ASM_REWRITE_TAC[CNJ_CX])
         [`(c:(A->complex)->complex) g = Cx(&0)`; `(b:(A->complex)->complex) g =
           Cx(&0)`]]);
      STRIP_TAC THEN CONJ_TAC THENL
       [REPEAT((MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_MUL ORELSE
                MATCH_MP_TAC RING_ADD) THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
                  ALL_TAC] THEN
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[INFINITE_ADELE_RING; INFINITE_ADELE_RING_SUB; rpow; rnum;
        BETA_THM] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MAP_EVERY (fun t -> ASM_CASES_TAC t THEN POP_ASSUM(fun th ->
        REWRITE_TAC[th] THEN MP_TAC th))
       [`(c:(A->complex)->complex) s = Cx(&0)`; `(b:(A->complex)->complex) s =
         Cx(&0)`] THEN
      CONV_TAC COMPLEX_RING]) in
  let cycad = prove
   (`!k:A ring. number_field k ==> !a b c e. a IN ring_carrier (adele_ring k) /\
     b IN ring_carrier
     (adele_ring k) /\ c IN ring_carrier (adele_ring k) /\ e IN ring_carrier
       (adele_ring k) /\ ring_unit
     (adele_ring k) (ring_sub (adele_ring k) (ring_pow (adele_ring k) (ring_add
       (adele_ring k) a e) 2)
     (ring_mul (adele_ring k) (ring_of_num (adele_ring k) 4) (ring_sub
       (adele_ring k) (ring_mul
     (adele_ring k) a e) (ring_mul (adele_ring k) b c)))) ==> ?p q. p IN
       ring_carrier (adele_ring k) /\ q
     IN ring_carrier (adele_ring k) /\ ring_unit (adele_ring k) (ring_sub
       (adele_ring k) (ring_mul
     (adele_ring k) p (ring_add (adele_ring k) (ring_mul (adele_ring k) c p)
       (ring_mul (adele_ring k) e
     q))) (ring_mul (adele_ring k) (ring_add (adele_ring k) (ring_mul
       (adele_ring k) a p) (ring_mul
     (adele_ring k) b q)) q))`,
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[adele_ring] THEN
    MATCH_MP_TAC cycprod THEN CONJ_TAC THENL
     [MATCH_ACCEPT_TAC(SPEC `k:A ring` cycinf);
      MATCH_MP_TAC cycfin THEN ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]]) in
  prove
 (`!(k:A ring)
   (d:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
   (C:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool).
    number_field k /\
    d IN group_carrier(general_linear_group(adele_ring k)) /\
    ring_unit (adele_ring k)
     (ring_sub (adele_ring k)
       (ring_pow (adele_ring k) (ring_matrix_trace (adele_ring k) d) 2)
       (ring_mul (adele_ring k) (ring_of_num (adele_ring k) 4)
         (ring_matrix_det (adele_ring k) d))) /\
    compact_in (general_linear_topology (adele_ring k) (adele_topology k)) C
    ==> ?D. compact_in
             (general_linear_topology (adele_ring k) (adele_topology k)) D /\
            !x. x IN group_carrier(general_linear_group(adele_ring k)) /\
                group_mul (general_linear_group(adele_ring k))
                 (group_inv (general_linear_group(adele_ring k)) x)
                 (group_mul (general_linear_group(adele_ring k)) d x) IN C
                ==> ?t y. t IN group_centralizer
                                (general_linear_group(adele_ring k)) {d} /\
                          y IN D /\
                          x = group_mul (general_linear_group(adele_ring k))
                                t y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC red1 THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`;
    `d:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2`]
        GENERAL_LINEAR_GROUP_2_CONJ_ORBIT_TRACE_DET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC
     `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (adele_ring k)
      (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2) IN
           group_carrier(general_linear_group(adele_ring k))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
      `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2)$1$1 IN ring_carrier(adele_ring k) /\
                  (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)$1$2 IN ring_carrier(adele_ring
                      k) /\
                  (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)$2$1 IN ring_carrier(adele_ring
                      k) /\
                  (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)$2$2 IN ring_carrier(adele_ring
                      k)`
     STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`adele_ring (k:A ring)`;
       `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2)$1$1`;
           `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))^2^2)$1$2`;
                     `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)$2$1`;
                         `(g:(((A->complex)->complex)#
                           ((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool))^2^2)$2$2`] RING_MATRIX_MAT2)
                               THEN
      REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `k:A ring` cycad) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
      [`(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2)$1$1`;
          `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2)$1$2`;
                               `(g:(((A->complex)->complex)#
                                 ((A->bool)->(num->A->bool)#
                                   (num->A->bool)->bool))^2^2)$2$1`;
                                     `(g:(((A->complex)->complex)#
                                       ((A->bool)->(num->A->bool)#
                                         (num->A->bool)->bool))^2^2)$2$2`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`;
        `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2`] RING_MATRIX_TRACE_DET_2) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th); GSYM(CONJUNCT2 th)])
        THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN
        `p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))` (X_CHOOSE_THEN
            `q:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC
        [`p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))`;
            `q:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))`] THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_ADD; RING_MUL]];
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_TRACE_DET_FIBRE_CLOSED THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING;
      HAUSDORFF_SPACE_ADELE_TOPOLOGY]]);;

(* For a Hausdorff, locally compact, second countable topological group G, d *)
(* in G, a closed abelian subgroup H of G with a Haar measure nu, and a      *)
(* compact D such that x is in H D whenever psi(x^-1 d x) is nonzero, there  *)
(* is a continuous section function for d, nu and psi.                       *)
let SECTION_FN_ON_EXISTS_CONTINUOUS_LOCALLY_COMPACT =
  let h3_ury = prove
   (`!(top:A topology) D.
       hausdorff_space top /\ locally_compact_space top /\ compact_in top D
       ==> ?g K. continuous_map (top,euclideanreal) g /\
                 (!x. &0 <= g x /\ g x <= &1) /\
                 (!x. x IN D ==> g x = &1) /\
                 compact_in top K /\ (!x. ~(x IN K) ==> g x = &0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `top:A topology`
      LOCALLY_COMPACT_SPACE_COMPACT_CLOSED_COMPACT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `D:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool` (X_CHOOSE_THEN `l:A->bool`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`subtopology top (l:A->bool)`; `l DIFF u:A->bool`;
                   `D:A->bool`; `&0`; `&1`] URYSOHN_LEMMA) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC COMPACT_HAUSDORFF_OR_REGULAR_IMP_NORMAL_SPACE THEN
        ASM_SIMP_TAC[COMPACT_SPACE_SUBTOPOLOGY; HAUSDORFF_SPACE_SUBTOPOLOGY];
        MATCH_MP_TAC CLOSED_IN_SUBSET_TOPSPACE THEN
        ASM_SIMP_TAC[CLOSED_IN_DIFF] THEN SET_TAC[];
        MATCH_MP_TAC CLOSED_IN_SUBSET_TOPSPACE THEN
        ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN ASM SET_TAC[];
        ASM SET_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `f:A->real` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `!x. x IN l ==> &0 <= (f:A->real) x /\ f x <= &1`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEANREAL; INTER_UNIV;
                  SUBSET; FORALL_IN_IMAGE; IN_INTER; IN_REAL_INTERVAL] THEN
      SUBGOAL_THEN `(l:A->bool) SUBSET topspace top` MP_TAC THENL
       [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; SET_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `\x. if x IN l then (f:A->real) x else &0` THEN
    EXISTS_TAC `l:A->bool` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_CASES THEN
      REWRITE_TAC[SET_RULE `!s:A->bool. {x | x IN s} = s`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[CLOSURE_OF_CLOSED_IN] THEN
        ASM_MESON_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY];
        REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV];
        ASM_SIMP_TAC[frontier_of; CLOSURE_OF_CLOSED_IN; IN_DIFF] THEN
        X_GEN_TAC `x:A` THEN STRIP_TAC THEN
        SUBGOAL_THEN `(u:A->bool) SUBSET top interior_of l` MP_TAC THENL
         [MATCH_MP_TAC INTERIOR_OF_MAXIMAL THEN ASM_REWRITE_TAC[];
          ASM SET_TAC[]]];
      GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN l` (fun th -> REWRITE_TAC[th]) THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[]];
      SIMP_TAC[]]) in
  let h3u_goal =
   `!(G:A group) top (g:A->real) K e.
       topological_group G top /\ continuous_map (top,euclideanreal) g /\
       compact_in top K /\ &0 < e
       ==> ?U. open_in top U /\ group_id G IN U /\
               !y z. y IN K /\ z IN U
                     ==> abs(g(group_mul G y z) - g y) < e` in
  let h3u_top =
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(K:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE; topological_group];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `K:A->bool`;
      `group_id G:A`;
      `{z | z IN topspace(prod_topology top top) /\
            abs((g:A->real)(group_mul G (FST z) (SND z)) - g(FST z)) < e}`]
      TUBE_LEMMA_LEFT) in
  let h3u_b1 =
    SUBGOAL_THEN
     `continuous_map (prod_topology top top,euclideanreal)
       (\z. abs((g:A->real)(group_mul G (FST z) (SND z)) - g(FST z)))`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`prod_topology top top:(A#A)topology`;
                       `top:A topology`; `euclideanreal`;
                       `\z. group_mul G (FST z) (SND z):A`;
                       `g:A->real`] CONTINUOUS_MAP_COMPOSE) THEN
        REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_MESON_TAC[topological_group];
        ASM_SIMP_TAC[CONTINUOUS_MAP_OF_FST]];
      REWRITE_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT] THEN
      SIMP_TAC[]] in
  let h3u_b2 = ASM_MESON_TAC[topological_group; GROUP_ID] in
  let h3u_b3 =
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_SING; IN_ELIM_THM;
                TOPSPACE_PROD_TOPOLOGY] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `z:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; REAL_SUB_REFL; REAL_ABS_0] THEN
    ASM_MESON_TAC[topological_group; GROUP_ID] in
  let h3u_fin =
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool` (X_CHOOSE_THEN `v:A->bool`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:A` THEN X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(y:A,z:A)` o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; SND] THEN ASM SET_TAC[] in
  let h3_unif = prove(h3u_goal,
    h3u_top THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL [h3u_b1; h3u_b2; h3u_b3];
      ALL_TAC] THEN h3u_fin) in
  let h3i_goal =
   `!(G:A group) top H (nu:A measure_space) (g:A->real) K x.
       topological_group G top /\ hausdorff_space top /\
       H subgroup_of G /\ closed_in top H /\
       haar_measure (subgroup_generated G H) (subtopology top H) nu /\
       continuous_map (top,euclideanreal) g /\ compact_in top K /\
       (!y. ~(y IN K) ==> g y = &0) /\ (!y. &0 <= g y /\ g y <= &1) /\
       x IN group_carrier G
       ==> measure_real_integrable nu (\t. g(group_mul G t x))` in
  let h3i_setup =
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [topological_group]); ALL_TAC] THEN
    SUBGOAL_THEN `(H:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]);
      ALL_TAC] THEN
    SUBGOAL_THEN `(K:A->bool) SUBSET topspace top` MP_TAC THENL
     [ASM_SIMP_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `topspace(subtopology top H) = (H:A->bool)` ASSUME_TAC THENL
     [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(H:A->bool) SUBSET group_carrier G` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN group_carrier G
                  ==> continuous_map (top,top) (\y. group_mul G y a)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`top:A topology`; `prod_topology top top:(A#A)topology`;
        `top:A topology`; `\y:A. (y,a:A)`;
        `\z. group_mul G (FST z) (SND z):A`] CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                      CONTINUOUS_MAP_CONST] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [topological_group]); ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    ABBREV_TAC `k' = {t | t IN H /\ group_mul G t x IN (K:A->bool)}` THEN
    SUBGOAL_THEN `compact_in top (k':A->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN `k' = IMAGE (\y. group_mul G y (group_inv G x)) K INTER
                         (H:A->bool)` SUBST1_TAC THENL
       [EXPAND_TAC "k'" THEN
        REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `t:A` THEN EQ_TAC THENL
         [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          EXISTS_TAC `group_mul G t x:A` THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
           [UNDISCH_TAC `(H:A->bool) SUBSET group_carrier G` THEN
            UNDISCH_TAC `(t:A) IN H` THEN SET_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                       GROUP_MUL_RID];
          REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `y:A` THEN
          DISCH_THEN SUBST1_TAC THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]
            THEN
          SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
           [UNDISCH_TAC `(K:A->bool) SUBSET group_carrier G` THEN
            UNDISCH_TAC `(y:A) IN K` THEN SET_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                       GROUP_MUL_RID]];
        MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
        ASM_SIMP_TAC[GROUP_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(k':A->bool) IN measure_finite nu` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN
      EXPAND_TAC "k'" THEN SET_TAC[]; ALL_TAC] in
  let h3i_main =
    MP_TAC(ISPECL [`nu:A measure_space`; `\t. (g:A->real)(group_mul G t x)`;
                   `\t:A. if t IN k' then &1 else &0`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST] THEN CONJ_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `c:real` THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
      SUBGOAL_THEN `continuous_map (subtopology top H,euclideanreal)
                      (\t. (g:A->real)(group_mul G t x))` MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `euclideanreal`;
          `\y. group_mul G y x:A`; `g:A->real`] CONTINUOUS_MAP_COMPOSE) THEN
        REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        REWRITE_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT; real_gt] THEN
        ASM_SIMP_TAC[]];
      X_GEN_TAC `t:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_LE_REFL] THEN
      SUBGOAL_THEN `~(group_mul G t x IN (K:A->bool))`
        (fun th -> ASM_SIMP_TAC[th; REAL_LE_REFL]) THEN
      UNDISCH_TAC `~((t:A) IN k')` THEN EXPAND_TAC "k'" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]] in
  let h3_int = prove(h3i_goal, h3i_setup THEN h3i_main) in
  let h3_bnd = prove
   (`!(nu:A measure_space) f h k e.
       measure_real_integrable nu f /\ measure_real_integrable nu h /\
       (k:A->bool) IN measure_finite nu /\
       (!t. t IN measure_carrier nu
            ==> abs(f t - h t) <= (if t IN k then e else &0))
       ==> abs(measure_real_integral nu f - measure_real_integral nu h)
           <= e * measure_value nu k`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `e:real` o
      MATCH_MP MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    MP_TAC(ISPECL [`nu:A measure_space`; `f:A->real`; `h:A->real`]
      MEASURE_REAL_INTEGRAL_SUB) THEN
    MP_TAC(ISPECL [`nu:A measure_space`; `h:A->real`; `f:A->real`]
      MEASURE_REAL_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_ae nu (\t:A. f t - h t <= (if t IN k then e else &0)) /\
      measure_ae nu (\t:A. h t - f t <= (if t IN k then e else &0))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `t:A` THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:A`) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`nu:A measure_space`; `\t:A. (f:A->real) t - h t`;
                   `\t:A. if t IN k then (e:real) else &0`]
      MEASURE_REAL_INTEGRAL_LE_AE) THEN
    MP_TAC(ISPECL [`nu:A measure_space`; `\t:A. (h:A->real) t - f t`;
                   `\t:A. if t IN k then (e:real) else &0`]
      MEASURE_REAL_INTEGRAL_LE_AE) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC) in
  let h3c_goal =
   `!(G:A group) top H (nu:A measure_space) (g:A->real) K.
       topological_group G top /\ hausdorff_space top /\
       locally_compact_space top /\ H subgroup_of G /\ closed_in top H /\
       haar_measure (subgroup_generated G H) (subtopology top H) nu /\
       continuous_map (top,euclideanreal) g /\ compact_in top K /\
       (!y. ~(y IN K) ==> g y = &0) /\ (!y. &0 <= g y /\ g y <= &1)
       ==> continuous_map (top,euclideanreal)
            (\x. measure_real_integral nu (\t. g(group_mul G t x)))` in
  let h3c_a =
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!x:A. x IN group_carrier G
                  ==> measure_real_integrable nu (\t. g(group_mul G t x))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPECL [`G:A group`; `top:A topology`;
        `H:A->bool`; `nu:A measure_space`; `g:A->real`; `K:A->bool`] h3_int)
          THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    SUBGOAL_THEN `(H:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]);
      ALL_TAC] THEN
    SUBGOAL_THEN `(K:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `topspace(subtopology top H) = (H:A->bool)` ASSUME_TAC THENL
     [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET t ==> t INTER s = s`];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN group_carrier G
                  ==> continuous_map (top,top) (group_mul G a)` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
      MP_TAC(ISPECL [`top:A topology`; `prod_topology top top:(A#A)topology`;
        `top:A topology`; `\y:A. (a:A,y)`;
        `\z. group_mul G (FST z) (SND z):A`] CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                      CONTINUOUS_MAP_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN `!a b:A. a IN group_carrier G /\ b IN group_carrier G
                  ==> group_mul G (group_mul G a b) (group_inv G b) = a`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV;
        GROUP_MUL_RINV; GROUP_MUL_RID]; ALL_TAC] THEN
    REWRITE_TAC[GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC;
                IN_MBALL; REAL_EUCLIDEAN_METRIC; IN_UNIV] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x0:A` THEN DISCH_TAC THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC in
  let h3c_b =
    FIRST_ASSUM(MP_TAC o SPEC `group_id G:A` o
      GEN_REWRITE_RULE I [locally_compact_space]) THEN
    ASM_SIMP_TAC[GROUP_ID] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `k:A->bool`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(k:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `compact_in top (k:A->bool)` THEN
      DISCH_THEN(fun th -> ASSUME_TAC th THEN
        MP_TAC(MATCH_MP COMPACT_IN_SUBSET_TOPSPACE th)) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `kt = IMAGE (\p. group_mul G (FST p) (group_inv G (SND p)))
                       ((K:A->bool) CROSS IMAGE (group_mul G x0) k) INTER H`
                         THEN
    SUBGOAL_THEN `compact_in top (kt:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "kt" THEN MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `prod_topology top top:(A#A)topology` THEN CONJ_TAC THENL
       [REWRITE_TAC[COMPACT_IN_CROSS] THEN ASM_REWRITE_TAC[] THEN
        REPEAT DISJ2_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
        EXISTS_TAC `top:A topology` THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`prod_topology top top:(A#A)topology`;
          `prod_topology top top:(A#A)topology`; `top:A topology`;
          `\p:A#A. (FST p,group_inv G (SND p))`;
          `\z. group_mul G (FST z) (SND z):A`] CONTINUOUS_MAP_COMPOSE) THEN
        REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_FST;
                        CONTINUOUS_MAP_OF_SND; ETA_AX]];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN `(kt:A->bool) IN measure_finite nu` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN
      EXPAND_TAC "kt" THEN SET_TAC[]; ALL_TAC] in
  let p_d1 =
    SUBGOAL_THEN `&0 < e / (abs(measure_value nu (kt:A->bool)) + &1)` ASSUME_TAC
      THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
       ALL_TAC] in
  let p_d2 =
    SUBGOAL_THEN `e / (abs(measure_value nu (kt:A->bool)) + &1) * measure_value
      nu kt < e` ASSUME_TAC THENL
     [ABBREV_TAC `M = measure_value nu (kt:A->bool)` THEN
      SUBGOAL_THEN `&0 < abs M + &1` ASSUME_TAC THENL [REAL_ARITH_TAC; ALL_TAC]
        THEN
      ASM_SIMP_TAC[REAL_FIELD `&0 < c ==> e / c * M = (e * M) / c`;
        REAL_LT_LDIV_EQ] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        ALL_TAC] in
  let p_d3 =
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `g:A->real`; `K:A->bool`;
      `e / (abs(measure_value nu (kt:A->bool)) + &1)`] h3_unif) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `U:A->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `{x | x IN topspace top /\ group_mul G (group_inv G x0) x IN
       (v INTER U INTER {z:A | z IN topspace top /\ group_inv G z IN U})}` in
  let p_e1 = MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN EXISTS_TAC `top:A
    topology` THEN CONJ_TAC in
  let p_f1 = REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC
    GROUP_INV THEN
    FIRST_ASSUM ACCEPT_TAC in
  let p_f2 = REPEAT(MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC) THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) in
  let p_f3 = MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN EXISTS_TAC `top:A
    topology` THEN CONJ_TAC THEN
    REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM ACCEPT_TAC in
  let p_g1 = CONJ_TAC THENL
    [REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN ASM_SIMP_TAC[GROUP_MUL_LINV;
      GROUP_INV_ID; GROUP_ID]; ALL_TAC] in
  let p_h1 = (X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN
    STRIP_TAC THEN
    ABBREV_TAC `z = group_mul G (group_inv G x0) (y:A)`) in
  let p_h2 = (SUBGOAL_THEN `(y:A) IN group_carrier G /\ (z:A) IN group_carrier
    G` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(y:A) IN topspace top` THEN UNDISCH_TAC `(z:A) IN topspace
       top` THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC]) in
  let p_h3 = (SUBGOAL_THEN `y = group_mul G x0 (z:A)` SUBST_ALL_TAC THENL
     [EXPAND_TAC "z" THEN SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
       GROUP_MUL_LID;
        ASSUME `(x0:A) IN group_carrier G`; ASSUME `(y:A) IN group_carrier G`];
          ALL_TAC]) in
  let p_h4 = (MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `e / (abs(measure_value nu (kt:A->bool)) + &1) * measure_value nu
      kt` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC]) in
  let p_h5 = (MATCH_MP_TAC h3_bnd THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) in
  let p_h6 = X_GEN_TAC `t:A` THEN ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY;
    IN_INTER] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(H:A->bool) subgroup_of G` THEN UNDISCH_TAC `(t:A) IN H` THEN
      REWRITE_TAC[subgroup_of] THEN SET_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC in
  let p_h7 =
    ASM_CASES_TAC `group_mul G (t:A) x0 IN K` THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN
      SUBGOAL_THEN `group_mul G (t:A) (group_mul G x0 z) = group_mul G
        (group_mul G t x0) z` SUBST1_TAC THENL
       [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `group_mul G t (group_mul G x0 z) IN (K:A->bool)` THENL
     [ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      SUBGOAL_THEN `group_mul G (t:A) x0 = group_mul G (group_mul G t (group_mul
        G x0 z)) (group_inv G z)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_SUB_REFL; REAL_ABS_NUM; REAL_LT_IMP_LE]] in
  let p_h8 = (SUBGOAL_THEN `(group_id G:A) IN k /\ (z:A) IN k` STRIP_ASSUME_TAC
    THENL
     [MATCH_MP_TAC(SET_RULE `!v k (a:A) b. v SUBSET k /\ a IN v /\ b IN v ==> a
       IN k /\ b IN k`) THEN
      EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(group_mul G t x0 IN (K:A->bool)) /\ ~(group_mul G t
      (group_mul G x0 z) IN K)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `~((t:A) IN kt)` THEN
       REWRITE_TAC[] THEN
      EXPAND_TAC "kt" THEN REWRITE_TAC[IN_INTER; IN_IMAGE; EXISTS_PAIR_THM;
        IN_CROSS; FST; SND] THEN
      ASM_REWRITE_TAC[] THENL
       [MAP_EVERY EXISTS_TAC [`group_mul G t x0:A`; `x0:A`] THEN
         ASM_SIMP_TAC[GROUP_MUL_RID] THEN
        EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_RID];
        MAP_EVERY EXISTS_TAC [`group_mul G t (group_mul G x0 z):A`; `group_mul G
          x0 z:A`] THEN
        ASM_SIMP_TAC[GROUP_MUL] THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[REAL_SUB_REFL; REAL_ABS_NUM; REAL_LE_REFL]]) in
  let h3c_c = p_d1 THEN p_d2 THEN p_d3 THEN CONJ_TAC THENL
    [p_e1 THENL [p_f1; p_f2 THEN p_f3];
     p_g1 THEN p_h1 THEN p_h2 THEN p_h3 THEN p_h4 THEN p_h5 THEN p_h6 THENL
       [p_h7; p_h8]] in
  let h3_cont = prove(h3c_goal, h3c_a THEN h3c_b THEN h3c_c) in
  let pf_cong = prove
   (`!(f:A->A) g u (m:A measure_space).
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> pushforward_measure f u m = pushforward_measure g u m`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[pushforward_measure] THEN
    SUBGOAL_THEN `!t. {x | x IN measure_carrier m /\ (f:A->A) x IN t} =
                      {x | x IN measure_carrier m /\ g x IN t}`
     (fun th -> REWRITE_TAC[th]) THEN
    GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]) in
  let right_inv = prove
   (`!G (top:A topology) (nu:A measure_space) H.
       H subgroup_of G /\
       (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
       haar_measure (subgroup_generated G H) (subtopology top H) nu
       ==> right_invariant_measure (subgroup_generated G H) nu`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[haar_measure; left_invariant_measure;
                right_invariant_measure] THEN
    DISCH_THEN(fun th -> MP_TAC th THEN ASSUME_TAC
      (MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP (CONJUNCT1 th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `pushforward_measure (group_mul (subgroup_generated G H) a) H
        (nu:A measure_space)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC pf_cong THEN ASM_REWRITE_TAC[SUBGROUP_GENERATED] THEN
      ASM_MESON_TAC[];
      ASM_MESON_TAC[]]) in
  let h3_inv = prove
   (`!(G:A group) top H (nu:A measure_space) (g:A->real) a x.
       H subgroup_of G /\ (!x y. x IN H /\ y IN H ==> group_mul G x y =
         group_mul G y x) /\
       haar_measure (subgroup_generated G H) (subtopology top H) nu /\
       a IN H /\ x IN group_carrier G
       ==> measure_real_integral nu (\t. g(group_mul G t (group_mul G a x))) =
           measure_real_integral nu (\t. g(group_mul G t x))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC
      RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL_SHIFT THEN
    EXISTS_TAC `H:A->bool` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC right_inv
      THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]) in
  let h3_min = prove
   (`!(top:A topology) (S:A->real) D.
       continuous_map (top,euclideanreal) S /\ compact_in top D /\
       (!x. x IN D ==> &0 < S x)
       ==> ?m. &0 < m /\ !x. x IN D ==> m <= S x`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `D:A->bool = {}` THENL
     [EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN REAL_ARITH_TAC;
       ALL_TAC] THEN
    MP_TAC(ISPEC `IMAGE (S:A->real) D` REAL_COMPACT_ATTAINS_INF) THEN ANTS_TAC
      THENL
     [ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; real_compact_def] THEN MATCH_MP_TAC
       IMAGE_COMPACT_IN THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(S:A->real) x0` THEN ASM_SIMP_TAC[]]) in
  let h3p_goal =
   `!(G:A group) top H (nu:A measure_space) (g:A->real) K x.
       topological_group G top /\ hausdorff_space top /\
       H subgroup_of G /\ closed_in top H /\
       haar_measure (subgroup_generated G H) (subtopology top H) nu /\
       continuous_map (top,euclideanreal) g /\ compact_in top K /\
       (!y. ~(y IN K) ==> g y = &0) /\ (!y. &0 <= g y /\ g y <= &1) /\
       x IN group_carrier G /\ g x = &1
       ==> &0 < measure_real_integral nu (\t. g(group_mul G t x))` in
  let p5_b =
    MP_TAC(SPECL [`G:A group`; `top:A topology`; `H:A->bool`; `nu:A
      measure_space`;
                  `g:A->real`; `K:A->bool`; `x:A`] h3_int) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `measure_carrier (nu:A measure_space) = H` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [haar_measure]) THEN
      REWRITE_TAC[radon_measure] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `open_in (subtopology top H)
                    {t | t IN H /\ &1 / &2 < (g:A->real)(group_mul G t x)}`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `continuous_map (subtopology top H,euclideanreal)
                      (\t. (g:A->real)(group_mul G t x))` MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `euclideanreal`;
          `\y. group_mul G y x:A`; `g:A->real`] CONTINUOUS_MAP_COMPOSE) THEN
        REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        REWRITE_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT; real_gt] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] in
  let p5_c =
    REWRITE_TAC[REAL_LT_LE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN BETA_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o SYM)] THEN
    MP_TAC(ISPECL [`nu:A measure_space`; `\t. (g:A->real)(group_mul G t x)`]
      MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[measure_ae] THEN BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~measure_null (nu:A measure_space)
                    {t | t IN H /\ &1 / &2 < (g:A->real)(group_mul G t x)}`
    MP_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_OPEN_POS THEN
      MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                            `subtopology top (H:A->bool)`] THEN
      ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `group_id G:A` THEN CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
          GEN_REWRITE_RULE I [subgroup_of]);
        ASM_SIMP_TAC[GROUP_MUL_LID] THEN CONV_TAC REAL_RAT_REDUCE_CONV];
      REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
      EXISTS_TAC `n:A->bool` THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `t:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:A`) THEN
      ASM_CASES_TAC `(t:A) IN n` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&1 / &2 < (g:A->real)(group_mul G t x)` THEN
      REAL_ARITH_TAC] in
  let h3_pos = prove(h3p_goal, h3i_setup THEN p5_b THEN p5_c) in
  let h3_wcont = prove
   (`!top (g:A->real) S m.
       continuous_map (top,euclideanreal) g /\
       continuous_map (top,euclideanreal) S /\ &0 < m
       ==> continuous_map (top,euclideanreal) (\x. g x / max (S x) m)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV];
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN UNDISCH_TAC `&0 < m` THEN
      REAL_ARITH_TAC]) in
  let h3_wone = prove
   (`!(G:A group) top H (nu:A measure_space) (g:A->real) K m x.
       topological_group G top /\ hausdorff_space top /\
       H subgroup_of G /\ closed_in top H /\
       (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
       haar_measure (subgroup_generated G H) (subtopology top H) nu /\
       continuous_map (top,euclideanreal) g /\ compact_in top K /\
       (!y. ~(y IN K) ==> g y = &0) /\ (!y. &0 <= g y /\ g y <= &1) /\
       x IN group_carrier G /\ &0 < m /\
       m <= measure_real_integral nu (\t. g(group_mul G t x))
       ==> measure_real_integral nu
            (\s. g(group_mul G s x) /
                 max (measure_real_integral nu
                       (\t. g(group_mul G t (group_mul G s x)))) m) = &1`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `H SUBSET group_carrier (G:A group)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]);
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (nu:A measure_space) = H` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [haar_measure]) THEN
      REWRITE_TAC[radon_measure] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[TOPSPACE_SUBTOPOLOGY]
        THEN
      FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [topological_group]) THEN
      UNDISCH_TAC `H SUBSET group_carrier (G:A group)` THEN SET_TAC[]; ALL_TAC]
        THEN
    MP_TAC(ISPECL [`nu:A measure_space`;
       `\s. (g:A->real)(group_mul G s x) /
            max (measure_real_integral nu (\t. g(group_mul G t (group_mul G s
              x)))) m`;
       `\s. inv(measure_real_integral nu (\t. (g:A->real)(group_mul G t x))) *
            g(group_mul G s x)`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`; `nu:A
        measure_space`;
                     `g:A->real`; `s:A`; `x:A`] h3_inv) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `max (measure_real_integral nu (\t. (g:A->real)(group_mul G t
        x))) m =
                    measure_real_integral nu (\t. g(group_mul G t x))`
                      SUBST1_TAC THENL
       [UNDISCH_TAC `m <= measure_real_integral nu (\t. (g:A->real)(group_mul G
         t x))` THEN
        REAL_ARITH_TAC;
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`nu:A measure_space`; `\s. (g:A->real)(group_mul G s x)`;
                   `inv(measure_real_integral nu (\t. (g:A->real)(group_mul G t
                     x)))`]
      MEASURE_REAL_INTEGRAL_LMUL) THEN
    BETA_TAC THEN
    MP_TAC(SPECL [`G:A group`; `top:A topology`; `H:A->bool`; `nu:A
      measure_space`;
                  `g:A->real`; `K:A->bool`; `x:A`] h3_int) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN MATCH_MP_TAC REAL_MUL_LINV THEN
    UNDISCH_TAC `m <= measure_real_integral nu (\t. (g:A->real)(group_mul G t
      x))` THEN
    UNDISCH_TAC `&0 < m` THEN REAL_ARITH_TAC) in
  let h3_a =
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
       [topological_group]); ALL_TAC] THEN
    SUBGOAL_THEN `(D:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`top:A topology`; `D:A->bool`] h3_ury) THEN ASM_REWRITE_TAC[]
      THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->real` (X_CHOOSE_THEN `K:A->bool`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`; `nu:A
      measure_space`;
                   `g:A->real`; `K:A->bool`] h3_cont) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`top:A topology`;
      `\x:A. measure_real_integral nu (\t. (g:A->real)(group_mul G t x))`;
        `D:A->bool`] h3_min) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL [ASM SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`; `nu:A
        measure_space`;
                     `g:A->real`; `K:A->bool`; `y:A`] h3_pos) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `m:real` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `continuous_map (top,euclideanreal)
       (\x:A. g x / max (measure_real_integral nu (\t. g(group_mul G t x))) m)`
         ASSUME_TAC THENL
     [MP_TAC(ISPECL [`top:A topology`; `g:A->real`;
        `\x:A. measure_real_integral nu (\t. (g:A->real)(group_mul G t x))`;
          `m:real`] h3_wcont) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `\x:A. g x / max (measure_real_integral nu (\t. g(group_mul G t
      x))) m` THEN
    ASM_REWRITE_TAC[section_fn_on] in
  let h3_b =
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:A` THEN MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; MATCH_MP_TAC(REAL_ARITH `&0 < m ==> &0 <= max a m`)
         THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `K:A->bool` THEN
      ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
      MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
        ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
      ASM_CASES_TAC `(z:A) IN K` THEN ASM_SIMP_TAC[real_div; REAL_MUL_LZERO];
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th -> free_in
        `psi:A->real^N` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `y:A`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o
          SYM))))) THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL [ASM SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `m <= measure_real_integral nu (\t. (g:A->real)(group_mul G t
        x))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`; `nu:A
         measure_space`;
                       `g:A->real`; `a:A`; `y:A`] h3_inv) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`; `nu:A
        measure_space`;
                     `g:A->real`; `K:A->bool`; `m:real`; `x:A`] h3_wone) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC] in
  prove
   (`!(G:A group) (top:A topology) (d:A) (nu:A measure_space) (psi:A->real^N)
      (H:A->bool) (D:A->bool).
      topological_group G top /\ hausdorff_space top /\
      locally_compact_space top /\ second_countable top /\
      H subgroup_of G /\ closed_in top H /\
      (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
      haar_measure (subgroup_generated G H) (subtopology top H) nu /\
      compact_in top D /\
      (!x. x IN group_carrier G /\
           ~(psi(group_mul G (group_inv G x) (group_mul G d x)) = vec 0)
           ==> ?t y. t IN H /\ y IN D /\ x = group_mul G t y)
      ==> ?w. section_fn_on G top d nu psi w /\
              continuous_map (top,euclideanreal) w`,
    h3_a THEN h3_b);;

(* For a Hausdorff, locally compact, second countable topological field r, d *)
(* in GL_2(r) whose discriminant tr(d)^2 - 4 det(d) is a unit and a compact  *)
(* C, there is a compact D such that every x in GL_2(r) with x^-1 d x in C   *)
(* is t y with t in the centralizer of d and y in D.                         *)
let GENERAL_LINEAR_GROUP_2_CONJ_COMPACT_PREIMAGE_FIELD =
  let h4_cyc = prove
   (`!(r:A ring) a b c e.
       field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
       c IN ring_carrier r /\ e IN ring_carrier r /\
       ring_unit r
        (ring_sub r (ring_pow r (ring_add r a e) 2)
          (ring_mul r (ring_of_num r 4)
            (ring_sub r (ring_mul r a e) (ring_mul r b c))))
       ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                 ring_unit r
                  (ring_sub r (ring_mul r p (ring_add r (ring_mul r c p)
                    (ring_mul r e q)))
                    (ring_mul r (ring_add r (ring_mul r a p) (ring_mul r b q))
                      q))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`; `c:A`; `e:A`]
      LOCAL_RING_DISCRIMINANT_UNIT_CYCLIC_CASES) THEN
    ASM_SIMP_TAC[FIELD_IMP_LOCAL_RING] THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `ring_0 r:A`];
      MAP_EVERY EXISTS_TAC [`ring_0 r:A`; `ring_1 r:A`];
      MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `ring_1 r:A`]] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO;
      RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_SUB_LZERO;
      RING_SUB_RZERO; RING_ADD; RING_MUL]) in
  prove
   (`!(r:A ring) (top:A topology) (d:A^2^2) (C:A^2^2->bool).
      field r /\ topological_ring r top /\ hausdorff_space top /\
      locally_compact_space top /\ second_countable top /\
      d IN group_carrier(general_linear_group r) /\
      ring_unit r
       (ring_sub r (ring_pow r (ring_matrix_trace r d) 2)
         (ring_mul r (ring_of_num r 4) (ring_matrix_det r d))) /\
      compact_in (general_linear_topology r top) C
      ==> ?D. compact_in (general_linear_topology r top) D /\
              !x. x IN group_carrier(general_linear_group r) /\
                  group_mul (general_linear_group r)
                   (group_inv (general_linear_group r) x)
                   (group_mul (general_linear_group r) d x) IN C
                  ==> ?t y. t IN group_centralizer
                                  (general_linear_group r) {d} /\
                            y IN D /\
                            x = group_mul (general_linear_group r) t y`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_CONJ_COMPACT_PREIMAGE_CLOSED_ORBIT THEN ASM_REWRITE_TAC[]
      THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY;
                 HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY;
                 LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `d:A^2^2`]
      GENERAL_LINEAR_GROUP_2_CONJ_ORBIT_TRACE_DET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A^2^2` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_matrix r (g:A^2^2)` ASSUME_TAC THENL
       [UNDISCH_TAC `(g:A^2^2) IN group_carrier(general_linear_group r)` THEN
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
      SUBGOAL_THEN `(g:A^2^2)$1$1 IN ring_carrier r /\ g$1$2 IN ring_carrier r
        /\
                    g$2$1 IN ring_carrier r /\ g$2$2 IN ring_carrier r`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `(g:A^2^2)$1$1`; `(g:A^2^2)$1$2`;
                       `(g:A^2^2)$2$1`; `(g:A^2^2)$2$2`] RING_MATRIX_MAT2) THEN
        REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `(g:A^2^2)$1$1`; `(g:A^2^2)$1$2`;
                     `(g:A^2^2)$2$1`; `(g:A^2^2)$2$2`] h4_cyc) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`r:A ring`; `g:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th); GSYM(CONJUNCT2
          th)]) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC))
          THEN
        MAP_EVERY EXISTS_TAC [`p:A`; `q:A`] THEN
        ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_ADD; RING_MUL]];
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_TRACE_DET_FIBRE_CLOSED THEN
        ASM_REWRITE_TAC[]]);;

(* For a Hausdorff, locally compact, second countable topological field r, d *)
(* in GL_2(r) whose discriminant is a unit, Haar measures mu on GL_2(r) and  *)
(* nu on the centralizer of d, and a bounded Borel measurable psi whose      *)
(* support has compact closure, there is a continuous section function for   *)
(* d, nu and psi, and for every section function w, v is an orbital integral *)
(* of psi at d iff v is the mu-integral of w(x) psi(x^-1 d x).               *)
let SECTION_FN_ON_CONTINUOUS_ORBITAL_INTEGRAL_FIELD_REGULAR_SEMISIMPLE = prove
 (`!(r:A ring) (top:A topology) (d:A^2^2) (mu:(A^2^2)measure_space)
    (nu:(A^2^2)measure_space) (psi:A^2^2->real^2).
    field r /\ topological_ring r top /\ hausdorff_space top /\
    locally_compact_space top /\ second_countable top /\
    d IN group_carrier(general_linear_group r) /\
    ring_unit r
     (ring_sub r (ring_pow r (ring_matrix_trace r d) 2)
       (ring_mul r (ring_of_num r 4) (ring_matrix_det r d))) /\
    haar_measure (general_linear_group r) (general_linear_topology r top) mu /\
    haar_measure
     (subgroup_generated (general_linear_group r)
       (group_centralizer (general_linear_group r) {d}))
     (subtopology (general_linear_topology r top)
       (group_centralizer (general_linear_group r) {d}))
     nu /\
    borel_measurable_map (general_linear_topology r top,euclidean) psi /\
    compact_in (general_linear_topology r top)
     (general_linear_topology r top closure_of {x | ~(psi x = vec 0)}) /\
    (?C. !x. x IN group_carrier(general_linear_group r)
             ==> norm(psi x) <= C)
    ==> (?w. section_fn_on (general_linear_group r)
               (general_linear_topology r top) d nu psi w /\
             continuous_map (general_linear_topology r top,euclideanreal) w) /\
        (!w. section_fn_on (general_linear_group r)
               (general_linear_topology r top) d nu psi w
             ==> !v. is_orbital_integral_on (general_linear_group r)
                       (general_linear_topology r top) d mu nu psi v <=>
                     v = measure_integral mu
                          (\x. w x %
                               psi(group_mul (general_linear_group r)
                                    (group_inv (general_linear_group r) x)
                                    (group_mul (general_linear_group r)
                                      d x))))`,
  let CEQ = prove
   (`!(G:A group) (d:A).
       d IN group_carrier G
       ==> {x | x IN group_carrier G /\
                group_mul G (group_mul G (group_inv G x) d) x = d} =
           group_centralizer G {d}`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[group_centralizer; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
    ASM_REWRITE_TAC[MESON[]
       `(!y:A. P y /\ y = d ==> Q y) <=> (P d ==> Q d)`] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`;
      `group_mul G (group_mul G (group_inv G x) d) (x:A)`; `d:A`]
      GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID] THEN
    MESON_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `top:A topology`; `d:A^2^2`;
      `general_linear_topology (r:A ring) top closure_of
       {x | ~((psi:A^2^2->real^2) x = vec 0)}`]
     GENERAL_LINEAR_GROUP_2_CONJ_COMPACT_PREIMAGE_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:A^2^2->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `closed_in (general_linear_topology (r:A ring) top)
        (group_centralizer (general_linear_group r) {d:A^2^2})`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`general_linear_group(r:A ring):(A^2^2)group`; `d:A^2^2`]
        CEQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`r:A ring`; `top:A topology`; `\x:A. x`; `d:A^2^2`]
        CLOSED_IN_GENERAL_LINEAR_TWISTED_CENTRALIZER) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID];
        REWRITE_TAC[RING_MATRIX_MAP_ID; GENERAL_LINEAR_GROUP]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `topological_group (general_linear_group(r:A ring))
        (general_linear_topology r top:(A^2^2)topology)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN group_centralizer (general_linear_group(r:A ring))
                  {d:A^2^2} /\
            y IN group_centralizer (general_linear_group r) {d}
            ==> group_mul (general_linear_group r) x y =
                group_mul (general_linear_group r) y x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
      EXISTS_TAC `d:A^2^2` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SECTION_FN_ON_EXISTS_CONTINUOUS_LOCALLY_COMPACT THEN
    MAP_EVERY EXISTS_TAC
     [`group_centralizer (general_linear_group(r:A ring)) {d:A^2^2}`;
      `D:A^2^2->bool`] THEN
    REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
    TRY(ASM_SIMP_TAC[SUBGROUP_GROUP_CENTRALIZER; SING_SUBSET;
                     HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY;
                     LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY;
                     SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY] THEN
        NO_TAC) THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
    ASM_SIMP_TAC[IN_INTER; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                 GROUP_MUL; GROUP_INV];
    X_GEN_TAC `w:A^2^2->real` THEN DISCH_TAC THEN
    X_GEN_TAC `v:real^2` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`r:A ring`; `top:A topology`; `d:A^2^2`; `mu:(A^2^2)measure_space`;
        `nu:(A^2^2)measure_space`; `psi:A^2^2->real^2`]
       IS_ORBITAL_INTEGRAL_ON_UNIQUE_REGULAR_SEMISIMPLE) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
      TRY(EXISTS_TAC `C:real` THEN FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
      REWRITE_TAC[is_orbital_integral_on] THEN
      EXISTS_TAC `w:A^2^2->real` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[is_orbital_integral_on] THEN
      EXISTS_TAC `w:A^2^2->real` THEN ASM_REWRITE_TAC[]]]);;

(* For a Hausdorff, locally compact, second countable topological field r    *)
(* with a compact open subgroup k0 of GL_2(r), d in GL_2(r) whose            *)
(* discriminant tr(d)^2 - 4 det(d) is a unit, a Haar measure nu on the       *)
(* centralizer of d and psi whose support has compact closure, there is a    *)
(* locally constant section function for d, nu and psi.                      *)
let SECTION_FN_ON_EXISTS_LOCALLY_CONSTANT_FIELD_REGULAR_SEMISIMPLE = prove
 (`!(r:A ring) (top:A topology) (k0:A^2^2->bool) (d:A^2^2)
    (nu:(A^2^2)measure_space) (psi:A^2^2->real^N).
     field r /\ topological_ring r top /\ hausdorff_space top /\
     locally_compact_space top /\ second_countable top /\
     k0 subgroup_of general_linear_group r /\
     compact_in (general_linear_topology r top) k0 /\
     open_in (general_linear_topology r top) k0 /\
     d IN group_carrier(general_linear_group r) /\
     ring_unit r
      (ring_sub r (ring_pow r (ring_matrix_trace r d) 2)
        (ring_mul r (ring_of_num r 4) (ring_matrix_det r d))) /\
     haar_measure
      (subgroup_generated (general_linear_group r)
        (group_centralizer (general_linear_group r) {d}))
      (subtopology (general_linear_topology r top)
        (group_centralizer (general_linear_group r) {d}))
      nu /\
     compact_in (general_linear_topology r top)
      (general_linear_topology r top closure_of {x | ~(psi x = vec 0)})
     ==> ?w. section_fn_on (general_linear_group r)
               (general_linear_topology r top) d nu psi w /\
             (!x. x IN topspace (general_linear_topology r top)
                  ==> ?u. open_in (general_linear_topology r top) u /\
                          x IN u /\ !y. y IN u ==> w y = w x)`,
  let CEQ = prove
   (`!(G:A group) (d:A).
       d IN group_carrier G
       ==> {x | x IN group_carrier G /\
                group_mul G (group_mul G (group_inv G x) d) x = d} =
           group_centralizer G {d}`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[group_centralizer; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
    ASM_REWRITE_TAC[MESON[]
       `(!y:A. P y /\ y = d ==> Q y) <=> (P d ==> Q d)`] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`;
      `group_mul G (group_mul G (group_inv G x) d) (x:A)`; `d:A`]
      GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID] THEN
    MESON_TAC[]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `top:A topology`; `d:A^2^2`;
    `general_linear_topology (r:A ring) top closure_of
     {x | ~((psi:A^2^2->real^N) x = vec 0)}`]
   GENERAL_LINEAR_GROUP_2_CONJ_COMPACT_PREIMAGE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:A^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `closed_in (general_linear_topology (r:A ring) top)
      (group_centralizer (general_linear_group r) {d:A^2^2})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group(r:A ring):(A^2^2)group`; `d:A^2^2`]
      CEQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `top:A topology`; `\x:A. x`; `d:A^2^2`]
      CLOSED_IN_GENERAL_LINEAR_TWISTED_CENTRALIZER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID];
      REWRITE_TAC[RING_MATRIX_MAP_ID; GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group(r:A ring))
      (general_linear_topology r top:(A^2^2)topology)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_centralizer (general_linear_group(r:A ring))
                {d:A^2^2} /\
          y IN group_centralizer (general_linear_group r) {d}
          ==> group_mul (general_linear_group r) x y =
              group_mul (general_linear_group r) y x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
    EXISTS_TAC `d:A^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SECTION_FN_ON_EXISTS_LOCALLY_CONSTANT THEN
  MAP_EVERY EXISTS_TAC
   [`k0:A^2^2->bool`;
    `group_centralizer (general_linear_group(r:A ring)) {d:A^2^2}`;
    `D:A^2^2->bool`] THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
  TRY(ASM_SIMP_TAC[SUBGROUP_GROUP_CENTRALIZER; SING_SUBSET] THEN NO_TAC) THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
  ASM_SIMP_TAC[IN_INTER; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
               GROUP_MUL; GROUP_INV]);;

(* For the completion K_P of a number field k at a nonzero prime P of its    *)
(* ring of integers, with its adic field topology: for d in GL_2(K_P) whose  *)
(* discriminant tr(d)^2 - 4 det(d) is a unit, a Haar measure nu on the       *)
(* centralizer of d and psi whose support has compact closure, there is a    *)
(* locally constant section function for d, nu and psi (the field form with  *)
(* k0 the compact open level-one subgroup local_level_one).                  *)
let SECTION_FN_ON_EXISTS_LOCALLY_CONSTANT_ADIC_COMPLETION = prove
 (`!(k:A ring) (P:A->bool) (d:((num->A->bool)#(num->A->bool)->bool)^2^2)
    (nu:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space)
    (psi:((num->A->bool)#(num->A->bool)->bool)^2^2->real^N).
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0 k}) /\
     d IN group_carrier
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
     ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
      (ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) P))
        (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k) P))
          (ring_matrix_trace
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)) d) 2)
        (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers k) P))
          (ring_of_num
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)) 4)
          (ring_matrix_det
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)) d))) /\
     haar_measure
      (subgroup_generated
        (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        (group_centralizer
          (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) P))) {d}))
      (subtopology
        (general_linear_topology
          (fraction_ring(adic_completion_ring (ring_of_integers k) P))
          (adic_completion_field_topology (ring_of_integers k) P))
        (group_centralizer
          (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) P))) {d}))
      nu /\
     compact_in
      (general_linear_topology
        (fraction_ring(adic_completion_ring (ring_of_integers k) P))
        (adic_completion_field_topology (ring_of_integers k) P))
      (general_linear_topology
        (fraction_ring(adic_completion_ring (ring_of_integers k) P))
        (adic_completion_field_topology (ring_of_integers k) P)
       closure_of {x | ~(psi x = vec 0)})
     ==> ?w. section_fn_on
               (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
               (general_linear_topology
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 (adic_completion_field_topology (ring_of_integers k) P))
               d nu psi w /\
             (!x. x IN topspace
                         (general_linear_topology
                           (fraction_ring
                             (adic_completion_ring (ring_of_integers k) P))
                           (adic_completion_field_topology
                             (ring_of_integers k) P))
                  ==> ?u. open_in
                            (general_linear_topology
                              (fraction_ring
                                (adic_completion_ring (ring_of_integers k) P))
                              (adic_completion_field_topology
                                (ring_of_integers k) P)) u /\
                          x IN u /\ !y. y IN u ==> w y = w x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers(k:A ring)) P))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_SIMP_TAC[COUNTABLE_RING_OF_INTEGERS] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `P:A->bool`]
    COMPACT_OPEN_LOCAL_LEVEL_ONE) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN STRIP_TAC THEN
  MATCH_MP_TAC
   SECTION_FN_ON_EXISTS_LOCALLY_CONSTANT_FIELD_REGULAR_SEMISIMPLE THEN
  EXISTS_TAC `local_level_one (ring_of_integers(k:A ring)) P P` THEN
  ASM_REWRITE_TAC[LOCAL_LEVEL_ONE_SUBGROUP]);;

(* The case of R (the completion of a number field at a real infinite place) *)
(* of                                                                        *)
(* SECTION_FN_ON_CONTINUOUS_ORBITAL_INTEGRAL_FIELD_REGULAR_SEMISIMPLE.       *)
let SECTION_FN_ON_CONTINUOUS_ORBITAL_INTEGRAL_REAL_REGULAR_SEMISIMPLE = prove
 (`!(d:real^2^2) (mu:(real^2^2)measure_space) (nu:(real^2^2)measure_space)
    (psi:real^2^2->real^2).
    d IN group_carrier(general_linear_group real_ring) /\
    ring_unit real_ring
     (ring_sub real_ring
       (ring_pow real_ring (ring_matrix_trace real_ring d) 2)
       (ring_mul real_ring (ring_of_num real_ring 4)
         (ring_matrix_det real_ring d))) /\
    haar_measure (general_linear_group real_ring)
     (general_linear_topology real_ring euclideanreal) mu /\
    haar_measure
     (subgroup_generated (general_linear_group real_ring)
       (group_centralizer (general_linear_group real_ring) {d}))
     (subtopology (general_linear_topology real_ring euclideanreal)
       (group_centralizer (general_linear_group real_ring) {d}))
     nu /\
    borel_measurable_map
     (general_linear_topology real_ring euclideanreal,euclidean) psi /\
    compact_in (general_linear_topology real_ring euclideanreal)
     (general_linear_topology real_ring euclideanreal closure_of
      {x | ~(psi x = vec 0)}) /\
    (?C. !x. x IN group_carrier(general_linear_group real_ring)
             ==> norm(psi x) <= C)
    ==> (?w. section_fn_on (general_linear_group real_ring)
               (general_linear_topology real_ring euclideanreal) d nu psi w /\
             continuous_map
              (general_linear_topology real_ring euclideanreal,euclideanreal)
              w) /\
        (!w. section_fn_on (general_linear_group real_ring)
               (general_linear_topology real_ring euclideanreal) d nu psi w
             ==> !v. is_orbital_integral_on (general_linear_group real_ring)
                       (general_linear_topology real_ring euclideanreal)
                       d mu nu psi v <=>
                     v = measure_integral mu
                          (\x. w x %
                               psi(group_mul (general_linear_group real_ring)
                                    (group_inv
                                      (general_linear_group real_ring) x)
                                    (group_mul
                                      (general_linear_group real_ring)
                                      d x))))`,
  let TRR = prove
   (`topological_ring real_ring euclideanreal`,
    REWRITE_TAC[topological_ring; TOPSPACE_EUCLIDEANREAL;
                REAL_RING_CLAUSES] THEN
    MP_TAC(ISPECL [`euclideanreal`; `\x:real. x`] CONTINUOUS_MAP_REAL_NEG) THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THEN
    (MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD ORELSE
     MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL) THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX]) in
  let SCR = prove
   (`second_countable euclideanreal`,
    MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
    EXISTS_TAC `euclidean:(real^1)topology` THEN
    REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
                TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`real_ring`; `euclideanreal`]
    SECTION_FN_ON_CONTINUOUS_ORBITAL_INTEGRAL_FIELD_REGULAR_SEMISIMPLE) THEN
  ASM_REWRITE_TAC[FIELD_REAL_RING; TRR; SCR; HAUSDORFF_SPACE_EUCLIDEANREAL;
                  LOCALLY_COMPACT_SPACE_EUCLIDEANREAL]);;

(* The orbital integral over GL2(R) of a continuous function whose support   *)
(* has compact closure in GL2(R) exists and is unique (from the real case    *)
(* of SECTION_FN_ON_CONTINUOUS_ORBITAL_INTEGRAL_FIELD_REGULAR_SEMISIMPLE).   *)
let ORBITAL_INTEGRAL_ON_EXISTS_UNIQUE_CONTINUOUS_REAL_REGULAR_SEMISIMPLE = prove
 (`!(d:real^2^2) (mu:(real^2^2)measure_space) (nu:(real^2^2)measure_space)
    (psi:real^2^2->real^2).
    d IN group_carrier(general_linear_group real_ring) /\
    ring_unit real_ring
     (ring_sub real_ring
       (ring_pow real_ring (ring_matrix_trace real_ring d) 2)
       (ring_mul real_ring (ring_of_num real_ring 4)
         (ring_matrix_det real_ring d))) /\
    haar_measure (general_linear_group real_ring)
     (general_linear_topology real_ring euclideanreal) mu /\
    haar_measure
     (subgroup_generated (general_linear_group real_ring)
       (group_centralizer (general_linear_group real_ring) {d}))
     (subtopology (general_linear_topology real_ring euclideanreal)
       (group_centralizer (general_linear_group real_ring) {d}))
     nu /\
    continuous_map
     (general_linear_topology real_ring euclideanreal,euclidean) psi /\
    compact_in (general_linear_topology real_ring euclideanreal)
     (general_linear_topology real_ring euclideanreal closure_of
      {x | ~(psi x = vec 0)})
    ==> ?v. is_orbital_integral_on (general_linear_group real_ring)
              (general_linear_topology real_ring euclideanreal)
              d mu nu psi v /\
            !v'. is_orbital_integral_on (general_linear_group real_ring)
                   (general_linear_topology real_ring euclideanreal)
                   d mu nu psi v'
                 ==> v' = v`,
  let u4_bnd = prove
   (`!(top:A topology) (psi:A->real^2).
          continuous_map (top,euclidean) psi /\
          compact_in top (top closure_of {x | ~(psi x = vec 0)})
          ==> ?C. !x. x IN topspace top ==> norm(psi x) <= C`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `compact(IMAGE (psi:A->real^2) (top closure_of {x:A | ~(psi x = vec 0)}))`
    MP_TAC THENL
     [REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `B:real` THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(psi:A->real^2) x = vec 0` THENL
     [ASM_REWRITE_TAC[NORM_0] THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`top:A topology`; `{x:A | ~(psi x = vec 0:real^2)}`]
        CLOSURE_OF_SUBSET_INTER) THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_MESON_TAC[]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`d:real^2^2`; `mu:(real^2^2)measure_space`;
                 `nu:(real^2^2)measure_space`; `psi:real^2^2->real^2`]
    SECTION_FN_ON_CONTINUOUS_ORBITAL_INTEGRAL_REAL_REGULAR_SEMISIMPLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP] THEN
    MP_TAC(ISPECL
     [`general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
      `psi:real^2^2->real^2`] u4_bnd) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w:real^2^2->real` STRIP_ASSUME_TAC)
   (MP_TAC o SPEC `w:real^2^2->real`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Twisted conjugation and fibre integrals.                                  *)
(* ------------------------------------------------------------------------- *)

(* For a left-invariant sigma-finite mu on G, delta in G^(n+2), gam the    *)
(* y0-conjugate of the product of the delta j, and the stabilizer T of       *)
(* delta under twisted conjugation, the integral over G^(n+2) of Phi at      *)
(* the twisted conjugate of delta by x times a section weight W0 for T       *)
(* equals the mu-integral of f(h^-1 gam h) times a section weight w0       *)
(* for the centralizer Z of gam, where f is the fibre integral of Phi      *)
(* over its first n+1 coordinates.                                           *)
(* The form with n + 2 factors, the cyclic shift as (j + 1) MOD (n + 2), T   *)
(*   and Z as carriers of measure spaces tT, tZ.                             *)
let TWISTED_CONJ_INTEGRAL_EQ_CONJ_FIBRE_INTEGRAL =
  let l600_itlist_in = prove
   (`!(G:A group) l b.
        ALL (\x. x IN group_carrier G) l /\ b IN group_carrier G
        ==> ITLIST (group_mul G) l b IN group_carrier G`,
    GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ITLIST; ALL; GROUP_MUL]) in
  let l600_itlist_mul = prove
   (`!(G:A group) l b.
        ALL (\x. x IN group_carrier G) l /\ b IN group_carrier G
        ==> ITLIST (group_mul G) l b =
            group_mul G (ITLIST (group_mul G) l (group_id G)) b`,
    GEN_TAC THEN LIST_INDUCT_TAC THEN SIMP_TAC[ITLIST; ALL; GROUP_MUL_LID] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; l600_itlist_in; GROUP_ID]) in
  let l600_all_seq = prove
   (`!(P:A->bool) d k. ALL P (list_of_seq d k) <=> !i. i < k ==> P (d i)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[list_of_seq; ALL; ALL_APPEND; LT] THEN MESON_TAC[]) in
  let l600_itlist_snoc = prove
   (`!(G:A group) l a.
        ALL (\x. x IN group_carrier G) l /\ a IN group_carrier G
        ==> ITLIST (group_mul G) (APPEND l [a]) (group_id G) =
            group_mul G (ITLIST (group_mul G) l (group_id G)) a`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ITLIST_APPEND; ITLIST] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN MATCH_MP_TAC l600_itlist_mul THEN
    ASM_REWRITE_TAC[]) in
  let l600_prod_tele = prove
   (`!(G:A group) (x:num->A) (d:num->A) n.
        (!i. i <= n + 1 ==> x i IN group_carrier G) /\
        (!i. i <= n ==> d i IN group_carrier G)
        ==> ITLIST (group_mul G)
             (list_of_seq (\i. group_mul G (group_mul G (group_inv G (x i)) (d
               i))
                                 (x (i + 1))) (n + 1)) (group_id G) =
            group_mul G (group_mul G (group_inv G (x 0))
              (ITLIST (group_mul G) (list_of_seq d (n + 1)) (group_id G)))
              (x (n + 1))`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[GSYM ADD1] THEN
    INDUCT_TAC THENL
    [REWRITE_TAC[list_of_seq; APPEND; ITLIST] THEN BETA_TAC THEN STRIP_TAC THEN
     MATCH_MP_TAC(GROUP_RULE
      `group_mul (G:A group) (group_mul G (group_mul G (group_inv G a) b) c)
         (group_id G) =
       group_mul G (group_mul G (group_inv G a) (group_mul G b (group_id G)))
         c`) THEN
     REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
     ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
    [CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
     ASM_ARITH_TAC;
     DISCH_TAC] THEN
    SUBGOAL_THEN
     `(x:num->A) 0 IN group_carrier G /\ x (SUC n) IN group_carrier G /\
      x (SUC (SUC n)) IN group_carrier G /\
      (d:num->A) (SUC n) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ALL (\y. y IN group_carrier G)
       (list_of_seq (\i. group_mul G (group_mul G (group_inv G ((x:num->A) i))
                        ((d:num->A) i)) (x (SUC i))) (SUC n)) /\
      ALL (\y. y IN group_carrier G) (list_of_seq d (SUC n))`
    STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[l600_all_seq] THEN BETA_TAC THEN CONJ_TAC THEN
     REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
     TRY(MATCH_MP_TAC GROUP_INV) THEN FIRST_ASSUM MATCH_MP_TAC THEN
     ASM_ARITH_TAC;
     ALL_TAC] THEN
    ONCE_REWRITE_TAC[CONJUNCT2 list_of_seq] THEN BETA_TAC THEN
    ASM_SIMP_TAC[l600_itlist_snoc; GROUP_MUL; GROUP_INV] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) l600_itlist_snoc (lhs
      w))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul (G:A group) (group_mul G (group_mul G (group_inv G a) D) b)
        (group_mul G (group_mul G (group_inv G b) e) c) =
      group_mul G (group_mul G (group_inv G a) (group_mul G D e)) c`) THEN
    ASM_SIMP_TAC[l600_itlist_in; GROUP_ID]) in
  let l600_seq_eq = prove
   (`!(f:num->A) g k. (!i. i < k ==> f i = g i)
                      ==> list_of_seq f k = list_of_seq g k`,
    (* ANT/algmisc.ml *)
    ACCEPT_TAC LIST_OF_SEQ_EQ_ON) in
  let l600_seq_restrict = prove
   (`!(f:num->A) n.
        list_of_seq (RESTRICTION (0..n) f) (n + 1) = list_of_seq f (n + 1)`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC l600_seq_eq THEN
    SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0;
      ARITH_RULE `i < n + 1 ==> i <= n`]) in
  let l600_twc_snoc = prove
   (`!(G:A group) (x:num->A) (delta:num->A) n.
        x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
        (!j. j <= SUC n ==> delta j IN group_carrier G)
        ==> RESTRICTION (0..SUC n)
             (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                   (x((j + 1) MOD (n + 2)))) =
            (\j. if j = SUC n
                 then group_mul G
                       (group_inv G (ITLIST (group_mul G)
                          (list_of_seq (RESTRICTION (0..n)
                             (\i. group_mul G
                                   (group_mul G (group_inv G (x i)) (delta i))
                                   (x (i + 1)))) (n + 1)) (group_id G)))
                       (group_mul G (group_mul G (group_inv G (x 0))
                          (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                             (group_id G))) (x 0))
                 else RESTRICTION (0..n)
                       (\i. group_mul G
                             (group_mul G (group_inv G (x i)) (delta i))
                             (x (i + 1))) j)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_NUMSEG; LE_0;
      l600_seq_restrict] THEN
    X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j = SUC n` THENL
    [ASM_REWRITE_TAC[LE_REFL] THEN
     SUBGOAL_THEN `(SUC n + 1) MOD (n + 2) = 0` SUBST1_TAC THENL
     [SIMP_TAC[ARITH_RULE `SUC n + 1 = n + 2`; MOD_REFL;
               ARITH_RULE `~(n + 2 = 0)`];
      ALL_TAC] THEN
     MP_TAC(ISPECL [`G:A group`; `x:num->A`; `delta:num->A`; `n:num`]
       l600_prod_tele) THEN
     ANTS_TAC THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
     SUBGOAL_THEN
      `ALL (\y. y IN group_carrier G) (list_of_seq (delta:num->A) (n + 1)) /\
       (x:num->A) 0 IN group_carrier G /\ x (n + 1) IN group_carrier G /\
       delta (n + 1) IN group_carrier G`
     STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[l600_all_seq] THEN BETA_TAC THEN REPEAT CONJ_TAC THEN
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
     REWRITE_TAC[ARITH_RULE `n + 2 = SUC(n + 1)`] THEN
     ONCE_REWRITE_TAC[CONJUNCT2 list_of_seq] THEN
     ASM_SIMP_TAC[l600_itlist_snoc] THEN
     UNDISCH_TAC `(x:num->A) (n + 1) IN group_carrier G` THEN
     UNDISCH_TAC `(delta:num->A) (n + 1) IN group_carrier G` THEN
     UNDISCH_TAC
      `ALL (\y. y IN group_carrier G) (list_of_seq (delta:num->A) (n + 1))` THEN
     REWRITE_TAC[GSYM ADD1] THEN REPEAT DISCH_TAC THEN
     MATCH_MP_TAC(GROUP_RULE
      `group_mul (G:A group) (group_mul G (group_inv G b) e) a =
       group_mul G (group_inv G (group_mul G (group_mul G (group_inv G a) D) b))
        (group_mul G (group_mul G (group_inv G a) (group_mul G D e)) a)`) THEN
     ASM_SIMP_TAC[l600_itlist_in; GROUP_ID];
     ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(j:num) <= n` THENL
     [ASM_SIMP_TAC[ARITH_RULE `j <= n ==> j <= SUC n`] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[ARITH_RULE `~(j <= n) /\
        ~(j = SUC n) ==> ~(j <= SUC n)`]]]) in
  let l600_cc_mul_T = prove
   (`!(G:A group) (delta:num->A) n (t:num->A) (x:num->A).
        t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
        (!j. j <= SUC n
             ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                  (t((j + 1) MOD (n + 2))) = delta j) /\
        x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
        (!j. j <= SUC n ==> delta j IN group_carrier G)
        ==> RESTRICTION (0..n)
             (\i. group_mul G
                   (group_mul G
                     (group_inv G
                       (group_mul (product_group (0..SUC n) (\j. G)) t x i))
                     (delta i))
                   (group_mul (product_group (0..SUC n) (\j. G)) t x (i + 1))) =
            RESTRICTION (0..n)
             (\i. group_mul G (group_mul G (group_inv G (x i)) (delta i))
                   (x (i + 1)))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; PRODUCT_GROUP; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ARITH_RULE `i <= n ==> i <= SUC n`;
                 ARITH_RULE `i <= n ==> i + 1 <= SUC n`] THEN
    SUBGOAL_THEN `(i + 1) MOD (n + 2) = i + 1` ASSUME_TAC THENL
    [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G (group_inv G ((t:num->A) i)) ((delta:num->A) i))
       (t (i + 1)) = delta i`
    ASSUME_TAC THENL
    [UNDISCH_TAC
      `!j. j <= SUC n
           ==> group_mul G (group_mul G (group_inv G ((t:num->A) j))
                ((delta:num->A) j)) (t((j + 1) MOD (n + 2))) = delta j` THEN
     DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
     ASM_SIMP_TAC[ARITH_RULE `i <= n ==> i <= SUC n`];
     ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul (G:A group)
       (group_mul G (group_inv G (group_mul G a b)) d) (group_mul G c e) =
      group_mul G
       (group_mul G (group_inv G b) (group_mul G (group_mul G (group_inv G a)
         d) c))
       e`) THEN
    ASM_SIMP_TAC[ARITH_RULE `i <= n ==> i <= SUC n`;
                 ARITH_RULE `i <= n ==> i + 1 <= SUC n`]) in
  let l600_twc_cc_in = prove
   (`!(G:A group) (delta:num->A) n (x:num->A).
        x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
        (!j. j <= SUC n ==> delta j IN group_carrier G)
        ==> RESTRICTION (0..SUC n)
             (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                   (x((j + 1) MOD (n + 2)))) IN
            cartesian_product (0..SUC n) (\j. group_carrier G) /\
            RESTRICTION (0..n)
             (\i. group_mul G (group_mul G (group_inv G (x i)) (delta i))
                   (x (i + 1))) IN
            cartesian_product (0..n) (\j. group_carrier G)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
    STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC GROUP_INV) THEN FIRST_ASSUM MATCH_MP_TAC THEN
    TRY(MATCH_MP_TAC(ARITH_RULE `m < n + 2 ==> m <= SUC n`) THEN
        SIMP_TAC[MOD_LT_EQ; ARITH_RULE `~(n + 2 = 0)`] THEN NO_TAC) THEN
    ASM_ARITH_TAC) in
  let l600_T_int = prove
   (`!(G:A group) n (tT:(num->A) measure_space) (tZ:A measure_space) (y0:A)
      (w:A->real) (x:num->A).
        measure_carrier tT SUBSET
        cartesian_product (0..SUC n) (\j. group_carrier G) /\
        measure_carrier tZ SUBSET group_carrier G /\
        pushforward_measure
         (\t. group_mul G (group_mul G (group_inv G y0) (t 0)) y0)
         (group_carrier G) tT =
        pushforward_measure (\s. s) (group_carrier G) tZ /\
        y0 IN group_carrier G /\
        x IN cartesian_product (0..SUC n) (\j. group_carrier G)
        ==> (measure_real_integrable tT
              (\t. w(group_mul G (group_inv G y0)
                      (group_mul (product_group (0..SUC n) (\j. G)) t x 0))) <=>
             measure_real_integrable tZ
              (\s. w(group_mul G s (group_mul G (group_inv G y0) (x 0))))) /\
            measure_real_integral tT
             (\t. w(group_mul G (group_inv G y0)
                     (group_mul (product_group (0..SUC n) (\j. G)) t x 0))) =
            measure_real_integral tZ
             (\s. w(group_mul G s (group_mul G (group_inv G y0) (x 0))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:num->A) 0 IN group_carrier G` ASSUME_TAC THENL
    [UNDISCH_TAC
      `(x:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier (G:A
        group))`
     THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0] THEN BETA_TAC THEN
     MESON_TAC[LE_0];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:num->A. t IN measure_carrier tT ==> t 0 IN group_carrier (G:A group)`
    ASSUME_TAC THENL
    [X_GEN_TAC `t:num->A` THEN DISCH_TAC THEN
     SUBGOAL_THEN
      `(t:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier (G:A
        group))`
     MP_TAC THENL
     [ASM SET_TAC[];
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0] THEN BETA_TAC THEN
      MESON_TAC[LE_0]];
     ALL_TAC] THEN
    MP_TAC(ISPECL
     [`tT:(num->A) measure_space`;
      `\t. (w:A->real)(group_mul G (group_inv G y0)
            (group_mul (product_group (0..SUC n) (\j. G)) t x 0))`;
      `(\s. (w:A->real)(group_mul G s (group_mul G (group_inv G y0) (x 0)))) o
       (\t:num->A. group_mul G (group_mul G (group_inv G y0) (t 0)) y0)`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
    [X_GEN_TAC `t:num->A` THEN DISCH_TAC THEN
     SUBGOAL_THEN `(t:num->A) 0 IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
     REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
     REWRITE_TAC[PRODUCT_GROUP; RESTRICTION; IN_NUMSEG; LE_0] THEN
     MATCH_MP_TAC(GROUP_RULE
      `group_mul (G:A group) (group_inv G y) (group_mul G a b) =
       group_mul G (group_mul G (group_mul G (group_inv G y) a) y)
        (group_mul G (group_inv G y) b)`) THEN
     ASM_SIMP_TAC[];
     DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(ISPECL
     [`\t:num->A. group_mul G (group_mul G (group_inv G y0) (t 0)) y0`;
      `group_carrier (G:A group)`; `tT:(num->A) measure_space`;
      `\s. (w:A->real)(group_mul G s (group_mul G (group_inv G y0) (x 0)))`]
     MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\s:A. s`; `group_carrier (G:A group)`; `tZ:A measure_space`;
      `\s. (w:A->real)(group_mul G s (group_mul G (group_inv G y0) (x 0)))`]
     MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[o_DEF]) in
  let l600_W_T = prove
   (`!(G:A group) n (delta:num->A) (T:(num->A)->bool)
      (tT:(num->A) measure_space) (tZ:A measure_space) (y0:A)
      (w1:A->real) (beta:(num->A)->real) (x:num->A).
        (!j. j <= SUC n ==> delta j IN group_carrier G) /\
        T = {t | t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
                 !j. j <= SUC n
                     ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                          (t((j + 1) MOD (n + 2))) = delta j} /\
        measure_carrier tT = T /\
        measure_carrier tZ SUBSET group_carrier G /\
        pushforward_measure
         (\t. group_mul G (group_mul G (group_inv G y0) (t 0)) y0)
         (group_carrier G) tT =
        pushforward_measure (\s. s) (group_carrier G) tZ /\
        y0 IN group_carrier G /\
        x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
        beta (RESTRICTION (0..n)
               (\i. group_mul G (group_mul G (group_inv G (x i)) (delta i))
                     (x (i + 1)))) = &1
        ==> measure_real_integral tT
             (\t. w1(group_mul G (group_inv G y0)
                      (group_mul (product_group (0..SUC n) (\j. G)) t x 0)) *
                  beta (RESTRICTION (0..n)
                   (\i. group_mul G
                         (group_mul G
                           (group_inv G
                             (group_mul (product_group (0..SUC n) (\j. G))
                               t x i))
                           (delta i))
                         (group_mul (product_group (0..SUC n) (\j. G))
                           t x (i + 1))))) =
            measure_real_integral tZ
             (\s. w1(group_mul G s (group_mul G (group_inv G y0) (x 0))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `measure_real_integral (tT:(num->A) measure_space)
       (\t. (w1:A->real)(group_mul G (group_inv G y0)
              (group_mul (product_group (0..SUC n) (\j. G)) t x 0)))` THEN
    CONJ_TAC THENL
    [MP_TAC(ISPECL
      [`tT:(num->A) measure_space`;
       `\t. (w1:A->real)(group_mul G (group_inv G y0)
               (group_mul (product_group (0..SUC n) (\j. G)) t x 0)) *
            (beta:(num->A)->real) (RESTRICTION (0..n)
             (\i. group_mul G
                   (group_mul G
                     (group_inv G
                       (group_mul (product_group (0..SUC n) (\j. G)) t x i))
                     (delta i))
                   (group_mul (product_group (0..SUC n) (\j. G)) t x (i +
                     1))))`;
       `\t. (w1:A->real)(group_mul G (group_inv G y0)
              (group_mul (product_group (0..SUC n) (\j. G)) t x 0))`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
     ANTS_TAC THENL
     [X_GEN_TAC `t:num->A` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `delta:num->A`; `n:num`; `t:num->A`;
                     `x:num->A`] l600_cc_mul_T) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[REAL_MUL_RID];
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])];
     MP_TAC(ISPECL [`G:A group`; `n:num`; `tT:(num->A) measure_space`;
                    `tZ:A measure_space`; `y0:A`; `w1:A->real`; `x:num->A`]
      l600_T_int) THEN
     ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])]]) in
  let l600_beta_one = prove
   (`!(G:A group) n (delta:num->A) (Phi:(num->A)->complex)
      (beta:(num->A)->real) (x:num->A).
        x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
        (!j. j <= SUC n ==> delta j IN group_carrier G) /\
        (!c h. c IN cartesian_product (0..n) (\j. group_carrier G) /\
               h IN group_carrier G /\
               ~(Phi (\j. if j = SUC n then h else c j) = Cx(&0))
               ==> beta c = &1) /\
        ~(Phi (RESTRICTION (0..SUC n)
                (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                      (x((j + 1) MOD (n + 2))))) = Cx(&0))
        ==> beta (RESTRICTION (0..n)
                   (\i. group_mul G (group_mul G (group_inv G (x i)) (delta i))
                         (x (i + 1)))) = &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `delta:num->A`; `n:num`; `x:num->A`]
      l600_twc_cc_in) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (MP_TAC o SPEC `SUC n` o CONJUNCT2 o REWRITE_RULE[IN_CARTESIAN_PRODUCT])
     ASSUME_TAC) THEN
    REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL] THEN BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `x:num->A`; `delta:num->A`; `n:num`]
      l600_twc_snoc) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[] o BETA_RULE o
                                        REWRITE_RULE[th])) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th ->
      let tm = concl th in
      if rand tm = `group_carrier (G:A group)` then EXISTS_TAC(lhand tm)
      else NO_TAC) THEN
    ASM_REWRITE_TAC[]) in
  let cart175_tac =
    REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER; FORALL_PAIR_THM;
                IN_CROSS; PAIR_EQ; FUN_EQ_THM; RESTRICTION;
                RESTRICTION_IN_CARTESIAN_PRODUCT; cartesian_product;
                EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG; LE_0; FST; SND] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] in
  let leaf175_tac =
    FIRST [ASM_ARITH_TAC;
           FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
           CONV_TAC SYM_CONV THEN
           FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
           AP_TERM_TAC THEN ASM_ARITH_TAC] in
  let itlistg = prove
   (`!(G:A group) l e.
          ALL (\a. a IN group_carrier G) l /\ e IN group_carrier G
          ==> ITLIST (group_mul G) l e IN group_carrier G /\
              ITLIST (group_mul G) l e =
              group_mul G (ITLIST (group_mul G) l (group_id G)) e`,
    GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; ALL] THENL
     [SIMP_TAC[GROUP_MUL_LID]; ALL_TAC] THEN
    X_GEN_TAC `e:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `group_id G:A` th) THEN
                            MP_TAC(SPEC `e:A` th)) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC]) in
  let allseq = prove
   (`!(G:A group) (s:num->A) m.
          (!j. j < m ==> s j IN group_carrier G)
          ==> ALL (\a. a IN group_carrier G) (list_of_seq s m)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[list_of_seq; ALL; ALL_APPEND] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[ARITH_RULE `(j:num) < m ==> j < SUC m`];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]) in
  let prodg = prove
   (`(!(G:A group) (s:num->A) m.
        (!j. j < m ==> s j IN group_carrier G)
        ==> ITLIST (group_mul G) (list_of_seq s m) (group_id G) IN
            group_carrier G) /\
     (!(G:A group) n (c:num->A).
        c IN cartesian_product (0..n) (\j. group_carrier G)
        ==> ITLIST (group_mul G) (list_of_seq c (n + 1)) (group_id G) IN
            group_carrier G)`,
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `list_of_seq (s:num->A) m`; `group_id G:A`]
        itlistg) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC allseq THEN
        ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      DISCH_TAC THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      POP_ASSUM MP_TAC THEN ARITH_TAC]) in
  let mtr = prove
   (`!(G:A group) (mu:A measure_space) (h:A->real^N) a.
       left_invariant_measure G mu /\ a IN group_carrier G /\
       measure_measurable mu h
       ==> measure_measurable mu (\x. h(group_mul G a x))`,
    REWRITE_TAC[left_invariant_measure] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC `measure_measurable mu (h:A->real^N)` THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) MEASURE_MEASURABLE_PUSHFORWARD o
      lhand o snd) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]) in
  let mk1 = prove
   (`!(G:A group) (mu:A measure_space) (D:A) (y0:A) (gam:A) (u:A->real^N).
       left_invariant_measure G mu /\ D IN group_carrier G /\
       y0 IN group_carrier G /\
       gam = group_mul G (group_mul G (group_inv G y0) D) y0 /\
       measure_measurable mu
        (\h. u(group_mul G (group_mul G (group_inv G h) gam) h))
       ==> measure_measurable mu
            (\a. u(group_mul G (group_mul G (group_inv G a) D) a))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`;
      `\h:A. (u:A->real^N)(group_mul G (group_mul G (group_inv G h) gam) h)`;
      `group_inv G y0:A`] mtr) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM
         ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
    EXISTS_TAC `\x:A. (u:A->real^N)(group_mul G (group_mul G (group_inv G
       (group_mul G (group_inv G y0) x)) gam) (group_mul G (group_inv G y0) x))`
    THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `gam:A`)) THEN
    SUBGOAL_THEN `!z:A. z IN group_carrier G
                    ==> group_mul G (group_mul G z y0) (group_inv G y0) = z`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_MUL;
                 GROUP_MUL_ASSOC] THEN
    SUBGOAL_THEN `!w:A. w IN group_carrier G
                    ==> group_mul G y0 (group_mul G (group_inv G y0) w) = w`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL]) in
  let mproj = prove
   (`!(m1:A measure_space) (m2:C measure_space).
       sigma_finite_measure m1 /\ sigma_finite_measure m2
       ==> (!h:A->real^N. measure_measurable m1 h
                          ==> measure_measurable (prod_measure m1 m2)
                               (\z. h(FST z))) /\
           (!h:C->real^N. measure_measurable m2 h
                          ==> measure_measurable (prod_measure m1 m2)
                               (\z. h(SND z)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN GEN_TAC THEN
    REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; PROD_MEASURE_CARRIER] THEN
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `t:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `t:real`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `{z | z IN measure_carrier m1 CROSS measure_carrier m2 /\
             t < (h:A->real^N)(FST z)$i} =
        {x | x IN measure_carrier m1 /\ t < h x$i} CROSS
        measure_carrier (m2:C measure_space)` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
        MESON_TAC[];
        ALL_TAC];
      SUBGOAL_THEN
       `{z | z IN measure_carrier m1 CROSS measure_carrier m2 /\
             t < (h:C->real^N)(SND z)$i} =
        measure_carrier (m1:A measure_space) CROSS
        {x | x IN measure_carrier m2 /\ t < h x$i}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
        MESON_TAC[];
        ALL_TAC]] THEN
    MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
    ASM_REWRITE_TAC[MEASURE_SETS_CARRIER]) in
  let mrmul = prove
   (`!(m:B measure_space) (f:B->real) (g:B->real).
       measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
       ==> measure_measurable m (lift o (\x. f x * g x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `lift o (\x:B. f x * g x) =
      (\z:real^(1,1)finite_sum. lift(drop(fstcart z) * drop(sndcart z))) o
      (\x. pastecart ((lift o f) x) ((lift o g) x))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART;
                  LIFT_DROP];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    GEN_TAC THEN REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
    MATCH_MP_TAC CONTINUOUS_MUL THEN
    REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]) in
  let domi = prove
   (`!(m1:A measure_space) (m2:B measure_space) (b:B->real) s C.
       sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
       s IN measure_finite m1 /\ measure_real_integrable m2 b /\
       (!y. y IN measure_carrier m2 ==> &0 <= b y) /\ &0 <= C
       ==> measure_real_integrable (prod_measure m1 m2)
            (\z. (if FST z IN s then &1 else &0) * C * b(SND z))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `b:B->real`; `C:real`]
      MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC PROD_TONELLI THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\z:A#B. if FST z IN s then &1 else &0`; `\z:A#B. C * b(SND z):real`]
        mrmul) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`]
        (INST_TYPE [`:1`,`:N`] mproj)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (MP_TAC o ISPEC `lift o (\x:A. if x IN s then &1 else &0)`)
        (MP_TAC o ISPEC `lift o (\y:B. C * b y)`)) THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_INDICATOR; MEASURE_FINITE_IMP_SETS;
                   MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE] THEN
      REWRITE_TAC[o_DEF] THEN SIMP_TAC[];
      REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST;
        SND] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_MUL_LID; REAL_LE_MUL; REAL_LE_REFL];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[FST; SND] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`m2:B measure_space`; `\y:B. C * b y:real`;
                     `if (x:A) IN s then &1 else &0`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REWRITE_TAC[FST; SND] THEN
      SUBGOAL_THEN
       `!x:A. measure_real_integral m2
                (\y:B. (if x IN s then &1 else &0) * C * b y) =
              (if x IN s then &1 else &0) * measure_real_integral m2 (\y. C * b
                y)`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN
        MP_TAC(ISPECL [`m2:B measure_space`; `\y:B. C * b y:real`;
                       `if (x:A) IN s then &1 else &0`]
          MEASURE_REAL_INTEGRAL_LMUL) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `measure_real_integrable m1 (\x:A. if x IN s then &1 else
        &0)`
       ASSUME_TAC THENL
       [MP_TAC(ISPECL [`m1:A measure_space`; `\x:A. &0`; `s:A->bool`; `&1`]
          MEASURE_REAL_INTEGRAL_POS_STEP) THEN
        ASM_REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_LE_REFL; REAL_LT_01;
                        REAL_ADD_LID] THEN SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`m1:A measure_space`; `\x:A. if x IN s then &1 else &0`;
                     `measure_real_integral m2 (\y:B. C * b y)`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_SYM] THEN SIMP_TAC[]]) in
  let nuls = prove
   (`!(m1:A measure_space) (m2:B measure_space) (q:A#B->real) (p:A->bool)
      (b:B->real) s C.
       sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
       s IN measure_finite m1 /\
       measure_measurable (prod_measure m1 m2) (lift o q) /\
       measure_measurable m1 (lift o (\x. if p x then &1 else &0)) /\
       measure_real_integrable m2 b /\
       (!y. y IN measure_carrier m2 ==> &0 <= b y) /\ &0 <= C /\
       (!z. z IN measure_carrier (prod_measure m1 m2)
            ==> &0 <= q z /\ q z <= C * b(SND z)) /\
       (!x. x IN measure_carrier m1 /\ p x /\
            measure_real_integrable m2 (\y. q(x,y))
            ==> measure_real_integral m2 (\y. q(x,y)) = &0)
       ==> measure_ae (prod_measure m1 m2)
            (\z. FST z IN s /\ p(FST z) ==> q z = &0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `measure_measurable (prod_measure m1 m2) (lift o (\z:A#B. (if
      FST
      z IN s then &1 else &0) * (if p(FST z) then &1 else &0) * q z))`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`]
        (INST_TYPE [`:1`,`:N`] mproj)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        MP_TAC(ISPEC `lift o (\x:A. if x IN s then &1 else &0)` (CONJUNCT1 th))
          THEN
        MP_TAC(ISPEC `lift o (\x:A. if p x then &1 else &0)` (CONJUNCT1 th)))
          THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_INDICATOR; MEASURE_FINITE_IMP_SETS]
        THEN
      REWRITE_TAC[o_DEF] THEN REPEAT DISCH_TAC THEN
      MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\z:A#B. (if FST z IN s then &1 else &0)`; `\z:A#B. (if p(FST z) then &1
        else &0) * q z`] mrmul) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\z:A#B. (if p(FST z) then &1 else &0)`; `q:A#B->real`] mrmul) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `measure_measurable (prod_measure m1 m2) (lift o
        (q:A#B->real))`
        THEN
      REWRITE_TAC[o_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A#B. z IN measure_carrier (prod_measure m1 m2)
              ==> &0 <= (if FST z IN s then &1 else &0) * (if p(FST z) then &1
                else &0) * q z /\
                  (if FST z IN s then &1 else &0) * (if p(FST z) then &1 else
                    &0)
                    * q z <= (if FST z IN s then &1 else &0) * C * b(SND z)`
     ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:A#B`) THEN
      ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN
      REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID;
        REAL_LE_REFL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `b:B->real`;
                   `s:A->bool`; `C:real`] domi) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
      `\z:A#B. (if FST z IN s then &1 else &0) * (if p(FST z) then &1 else &0)
        * q
      z`; `\z:A#B. (if FST z IN s then &1 else &0) * C * b(SND z)`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
      `\z:A#B. (if FST z
      IN s then &1 else &0) * (if p(FST z) then &1 else &0) * q z`]
      PROD_FUBINI_POS) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_ae m1 (\x:A. &0 = measure_real_integral m2 (\y:B. (if x IN s then
       &1
       else &0) * (if p x then &1 else &0) * q(x,y)))` ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x:A. measure_real_integrable m2 (\y:B. (if x IN s then &1
        else
        &0) * (if p x then &1 else &0) * q(x,y))` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      MAP_EVERY ASM_CASES_TAC [`(x:A) IN s`; `(p:A->bool) x`] THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID; MEASURE_REAL_INTEGRAL_ZERO]
        THEN
      DISCH_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`m1:A measure_space`; `\x:A. &0`;
        `\x:A. measure_real_integral m2 (\y:B. (if x IN s then &1 else &0) *
          (if p
          x then &1 else &0) * q(x,y))`] MEASURE_REAL_INTEGRAL_AE_EQ) THEN
      ASM_REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO] THEN STRIP_TAC THEN
      SUBGOAL_THEN `measure_real_integral (prod_measure m1 m2) (\z:A#B. (if FST
        z
        IN s then &1 else &0) * (if p(FST z) then &1 else &0) * q z) = &0`
       ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\z:A#B. (if FST z IN s then &1 else &0) * (if p(FST z) then &1 else
          &0) *
        q z`] MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\z:A#B. (if FST z IN s then &1 else &0) * (if p(FST z) then &1
        else &0) * q z = &0` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:A#B` THEN REPEAT COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_MUL_LID] THEN MESON_TAC[]]) in
  let nul = prove
   (`!(m1:A measure_space) (m2:B measure_space) (q:A#B->real) (p:A->bool)
      (b:B->real) C.
       sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
       measure_measurable (prod_measure m1 m2) (lift o q) /\
       measure_measurable m1 (lift o (\x. if p x then &1 else &0)) /\
       measure_real_integrable m2 b /\
       (!y. y IN measure_carrier m2 ==> &0 <= b y) /\ &0 <= C /\
       (!z. z IN measure_carrier (prod_measure m1 m2)
            ==> &0 <= q z /\ q z <= C * b(SND z)) /\
       (!x. x IN measure_carrier m1 /\ p x /\
            measure_real_integrable m2 (\y. q(x,y))
            ==> measure_real_integral m2 (\y. q(x,y)) = &0)
       ==> measure_ae (prod_measure m1 m2)
            (\z. p(FST z) ==> q z = &0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ASSUME `sigma_finite_measure (m1:A measure_space)`) THEN
    REWRITE_TAC[sigma_finite_measure] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `c:(A->bool)->bool = {}` THENL
     [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
      UNDISCH_TAC `UNIONS c = measure_carrier (m1:A measure_space)` THEN
      ASM_REWRITE_TAC[UNIONS_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[NOT_IN_EMPTY];
      ALL_TAC] THEN
    MP_TAC(ISPEC `c:(A->bool)->bool` COUNTABLE_AS_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num->A->bool` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `!k. (e:num->A->bool) k IN measure_finite m1` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (e:num->A->bool) (:num) SUBSET measure_finite m1` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\z:A#B. !k. FST z IN (e:num->A->bool) k /\
      p(FST z) ==> q z = &0`
      THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MEASURE_AE_COUNTABLE] THEN X_GEN_TAC `k:num` THEN
      MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `q:A#B->real`;
        `p:A->bool`; `b:B->real`; `(e:num->A->bool) k`; `C:real`] nuls) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `y:B`] THEN STRIP_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `?k. (x:A) IN (e:num->A->bool) k` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `UNIONS (IMAGE e (:num)) = measure_carrier (m1:A measure_space)` THEN
        REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_UNIV] THEN
        ASM_SMT_TAC[];
        ASM_SMT_TAC[]]]) in
  let pf_sets = prove
   (`!(f:A->B) u (m:A measure_space) t.
          (!x. x IN measure_carrier m ==> f x IN u) /\ t SUBSET u /\
          {x | x IN measure_carrier m /\ f x IN t} IN measure_sets m
          ==> t IN measure_sets (pushforward_measure f u m)`,
    SIMP_TAC[PUSHFORWARD_MEASURE; IN_ELIM_THM]) in
  let lift0 = prove
   (`!(mu:A measure_space) E.
          sigma_finite_measure mu /\ E IN measure_sets (prod_measure mu mu)
          ==> {z | z IN cartesian_product (0..0) (\j. measure_carrier mu) CROSS
                        measure_carrier mu /\
                   (FST z 0,SND z) IN E} IN
              measure_sets (prod_measure (pi_measure 0 mu) mu)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `pi_measure 0 (mu:A measure_space)`;
                   `mu:A measure_space`;
                   `\a:A. \j:num. if j = 0 then a else ARB`;
                   `\y:num->A. y 0`] PROD_MEASURE_PUSHFORWARD_BIJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN
      REWRITE_TAC[CONJUNCT1 pi_measure] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN cart175_tac THEN leaf175_tac;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC pf_sets THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [cart175_tac THEN leaf175_tac;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(lhand w,`E:A#A->bool`))
        SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; FST;
        SND] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
      ASM_CASES_TAC `(a:A,(b:A)) IN E` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(a:A,(b:A))` o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[IN_CROSS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                  LE_0; LE] THEN
      CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]) in
  let lifts = prove
   (`!k (mu:A measure_space) E.
          sigma_finite_measure mu /\ E IN measure_sets (prod_measure mu mu)
          ==> {z | z IN cartesian_product (0..SUC k) (\j. measure_carrier mu)
                        CROSS measure_carrier mu /\
                   (FST z (SUC k),SND z) IN E} IN
              measure_sets (prod_measure (pi_measure (SUC k) mu) mu)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`prod_measure (pi_measure k mu) (mu:A measure_space)`;
                   `pi_measure (SUC k) (mu:A measure_space)`;
                   `mu:A measure_space`;
                   `\p:(num->A)#A. \j:num. if j = SUC k then SND p else FST p
                     j`;
                   `\y:num->A. RESTRICTION (0..k) y,y(SUC k)`]
                  PROD_MEASURE_PUSHFORWARD_BIJ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PROD_SIGMA_FINITE; PI_MEASURE_SIGMA_FINITE] THEN
      REWRITE_TAC[PI_MEASURE_CARRIER] THEN
      REWRITE_TAC[CONJUNCT2 pi_measure] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN cart175_tac THEN leaf175_tac;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC pf_sets THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [cart175_tac THEN leaf175_tac;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`pi_measure k (mu:A measure_space)`; `mu:A measure_space`;
                   `mu:A measure_space`] PROD_MEASURE_ASSOC) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `cartesian_product (0..k) (\j. measure_carrier mu) CROSS (E:A#A->bool) IN
      measure_sets (prod_measure (pi_measure k mu) (prod_measure mu mu))`
    MP_TAC THENL
     [MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
      ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE; PROD_SIGMA_FINITE] THEN
      REWRITE_TAC[GSYM PI_MEASURE_CARRIER; MEASURE_SETS_CARRIER];
      FIRST_X_ASSUM(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`\z:((num->A)#A)#A. FST(FST z),(SND(FST z),SND z)`;
      `measure_carrier (pi_measure k (mu:A measure_space)) CROSS
       (measure_carrier mu CROSS measure_carrier mu)`;
      `prod_measure (prod_measure (pi_measure k (mu:A measure_space)) mu) mu`]
     PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL
     [cart175_tac THEN leaf175_tac; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[] `(s:B->bool) = t ==> s IN m ==> t IN m`) THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`y:num->A`; `b:A`; `a:A`] THEN
    ASM_CASES_TAC `(b:A,(a:A)) IN E` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(b:A,(a:A))` o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_CROSS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `(y:num->A) IN cartesian_product (0..k) (\j. measure_carrier mu)` THEN
    ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
    cart175_tac THEN leaf175_tac) in
  let lift_l = prove
   (`!k (mu:A measure_space) E.
          sigma_finite_measure mu /\ E IN measure_sets (prod_measure mu mu)
          ==> {z | z IN cartesian_product (0..k) (\j. measure_carrier mu) CROSS
                        measure_carrier mu /\
                   (FST z k,SND z) IN E} IN
              measure_sets (prod_measure (pi_measure k mu) mu)`,
    INDUCT_TAC THENL
     [ACCEPT_TAC lift0;
      ACCEPT_TAC(SPEC `k:num` lifts)]) in
  let sh1 = prove
   (`!(G:A group) (mu:A measure_space) d s.
          left_invariant_measure G mu /\ sigma_finite_measure mu /\
          d IN group_carrier G /\
          {z | z IN group_carrier G CROSS group_carrier G /\
               group_mul G (group_inv G (FST z)) (SND z) IN s} IN
          measure_sets (prod_measure mu mu)
          ==> {z | z IN group_carrier G CROSS group_carrier G /\
                   group_mul G (group_mul G (group_inv G (FST z)) d) (SND z)
                   IN s} IN measure_sets (prod_measure mu mu)`,
    REWRITE_TAC[left_invariant_measure] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `mu:A measure_space`;
                   `mu:A measure_space`; `group_mul G (d:A)`;
                   `group_mul G (group_inv G (d:A))`]
                  PROD_MEASURE_PUSHFORWARD_BIJ_SND) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                   GROUP_MUL_RINV; GROUP_MUL_LID];
      DISCH_TAC] THEN
    UNDISCH_TAC
     `{z | z IN group_carrier G CROSS group_carrier G /\
           group_mul G (group_inv G (FST z)) (SND z) IN s} IN
      measure_sets (prod_measure mu (mu:A measure_space))` THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [GSYM th]) THEN
    MP_TAC(ISPECL [`\z:A#A. FST z,group_mul G (d:A) (SND z)`;
                   `measure_carrier (mu:A measure_space) CROSS measure_carrier
                     mu`;
                   `prod_measure (mu:A measure_space) mu`] PUSHFORWARD_MEASURE)
                     THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; GROUP_MUL];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[] `(s:B->bool) = t ==> s IN m ==> t IN m`) THEN
    ASM_REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                    PROD_MEASURE_CARRIER; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `a:A`] THEN
    ASM_CASES_TAC `(u:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(a:A) IN group_carrier G` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC]) in
  let sh2 = prove
   (`!(G:A group) (mu:A measure_space) d s.
          left_invariant_measure G mu /\ sigma_finite_measure mu /\
          d IN group_carrier G /\
          {z | z IN group_carrier G CROSS group_carrier G /\
               group_mul G (FST z) (SND z) IN s} IN
          measure_sets (prod_measure mu mu)
          ==> {z | z IN group_carrier G CROSS group_carrier G /\
                   group_mul G (group_inv G (group_mul G (group_inv G (FST z))
                     d))
                    (SND z)
                   IN s} IN measure_sets (prod_measure mu mu)`,
    REWRITE_TAC[left_invariant_measure] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `mu:A measure_space`;
                   `mu:A measure_space`; `group_mul G (group_inv G (d:A))`;
                   `group_mul G (d:A)`]
                  PROD_MEASURE_PUSHFORWARD_BIJ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                   GROUP_MUL_RINV; GROUP_MUL_LID];
      DISCH_TAC] THEN
    UNDISCH_TAC
     `{z | z IN group_carrier G CROSS group_carrier G /\
           group_mul G (FST z) (SND z) IN s} IN
      measure_sets (prod_measure mu (mu:A measure_space))` THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [GSYM th]) THEN
    MP_TAC(ISPECL [`\z:A#A. group_mul G (group_inv G (d:A)) (FST z),SND z`;
                   `measure_carrier (mu:A measure_space) CROSS measure_carrier
                     mu`;
                   `prod_measure (mu:A measure_space) mu`] PUSHFORWARD_MEASURE)
                     THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; GROUP_MUL;
                   GROUP_INV];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[] `(s:B->bool) = t ==> s IN m ==> t IN m`) THEN
    ASM_REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                    PROD_MEASURE_CARRIER; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `a:A`] THEN
    ASM_CASES_TAC `(u:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(a:A) IN group_carrier G` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_MUL; GROUP_INV_INV]) in
  let shc = prove
   (`!(G:A group) (mu:A measure_space) k (c:A) (s:A->bool).
          left_invariant_measure G mu /\ sigma_finite_measure mu /\
          c IN group_carrier G /\
          (!s. s IN measure_sets mu
               ==> {z | z IN group_carrier G CROSS group_carrier G /\
                        group_mul G (FST z) (SND z) IN s} IN
                   measure_sets (prod_measure mu mu)) /\
          (!s. s IN measure_sets mu
               ==> {z | z IN group_carrier G CROSS group_carrier G /\
                        group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                   measure_sets (prod_measure mu mu)) /\
          s IN measure_sets mu
          ==> {z | z IN measure_carrier (pi_measure k mu) CROSS
                        group_carrier G /\
                   group_mul G (group_mul G (group_inv G (FST z k)) c) (SND z)
                   IN s} IN measure_sets (prod_measure (pi_measure k mu) mu) /\
              {z | z IN measure_carrier (pi_measure k mu) CROSS
                        group_carrier G /\
                   group_mul G
                    (group_inv G (group_mul G (group_inv G (FST z k)) c))
                    (SND z) IN s} IN
              measure_sets (prod_measure (pi_measure k mu) mu)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[left_invariant_measure])
      THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:num`; `mu:A measure_space`;
        `{z | z IN group_carrier (G:A group) CROSS group_carrier G /\
              group_mul G (group_mul G (group_inv G (FST z)) (c:A)) (SND z)
              IN (s:A->bool)}`]
        lift_l) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC sh1 THEN ASM_SIMP_TAC[];
        ALL_TAC];
      MP_TAC(ISPECL [`k:num`; `mu:A measure_space`;
        `{z | z IN group_carrier (G:A group) CROSS group_carrier G /\
              group_mul G (group_inv G (group_mul G (group_inv G (FST z))
                (c:A)))
               (SND z) IN (s:A->bool)}`]
        lift_l) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC sh2 THEN ASM_SIMP_TAC[];
        ALL_TAC]] THEN
    MATCH_MP_TAC(MESON[] `(s:B->bool) = t ==> s IN m ==> t IN m`) THEN
    ASM_REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                    PI_MEASURE_CARRIER; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`y:num->A`; `a:A`] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0] THEN
    SMT_TAC[LE_REFL]) in
  let psi0 =
    let cart_tac =
      REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER; FORALL_PAIR_THM;
                  IN_CROSS; PAIR_EQ; FUN_EQ_THM; RESTRICTION;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; cartesian_product;
                  EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG; LE_0; FST; SND;
                  ARITH_RULE `~(0 = SUC 0) /\ 0 + 1 = SUC 0`;
                  ARITH_RULE `!j:num. j <= 0 <=> j = 0`] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] in
    let leaf_tac =
      FIRST [ASM_ARITH_TAC;
             FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
             CONV_TAC SYM_CONV THEN
             FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
             AP_TERM_TAC THEN ASM_ARITH_TAC] in
    let grp_tac =
      REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
      TRY(MATCH_MP_TAC GROUP_INV) THEN
      ASM_SIMP_TAC[LE_REFL; LE_0;
        ARITH_RULE `0 + 1 <= SUC 0 /\ 0 + 1 = SUC 0`] in
    let fin_tac =
      ASM_REWRITE_TAC[] THEN cart_tac THEN
      RULE_ASSUM_TAC(REWRITE_RULE
       [ASSUME `measure_carrier (mu:A measure_space) = group_carrier G`]) THEN
      ASM_REWRITE_TAC[] THEN TRY leaf_tac THEN TRY grp_tac in
    prove
     (`!(G:A group) (mu:A measure_space) (d:num->A).
         left_invariant_measure G mu /\ sigma_finite_measure mu /\
         (!s. s IN measure_sets mu
              ==> {z | z IN group_carrier G CROSS group_carrier G /\
                       group_mul G (FST z) (SND z) IN s} IN
                  measure_sets (prod_measure mu mu)) /\
         (!s. s IN measure_sets mu
              ==> {z | z IN group_carrier G CROSS group_carrier G /\
                       group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                  measure_sets (prod_measure mu mu)) /\
         d 0 IN group_carrier G
         ==> pushforward_measure
              (\x:num->A. x 0,
                 RESTRICTION (0..0)
                  (\j. group_mul G (group_mul G (group_inv G (x j)) (d j))
                        (x(j + 1))))
              (measure_carrier mu CROSS
               cartesian_product (0..0) (\j. measure_carrier mu))
              (pi_measure (SUC 0) mu) =
             prod_measure mu (pi_measure 0 mu)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G`
      ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
      SUBGOAL_THEN
       `pushforward_measure
         (\z:(num->A)#A. FST z,
            group_mul G (group_mul G (group_inv G (FST z 0)) (d 0)) (SND z))
         (measure_carrier (pi_measure 0 mu) CROSS measure_carrier mu)
         (prod_measure (pi_measure 0 mu) mu) =
        prod_measure (pi_measure 0 (mu:A measure_space)) mu`
      (LABEL_TAC "shear") THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `pi_measure 0 (mu:A measure_space)`;
                       `mu:A measure_space`;
                       `\y:num->A. group_mul G (group_inv G (y 0)) ((d:num->A)
                         0)`]
          PROD_MEASURE_SHEAR) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE] THEN CONJ_TAC THENL
         [REWRITE_TAC[PI_MEASURE_CARRIER; IN_CARTESIAN_PRODUCT; IN_NUMSEG;
                      LE_0] THEN
          ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
          SUBGOAL_THEN `(y:num->A) 0 IN group_carrier G` ASSUME_TAC THENL
           [ASM_SIMP_TAC[LE_REFL]; ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
          GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC shc THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT2 pi_measure] THEN
      MP_TAC(ISPECL
       [`\p:(num->A)#A. \j:num. if j = SUC 0 then SND p else FST p j`;
        `\x:num->A. x 0,
           RESTRICTION (0..0)
            (\j. group_mul G (group_mul G (group_inv G (x j)) ((d:num->A) j))
                  (x(j + 1)))`;
        `\z:(num->A)#A. FST z 0,
           (\j:num. if j = 0
                    then group_mul G (group_mul G (group_inv G (FST z 0))
                           ((d:num->A) 0)) (SND z)
                    else ARB)`;
        `cartesian_product (0..SUC 0) (\j. measure_carrier (mu:A
          measure_space))`;
        `measure_carrier (mu:A measure_space) CROSS
         cartesian_product (0..0) (\j. measure_carrier (mu:A measure_space))`;
        `prod_measure (pi_measure 0 (mu:A measure_space)) mu`]
       PUSHFORWARD_MEASURE_COMPOSE) THEN
      ANTS_TAC THENL
       [fin_tac; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`\z:(num->A)#A. FST z,
           group_mul G (group_mul G (group_inv G (FST z 0)) ((d:num->A) 0))
            (SND z)`;
        `\z:(num->A)#A. FST z 0,(\j:num. if j = 0 then SND z else ARB)`;
        `\z:(num->A)#A. FST z 0,
           (\j:num. if j = 0
                    then group_mul G (group_mul G (group_inv G (FST z 0))
                           ((d:num->A) 0)) (SND z)
                    else ARB)`;
        `measure_carrier (pi_measure 0 (mu:A measure_space)) CROSS
         measure_carrier mu`;
        `measure_carrier (mu:A measure_space) CROSS
         cartesian_product (0..0) (\j. measure_carrier (mu:A measure_space))`;
        `prod_measure (pi_measure 0 (mu:A measure_space)) mu`]
       PUSHFORWARD_MEASURE_COMPOSE) THEN
      ANTS_TAC THENL
       [fin_tac;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "shear" (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL
       [`\p:(num->A)#A. \j:num. if j = SUC 0 then SND p else FST p j`;
        `\x:num->A. x 0,RESTRICTION (0..0) (\j. x(j + 1))`;
        `\z:(num->A)#A. FST z 0,(\j:num. if j = 0 then SND z else ARB)`;
        `cartesian_product (0..SUC 0) (\j. measure_carrier (mu:A
          measure_space))`;
        `measure_carrier (mu:A measure_space) CROSS
         cartesian_product (0..0) (\j. measure_carrier (mu:A measure_space))`;
        `prod_measure (pi_measure 0 (mu:A measure_space)) mu`]
       PUSHFORWARD_MEASURE_COMPOSE) THEN
      ANTS_TAC THENL
       [fin_tac;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      REWRITE_TAC[GSYM(CONJUNCT2 pi_measure)] THEN
      ASM_SIMP_TAC[PI_MEASURE_CONS]) in
  let psii = prove
   (`!(G:A group) k (d:num->A) x y.
          (!j. d j IN group_carrier G) /\
          x IN cartesian_product (0..SUC k) (\j. group_carrier G) /\
          y IN cartesian_product (0..SUC k) (\j. group_carrier G) /\
          x 0 = y 0 /\
          RESTRICTION (0..k)
           (\j. group_mul G (group_mul G (group_inv G (x j)) (d j)) (x(j + 1)))
             =
          RESTRICTION (0..k)
           (\j. group_mul G (group_mul G (group_inv G (y j)) (d j)) (y(j + 1)))
          ==> x = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i <= SUC k
          ==> (x:num->A) i IN group_carrier G /\
            (y:num->A) i IN group_carrier G`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    EXISTS_TAC `0..SUC k` THEN
      EXISTS_TAC `\j:num. group_carrier(G:A group)` THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    INDUCT_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `(i:num) <= k` ASSUME_TAC THENL
     [UNDISCH_TAC `SUC i <= SUC k` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(x:num->A) i = y i` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `(i:num) <= k` THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `i:num`) THEN
    REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ADD1] THEN
    SUBGOAL_THEN
     `(y:num->A) i IN group_carrier G /\ x(SUC i) IN group_carrier G /\
      y(SUC i) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `(i:num) <= k ==> i <= SUC k`]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_LCANCEL; GROUP_MUL; GROUP_INV]) in
  let psis =
    let gcanc = prove
     (`!(G:A group) a b c.
            a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G
            ==> group_mul G (group_mul G (group_inv G a) b)
                 (group_mul G (group_mul G (group_inv G b) a) c) = c`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `!x y:A. x IN group_carrier G /\ y IN group_carrier G
                ==> group_mul G x (group_mul G (group_inv G x) y) = y /\
                    group_mul G (group_inv G x) (group_mul G x y) = y`
      ASSUME_TAC THENL
       [SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LINV;
                 GROUP_MUL_LID];
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV]]) in
    prove
     (`!(G:A group) k (d:num->A) y0 c.
            (!j. d j IN group_carrier G) /\ y0 IN group_carrier G /\
            c IN cartesian_product (0..k) (\j. group_carrier G)
            ==> ?x. x IN cartesian_product (0..SUC k) (\j. group_carrier G) /\
                    x 0 = y0 /\
                    RESTRICTION (0..k)
                     (\j. group_mul G (group_mul G (group_inv G (x j)) (d j))
                           (x(j + 1))) = c`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `!j. j <= k ==> (c:num->A) j IN group_carrier G`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(c:num->A) IN cartesian_product (0..k) (\j. group_carrier G)` THEN
        SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`y0:A`;
        `\(a:A) (j:num). group_mul G (group_mul G (group_inv G (d j)) a)
                          ((c:num->A) j)`]
       num_RECURSION) THEN
      REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `h:num->A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `!j. j <= SUC k ==> (h:num->A) j IN group_carrier G`
      ASSUME_TAC THENL
       [INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(j:num) <= k` ASSUME_TAC THENL
         [UNDISCH_TAC `SUC j <= SUC k` THEN ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `(h:num->A) j IN group_carrier G` ASSUME_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `(j:num) <= k` THEN
          ARITH_TAC;
          ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
        ALL_TAC] THEN
      EXISTS_TAC `RESTRICTION (0..SUC k) (h:num->A)` THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0] THEN
        ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0];
        ALL_TAC] THEN
      MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
      EXISTS_TAC `0..k` THEN EXISTS_TAC `\j:num. group_carrier(G:A group)` THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0] THEN
      CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      (SUBGOAL_THEN
        `(h:num->A) i IN group_carrier G /\ (c:num->A) i IN group_carrier G`
       STRIP_ASSUME_TAC THENL
        [ASM_SIMP_TAC[ARITH_RULE `(i:num) <= k ==> i <= SUC k`]; ALL_TAC]) THEN
      ASM_SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0;
                   ARITH_RULE `(i:num) <= k ==> i <= SUC k`;
                   ARITH_RULE `(i:num) <= k ==> i + 1 <= SUC k`] THEN
      REWRITE_TAC[GSYM ADD1] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[gcanc; GROUP_MUL; GROUP_INV]) in
  let psib = prove
   (`!(G:A group) k (d:num->A).
          (!j. d j IN group_carrier G)
          ==> ?g. (!x. x IN cartesian_product (0..SUC k) (\j. group_carrier G)
                       ==> (x 0,
                            RESTRICTION (0..k)
                             (\j. group_mul G
                                   (group_mul G (group_inv G (x j)) (d j))
                                   (x(j + 1)))) IN
                           group_carrier G CROSS
                           cartesian_product (0..k) (\j. group_carrier G) /\
                           g(x 0,
                             RESTRICTION (0..k)
                              (\j. group_mul G
                                    (group_mul G (group_inv G (x j)) (d j))
                                    (x(j + 1)))) = x) /\
                  (!p. p IN group_carrier G CROSS
                            cartesian_product (0..k) (\j. group_carrier G)
                       ==> g p IN
                           cartesian_product (0..SUC k) (\j. group_carrier G) /\
                           (g p 0,
                            RESTRICTION (0..k)
                             (\j. group_mul G
                                   (group_mul G (group_inv G (g p j)) (d j))
                                   (g p (j + 1)))) = p)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN cartesian_product (0..SUC k) (\j. group_carrier G)
          ==> (x 0,
               RESTRICTION (0..k)
                (\j. group_mul G (group_mul G (group_inv G (x j)) (d j))
                      (x(j + 1)))) IN
              group_carrier G CROSS
              cartesian_product (0..k) (\j. group_carrier (G:A group))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:num->A` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0] THEN STRIP_TAC THEN
      REWRITE_TAC[IN_CROSS; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_NUMSEG;
                  LE_0] THEN
      ASM_SIMP_TAC[LE_0] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(x:num->A) i IN group_carrier G /\ x(i + 1) IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[ARITH_RULE `(i:num) <= k ==> i <= SUC k`;
                     ARITH_RULE `(i:num) <= k ==> i + 1 <= SUC k`];
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\x:num->A. x 0,
         RESTRICTION (0..k)
          (\j. group_mul G (group_mul G (group_inv G (x j)) ((d:num->A) j))
                (x(j + 1)))`;
      `cartesian_product (0..SUC k) (\j. group_carrier (G:A group))`;
      `group_carrier (G:A group) CROSS
       cartesian_product (0..k) (\j. group_carrier G)`]
     BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT GEN_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
        MATCH_MP_TAC(ISPECL [`G:A group`; `k:num`; `d:num->A`] psii) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
        MAP_EVERY X_GEN_TAC [`y0:A`; `c:num->A`] THEN STRIP_TAC THEN
        MATCH_MP_TAC psis THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `g:A#(num->A)->num->A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `g:A#(num->A)->num->A` THEN ASM_SIMP_TAC[]]) in
  let psist =
    let cart_tac =
      REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER; FORALL_PAIR_THM;
                  IN_CROSS; PAIR_EQ; FUN_EQ_THM; RESTRICTION;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; cartesian_product;
                  EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG; LE_0; FST; SND;
                  ARITH_RULE `!k:num. ~(0 = SUC k)`] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] in
    let leaf_tac =
      FIRST [ASM_ARITH_TAC;
             FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
             CONV_TAC SYM_CONV THEN
             FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
             AP_TERM_TAC THEN ASM_ARITH_TAC] in
    let grp_tac =
      REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
      TRY(MATCH_MP_TAC GROUP_INV) THEN ASM_REWRITE_TAC[] THEN
      TRY(FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC)) in
    let fin_tac =
      ASM_REWRITE_TAC[] THEN cart_tac THEN
      RULE_ASSUM_TAC(REWRITE_RULE
       [ASSUME `measure_carrier (mu:A measure_space) = group_carrier G`]) THEN
      ASM_REWRITE_TAC[] THEN TRY leaf_tac THEN TRY grp_tac in
    prove
     (`!(G:A group) (mu:A measure_space) k (d:num->A).
         left_invariant_measure G mu /\ sigma_finite_measure mu /\
         (!s. s IN measure_sets mu
              ==> {z | z IN group_carrier G CROSS group_carrier G /\
                       group_mul G (FST z) (SND z) IN s} IN
                  measure_sets (prod_measure mu mu)) /\
         (!s. s IN measure_sets mu
              ==> {z | z IN group_carrier G CROSS group_carrier G /\
                       group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                  measure_sets (prod_measure mu mu)) /\
         (!j. d j IN group_carrier G) /\
         pushforward_measure
          (\x:num->A. x 0,
             RESTRICTION (0..k)
              (\j. group_mul G (group_mul G (group_inv G (x j)) (d j))
                    (x(j + 1))))
          (measure_carrier mu CROSS
           cartesian_product (0..k) (\j. measure_carrier mu))
          (pi_measure (SUC k) mu) =
         prod_measure mu (pi_measure k mu)
         ==> pushforward_measure
              (\x:num->A. x 0,
                 RESTRICTION (0..SUC k)
                  (\j. group_mul G (group_mul G (group_inv G (x j)) (d j))
                        (x(j + 1))))
              (measure_carrier mu CROSS
               cartesian_product (0..SUC k) (\j. measure_carrier mu))
              (pi_measure (SUC(SUC k)) mu) =
             prod_measure mu (pi_measure (SUC k) mu)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G`
      ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
      SUBGOAL_THEN
       `pushforward_measure
         (\z:(num->A)#A. FST z,
            group_mul G (group_mul G (group_inv G (FST z (SUC k))) (d(SUC k)))
             (SND z))
         (measure_carrier (pi_measure (SUC k) mu) CROSS measure_carrier mu)
         (prod_measure (pi_measure (SUC k) mu) mu) =
        prod_measure (pi_measure (SUC k) (mu:A measure_space)) mu`
      (LABEL_TAC "shear") THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `pi_measure (SUC k) (mu:A measure_space)`;
                       `mu:A measure_space`;
                       `\y:num->A. group_mul G (group_inv G (y(SUC k)))
                                    ((d:num->A) (SUC k))`]
          PROD_MEASURE_SHEAR) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE] THEN CONJ_TAC THENL
         [REWRITE_TAC[PI_MEASURE_CARRIER; IN_CARTESIAN_PRODUCT; IN_NUMSEG;
                      LE_0] THEN
          ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
          SUBGOAL_THEN `(y:num->A) (SUC k) IN group_carrier G` ASSUME_TAC THENL
           [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL];
            REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
            TRY(MATCH_MP_TAC GROUP_INV) THEN ASM_REWRITE_TAC[]];
          GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC shc THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MP_TAC(SPECL [`G:A group`; `k:num`; `d:num->A`] psib) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `gi:A#(num->A)->num->A` STRIP_ASSUME_TAC) THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT2 pi_measure] THEN
      MP_TAC(ISPECL
       [`\p:(num->A)#A. \j:num. if j = SUC(SUC k) then SND p else FST p j`;
        `\x:num->A. x 0,
           RESTRICTION (0..SUC k)
            (\j. group_mul G (group_mul G (group_inv G (x j)) ((d:num->A) j))
                  (x(j + 1)))`;
        `\p:(num->A)#A. FST p 0,
           (\j:num. if j = SUC k
                    then group_mul G (group_mul G (group_inv G (FST p (SUC k)))
                           ((d:num->A) (SUC k))) (SND p)
                    else RESTRICTION (0..k)
                          (\j. group_mul G (group_mul G (group_inv G (FST p j))
                                 (d j)) (FST p (j + 1))) j)`;
        `cartesian_product (0..SUC(SUC k))
          (\j. measure_carrier (mu:A measure_space))`;
        `measure_carrier (mu:A measure_space) CROSS
         cartesian_product (0..SUC k) (\j. measure_carrier (mu:A
           measure_space))`;
        `prod_measure (pi_measure (SUC k) (mu:A measure_space)) mu`]
       PUSHFORWARD_MEASURE_COMPOSE) THEN
      ANTS_TAC THENL [fin_tac; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`\z:(num->A)#A. FST z,
           group_mul G (group_mul G (group_inv G (FST z (SUC k)))
            ((d:num->A) (SUC k))) (SND z)`;
        `\p:(num->A)#A. FST p 0,
           (\j:num. if j = SUC k then SND p
                    else RESTRICTION (0..k)
                          (\j. group_mul G (group_mul G (group_inv G (FST p j))
                                 ((d:num->A) j)) (FST p (j + 1))) j)`;
        `\p:(num->A)#A. FST p 0,
           (\j:num. if j = SUC k
                    then group_mul G (group_mul G (group_inv G (FST p (SUC k)))
                           ((d:num->A) (SUC k))) (SND p)
                    else RESTRICTION (0..k)
                          (\j. group_mul G (group_mul G (group_inv G (FST p j))
                                 (d j)) (FST p (j + 1))) j)`;
        `measure_carrier (pi_measure (SUC k) (mu:A measure_space)) CROSS
         measure_carrier mu`;
        `measure_carrier (mu:A measure_space) CROSS
         cartesian_product (0..SUC k) (\j. measure_carrier (mu:A
           measure_space))`;
        `prod_measure (pi_measure (SUC k) (mu:A measure_space)) mu`]
       PUSHFORWARD_MEASURE_COMPOSE) THEN
      ANTS_TAC THENL [fin_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "shear" (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL
       [`pi_measure (SUC k) (mu:A measure_space)`;
        `prod_measure (mu:A measure_space) (pi_measure k mu)`;
        `mu:A measure_space`;
        `\x:num->A. x 0,
           RESTRICTION (0..k)
            (\j. group_mul G (group_mul G (group_inv G (x j)) ((d:num->A) j))
                  (x(j + 1)))`;
        `gi:A#(num->A)->num->A`]
       PROD_MEASURE_PUSHFORWARD_BIJ) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER] THEN
        REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE];
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          FIRST_X_ASSUM(fun th -> REWRITE_TAC[th] THEN NO_TAC)];
        DISCH_THEN(LABEL_TAC "bij" o REWRITE_RULE[PROD_MEASURE_CARRIER;
                                                  PI_MEASURE_CARRIER])] THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `pi_measure k (mu:A measure_space)`;
                     `mu:A measure_space`] PROD_MEASURE_ASSOC) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE];
        DISCH_THEN(LABEL_TAC "assoc" o REWRITE_RULE[PI_MEASURE_CARRIER])] THEN
      MP_TAC(ISPECL
       [`mu:A measure_space`; `prod_measure (pi_measure k (mu:A measure_space))
         mu`;
        `pi_measure (SUC k) (mu:A measure_space)`;
        `\p:(num->A)#A. \j:num. if j = SUC k then SND p else FST p j`;
        `\x:num->A. RESTRICTION (0..k) x,x(SUC k)`]
          PROD_MEASURE_PUSHFORWARD_BIJ_SND) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[PI_MEASURE_CARRIER; PROD_MEASURE_CARRIER] THEN
        REPEAT CONJ_TAC THEN
        TRY(ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE; PROD_SIGMA_FINITE] THEN
            NO_TAC) THEN
        TRY(REWRITE_TAC[CONJUNCT2 pi_measure] THEN NO_TAC) THEN
        fin_tac;
        DISCH_THEN(LABEL_TAC "snd" o REWRITE_RULE[PI_MEASURE_CARRIER])] THEN
      MP_TAC(ISPECL
       [`\p:(num->A)#A. FST p 0,
           (RESTRICTION (0..k)
             (\j. group_mul G (group_mul G (group_inv G (FST p j))
                    ((d:num->A) j)) (FST p (j + 1))),SND p)`;
        `\z:A#((num->A)#A). FST z,
           (\j:num. if j = SUC k then SND(SND z) else FST(SND z) j)`;
        `\p:(num->A)#A. FST p 0,
           (\j:num. if j = SUC k then SND p
                    else RESTRICTION (0..k)
                          (\j. group_mul G (group_mul G (group_inv G (FST p j))
                                 ((d:num->A) j)) (FST p (j + 1))) j)`;
        `measure_carrier (mu:A measure_space) CROSS
         (cartesian_product (0..k) (\j. measure_carrier (mu:A measure_space))
          CROSS measure_carrier mu)`;
        `measure_carrier (mu:A measure_space) CROSS
         cartesian_product (0..SUC k) (\j. measure_carrier (mu:A
           measure_space))`;
        `prod_measure (pi_measure (SUC k) (mu:A measure_space)) mu`]
       PUSHFORWARD_MEASURE_COMPOSE) THEN
      ANTS_TAC THENL [fin_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL
       [`\z:(num->A)#A. (FST z 0,
           RESTRICTION (0..k)
            (\j. group_mul G (group_mul G (group_inv G (FST z j))
                   ((d:num->A) j)) (FST z (j + 1)))),SND z`;
        `\z:(A#(num->A))#A. FST(FST z),(SND(FST z),SND z)`;
        `\p:(num->A)#A. FST p 0,
           (RESTRICTION (0..k)
             (\j. group_mul G (group_mul G (group_inv G (FST p j))
                    ((d:num->A) j)) (FST p (j + 1))),SND p)`;
        `(measure_carrier (mu:A measure_space) CROSS
          cartesian_product (0..k) (\j. measure_carrier (mu:A measure_space)))
            CROSS measure_carrier mu`;
        `measure_carrier (mu:A measure_space) CROSS
         (cartesian_product (0..k) (\j. measure_carrier (mu:A measure_space))
          CROSS measure_carrier mu)`;
        `prod_measure (pi_measure (SUC k) (mu:A measure_space)) mu`]
       PUSHFORWARD_MEASURE_COMPOSE) THEN
      ANTS_TAC THENL [fin_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "bij" (fun b -> USE_THEN "assoc" (fun a ->
        USE_THEN "snd" (fun c -> REWRITE_TAC[b; a; c])))) in
  let psi = prove
   (`!(G:A group) (mu:A measure_space).
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu))
       ==> !k (d:num->A).
             (!j. d j IN group_carrier G)
             ==> pushforward_measure
                  (\x:num->A. x 0,
                     RESTRICTION (0..k)
                      (\j. group_mul G (group_mul G (group_inv G (x j)) (d j))
                            (x(j + 1))))
                  (measure_carrier mu CROSS
                   cartesian_product (0..k) (\j. measure_carrier mu))
                  (pi_measure (SUC k) mu) =
                 prod_measure mu (pi_measure k mu)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN GEN_TAC THEN
    DISCH_TAC THENL
     [MATCH_MP_TAC psi0 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC psist THEN ASM_SIMP_TAC[]]) in
  let mpsic = prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A).
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G)
       ==> !H:A#(num->A)->real^N.
             measure_measurable (pi_measure (SUC n) mu)
              (\x. H(x 0,
                     RESTRICTION (0..n)
                      (\j. group_mul G
                            (group_mul G (group_inv G (x j)) (delta j))
                            (x(j + 1)))))
             ==> measure_measurable (prod_measure mu (pi_measure n mu)) H`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `H:A#(num->A)->real^N` THEN
    ABBREV_TAC `d = \j. if j <= SUC n then (delta:num->A) j else group_id G`
      THEN
    SUBGOAL_THEN `!j. (d:num->A) j IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GROUP_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:num->A.
        RESTRICTION (0..n)
         (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
               (x(j + 1))) =
        RESTRICTION (0..n)
         (\j. group_mul G (group_mul G (group_inv G (x j)) (d j)) (x(j + 1)))`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN EXPAND_TAC "d" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[ARITH_RULE `j <= n ==> j <= SUC n`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`] psi) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`n:num`; `d:num->A`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) MEASURE_MEASURABLE_PUSHFORWARD o
      rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PI_MEASURE_CARRIER] THEN
      FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [left_invariant_measure]) THEN
      MP_TAC(ISPECL [`G:A group`; `n:num`; `d:num->A`] psib) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]) in
  let itsnoc = prove
   (`!(G:A group) (s:num->A) m.
          (!j. j <= m ==> s j IN group_carrier G)
          ==> ITLIST (group_mul G) (list_of_seq s (SUC m)) (group_id G) =
              group_mul G (ITLIST (group_mul G) (list_of_seq s m) (group_id G))
               (s m)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[list_of_seq; ITLIST_APPEND; ITLIST] THEN
    SUBGOAL_THEN `(s:num->A) m IN group_carrier G` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN
    MP_TAC(ISPECL [`G:A group`; `list_of_seq (s:num->A) m`; `(s:num->A) m`]
      itlistg) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC allseq THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      SIMP_TAC[]]) in
  let tele =
    let gcanc2 = prove
     (`!(G:A group) x y.
            x IN group_carrier G /\ y IN group_carrier G
            ==> group_mul G x (group_mul G (group_inv G x) y) = y`,
      SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]) in
    prove
     (`!(G:A group) (x:num->A) (d:num->A) m.
            (!j. j <= SUC m ==> x j IN group_carrier G) /\
            (!j. d j IN group_carrier G)
            ==> ITLIST (group_mul G)
                 (list_of_seq
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (d j))
                         (x(j + 1)))
                   (SUC m))
                 (group_id G) =
                group_mul G
                 (group_mul G (group_inv G (x 0))
                   (ITLIST (group_mul G) (list_of_seq d (SUC m)) (group_id G)))
                 (x(SUC m))`,
      GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL
       [REWRITE_TAC[list_of_seq; APPEND; ITLIST;
         ARITH_RULE `0 + 1 = SUC 0`] THEN
        SUBGOAL_THEN
         `(x:num->A) 0 IN group_carrier G /\ x(SUC 0) IN group_carrier G`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul G (group_mul G (group_inv G ((x:num->A) 0)) (d 0)) (x(SUC
           0))
          IN group_carrier G`
        ASSUME_TAC THENL
         [REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
          TRY(MATCH_MP_TAC GROUP_INV) THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[GROUP_MUL_RID]];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        DISCH_TAC] THEN
      SUBGOAL_THEN
       `(x:num->A) 0 IN group_carrier G /\ x(SUC m) IN group_carrier G /\
        x(SUC(SUC m)) IN group_carrier G /\
        ITLIST (group_mul G) (list_of_seq d (SUC m)) (group_id G) IN
        group_carrier G`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
          FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
          FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
          MP_TAC(ISPECL [`G:A group`; `list_of_seq (d:num->A) (SUC m)`;
                         `group_id G:A`] itlistg) THEN
          ANTS_TAC THENL
           [ASM_SIMP_TAC[allseq; GROUP_ID];
            DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`G:A group`;
        `\j. group_mul G (group_mul G (group_inv G ((x:num->A) j)) ((d:num->A)
          j))
              (x(j + 1))`;
        `SUC m`] itsnoc) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `(x:num->A) j IN group_carrier G /\ x(j + 1) IN group_carrier G`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
          REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
          TRY(MATCH_MP_TAC GROUP_INV) THEN ASM_REWRITE_TAC[]];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `d:num->A`; `SUC m`] itsnoc) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[ARITH_RULE `SUC m + 1 = SUC(SUC m)`] THEN
      UNDISCH_TAC `!j. j <= SUC(SUC m) ==> (x:num->A) j IN group_carrier G` THEN
      DISCH_THEN(K ALL_TAC) THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; gcanc2]) in
  let loseq = prove
   (`!(s:num->A) t m.
          (!j. j < m ==> s j = t j) ==> list_of_seq s m = list_of_seq t m`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LIST_EQ; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]) in
  let twc =
    let gc1 = prove
     (`!(G:A group) x y.
            x IN group_carrier G /\ y IN group_carrier G
            ==> group_mul G (group_inv G x) (group_mul G x y) = y`,
      SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID])
    and gc2 = prove
     (`!(G:A group) x y.
            x IN group_carrier G /\ y IN group_carrier G
            ==> group_mul G x (group_mul G (group_inv G x) y) = y`,
      SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]) in
    prove
     (`!(G:A group) n (delta:num->A) (x:num->A).
            (!j. j <= SUC n ==> delta j IN group_carrier G) /\
            x IN cartesian_product (0..SUC n) (\j. group_carrier G)
            ==> RESTRICTION (0..SUC n)
                 (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                       (x((j + 1) MOD (n + 2)))) =
                (\j. if j = SUC n
                     then group_mul G
                           (group_inv G
                             (ITLIST (group_mul G)
                               (list_of_seq
                                 (RESTRICTION (0..n)
                                   (\j. group_mul G
                                         (group_mul G (group_inv G (x j))
                                           (delta j))
                                         (x(j + 1))))
                                 (n + 1))
                               (group_id G)))
                           (group_mul G
                             (group_mul G (group_inv G (x 0))
                               (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                                 (group_id G)))
                             (x 0))
                     else RESTRICTION (0..n)
                           (\j. group_mul G
                                 (group_mul G (group_inv G (x j)) (delta j))
                                 (x(j + 1))) j)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `!j. j <= SUC n ==> (x:num->A) j IN group_carrier G`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(x:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier G)` THEN
        SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ITLIST (group_mul G)
          (list_of_seq
            (RESTRICTION (0..n)
              (\j. group_mul G
                    (group_mul G (group_inv G ((x:num->A) j)) ((delta:num->A)
                      j))
                    (x(j + 1))))
            (n + 1))
          (group_id G) =
        group_mul G
         (group_mul G (group_inv G (x 0))
           (ITLIST (group_mul G) (list_of_seq delta (SUC n)) (group_id G)))
         (x(SUC n))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL
         [`G:A group`; `x:num->A`;
          `\j. if j <= SUC n then (delta:num->A) j else group_id G`;
          `n:num`] tele) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[GROUP_ID];
          ALL_TAC] THEN
        MATCH_MP_TAC(MESON[] `(a:A) = a' /\ (b:A) = b' ==> a = b ==> a' = b'`)
          THEN
        CONJ_TAC THENL
         [SUBST1_TAC(ARITH_RULE `n + 1 = SUC n`) THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC loseq THEN
          SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0;
                   ARITH_RULE `j < SUC n ==> j <= SUC n`;
                   ARITH_RULE `j < SUC n ==> j <= n`];
          AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC loseq THEN
          SIMP_TAC[ARITH_RULE `j < SUC n ==> j <= SUC n`]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id G) =
        group_mul G (ITLIST (group_mul G) (list_of_seq delta (SUC n))
                      (group_id G)) (delta(SUC n))`
      SUBST1_TAC THENL
       [SUBST1_TAC(ARITH_RULE `n + 2 = SUC(SUC n)`) THEN
        MATCH_MP_TAC itsnoc THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ITLIST (group_mul G) (list_of_seq (delta:num->A) (SUC n)) (group_id G)
        IN group_carrier G`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`G:A group`; `list_of_seq (delta:num->A) (SUC n)`;
                       `group_id G:A`] itlistg) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC allseq THEN
          REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
        ALL_TAC] THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `j:num` THEN
      ASM_CASES_TAC `j = SUC n` THEN ASM_REWRITE_TAC[LE_REFL] THENL
       [SUBGOAL_THEN `(SUC n + 1) MOD (n + 2) = 0` SUBST1_TAC THENL
         [REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2`; MOD_REFL];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(x:num->A) 0 IN group_carrier G /\ x(SUC n) IN group_carrier G /\
          (delta:num->A)(SUC n) IN group_carrier G`
        STRIP_ASSUME_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
          ALL_TAC] THEN
        UNDISCH_TAC `!j. j <= SUC n ==> (x:num->A) j IN group_carrier G` THEN
        DISCH_THEN(K ALL_TAC) THEN
        UNDISCH_TAC `!j. j <= SUC n ==> (delta:num->A) j IN group_carrier G`
          THEN
        DISCH_THEN(K ALL_TAC) THEN
        ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_MUL; GROUP_INV;
                     GSYM GROUP_MUL_ASSOC; gc1; gc2] THEN
        SUBGOAL_THEN
         `group_mul G (group_inv G (ITLIST (group_mul G)
            (list_of_seq (delta:num->A) (SUC n)) (group_id G))) (x 0)
          IN group_carrier G /\
          group_mul G (group_inv G ((x:num->A) 0))
           (group_mul G (ITLIST (group_mul G) (list_of_seq delta (SUC n))
              (group_id G)) (group_mul G (delta (SUC n)) (x 0)))
          IN group_carrier G`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
          TRY(MATCH_MP_TAC GROUP_INV) THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; gc1; gc2]];
        ASM_CASES_TAC `(j:num) <= n` THEN ASM_REWRITE_TAC[] THENL
         [SUBGOAL_THEN `j <= SUC n /\ (j + 1) MOD (n + 2) = j + 1`
            (fun th -> REWRITE_TAC[th]) THEN
          CONJ_TAC THENL [ASM_ARITH_TAC;
            MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];
          SUBGOAL_THEN `~(j <= SUC n)` (fun th -> REWRITE_TAC[th]) THEN
          ASM_ARITH_TAC]]) in
  let qm_l = prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A) (Phi:(num->A)->complex).
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G) /\
       measure_measurable (pi_measure (SUC n) mu) (\x. Phi (RESTRICTION (0..SUC
         n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2))))))
       ==> measure_measurable (prod_measure mu (pi_measure n mu))
            (lift o (\z:A#(num->A). norm((Phi:(num->A)->complex) (\j. if j =
              SUC n
                  then group_mul G (group_inv G (ITLIST (group_mul G)
                        (list_of_seq (SND z) (n + 1)) (group_id G)))
                       (group_mul G (group_mul G (group_inv G (FST z))
                         (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n +
                           2)) (group_id G))) (FST z))
                  else (SND z) j))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `lift o (\z:A#(num->A). norm((Phi:(num->A)->complex) (\j. if j
      =
      SUC n
                  then group_mul G (group_inv G (ITLIST (group_mul G)
                        (list_of_seq (SND z) (n + 1)) (group_id G)))
                       (group_mul G (group_mul G (group_inv G (FST z))
                         (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n +
                           2)) (group_id G))) (FST z))
                  else (SND z) j))) =
                  (lift o (norm:complex->real)) o (\z:A#(num->A).
                    (Phi:(num->A)->complex) (\j. if j = SUC n
                  then group_mul G (group_inv G (ITLIST (group_mul G)
                        (list_of_seq (SND z) (n + 1)) (group_id G)))
                       (group_mul G (group_mul G (group_inv G (FST z))
                         (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n +
                           2)) (group_id G))) (FST z))
                  else (SND z) j))`
     SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM] THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `n:num`;
                   `delta:num->A`] (INST_TYPE [`:2`,`:N`] mpsic)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o ISPEC `\z:A#(num->A). (Phi:(num->A)->complex) (\j. if j
      =
      SUC n
                  then group_mul G (group_inv G (ITLIST (group_mul G)
                        (list_of_seq (SND z) (n + 1)) (group_id G)))
                       (group_mul G (group_mul G (group_inv G (FST z))
                         (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n +
                           2)) (group_id G))) (FST z))
                  else (SND z) j)`) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
    EXISTS_TAC `\x:num->A. (Phi:(num->A)->complex) (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:num->A` THEN REWRITE_TAC[PI_MEASURE_CARRIER] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`; `x:num->A`] twc) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]) in
  let ind = prove
   (`!m (g:B->complex).
       measure_measurable m g
       ==> measure_measurable m (lift o (\x. if g x = Cx(&0) then &1 else &0))`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `e = {x:B | x IN measure_carrier m /\
      &0 < norm(g x:complex)}` THEN
    SUBGOAL_THEN `(e:B->bool) IN measure_sets m` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN
      MP_TAC(ISPECL [`m:B measure_space`; `g:B->complex`;
                     `lift o (norm:complex->real)`]
        MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM] THEN
      REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
      DISCH_THEN(MP_TAC o SPECL [`1`; `&0`]) THEN
      REWRITE_TAC[LE_REFL; o_THM; LIFT_COMPONENT] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
    EXISTS_TAC
     `lift o (\x:B. if x IN measure_carrier m DIFF e then &1 else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_INDICATOR THEN
      ASM_SIMP_TAC[MEASURE_SETS_COMPL];
      ALL_TAC] THEN
    EXPAND_TAC "e" THEN
    REWRITE_TAC[o_THM; IN_DIFF; IN_ELIM_THM; NORM_POS_LT; COMPLEX_VEC_0] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let snocg = prove
   (`!(G:A group) n (c:num->A) h.
       c IN cartesian_product (0..n) (\j. group_carrier G) /\
       h IN group_carrier G
       ==> (\j. if j = SUC n then h else c j) IN
           cartesian_product (0..SUC n) (\j. group_carrier G)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_NUMSEG; IN_ELIM_THM;
                LE_0] THEN
    STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC) in
  let rcx = prove
   (`!m (r:B->real).
       measure_real_integrable m r /\
       measure_integral m (\x. Cx(r x)) = Cx(&0)
       ==> measure_real_integral m r = &0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `measure_integrable m (\x:B. Cx(r x))` ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN
      REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`] THEN
      REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX; ETA_AX;
                      MEASURE_REAL_INTEGRAL_ZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:B measure_space`; `\x:B. Cx(r x)`; `1`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; LE_REFL; ARITH_RULE `1 <= 2`; GSYM RE_DEF;
                    RE_CX; ETA_AX] THEN
    MESON_TAC[]) in
  let aeq = prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A) (y0:A) (gam:A)
      (Phi:(num->A)->complex) (f1:A->complex) (beta:(num->A)->real) C.
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G) /\
       y0 IN group_carrier G /\
       gam = group_mul G (group_mul G (group_inv G y0)
                 (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                    (group_id G))) y0 /\
       measure_measurable (pi_measure (SUC n) mu) (\x. Phi (RESTRICTION (0..SUC
         n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))) /\
       (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
            ==> norm(Phi x) <= C) /\
       (!h. f1 h =
            measure_integral (pi_measure n mu)
             (\c. Cx(norm(Phi (\j. if j = SUC n
                                   then group_mul G
                                         (group_inv G (ITLIST (group_mul G)
                                            (list_of_seq c (n + 1))
                                            (group_id G))) h
                                   else c j))))) /\
       measure_measurable mu
        (\h. f1(group_mul G (group_mul G (group_inv G h) gam) h)) /\
       (!c. c IN cartesian_product (0..n) (\j. group_carrier G)
            ==> &0 <= beta c) /\
       measure_real_integrable (pi_measure n mu) beta /\
       (!c h. c IN cartesian_product (0..n) (\j. group_carrier G) /\
              h IN group_carrier G /\
              ~(Phi (\j. if j = SUC n then h else c j) = Cx(&0))
              ==> beta c = &1)
       ==> measure_ae (prod_measure mu (pi_measure n mu))
            (\z. f1(group_mul G (group_mul G (group_inv G (FST z)) (ITLIST
              (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id G)))
              (FST z)) = Cx(&0) ==> norm((Phi:(num->A)->complex) (\j. if j =
                SUC n
                  then group_mul G (group_inv G (ITLIST (group_mul G)
                        (list_of_seq (SND z) (n + 1)) (group_id G)))
                       (group_mul G (group_mul G (group_inv G (FST z))
                         (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n +
                           2)) (group_id G))) (FST z))
                  else (SND z) j)) = &0)`,
    REPEAT STRIP_TAC THEN SUBGOAL_THEN `ITLIST (group_mul G) (list_of_seq
      (delta:num->A) (n + 2)) (group_id G) IN group_carrier G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `list_of_seq (delta:num->A) (n + 2)`;
                     `group_id G:A`] itlistg) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC allseq THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `ITLIST (group_mul G)
      (list_of_seq (delta:num->A) (n + 2)) (group_id G)`;
      `y0:A`; `gam:A`; `f1:A->complex`] mk1) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `pi_measure n (mu:A measure_space)`;
      `\z:A#(num->A). norm((Phi:(num->A)->complex) (\j. if j = SUC n
                  then group_mul G (group_inv G (ITLIST (group_mul G)
                        (list_of_seq (SND z) (n + 1)) (group_id G)))
                       (group_mul G (group_mul G (group_inv G (FST z))
                         (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n +
                           2)) (group_id G))) (FST z))
                  else (SND z) j))`;
      `\a:A. (f1:A->complex)(group_mul G (group_mul G (group_inv G (a)) (ITLIST
        (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id G))) (a)) =
        Cx(&0)`;
      `beta:(num->A)->real`; `abs(C:real)`] nul) THEN
    REWRITE_TAC[FST;
      SND] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE];
      MATCH_MP_TAC qm_l THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`mu:A measure_space`; `\a:A. (f1:A->complex)(group_mul G
        (group_mul G (group_inv G (a)) (ITLIST (group_mul G) (list_of_seq
        (delta:num->A) (n + 2)) (group_id G))) (a))`]
        ind) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[PI_MEASURE_CARRIER] THEN FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [left_invariant_measure]) THEN
          FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[REAL_ABS_POS];
      REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER; FORALL_PAIR_THM;
                  IN_CROSS; FST; SND] THEN
      FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [left_invariant_measure]) THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `c:num->A`] THEN STRIP_TAC THEN
      REWRITE_TAC[NORM_POS_LE] THEN
      SUBGOAL_THEN `ITLIST (group_mul G) (list_of_seq (c:num->A) (n + 1))
                      (group_id G) IN group_carrier G` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`G:A group`; `list_of_seq (c:num->A) (n + 1)`;
                       `group_id G:A`] itlistg) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC allseq THEN
        UNDISCH_TAC
         `(c:num->A) IN cartesian_product (0..n) (\j. group_carrier G)` THEN
        REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG] THEN
        MESON_TAC[ARITH_RULE `j < n + 1 ==> 0 <= j /\ j <= n`];
        ALL_TAC] THEN
      ABBREV_TAC `h = group_mul G (group_inv G (ITLIST (group_mul G)
                        (list_of_seq (c:num->A) (n + 1)) (group_id G)))
                       (group_mul G (group_mul G (group_inv G (a)) (ITLIST
                         (group_mul G) (list_of_seq (delta:num->A) (n + 2))
                         (group_id G))) (a))` THEN
      SUBGOAL_THEN `(h:A) IN group_carrier G` ASSUME_TAC THENL
       [EXPAND_TAC "h" THEN ASM_SMT_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      ASM_CASES_TAC
       `(Phi:(num->A)->complex) (\j. if j = SUC n then h else c j) = Cx(&0)`
         THENL
       [ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(beta:(num->A)->real) c = &1` SUBST1_TAC THENL
       [FIRST_ASSUM(fun th -> MP_TAC(ISPECL [`c:num->A`; `h:A`] th)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C:real` THEN
      REWRITE_TAC[REAL_ARITH `C <= abs C`] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC snocg THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FST; SND] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC rcx THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(f1:A->complex)(group_mul G (group_mul G (group_inv G (x))
        (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id
          G)))
        (x)) = Cx(&0)` THEN ASM_REWRITE_TAC[]]) in
  let aep = prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A) (y0:A) (gam:A)
      (Phi:(num->A)->complex) (f1:A->complex) (beta:(num->A)->real) C.
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G) /\
       y0 IN group_carrier G /\
       gam = group_mul G (group_mul G (group_inv G y0)
                 (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                    (group_id G))) y0 /\
       measure_measurable (pi_measure (SUC n) mu) (\x. Phi (RESTRICTION (0..SUC
         n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))) /\
       (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
            ==> norm(Phi x) <= C) /\
       (!h. f1 h =
            measure_integral (pi_measure n mu)
             (\c. Cx(norm(Phi (\j. if j = SUC n
                                   then group_mul G
                                         (group_inv G (ITLIST (group_mul G)
                                            (list_of_seq c (n + 1))
                                            (group_id G))) h
                                   else c j))))) /\
       measure_measurable mu
        (\h. f1(group_mul G (group_mul G (group_inv G h) gam) h)) /\
       (!c. c IN cartesian_product (0..n) (\j. group_carrier G)
            ==> &0 <= beta c) /\
       measure_real_integrable (pi_measure n mu) beta /\
       (!c h. c IN cartesian_product (0..n) (\j. group_carrier G) /\
              h IN group_carrier G /\
              ~(Phi (\j. if j = SUC n then h else c j) = Cx(&0))
              ==> beta c = &1)
       ==> measure_ae (pi_measure (SUC n) mu)
            (\x. f1(group_mul G (group_mul G (group_inv G (x 0))
                    (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                      (group_id G))) (x 0)) = Cx(&0)
                 ==> Phi (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2))))) = Cx(&0))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP aeq) THEN
    POP_ASSUM STRIP_ASSUME_TAC THEN
    ABBREV_TAC `d = \j. if j <= SUC n then (delta:num->A) j else group_id G`
      THEN
    SUBGOAL_THEN `!j. (d:num->A) j IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GROUP_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`] psi) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `d:num->A`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) MEASURE_AE_PUSHFORWARD o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PI_MEASURE_CARRIER] THEN FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
      MP_TAC(ISPECL [`G:A group`; `n:num`; `d:num->A`] psib) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC (rand(concl th)) THEN CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC])
        THEN
    X_GEN_TAC `x:num->A` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `RESTRICTION (0..n) (\j. group_mul G (group_mul G (group_inv G
      ((x:num->A) j)) ((d:num->A) j)) (x(j + 1))) = RESTRICTION (0..n) (\j.
      group_mul G (group_mul G (group_inv G ((x:num->A) j)) ((delta:num->A) j))
      (x(j + 1)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN EXPAND_TAC "d" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[ARITH_RULE `j <= n ==> j <= SUC n`];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    MATCH_MP_TAC(TAUT `(b ==> c) ==> (a ==> b) ==> (a ==> c)`) THEN
    REWRITE_TAC[NORM_EQ_0; COMPLEX_VEC_0] THEN
    UNDISCH_TAC `(x:num->A) IN measure_carrier (pi_measure (SUC n) mu)` THEN
    REWRITE_TAC[PI_MEASURE_CARRIER] THEN FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`; `x:num->A`] twc) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC]
      THEN
    REWRITE_TAC[]) in
  let aew = prove
   (`!m (u:B->complex) (v:B->complex) (w:B->real).
       measure_ae m (\x. u x = v x)
       ==> measure_integral m (\x. u x * Cx(w x)) =
           measure_integral m (\x. v x * Cx(w x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_ae m (\x:B. u x * Cx(w x) = v x * Cx(w x)) /\
      measure_ae m (\x:B. v x * Cx(w x) = u x * Cx(w x))`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x:B. (u:B->complex) x = v x` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `measure_integrable m (\x:B. u x * Cx(w x))` THENL
     [MP_TAC(ISPECL [`m:B measure_space`; `\x:B. u x * Cx(w x)`;
                     `\x:B. v x * Cx(w x)`] MEASURE_INTEGRAL_AE_EQ) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `measure_integrable m (\x:B. v x * Cx(w x))` THENL
     [MP_TAC(ISPECL [`m:B measure_space`; `\x:B. v x * Cx(w x)`;
                     `\x:B. u x * Cx(w x)`] MEASURE_INTEGRAL_AE_EQ) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[measure_integral]]) in
  let aeb = prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A) (y0:A) (gam:A)
      (Phi:(num->A)->complex) (f1:A->complex) (beta:(num->A)->real) C
      (W0:(num->A)->real).
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G) /\
       y0 IN group_carrier G /\
       gam = group_mul G (group_mul G (group_inv G y0)
                 (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                    (group_id G))) y0 /\
       measure_measurable (pi_measure (SUC n) mu) (\x. Phi (RESTRICTION (0..SUC
         n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))) /\
       (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
            ==> norm(Phi x) <= C) /\
       (!h. f1 h =
            measure_integral (pi_measure n mu)
             (\c. Cx(norm(Phi (\j. if j = SUC n
                                   then group_mul G
                                         (group_inv G (ITLIST (group_mul G)
                                            (list_of_seq c (n + 1))
                                            (group_id G))) h
                                   else c j))))) /\
       measure_measurable mu
        (\h. f1(group_mul G (group_mul G (group_inv G h) gam) h)) /\
       (!c. c IN cartesian_product (0..n) (\j. group_carrier G)
            ==> &0 <= beta c) /\
       measure_real_integrable (pi_measure n mu) beta /\
       (!c h. c IN cartesian_product (0..n) (\j. group_carrier G) /\
              h IN group_carrier G /\
              ~(Phi (\j. if j = SUC n then h else c j) = Cx(&0))
              ==> beta c = &1)
       ==> measure_integral (pi_measure (SUC n) mu)
            (\x. (Phi:(num->A)->complex) (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2))))) * Cx(W0 x)) =
           measure_integral (pi_measure (SUC n) mu)
            (\x. (if (f1:A->complex)(group_mul G (group_mul G (group_inv G (x
              0))
              (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
                (group_id
              G))) (x 0)) = Cx(&0) then Cx(&0) else (Phi:(num->A)->complex)
              (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))) * Cx(W0 x))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP aep th)) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`pi_measure (SUC n) (mu:A measure_space)`;
      `\x:num->A. (Phi:(num->A)->complex) (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))`; `\x:num->A. (if
                           (f1:A->complex)(group_mul G (group_mul G (group_inv G
                           (x 0)) (ITLIST (group_mul G) (list_of_seq
                           (delta:num->A) (n + 2)) (group_id G))) (x 0)) =
                             Cx(&0)
                           then Cx(&0) else (Phi:(num->A)->complex) (RESTRICTION
                           (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2))))))`; `W0:(num->A)->real`]
                           aew) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(fun th -> MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC (rand(concl th)) THEN CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC])
        THEN
    X_GEN_TAC `x:num->A` THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]) in
  let mcmul = prove
   (`!(m:B measure_space) (u:B->complex) (w:B->real).
       measure_measurable m u /\ measure_measurable m (lift o w)
       ==> measure_measurable m (\x. u x * Cx(w x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x:B. u x * Cx(w x)) =
      (\z:real^(2,1)finite_sum. drop(sndcart z) % fstcart z) o
      (\x. pastecart (u x) ((lift o w) x))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART;
                  LIFT_DROP; COMPLEX_CMUL] THEN
      MESON_TAC[COMPLEX_MUL_SYM];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MUL THEN
    REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]) in
  let mind = prove
   (`!(m:B measure_space) (g:B->complex) (u:B->complex).
       measure_measurable m g /\ measure_measurable m u
       ==> measure_measurable m (\x. if g x = Cx(&0) then Cx(&0) else u x)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `e = {x:B | x IN measure_carrier m /\
      &0 < norm(g x:complex)}` THEN
    SUBGOAL_THEN `(e:B->bool) IN measure_sets m` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN
      MP_TAC(ISPECL [`m:B measure_space`; `g:B->complex`;
                     `lift o (norm:complex->real)`]
        MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM] THEN
      REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
      DISCH_THEN(MP_TAC o SPECL [`1`; `&0`]) THEN
      REWRITE_TAC[LE_REFL; o_THM; LIFT_COMPONENT] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
    EXISTS_TAC `\x:B. u x * Cx(if x IN e then &1 else &0)` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:B measure_space`; `u:B->complex`;
                     `\x:B. if x IN e then &1 else &0`] mcmul) THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_INDICATOR];
      ALL_TAC] THEN
    EXPAND_TAC "e" THEN REWRITE_TAC[IN_ELIM_THM; NORM_POS_LT;
      COMPLEX_VEC_0] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(g:B->complex) x = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]) in
  let mpsi = prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A).
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G)
       ==> !H:A#(num->A)->real^N.
             measure_measurable (prod_measure mu (pi_measure n mu)) H
             ==> measure_measurable (pi_measure (SUC n) mu)
                  (\x. H(x 0,
                         RESTRICTION (0..n)
                          (\j. group_mul G
                                (group_mul G (group_inv G (x j)) (delta j))
                                (x(j + 1)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `H:A#(num->A)->real^N` THEN DISCH_TAC THEN
    ABBREV_TAC `d = \j. if j <= SUC n then (delta:num->A) j else group_id G`
      THEN
    SUBGOAL_THEN `!j. (d:num->A) j IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GROUP_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:num->A.
        RESTRICTION (0..n)
         (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
               (x(j + 1))) =
        RESTRICTION (0..n)
         (\j. group_mul G (group_mul G (group_inv G (x j)) (d j)) (x(j + 1)))`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN EXPAND_TAC "d" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[ARITH_RULE `j <= n ==> j <= SUC n`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`] psi) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`n:num`; `d:num->A`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC
       `measure_measurable (prod_measure mu (pi_measure n mu))
          (H:A#(num->A)->real^N)` THEN
      REWRITE_TAC[SYM th]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) MEASURE_MEASURABLE_PUSHFORWARD o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PI_MEASURE_CARRIER] THEN
      FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [left_invariant_measure]) THEN
      MP_TAC(ISPECL [`G:A group`; `n:num`; `d:num->A`] psib) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]) in
  let mfp = prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A) (y0:A) (gam:A)
      (f1:A->complex) (Phi:(num->A)->complex).
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G) /\
       y0 IN group_carrier G /\
       gam = group_mul G (group_mul G (group_inv G y0)
                 (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                    (group_id G))) y0 /\
       measure_measurable (pi_measure (SUC n) mu) (\x. Phi (RESTRICTION (0..SUC
         n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))) /\
       measure_measurable mu
        (\h. f1(group_mul G (group_mul G (group_inv G h) gam) h))
       ==> measure_measurable (pi_measure (SUC n) mu)
            (\x. if f1(group_mul G
                      (group_mul G (group_inv G (x 0))
                        (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                          (group_id G)))
                      (x 0)) = Cx(&0)
                 then Cx(&0)
                 else Phi (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
      (group_id G) IN group_carrier G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `list_of_seq (delta:num->A) (n + 2)`;
                     `group_id G:A`] itlistg) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC allseq THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `ITLIST (group_mul G)
      (list_of_seq (delta:num->A) (n + 2)) (group_id G)`;
      `y0:A`; `gam:A`; `f1:A->complex`] mk1) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`pi_measure (SUC n) (mu:A measure_space)`;
      `\x:num->A. f1(group_mul G (group_mul G (group_inv G (x 0))
          (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id
            G))) (x 0)):complex`;
      `\x:num->A. Phi(RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2))))):complex`] mind) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `n:num`;
                   `delta:num->A`] (INST_TYPE [`:2`,`:N`] mpsi)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o ISPEC `\z:A#(num->A). f1(group_mul G (group_mul G
      (group_inv G (FST z))
          (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id
            G))) (FST z)):complex`) THEN
    REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `pi_measure n (mu:A measure_space)`]
      (INST_TYPE [`:2`,`:N`] mproj)) THEN
    ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE] THEN
    DISCH_THEN(MP_TAC o ISPEC `\a:A. f1(group_mul G (group_mul G (group_inv G
      (a))
          (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id
            G))) (a)):complex` o CONJUNCT1) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  let twt =
    let gc4 = prove
     (`!(G:A group) a b c d e.
            a IN group_carrier G /\ b IN group_carrier G /\
            c IN group_carrier G /\ d IN group_carrier G /\
            e IN group_carrier G
            ==> group_mul G (group_mul G (group_mul G a b) c) (group_mul G d e)
              =
                group_mul G (group_mul G a (group_mul G (group_mul G b c) d))
                  e`,
      SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL]) in
    prove
     (`!(G:A group) n (delta:num->A) (t:num->A) (x:num->A).
            (!j. j <= SUC n ==> delta j IN group_carrier G) /\
            t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
            (!j. j <= SUC n
                 ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                      (t((j + 1) MOD (n + 2))) = delta j) /\
            x IN cartesian_product (0..SUC n) (\j. group_carrier G)
            ==> RESTRICTION (0..SUC n)
                 (\j. group_mul G
                       (group_mul G
                         (group_inv G
                           (group_mul (product_group (0..SUC n) (\j. G)) t x j))
                         (delta j))
                       (group_mul (product_group (0..SUC n) (\j. G)) t x
                         ((j + 1) MOD (n + 2)))) =
                RESTRICTION (0..SUC n)
                 (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                       (x((j + 1) MOD (n + 2))))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!j. j <= SUC n
            ==> (t:num->A) j IN group_carrier G /\
                (x:num->A) j IN group_carrier G`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(t:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier G)` THEN
        UNDISCH_TAC
         `(x:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier G)` THEN
        SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0];
        ALL_TAC] THEN
      REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_EXTENSION; IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ABBREV_TAC `i = (j + 1) MOD (n + 2)` THEN
      SUBGOAL_THEN `i <= SUC n` ASSUME_TAC THENL
       [EXPAND_TAC "i" THEN
        MATCH_MP_TAC(ARITH_RULE `m < n + 2 ==> m <= SUC n`) THEN
        REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(t:num->A) j IN group_carrier G /\ (x:num->A) j IN group_carrier G /\
        t i IN group_carrier G /\ x i IN group_carrier G /\
        (delta:num->A) j IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G (group_inv G ((t:num->A) j)) ((delta:num->A)
         j))
         (t i) = delta j`
      ASSUME_TAC THENL [EXPAND_TAC "i" THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; gc4]) in
  let tw0 =
    let gc2 = prove
     (`!(G:A group) x y.
            x IN group_carrier G /\ y IN group_carrier G
            ==> group_mul G x (group_mul G (group_inv G x) y) = y`,
      SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]) in
    prove
     (`!(G:A group) n (delta:num->A) (t:num->A).
            (!j. j <= SUC n ==> delta j IN group_carrier G) /\
            t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
            (!j. j <= SUC n
                 ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                      (t((j + 1) MOD (n + 2))) = delta j)
            ==> group_mul G
                 (group_mul G (group_inv G (t 0))
                   (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                     (group_id G)))
                 (t 0) =
                ITLIST (group_mul G) (list_of_seq delta (n + 2)) (group_id G)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(t:num->A) 0 IN group_carrier G /\
        (delta:num->A)(SUC n) IN group_carrier G /\
        ITLIST (group_mul G) (list_of_seq delta (SUC n)) (group_id G)
        IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [UNDISCH_TAC
           `(t:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier G)`
             THEN
          SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0];
          FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
          MP_TAC(ISPECL [`G:A group`; `list_of_seq (delta:num->A) (SUC n)`;
                         `group_id G:A`] itlistg) THEN
          ANTS_TAC THENL
           [REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC allseq THEN
            REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
            DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`; `t:num->A`]
        twc) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o C AP_THM `SUC n`) THEN
      REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0; LE_REFL] THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G (group_inv G ((t:num->A)(SUC n)))
          ((delta:num->A)(SUC n))) (t((SUC n + 1) MOD (n + 2))) = delta(SUC n)`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `list_of_seq
         (RESTRICTION (0..n)
           (\j. group_mul G
                 (group_mul G (group_inv G ((t:num->A) j)) ((delta:num->A) j))
                 (t(j + 1))))
         (n + 1) = list_of_seq delta (SUC n)`
      SUBST1_TAC THENL
       [SUBST1_TAC(ARITH_RULE `n + 1 = SUC n`) THEN MATCH_MP_TAC loseq THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
        SUBGOAL_THEN `(j:num) <= n` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
        SUBGOAL_THEN `(j + 1) MOD (n + 2) = j + 1` SUBST1_TAC THENL
         [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id G) =
        group_mul G (ITLIST (group_mul G) (list_of_seq delta (SUC n))
                      (group_id G)) (delta(SUC n))`
      SUBST1_TAC THENL
       [SUBST1_TAC(ARITH_RULE `n + 2 = SUC(SUC n)`) THEN
        MATCH_MP_TAC itsnoc THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ABBREV_TAC
       `q = group_mul G
             (group_mul G (group_inv G ((t:num->A) 0))
               (group_mul G
                 (ITLIST (group_mul G) (list_of_seq (delta:num->A) (SUC n))
                   (group_id G))
                 (delta(SUC n))))
             (t 0)` THEN
      SUBGOAL_THEN `(q:A) IN group_carrier G` ASSUME_TAC THENL
       [EXPAND_TAC "q" THEN REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
        TRY(MATCH_MP_TAC GROUP_INV) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC gc2 THEN ASM_REWRITE_TAC[]) in
  let tk =
    let gc6 = prove
     (`!(G:A group) a b c.
            a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G
            ==> group_mul G (group_mul G (group_inv G (group_mul G a b)) c)
                 (group_mul G a b) =
                group_mul G
                 (group_mul G (group_inv G b)
                   (group_mul G (group_mul G (group_inv G a) c) a)) b`,
      SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL; GSYM GROUP_MUL_ASSOC] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL]) in
    prove
     (`!(G:A group) n (delta:num->A) (t:num->A) (x:num->A).
            (!j. j <= SUC n ==> delta j IN group_carrier G) /\
            t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
            (!j. j <= SUC n
                 ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                      (t((j + 1) MOD (n + 2))) = delta j) /\
            x IN cartesian_product (0..SUC n) (\j. group_carrier G)
            ==> group_mul G
                 (group_mul G
                   (group_inv G
                     (group_mul (product_group (0..SUC n) (\j. G)) t x 0))
                   (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                     (group_id G)))
                 (group_mul (product_group (0..SUC n) (\j. G)) t x 0) =
                group_mul G
                 (group_mul G (group_inv G (x 0))
                   (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                     (group_id G)))
                 (x 0)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(t:num->A) 0 IN group_carrier G /\ (x:num->A) 0 IN group_carrier G /\
        ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id G)
        IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [UNDISCH_TAC
           `(t:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier G)`
             THEN
          SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0];
          UNDISCH_TAC
           `(x:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier G)`
             THEN
          SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0];
          MP_TAC(ISPECL [`G:A group`; `list_of_seq (delta:num->A) (n + 2)`;
                         `group_id G:A`] itlistg) THEN
          ANTS_TAC THENL
           [REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC allseq THEN
            REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
            DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`; `t:num->A`]
        tw0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REWRITE_TAC[PRODUCT_GROUP; RESTRICTION; IN_NUMSEG; LE_0] THEN
      ASM_SIMP_TAC[gc6]) in
  let ft = prove
   (`!(G:A group) n (delta:num->A) (f1:A->complex) (Phi:(num->A)->complex)
      (t:num->A) (x:num->A).
          (!j. j <= SUC n ==> delta j IN group_carrier G) /\
          t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
          (!j. j <= SUC n
               ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                    (t((j + 1) MOD (n + 2))) = delta j) /\
          x IN cartesian_product (0..SUC n) (\j. group_carrier G)
          ==> (if f1(group_mul G
                      (group_mul G
                        (group_inv G
                          (group_mul (product_group (0..SUC n) (\j. G)) t x 0))
                        (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                          (group_id G)))
                      (group_mul (product_group (0..SUC n) (\j. G)) t x 0)) =
                  Cx(&0)
               then Cx(&0)
               else Phi (RESTRICTION (0..SUC n)
                     (\j. group_mul G
                           (group_mul G
                             (group_inv G
                               (group_mul (product_group (0..SUC n) (\j. G))
                                 t x j))
                             (delta j))
                           (group_mul (product_group (0..SUC n) (\j. G)) t x
                             ((j + 1) MOD (n + 2)))))) =
              (if f1(group_mul G
                      (group_mul G (group_inv G (x 0))
                        (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                          (group_id G)))
                      (x 0)) = Cx(&0)
               then Cx(&0)
               else Phi (RESTRICTION (0..SUC n)
                     (\j. group_mul G
                           (group_mul G (group_inv G (x j)) (delta j))
                           (x((j + 1) MOD (n + 2))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`; `t:num->A`;
                   `x:num->A`] twt) THEN
    MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`; `t:num->A`;
                   `x:num->A`] tk) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]) in
  let ccg = prove
   (`!(G:A group) n (delta:num->A) (x:num->A).
       x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G)
       ==> x 0 IN group_carrier G /\
           RESTRICTION (0..n)
            (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                  (x(j + 1))) IN
           cartesian_product (0..n) (\j. group_carrier G)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_INV; ALL_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC) in
  let mpw = prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A) (y0:A) (w1:A->real)
      (beta:(num->A)->real).
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G) /\
       y0 IN group_carrier G /\ measure_measurable mu (lift o w1) /\
       measure_measurable (pi_measure n mu) (lift o beta)
       ==> measure_measurable (pi_measure (SUC n) mu)
            (lift o (\x. w1(group_mul G (group_inv G y0) (x 0)) *
                         beta(RESTRICTION (0..n)
                          (\j. group_mul G
                                (group_mul G (group_inv G (x j)) (delta j))
                                (x(j + 1))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `n:num`;
                   `delta:num->A`] (INST_TYPE [`:1`,`:N`] mpsi)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPEC
     `\z:A#(num->A). lift(w1(group_mul G (group_inv G y0) (FST z)) *
                          beta(SND z))`) THEN
    REWRITE_TAC[o_DEF; FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`prod_measure mu (pi_measure n (mu:A measure_space))`;
      `\z:A#(num->A). w1(group_mul G (group_inv G y0) (FST z)):real`;
      `\z:A#(num->A). beta(SND z):real`] mrmul) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `pi_measure n (mu:A measure_space)`]
      (INST_TYPE [`:1`,`:N`] mproj)) THEN
    ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o ISPEC
       `\a:A. lift(w1(group_mul G (group_inv G y0) a))`)
      (MP_TAC o ISPEC `lift o (beta:(num->A)->real)`)) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `lift o (w1:A->real)`;
                   `group_inv G y0:A`] mtr) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN REWRITE_TAC[o_DEF]) in
  let wt1 =
    let gc2 = prove
     (`!(G:A group) x y.
            x IN group_carrier G /\ y IN group_carrier G
            ==> group_mul G x (group_mul G (group_inv G x) y) = y`,
      SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]) in
    let gc5 = prove
     (`!(G:A group) a b c.
            a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G
            ==> group_mul G
                 (group_mul G (group_inv G (group_mul G (group_inv G a) b))
                   (group_mul G (group_mul G (group_inv G a) c) a))
                 (group_mul G (group_inv G a) b) =
                group_mul G (group_mul G (group_inv G b) c) b`,
      SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_MUL;
               GSYM GROUP_MUL_ASSOC] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; gc2] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; gc2]) in
    prove
     (`!(G:A group) n (delta:num->A) (T:(num->A)->bool)
        (tT:(num->A) measure_space) (tZ:A measure_space) (y0:A) (gam:A)
        (Phi:(num->A)->complex) (f1:A->complex) (w1:A->real)
        (beta:(num->A)->real) (x:num->A).
          (!j. j <= SUC n ==> delta j IN group_carrier G) /\
          T = {t | t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
                   !j. j <= SUC n
                       ==> group_mul G (group_mul G (group_inv G (t j)) (delta
                         j))
                            (t((j + 1) MOD (n + 2))) = delta j} /\
          measure_carrier tT = T /\
          measure_carrier tZ SUBSET group_carrier G /\
          pushforward_measure
           (\t. group_mul G (group_mul G (group_inv G y0) (t 0)) y0)
           (group_carrier G) tT =
          pushforward_measure (\s. s) (group_carrier G) tZ /\
          y0 IN group_carrier G /\
          gam = group_mul G (group_mul G (group_inv G y0)
                    (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                       (group_id G))) y0 /\
          (!c h. c IN cartesian_product (0..n) (\j. group_carrier G) /\
                 h IN group_carrier G /\
                 ~(Phi (\j. if j = SUC n then h else c j) = Cx(&0))
                 ==> beta c = &1) /\
          (!h. h IN group_carrier G /\
               ~(f1(group_mul G (group_mul G (group_inv G h) gam) h) = Cx(&0))
               ==> measure_real_integral tZ (\s. w1(group_mul G s h)) = &1) /\
          x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
          ~(Phi (RESTRICTION (0..SUC n)
                  (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                        (x((j + 1) MOD (n + 2))))) = Cx(&0)) /\
          ~(f1(group_mul G
                (group_mul G (group_inv G (x 0))
                  (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                    (group_id G)))
                (x 0)) = Cx(&0))
          ==> measure_real_integral tT
               (\t. w1(group_mul G (group_inv G y0)
                        (group_mul (product_group (0..SUC n) (\j. G)) t x 0)) *
                    beta (RESTRICTION (0..n)
                     (\i. group_mul G
                           (group_mul G
                             (group_inv G
                               (group_mul (product_group (0..SUC n) (\j. G))
                                 t x i))
                             (delta i))
                           (group_mul (product_group (0..SUC n) (\j. G))
                             t x (i + 1))))) = &1`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(x:num->A) 0 IN group_carrier G /\
        ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id G)
        IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC
           `(x:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier G)`
             THEN
          SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0];
          MP_TAC(ISPECL [`G:A group`; `list_of_seq (delta:num->A) (n + 2)`;
                         `group_id G:A`] itlistg) THEN
          ANTS_TAC THENL
           [REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC allseq THEN
            REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
            DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`;
                     `Phi:(num->A)->complex`; `beta:(num->A)->real`;
                     `x:num->A`] l600_beta_one) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`;
                     mk_var("T'",`:(num->A)->bool`);
                       `tT:(num->A) measure_space`;
                     `tZ:A measure_space`; `y0:A`; `w1:A->real`;
                     `beta:(num->A)->real`; `x:num->A`] l600_W_T) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G (group_inv G y0) ((x:num->A) 0)`)
        THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; gc5];
        REWRITE_TAC[]]) in
  let hut = prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A) (T:(num->A)->bool)
      (tT:(num->A) measure_space) (y0:A) (gam:A) (Phi:(num->A)->complex)
      (f1:A->complex) (tZ:A measure_space) (W0:(num->A)->real) (w1:A->real)
      (beta:(num->A)->real).
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G) /\
       y0 IN group_carrier G /\
       gam = group_mul G (group_mul G (group_inv G y0)
                 (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                    (group_id G))) y0 /\
       measure_measurable (pi_measure (SUC n) mu) (\x. Phi (RESTRICTION (0..SUC
         n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))) /\
       measure_measurable mu
        (\h. f1(group_mul G (group_mul G (group_inv G h) gam) h)) /\
       T = {t | t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
                !j. j <= SUC n
                    ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                         (t((j + 1) MOD (n + 2))) = delta j} /\
       measure_carrier tT = T /\
       measure_carrier tZ =
       {s | s IN group_carrier G /\ group_mul G s gam = group_mul G gam s} /\
       pushforward_measure
        (\t. group_mul G (group_mul G (group_inv G y0) (t 0)) y0)
        (group_carrier G) tT =
       pushforward_measure (\s. s) (group_carrier G) tZ /\
       (!(F:(num->A)->complex) (w:(num->A)->real) (w':(num->A)->real).
          measure_measurable (pi_measure (SUC n) mu) F /\
          (!t x. t IN T /\
                 x IN cartesian_product (0..SUC n) (\j. group_carrier G)
                 ==> F(group_mul (product_group (0..SUC n) (\j. G)) t x) = F x)
                   /\
          (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
               ==> &0 <= w x /\ &0 <= w' x) /\
          measure_measurable (pi_measure (SUC n) mu) (lift o w) /\
          measure_measurable (pi_measure (SUC n) mu) (lift o w') /\
          (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
               ~(F x = Cx(&0))
               ==> measure_real_integral tT
                    (\t. w(group_mul (product_group (0..SUC n) (\j. G)) t x)) =
                   &1 /\
                   measure_real_integral tT
                    (\t. w'(group_mul (product_group (0..SUC n) (\j. G)) t x)) =
                   &1)
          ==> measure_integral (pi_measure (SUC n) mu) (\x. F x * Cx(w x)) =
              measure_integral (pi_measure (SUC n) mu) (\x. F x * Cx(w' x))) /\
       (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
            ==> &0 <= W0 x) /\
       measure_measurable (pi_measure (SUC n) mu) (lift o W0) /\
       (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
            ~(Phi (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2))))) = Cx(&0))
            ==> measure_real_integral tT
                 (\t. W0(group_mul (product_group (0..SUC n) (\j. G)) t x)) =
                &1) /\
       (!h. h IN group_carrier G ==> &0 <= w1 h) /\
       measure_real_integrable mu w1 /\
       (!h. h IN group_carrier G /\
            ~(f1(group_mul G (group_mul G (group_inv G h) gam) h) = Cx(&0))
            ==> measure_real_integral tZ (\s. w1(group_mul G s h)) = &1) /\
       (!c. c IN cartesian_product (0..n) (\j. group_carrier G)
            ==> &0 <= beta c) /\
       measure_real_integrable (pi_measure n mu) beta /\
       (!c h. c IN cartesian_product (0..n) (\j. group_carrier G) /\
              h IN group_carrier G /\
              ~(Phi (\j. if j = SUC n then h else c j) = Cx(&0))
              ==> beta c = &1)
       ==> measure_integral (pi_measure (SUC n) mu)
            (\x. (if (f1:A->complex)(group_mul G (group_mul G (group_inv G (x
              0))
              (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
                (group_id
              G))) (x 0)) = Cx(&0) then Cx(&0) else (Phi:(num->A)->complex)
              (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))) * Cx(W0 x)) =
           measure_integral (pi_measure (SUC n) mu)
            (\x. (if (f1:A->complex)(group_mul G (group_mul G (group_inv G (x
              0))
              (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
                (group_id
              G))) (x 0)) = Cx(&0) then Cx(&0) else (Phi:(num->A)->complex)
              (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))) *
                           Cx((w1:A->real)(group_mul G
                           (group_inv G y0) (x 0)) *
                (beta:(num->A)->real)(RESTRICTION (0..n)
                  (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                        (x(j + 1))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(ISPECL [`\x:num->A. (if
      (f1:A->complex)(group_mul G (group_mul G (group_inv G (x 0)) (ITLIST
      (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id G))) (x 0)) =
      Cx(&0) then Cx(&0) else (Phi:(num->A)->complex) (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2))))))`;
      `W0:(num->A)->real`; `\x:num->A. (w1:A->real)(group_mul G (group_inv G y0)
        (x 0)) *
                (beta:(num->A)->real)(RESTRICTION (0..n)
                  (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                        (x(j + 1))))`] th)) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC mfp THEN MAP_EVERY EXISTS_TAC [`y0:A`; `gam:A`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`t:num->A`; `x:num->A`] THEN STRIP_TAC THEN
      MATCH_MP_TAC ft THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
        rand(concl th) = mk_var("T'",`:(num->A)->bool`))) THEN
          ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`; `x:num->A`] ccg)
        THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC mpw THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)
        THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `x:num->A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC wt1 THEN
        EXISTS_TAC(mk_var("T'",`:(num->A)->bool`)) THEN
        MAP_EVERY EXISTS_TAC [`tZ:A measure_space`; `gam:A`;
                              `Phi:(num->A)->complex`; `f1:A->complex`] THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]]) in
  let vdom = prove
   (`!(m:B measure_space) (H:B->real^N) (g:B->real).
       measure_measurable m H /\ measure_real_integrable m g /\
       (!z. z IN measure_carrier m ==> norm(H z) <= g z)
       ==> measure_integrable m H`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x:B. (H:B->real^N) x$i))`
     ASSUME_TAC THENL
     [SUBGOAL_THEN
       `lift o (\x:B. (H:B->real^N) x$i) = (\v:real^N. lift(v$i)) o H`
       SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_SIMP_TAC[CONTINUOUS_AT_LIFT_COMPONENT];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:B measure_space`; `\x:B. abs((H:B->real^N) x$i)`;
                   `g:B->real`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `lift o (\x:B. abs((H:B->real^N) x$i)) =
                    (lift o norm) o (lift o (\x:B. (H:B->real^N) x$i))`
       SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; NORM_LIFT];
         ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm((H:B->real^N) x)` THEN
      ASM_SIMP_TAC[COMPONENT_LE_NORM]]) in
  let domi2 = prove
   (`!(m1:A measure_space) (m2:B measure_space) (a:A->real) (b:B->real).
       sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
       measure_real_integrable m1 a /\
       (!x. x IN measure_carrier m1 ==> &0 <= a x) /\
       measure_real_integrable m2 b /\
       (!y. y IN measure_carrier m2 ==> &0 <= b y)
       ==> measure_real_integrable (prod_measure m1 m2)
            (\z. a(FST z) * b(SND z))`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC PROD_TONELLI THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\z:A#B. (a:A->real)(FST z)`; `\z:A#B. (b:B->real)(SND z)`]
        mrmul) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`]
        (INST_TYPE [`:1`,`:N`] mproj)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (MP_TAC o ISPEC `lift o (a:A->real)`)
        (MP_TAC o ISPEC `lift o (b:B->real)`)) THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE] THEN
      REWRITE_TAC[o_DEF] THEN SIMP_TAC[];
      REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST;
        SND] THEN
      ASM_SIMP_TAC[REAL_LE_MUL];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[FST; SND] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`m2:B measure_space`; `b:B->real`; `(a:A->real) x`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REWRITE_TAC[FST; SND] THEN
      SUBGOAL_THEN
       `!x:A. measure_real_integral m2 (\y:B. (a:A->real) x * b y) =
              a x * measure_real_integral m2 b`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN
        MP_TAC(ISPECL [`m2:B measure_space`; `b:B->real`; `(a:A->real) x`]
          MEASURE_REAL_INTEGRAL_LMUL) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`m1:A measure_space`; `a:A->real`;
                     `measure_real_integral m2 (b:B->real)`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_SYM] THEN SIMP_TAC[]]) in
  let hint = prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A) (y0:A) (gam:A)
      (Phi:(num->A)->complex) (f1:A->complex) (w1:A->real)
      (beta:(num->A)->real) C.
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G) /\
       y0 IN group_carrier G /\
       gam = group_mul G (group_mul G (group_inv G y0)
                 (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                    (group_id G))) y0 /\
       measure_measurable (pi_measure (SUC n) mu)
        (\x. Phi (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))) /\
       (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
            ==> norm(Phi x) <= C) /\
       measure_measurable mu
        (\h. f1(group_mul G (group_mul G (group_inv G h) gam) h)) /\
       (!h. h IN group_carrier G ==> &0 <= w1 h) /\
       measure_real_integrable mu w1 /\
       (!c. c IN cartesian_product (0..n) (\j. group_carrier G)
            ==> &0 <= beta c) /\
       measure_real_integrable (pi_measure n mu) beta
       ==> measure_integrable (prod_measure mu (pi_measure n mu))
            (\z:A#(num->A).
               (if f1(group_mul G (group_mul G (group_inv G (FST z))
                        (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                          (group_id G))) (FST z)) = Cx(&0)
                then Cx(&0)
                else Phi (\j. if j = SUC n
                              then group_mul G
                                    (group_inv G (ITLIST (group_mul G)
                                       (list_of_seq (SND z) (n + 1))
                                       (group_id G)))
                                    (group_mul G (group_mul G
                                       (group_inv G (FST z))
                                       (ITLIST (group_mul G)
                                         (list_of_seq delta (n + 2))
                                         (group_id G))) (FST z))
                              else SND z j)) *
               Cx(w1(group_mul G (group_inv G y0) (FST z)) * beta(SND z)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G`
      ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
                    (group_id G) IN group_carrier G` ASSUME_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1 prodg) THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable mu
                   (\a:A. (w1:A->real)(group_mul G (group_inv G y0) a))`
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `group_inv G (y0:A)`;
                     `w1:A->real`] LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    MATCH_MP_TAC vdom THEN
    EXISTS_TAC `\z:A#(num->A). abs C *
       ((w1:A->real)(group_mul G (group_inv G y0) (FST z)) *
        (beta:(num->A)->real)(SND z))` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `n:num`;
                     `delta:num->A`] (INST_TYPE [`:2`,`:N`] mpsic)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[FST; SND] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
      EXISTS_TAC `\x:num->A.
        (if (f1:A->complex)(group_mul G (group_mul G (group_inv G (x 0))
              (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
                (group_id G))) (x 0)) = Cx(&0)
         then Cx(&0)
         else (Phi:(num->A)->complex) (RESTRICTION (0..SUC n)
                (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                      (x((j + 1) MOD (n + 2)))))) *
        Cx((w1:A->real)(group_mul G (group_inv G y0) (x 0)) *
           (beta:(num->A)->real)(RESTRICTION (0..n)
             (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                   (x(j + 1)))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC mcmul THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `n:num`;
            `delta:num->A`; `y0:A`; `gam:A`; `f1:A->complex`;
            `Phi:(num->A)->complex`] mfp) THEN
          ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `n:num`;
            `delta:num->A`; `y0:A`; `w1:A->real`; `beta:(num->A)->real`]
            mpw) THEN
          ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE]];
        X_GEN_TAC `x:num->A` THEN ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`; `x:num->A`]
          twc) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      MP_TAC(ISPECL [`mu:A measure_space`; `pi_measure n (mu:A measure_space)`;
                     `\a:A. (w1:A->real)(group_mul G (group_inv G y0) a)`;
                     `beta:(num->A)->real`] domi2) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE; PI_MEASURE_CARRIER] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> MP_TAC(ISPECL
        [`prod_measure (mu:A measure_space) (pi_measure n mu)`;
         `\z:A#(num->A). (w1:A->real)(group_mul G (group_inv G y0) (FST z)) *
                         (beta:(num->A)->real)(SND z)`; `abs C`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN REWRITE_TAC[th]) THEN
      SIMP_TAC[];
      ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER; FORALL_PAIR_THM;
                      IN_CROSS; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `c:num->A`] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
      CONJ_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_NORM_0] THENL
         [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH `x <= c ==> x <= abs c`) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC snocg THEN
          ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `ITLIST (group_mul G) (list_of_seq (c:num->A) (n + 1))
                       (group_id G) IN group_carrier G` ASSUME_TAC THENL
         [MATCH_MP_TAC(CONJUNCT2 prodg) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        REPEAT((MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) ORELSE
               MATCH_MP_TAC GROUP_INV) THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x <= x`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC
          THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]]) in
  let psif = prove
   (`!(G:A group) (mu:A measure_space) k (d:num->A) (H:A#(num->A)->real^N).
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!j. d j IN group_carrier G) /\
       measure_integrable (prod_measure mu (pi_measure k mu)) H
       ==> measure_integrable (pi_measure (SUC k) mu)
            (\x. H(x 0,
                   RESTRICTION (0..k)
                    (\j. group_mul G (group_mul G (group_inv G (x j)) (d j))
                          (x(j + 1))))) /\
           measure_ae mu (\a. measure_integrable (pi_measure k mu)
                               (\c. H(a,c))) /\
           measure_integral (pi_measure (SUC k) mu)
            (\x. H(x 0,
                   RESTRICTION (0..k)
                    (\j. group_mul G (group_mul G (group_inv G (x j)) (d j))
                          (x(j + 1))))) =
           measure_integral mu
            (\a. measure_integral (pi_measure k mu) (\c. H(a,c)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`G:A group`; `mu:A measure_space`] psi) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`k:num`; `d:num->A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\x:num->A. x 0,
         RESTRICTION (0..k)
          (\j. group_mul G (group_mul G (group_inv G (x j)) ((d:num->A) j))
                (x(j + 1)))`;
      `measure_carrier (mu:A measure_space) CROSS
       cartesian_product (0..k) (\j. measure_carrier (mu:A measure_space))`;
      `pi_measure (SUC k) (mu:A measure_space)`;
      `H:A#(num->A)->real^N`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PI_MEASURE_CARRIER] THEN
      SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G`
      SUBST1_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
      MP_TAC(SPECL [`G:A group`; `k:num`; `d:num->A`] psib) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[o_DEF]] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o GSYM) (ASSUME_TAC o GSYM)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `pi_measure k (mu:A measure_space)`;
                   `H:A#(num->A)->real^N`] PROD_FUBINI_VECTOR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]) in
  let mieq = prove
   (`!(m:B measure_space) (f:B->real^N) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> (measure_integrable m f <=> measure_integrable m g) /\
           measure_integral m f = measure_integral m g`,
    (* FLT/haarmeasure.ml *)
    MATCH_ACCEPT_TAC MEASURE_INTEGRAL_EQ_ON) in
  let ff1 = prove
   (`!(m:B measure_space) (g:B->complex).
       ~(measure_integral m g = Cx(&0))
       ==> ~(measure_integral m (\x. Cx(norm(g x))) = Cx(&0))`,
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `measure_integrable m (g:B->complex)` THENL
     [ALL_TAC; ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `measure_real_integrable m (\x:B. Re(g x:complex)) /\
                  measure_real_integrable m (\x:B. Im(g x:complex))`
     STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [measure_integrable]) THEN
      DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th)) THEN
      REWRITE_TAC[DIMINDEX_2; RE_DEF; IM_DEF] THEN
      CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x:B. norm(g x:complex)))`
     ASSUME_TAC THENL
     [SUBGOAL_THEN `lift o (\x:B. norm(g x:complex)) = (lift o norm) o g`
       SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM] THEN
      REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o
        GEN_REWRITE_RULE I [measure_integrable]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
      REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
      DISCH_THEN(MP_TAC o SPECL [`1`; `t:real`]) THEN
      REWRITE_TAC[LE_REFL; o_THM; LIFT_COMPONENT];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable m (\x:B. abs(Re(g x:complex))) /\
                  measure_real_integrable m (\x:B. abs(Im(g x:complex)))`
     STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:B measure_space`; `\x:B. Re(g x:complex)`]
        MEASURE_REAL_INTEGRABLE_ABS_EQ) THEN
      MP_TAC(ISPECL [`m:B measure_space`; `\x:B. Im(g x:complex)`]
        MEASURE_REAL_INTEGRABLE_ABS_EQ) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable m (\x:B. norm(g x:complex))`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:B measure_space`; `\x:B. norm(g x:complex)`;
                     `\x:B. abs(Re(g x:complex)) + abs(Im(g x))`]
        MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
      MP_TAC(ISPECL [`m:B measure_space`; `\x:B. abs(Re(g x:complex))`;
                     `\x:B. abs(Im(g x:complex))`] MEASURE_REAL_INTEGRAL_ADD)
                       THEN
      ASM_REWRITE_TAC[NORM_POS_LE; COMPLEX_NORM_LE_RE_IM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable m (\x:B. Cx(norm(g x:complex)))`
     ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN
      REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`] THEN
      REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX] THEN
      MP_TAC(ISPECL [`m:B measure_space`; `\x:B. vec 0:real^1`; `1`]
        MEASURE_INTEGRAL_COMPONENT) THEN
      REWRITE_TAC[MEASURE_INTEGRAL_0; VEC_COMPONENT; DIMINDEX_1; LE_REFL] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `~(measure_integral m (g:B->complex) = Cx(&0))` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:B measure_space`; `\x:B. norm(g x:complex)`]
      MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
    ASM_REWRITE_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`m:B measure_space`; `\x:B. Cx(norm(g x:complex))`; `1`]
        MEASURE_INTEGRAL_COMPONENT) THEN
      ASM_REWRITE_TAC[DIMINDEX_2; LE_REFL; ARITH_RULE `1 <= 2`; GSYM RE_DEF;
                      RE_CX] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[NORM_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:B measure_space`; `g:B->complex`; `\x:B. vec 0:complex`]
      MEASURE_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[MEASURE_INTEGRAL_0] THEN
    MESON_TAC[COMPLEX_VEC_0]) in
  let phib = prove
   (`!(G:A group) n (Phi:(num->A)->complex) (beta:(num->A)->real)
      (c:num->A) (h:A).
          (!c h. c IN cartesian_product (0..n) (\j. group_carrier G) /\
                 h IN group_carrier G /\
                 ~(Phi (\j. if j = SUC n then h else c j) = Cx(&0))
                 ==> beta c = &1) /\
          c IN cartesian_product (0..n) (\j. group_carrier G) /\
          h IN group_carrier G
          ==> Phi (\j. if j = SUC n then h else c j) * Cx(beta c) =
              Phi (\j. if j = SUC n then h else c j)`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `(Phi:(num->A)->complex) (\j. if j = SUC n then h else c j) =
                   Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    SUBGOAL_THEN `(beta:(num->A)->real) c = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `h:A` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[COMPLEX_MUL_RID]]) in
  let clmul = prove
   (`!(m:B measure_space) (f:B->complex) a.
       measure_integral m (\x. a * f x) = a * measure_integral m f`,
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `measure_integrable m (f:B->complex)` THENL
     [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]; ALL_TAC] THEN
    ASM_CASES_TAC `a = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `~measure_integrable m (\x:B. a * (f:B->complex) x)`
     ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~measure_integrable m (f:B->complex)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m:B measure_space`; `\x:B. a * (f:B->complex) x`;
                     `inv a:complex`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                   ETA_AX];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0; COMPLEX_MUL_RZERO]) in
  let inner = prove
   (`!(G:A group) (mu:A measure_space) n (Phi:(num->A)->complex)
      (beta:(num->A)->real) (f:A->complex) (f1:A->complex) (g:A) (r:real).
       left_invariant_measure G mu /\
       (!c h. c IN cartesian_product (0..n) (\j. group_carrier G) /\
              h IN group_carrier G /\
              ~(Phi (\j. if j = SUC n then h else c j) = Cx(&0))
              ==> beta c = &1) /\
       (!h. f h =
            measure_integral (pi_measure n mu)
             (\c. Phi (\j. if j = SUC n
                           then group_mul G
                                 (group_inv G (ITLIST (group_mul G)
                                    (list_of_seq c (n + 1)) (group_id G))) h
                           else c j))) /\
       (!h. f1 h =
            measure_integral (pi_measure n mu)
             (\c. Cx(norm(Phi (\j. if j = SUC n
                                   then group_mul G
                                         (group_inv G (ITLIST (group_mul G)
                                            (list_of_seq c (n + 1))
                                            (group_id G))) h
                                   else c j))))) /\
       g IN group_carrier G
       ==> measure_integral (pi_measure n mu)
            (\c. (if f1 g = Cx(&0) then Cx(&0) else (Phi:(num->A)->complex) (\j.
              if j = SUC n then group_mul G (group_inv G
              (ITLIST (group_mul G) (list_of_seq c (n + 1)) (group_id G))) g
            else c j)) * Cx(r * beta c)) =
           f g * Cx r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(f(g:A) = Cx(&0)) ==> ~(f1 g = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`pi_measure n (mu:A measure_space)`; `\c:num->A.
        (Phi:(num->A)->complex) (\j. if j = SUC n then group_mul G (group_inv G
              (ITLIST (group_mul G) (list_of_seq c (n + 1)) (group_id G))) g
            else c j)`]
        ff1) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(f1:A->complex) g = Cx(&0)` THENL
     [SUBGOAL_THEN `f(g:A) = Cx(&0)` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(f1:A->complex) g = Cx(&0)` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
      ALL_TAC] THEN
    UNDISCH_TAC `~((f1:A->complex) g = Cx(&0))` THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `measure_integral (pi_measure n (mu:A measure_space))
                 (\c. Cx r * (Phi:(num->A)->complex) (\j. if j = SUC n then
                   group_mul G (group_inv G
              (ITLIST (group_mul G) (list_of_seq c (n + 1)) (group_id G))) g
            else c j))` THEN
    CONJ_TAC THENL
     [W(fun (_,w) -> MP_TAC(PART_MATCH (rand o rand) mieq w)) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REWRITE_TAC[PI_MEASURE_CARRIER] THEN
      FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [left_invariant_measure]) THEN
      X_GEN_TAC `c:num->A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ITLIST (group_mul G) (list_of_seq (c:num->A) (n + 1))
                      (group_id G) IN group_carrier G` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`G:A group`; `list_of_seq (c:num->A) (n + 1)`;
                       `group_id G:A`] itlistg) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC allseq THEN
        UNDISCH_TAC
         `(c:num->A) IN cartesian_product (0..n) (\j. group_carrier G)` THEN
        REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_NUMSEG] THEN
        MESON_TAC[ARITH_RULE `j < n + 1 ==> 0 <= j /\ j <= n`];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `n:num`; `Phi:(num->A)->complex`;
        `beta:(num->A)->real`; `c:num->A`;
        `group_mul G (group_inv G (ITLIST (group_mul G)
           (list_of_seq (c:num->A) (n + 1)) (group_id G))) g`] phib) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
        ALL_TAC] THEN
      REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[clmul] THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[COMPLEX_MUL_SYM]]) in
  let stepd = prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A) (y0:A) (gam:A)
      (Phi:(num->A)->complex) (f:A->complex) (f1:A->complex) (w1:A->real)
      (beta:(num->A)->real) C.
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G) /\
       y0 IN group_carrier G /\
       gam = group_mul G (group_mul G (group_inv G y0)
                 (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                    (group_id G))) y0 /\
       measure_measurable (pi_measure (SUC n) mu)
        (\x. Phi (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))) /\
       (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
            ==> norm(Phi x) <= C) /\
       measure_measurable mu
        (\h. f1(group_mul G (group_mul G (group_inv G h) gam) h)) /\
       (!h. h IN group_carrier G ==> &0 <= w1 h) /\
       measure_real_integrable mu w1 /\
       (!c. c IN cartesian_product (0..n) (\j. group_carrier G)
            ==> &0 <= beta c) /\
       measure_real_integrable (pi_measure n mu) beta /\
       (!h. f h =
            measure_integral (pi_measure n mu)
             (\c. Phi (\j. if j = SUC n
                           then group_mul G
                                 (group_inv G (ITLIST (group_mul G)
                                    (list_of_seq c (n + 1)) (group_id G))) h
                           else c j))) /\
       (!h. f1 h =
            measure_integral (pi_measure n mu)
             (\c. Cx(norm(Phi (\j. if j = SUC n
                                   then group_mul G
                                         (group_inv G (ITLIST (group_mul G)
                                            (list_of_seq c (n + 1))
                                            (group_id G))) h
                                   else c j))))) /\
       (!c h. c IN cartesian_product (0..n) (\j. group_carrier G) /\
              h IN group_carrier G /\
              ~(Phi (\j. if j = SUC n then h else c j) = Cx(&0))
              ==> beta c = &1)
       ==> measure_integral (pi_measure (SUC n) mu)
            (\x. (if (f1:A->complex)(group_mul G (group_mul G (group_inv G (x
              0))
              (ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
                (group_id
              G))) (x 0)) = Cx(&0) then Cx(&0) else (Phi:(num->A)->complex)
              (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))) *
                           Cx((w1:A->real)(group_mul G
                           (group_inv G y0) (x 0)) *
                (beta:(num->A)->real)(RESTRICTION (0..n)
                  (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                        (x(j + 1)))))) =
           measure_integral mu
            (\a. f(group_mul G (group_mul G (group_inv G a)
                    (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                      (group_id G))) a) *
                 Cx(w1(group_mul G (group_inv G y0) a)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G`
      ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
                    (group_id G) IN group_carrier G` ASSUME_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1 prodg) THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `d = \j. if j <= SUC n then (delta:num->A) j else group_id G`
      THEN
    SUBGOAL_THEN `!j. (d:num->A) j IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GROUP_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:num->A. RESTRICTION (0..n)
        (\j. group_mul G (group_mul G (group_inv G (x j)) ((d:num->A) j))
              (x(j + 1))) =
       RESTRICTION (0..n)
        (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
              (x(j + 1)))` (LABEL_TAC "rd") THENL
     [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN EXPAND_TAC "d" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[ARITH_RULE `j <= n ==> j <= SUC n`];
      ALL_TAC] THEN
    MP_TAC(SPECL [`G:A group`; `mu:A measure_space`; `n:num`; `delta:num->A`;
      `y0:A`; `gam:A`; `Phi:(num->A)->complex`; `f1:A->complex`;
      `w1:A->real`; `beta:(num->A)->real`; `C:real`] hint) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `n:num`; `d:num->A`;
        rand(concl th)] psif)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[FST; SND] THEN USE_THEN "rd" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[]
     `!a b c d:complex. a = b /\ c = d ==> b = c ==> a = d`) THEN
    CONJ_TAC THENL
     [W(fun (_,w) -> MP_TAC(PART_MATCH (rand o rand) mieq w)) THEN
      ANTS_TAC THENL
       [X_GEN_TAC `x:num->A` THEN ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`; `x:num->A`]
          twc) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
        SIMP_TAC[]];
      W(fun (_,w) -> MP_TAC(PART_MATCH (rand o rand) mieq w)) THEN
      ANTS_TAC THENL
       [X_GEN_TAC `a:A` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
         [UNDISCH_TAC `(a:A) IN measure_carrier mu` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC inner THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        REPEAT((MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) ORELSE
               MATCH_MP_TAC GROUP_INV) THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]]]) in
  let lit_l = prove
   (`!G (m:A measure_space) a (h:A->real^N).
          left_invariant_measure G m /\ a IN group_carrier G
          ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
               measure_integrable m h) /\
              measure_integral m (\x. h(group_mul G a x)) =
              measure_integral m h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(GEN `i:num` (ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                                `\x. (h:A->real^N) x$i`]
      LEFT_INVARIANT_MEASURE_REAL_INTEGRAL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[measure_integrable; measure_integral]) in
  let stepy = prove
   (`!(G:A group) (mu:A measure_space) (D:A) (y0:A) (gam:A) (u:A->complex)
      (w1:A->real).
       left_invariant_measure G mu /\ D IN group_carrier G /\
       y0 IN group_carrier G /\
       gam = group_mul G (group_mul G (group_inv G y0) D) y0
       ==> measure_integral mu
            (\a. u(group_mul G (group_mul G (group_inv G a) D) a) *
                 Cx(w1(group_mul G (group_inv G y0) a))) =
           measure_integral mu
            (\h. u(group_mul G (group_mul G (group_inv G h) gam) h) *
                 Cx(w1 h))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `y0:A`;
      `\a:A. (u:A->complex)(group_mul G (group_mul G (group_inv G a) D) a) *
             Cx((w1:A->real)(group_mul G (group_inv G y0) a))`] lit_l) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (rand o rand) mieq w)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
      BINOP_TAC THENL
       [AP_TERM_TAC THEN
        ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
        SUBGOAL_THEN `group_mul G (group_mul G (group_inv G x) (group_inv G y0))
                       (D:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC];
        AP_TERM_TAC THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
          GROUP_MUL_LID]];
      SIMP_TAC[]]) in
  let stepg = prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A) (y0:A) (gam:A)
      (Phi:(num->A)->complex) (f:A->complex) (f1:A->complex)
      (tZ:A measure_space) (w0:A->real) (w1:A->real).
       (!j. j <= SUC n ==> delta j IN group_carrier G) /\
       y0 IN group_carrier G /\
       gam = group_mul G (group_mul G (group_inv G y0)
                 (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                    (group_id G))) y0 /\
       (!h. f h =
            measure_integral (pi_measure n mu)
             (\c. Phi (\j. if j = SUC n
                           then group_mul G
                                 (group_inv G (ITLIST (group_mul G)
                                    (list_of_seq c (n + 1)) (group_id G))) h
                           else c j))) /\
       (!h. f1 h =
            measure_integral (pi_measure n mu)
             (\c. Cx(norm(Phi (\j. if j = SUC n
                                   then group_mul G
                                         (group_inv G (ITLIST (group_mul G)
                                            (list_of_seq c (n + 1))
                                            (group_id G))) h
                                   else c j))))) /\
       measure_measurable mu
        (\h. f(group_mul G (group_mul G (group_inv G h) gam) h)) /\
       measure_carrier tZ =
       {s | s IN group_carrier G /\ group_mul G s gam = group_mul G gam s} /\
       (!(F:A->complex) (w:A->real) (w':A->real).
          measure_measurable mu F /\
          (!s h. s IN measure_carrier tZ /\ h IN group_carrier G
                 ==> F(group_mul G s h) = F h) /\
          (!h. h IN group_carrier G ==> &0 <= w h /\ &0 <= w' h) /\
          measure_measurable mu (lift o w) /\
          measure_measurable mu (lift o w') /\
          (!h. h IN group_carrier G /\ ~(F h = Cx(&0))
               ==> measure_real_integral tZ (\s. w(group_mul G s h)) = &1 /\
                   measure_real_integral tZ (\s. w'(group_mul G s h)) = &1)
          ==> measure_integral mu (\h. F h * Cx(w h)) =
              measure_integral mu (\h. F h * Cx(w' h))) /\
       (!h. h IN group_carrier G ==> &0 <= w0 h) /\
       measure_measurable mu (lift o w0) /\
       (!h. h IN group_carrier G /\
            ~(f(group_mul G (group_mul G (group_inv G h) gam) h) = Cx(&0))
            ==> measure_real_integral tZ (\s. w0(group_mul G s h)) = &1) /\
       (!h. h IN group_carrier G ==> &0 <= w1 h) /\
       measure_real_integrable mu w1 /\
       (!h. h IN group_carrier G /\
            ~(f1(group_mul G (group_mul G (group_inv G h) gam) h) = Cx(&0))
            ==> measure_real_integral tZ (\s. w1(group_mul G s h)) = &1)
       ==> measure_integral mu
            (\h. f(group_mul G (group_mul G (group_inv G h) gam) h) *
                 Cx(w1 h)) =
           measure_integral mu
            (\h. f(group_mul G (group_mul G (group_inv G h) gam) h) *
                 Cx(w0 h))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!g:A. ~(f g = Cx(&0)) ==> ~(f1 g = Cx(&0))` ASSUME_TAC THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`pi_measure n (mu:A measure_space)`;
        `\c:num->A. (Phi:(num->A)->complex)
           (\j. if j = SUC n
                then group_mul G (group_inv G (ITLIST (group_mul G)
                       (list_of_seq c (n + 1)) (group_id G))) g
                else c j)`] ff1) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(gam:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `list_of_seq (delta:num->A) (n + 2)`;
                     `group_id G:A`] itlistg) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC allseq THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `gam:A`)) THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(ISPECL
      [`\h:A. (f:A->complex)(group_mul G (group_mul G (group_inv G h) gam) h)`;
       `w1:A->real`; `w0:A->real`] th)) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`s:A`; `h:A`] THEN STRIP_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(s:A) IN measure_carrier tZ` THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) &&
        lhs(concl th) = `measure_carrier(tZ:A measure_space)`
        then REWRITE_TAC[th; IN_ELIM_THM] else NO_TAC) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `!y:A. y IN group_carrier G
                      ==> group_mul G (group_inv G s) (group_mul G s y) = y`
       ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV_MUL] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
      SUBGOAL_THEN `group_mul G gam (group_mul G s h) =
                    group_mul G s (group_mul G (gam:A) h)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SMT_TAC[]]) in
  prove
   (`!(G:A group) (mu:A measure_space) n (delta:num->A) (T:(num->A)->bool)
     (tT:(num->A) measure_space) (y0:A) (gam:A) (Phi:(num->A)->complex)
     (f:A->complex) (f1:A->complex) (tZ:A measure_space)
     (W0:(num->A)->real) (w0:A->real).
       left_invariant_measure G mu /\ sigma_finite_measure mu /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (FST z) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {z | z IN group_carrier G CROSS group_carrier G /\
                     group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                measure_sets (prod_measure mu mu)) /\
       (!s. s IN measure_sets mu
            ==> {x | x IN group_carrier G /\ group_inv G x IN s} IN
                measure_sets mu) /\
       (!j. j <= SUC n ==> delta j IN group_carrier G) /\
       T = {t | t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
                !j. j <= SUC n
                    ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                         (t((j + 1) MOD (n + 2))) = delta j} /\
       y0 IN group_carrier G /\
       gam = group_mul G (group_mul G (group_inv G y0)
                 (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                    (group_id G))) y0 /\
       measure_measurable (pi_measure (SUC n) mu) Phi /\
       measure_measurable (pi_measure (SUC n) mu)
        (\x. Phi (RESTRICTION (0..SUC n)
                   (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                         (x((j + 1) MOD (n + 2)))))) /\
       (?C. !x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
                ==> norm(Phi x) <= C) /\
       (!h. f h =
            measure_integral (pi_measure n mu)
             (\c. Phi (\j. if j = SUC n
                           then group_mul G
                                 (group_inv G (ITLIST (group_mul G)
                                    (list_of_seq c (n + 1)) (group_id G))) h
                           else c j))) /\
       (!h. f1 h =
            measure_integral (pi_measure n mu)
             (\c. Cx(norm(Phi (\j. if j = SUC n
                                   then group_mul G
                                         (group_inv G (ITLIST (group_mul G)
                                            (list_of_seq c (n + 1))
                                            (group_id G))) h
                                   else c j))))) /\
       measure_measurable mu
        (\h. f(group_mul G (group_mul G (group_inv G h) gam) h)) /\
       measure_measurable mu
        (\h. f1(group_mul G (group_mul G (group_inv G h) gam) h)) /\
       measure_carrier tT = T /\
       measure_carrier tZ =
       {s | s IN group_carrier G /\ group_mul G s gam = group_mul G gam s} /\
       pushforward_measure
        (\t. group_mul G (group_mul G (group_inv G y0) (t 0)) y0)
        (group_carrier G) tT =
       pushforward_measure (\s. s) (group_carrier G) tZ /\
       (!(F:(num->A)->complex) (w:(num->A)->real) (w':(num->A)->real).
          measure_measurable (pi_measure (SUC n) mu) F /\
          (!t x. t IN T /\
                 x IN cartesian_product (0..SUC n) (\j. group_carrier G)
                 ==> F(group_mul (product_group (0..SUC n) (\j. G)) t x) = F x)
                   /\
          (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
               ==> &0 <= w x /\ &0 <= w' x) /\
          measure_measurable (pi_measure (SUC n) mu) (lift o w) /\
          measure_measurable (pi_measure (SUC n) mu) (lift o w') /\
          (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
               ~(F x = Cx(&0))
               ==> measure_real_integral tT
                    (\t. w(group_mul (product_group (0..SUC n) (\j. G)) t x)) =
                   &1 /\
                   measure_real_integral tT
                    (\t. w'(group_mul (product_group (0..SUC n) (\j. G)) t x)) =
                   &1)
          ==> measure_integral (pi_measure (SUC n) mu) (\x. F x * Cx(w x)) =
              measure_integral (pi_measure (SUC n) mu) (\x. F x * Cx(w' x))) /\
       (!(F:A->complex) (w:A->real) (w':A->real).
          measure_measurable mu F /\
          (!s h. s IN measure_carrier tZ /\ h IN group_carrier G
                 ==> F(group_mul G s h) = F h) /\
          (!h. h IN group_carrier G ==> &0 <= w h /\ &0 <= w' h) /\
          measure_measurable mu (lift o w) /\
          measure_measurable mu (lift o w') /\
          (!h. h IN group_carrier G /\ ~(F h = Cx(&0))
               ==> measure_real_integral tZ (\s. w(group_mul G s h)) = &1 /\
                   measure_real_integral tZ (\s. w'(group_mul G s h)) = &1)
          ==> measure_integral mu (\h. F h * Cx(w h)) =
              measure_integral mu (\h. F h * Cx(w' h))) /\
       (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
            ==> &0 <= W0 x) /\
       measure_measurable (pi_measure (SUC n) mu) (lift o W0) /\
       (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
            ~(Phi (RESTRICTION (0..SUC n)
                    (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                          (x((j + 1) MOD (n + 2))))) = Cx(&0))
            ==> measure_real_integral tT
                 (\t. W0(group_mul (product_group (0..SUC n) (\j. G)) t x)) =
                &1) /\
       (!h. h IN group_carrier G ==> &0 <= w0 h) /\
       measure_measurable mu (lift o w0) /\
       (!h. h IN group_carrier G /\
            ~(f(group_mul G (group_mul G (group_inv G h) gam) h) = Cx(&0))
            ==> measure_real_integral tZ (\s. w0(group_mul G s h)) = &1) /\
       (?w1. (!h. h IN group_carrier G ==> &0 <= w1 h) /\
             measure_real_integrable mu w1 /\
             (!h. h IN group_carrier G /\
                  ~(f1(group_mul G (group_mul G (group_inv G h) gam) h) =
                    Cx(&0))
                  ==> measure_real_integral tZ (\s. w1(group_mul G s h)) = &1))
                    /\
       (?beta. (!c. c IN cartesian_product (0..n) (\j. group_carrier G)
                    ==> &0 <= beta c) /\
               measure_real_integrable (pi_measure n mu) beta /\
               (!c h. c IN cartesian_product (0..n) (\j. group_carrier G) /\
                      h IN group_carrier G /\
                      ~(Phi (\j. if j = SUC n then h else c j) = Cx(&0))
                      ==> beta c = &1))
       ==> measure_integral (pi_measure (SUC n) mu)
            (\x. Phi (RESTRICTION (0..SUC n)
                       (\j. group_mul G
                             (group_mul G (group_inv G (x j)) (delta j))
                             (x((j + 1) MOD (n + 2))))) * Cx(W0 x)) =
           measure_integral mu
            (\h. f(group_mul G (group_mul G (group_inv G h) gam) h) *
                 Cx(w0 h))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
                    (group_id G) IN group_carrier G` ASSUME_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1 prodg) THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`G:A group`; `mu:A measure_space`; `n:num`; `delta:num->A`;
      `y0:A`; `gam:A`; `Phi:(num->A)->complex`; `f1:A->complex`;
      `beta:(num->A)->real`; `C:real`; `W0:(num->A)->real`] aeb) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`G:A group`; `mu:A measure_space`; `n:num`; `delta:num->A`;
      mk_var("T'",`:(num->A)->bool`); `tT:(num->A) measure_space`; `y0:A`;
        `gam:A`;
      `Phi:(num->A)->complex`; `f1:A->complex`; `tZ:A measure_space`;
      `W0:(num->A)->real`; `w1:A->real`; `beta:(num->A)->real`] hut) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`G:A group`; `mu:A measure_space`; `n:num`; `delta:num->A`;
      `y0:A`; `gam:A`; `Phi:(num->A)->complex`; `f:A->complex`;
      `f1:A->complex`; `w1:A->real`; `beta:(num->A)->real`; `C:real`]
      stepd) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`;
      `ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id G)`;
      `y0:A`; `gam:A`; `f:A->complex`; `w1:A->real`] stepy) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`G:A group`; `mu:A measure_space`; `n:num`; `delta:num->A`;
      `y0:A`; `gam:A`; `Phi:(num->A)->complex`; `f:A->complex`;
      `f1:A->complex`; `tZ:A measure_space`; `w0:A->real`; `w1:A->real`]
      stepg) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;
