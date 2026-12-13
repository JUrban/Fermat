(* ========================================================================= *)
(* Automorphic functions on slab fundamental domains: an automorphic         *)
(* function for the Siegel union of a cover mod centre is automorphic        *)
(* for every fundamental domain inside a slab, and the cuspidal K-finite     *)
(* submodule lies in the cuspidal member submodule of every slab             *)
(* fundamental domain.                                                       *)
(*                                                                           *)
(* No new definitions, overloads, infix or priority changes.                 *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/complexes.ml";;
needs "FLT/spectralcarrier.ml";;
needs "FLT/siegelvolume.ml";;

(* ------------------------------------------------------------------------- *)
(* An automorphic function for the Siegel union of a finite cover mod        *)
(* centre is automorphic for every fundamental domain s of the global        *)
(* points of GL2 inside the slab where the idele norm of the                 *)
(* determinant lies in [alpha,beta] (local lemmas: measurability of the      *)
(* Siegel union and of the slab, the translates of s cover the slab,         *)
(* the change of variables on the slab and L2 facts).                        *)
(* The hypotheses &0 < c /\ &0 < d1: restrict_measure needs a measurable set *)
(* and the Siegel union is measurable for c, d1 > 0.                         *)
(* The local lemmas lp2c_l, slab_sets_l and                                  *)
(* sv_countable_gl2 repeat IN_MEASURE_LP_2_COMPLEX,                          *)
(* DET_NORM_SLAB_HAAR_MEASURABLE and COUNTABLE_GL2_NUMBER_FIELD of           *)
(* spectralcuspops.ml; fdr39_l repeats ACM_FD_REAL of adelicpoisson.ml.      *)
(* ------------------------------------------------------------------------- *)

let IS_AUTOMORPHIC_FN_AT_OF_FUNDAMENTAL_DOMAIN_COVERS_MOD_CENTRE =
  let sv_countable_gl2 = prove
   (`!k:A ring. number_field k
       ==> COUNTABLE (group_carrier(general_linear_group k:(A^2^2)group))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `COUNTABLE (ring_carrier (k:A ring))` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
        COUNTABLE_FIELD_OF_FRACTIONS) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; COUNTABLE_RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPEC `\(j:num) (a:A). a IN ring_carrier k`
      (INST_TYPE [`:2`,`:N`] COUNTABLE_CART)) THEN
    REWRITE_TAC[SET_RULE `{x:A | x IN s} = s`] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `\(i:num) (w:A^2).
                    !j. 1 <= j /\ j <= dimindex(:2) ==> w$j IN ring_carrier k`
      (INST_TYPE [`:2`,`:N`; `:A^2`,`:A`] COUNTABLE_CART)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] COUNTABLE_SUBSET) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; SUBSET; IN_ELIM_THM; ring_matrix] THEN
    MESON_TAC[]) in
  let slab_sets_l = prove
   (`!(k:A ring) (alpha:real) (beta:real)
      (h:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space).
          number_field k /\
          haar_measure (general_linear_group(adele_ring k))
            (general_linear_topology (adele_ring k) (adele_topology k)) h
          ==> det_norm_slab k alpha beta IN measure_sets h`,
    REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN REWRITE_TAC[det_norm_slab] THEN
    MP_TAC(ISPECL
     [`\g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
         idele_norm (k:A ring) (ring_matrix_det (adele_ring k) g)`;
      `general_linear_topology (adele_ring k) (adele_topology (k:A ring))
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `euclideanreal`; `real_interval[alpha:real,beta]`]
     CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET; GSYM REAL_CLOSED_IN;
                 REAL_CLOSED_REAL_INTERVAL; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                 IN_REAL_INTERVAL]) in
  let cov33_l = prove
   (`!(k:A ring) (c:real) (u:real) (d1:real) (d2:real)
       (t:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
      (a:real) (b:real).
       number_field k /\ FINITE t /\
       t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
       d1 < d2 /\ covers_mod_centre k (siegel_union k t c u d1 d2) /\ &0 < a
       ==> ?n. FINITE n /\ (!z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool). z IN n ==> ring_unit
           (adele_ring k) z) /\
               !g. g IN det_norm_slab k a b
                   ==> ?(q:A^2^2) z.
                         q IN group_carrier(general_linear_group k) /\ z IN n /\
                         ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k)
                            (ring_inv (adele_ring k) z))
                          (ring_matrix_mul (adele_ring k)
                            (ring_matrix_map (adele_map k) q) g) IN
                         siegel_union k t c u d1 d2`,
    REPEAT GEN_TAC THEN REWRITE_TAC[siegel_union; SIMPLE_IMAGE] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:real`; `u:real`; `d1:real`; `d2:real`;
                   `t:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; `a:real`;
           `b:real`]
           CENTRE_CUT_SIEGEL_SET_CENTRAL_SLAB_COVER) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
           REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2^2` (X_CHOOSE_THEN
        `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
     (X_CHOOSE_THEN `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` MP_TAC))) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
           STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`q:A^2^2`; `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    ASM_REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
    EXISTS_TAC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
           ASM_REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
           ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
           (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
      ring_matrix_scalar (adele_ring k) z IN group_carrier
          (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
      ring_matrix_scalar (adele_ring k) (ring_inv (adele_ring k) z) IN
      group_carrier (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `(h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
           centre_cut_siegel_set k c u d1 d2` THEN
        REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM] THEN
        SMT_TAC[ADELIC_LEVEL_ZERO_SUBGROUP; subgroup_of; SUBSET];
        ASM SET_TAC[];
        ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
        ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR; RING_UNIT_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       (ring_matrix_scalar (adele_ring k) (ring_inv (adele_ring k) z))
       (ring_matrix_scalar (adele_ring k) z) = group_id
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
           ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_UNIT_IN_CARRIER; RING_INV;
                   RING_MUL_LINV; RING_MATRIX_SCALAR_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) h
           (ring_matrix_scalar (adele_ring k) z) =
                  group_mul (general_linear_group(adele_ring (k:A
                      ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) z) h`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul (adele_ring k) = group_mul
        (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    SUBST1_TAC THENL [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) h
           (group_mul (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) z) x) =
      group_mul (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (ring_matrix_scalar (adele_ring k) z) (group_mul
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) h x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_MUL_LID]) in
  let fdr39_l = prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) s t (f:A->real).
         group_action H (measure_carrier m) act /\
         COUNTABLE(group_carrier H) /\
         (!z. z IN group_carrier H
              ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
         fundamental_domain (group_carrier H) act m s /\
         fundamental_domain (group_carrier H) act m t /\
         measure_measurable m (lift o f) /\
         (!z x. z IN group_carrier H /\ x IN measure_carrier m
                ==> f(act z x) = f x)
         ==> (measure_real_integrable (restrict_measure m s) f <=>
              measure_real_integrable (restrict_measure m t) f) /\
             measure_real_integral (restrict_measure m s) f =
             measure_real_integral (restrict_measure m t) f`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
     `s:A->bool`; `t:A->bool`; `\x:A. max (--(f:A->real) x) (&0)`]
     FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
   MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
     `s:A->bool`; `t:A->bool`; `\x:A. max ((f:A->real) x) (&0)`]
     FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
   ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
                MEASURE_MEASURABLE_REAL_CONST; ETA_AX;
                REAL_ARITH `&0 <= max (x:real) (&0)`] THEN
   DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
   DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
   SUBGOAL_THEN
    `!e. e IN measure_sets m
         ==> ((measure_real_integrable (restrict_measure m e) (f:A->real) <=>
               measure_real_integrable (restrict_measure m e)
                 (\x. max (f x) (&0)) /\
               measure_real_integrable (restrict_measure m e)
                 (\x. max (--f x) (&0))) /\
              (measure_real_integrable (restrict_measure m e) f
               ==> measure_real_integral (restrict_measure m e) f =
                   measure_real_integral (restrict_measure m e)
                     (\x. max (f x) (&0)) -
                   measure_real_integral (restrict_measure m e)
                     (\x. max (--f x) (&0))))`
   ASSUME_TAC THENL
    [X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN
     SUBGOAL_THEN
       `measure_measurable (restrict_measure m e) (lift o (f:A->real))`
     ASSUME_TAC THENL
      [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT;
                    MEASURE_MEASURABLE_REAL_CASES_ZERO];
       ALL_TAC] THEN
     MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `f:A->real`]
       MEASURE_REAL_INTEGRAL_POSNEG) THEN
     MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `f:A->real`;
       `\x:A. max ((f:A->real) x) (&0)`; `\x:A. max (--(f:A->real) x) (&0)`]
       MEASURE_REAL_INTEGRAL_DIFF_POS) THEN
     ASM_REWRITE_TAC[REAL_ARITH `&0 <= max (x:real) (&0)`;
       REAL_ARITH `x:real = max x (&0) - max (--x) (&0)`] THEN
     SMT_TAC[];
     ALL_TAC] THEN
   SUBGOAL_THEN
     `(s:A->bool) IN measure_sets m /\ (t:A->bool) IN measure_sets m`
   STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
   SUBGOAL_THEN
    `measure_real_integrable (restrict_measure m s) (f:A->real) <=>
     measure_real_integrable (restrict_measure m t) f`
   ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   ASM_CASES_TAC
     `measure_real_integrable (restrict_measure m t) (f:A->real)` THENL
    [ASM_SMT_TAC[]; ASM_REWRITE_TAC[measure_real_integral]]) in
  let ltr39_l = prove
   (`!(G:A group) (m:A measure_space) (a:A) (s:A->bool) (t:A->bool)
      (f:A->real).
       left_invariant_measure G m /\ a IN group_carrier G /\
       s IN measure_sets m /\ t IN measure_sets m /\
       (!x. x IN group_carrier G ==> (group_mul G a x IN s <=> x IN t))
       ==> (measure_real_integrable (restrict_measure m t)
              (\x. f(group_mul G a x)) <=>
            measure_real_integrable (restrict_measure m s) f) /\
           measure_real_integral (restrict_measure m t)
              (\x. f(group_mul G a x)) =
           measure_real_integral (restrict_measure m s) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                   `\x:A. if x IN s then (f:A->real) x else &0`]
      LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. if group_mul G a x IN s then (f:A->real)(group_mul G a x)
             else &0`;
      `\x:A. if x IN t then (f:A->real)(group_mul G a x) else &0`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [left_invariant_measure]) THEN
      ASM_SIMP_TAC[];
      SMT_TAC[]]) in
  let pfr39_l = prove
   (`!(m:A measure_space) (n:B measure_space) (p:A->B) (s:B->bool).
       (!x. x IN measure_carrier m ==> p x IN measure_carrier n) /\
       pushforward_measure p (measure_carrier n) m = n /\
       s IN measure_sets n
       ==> pushforward_measure p s
             (restrict_measure m {x | x IN measure_carrier m /\ p x IN s}) =
           restrict_measure n s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:A->B`; `measure_carrier(n:B measure_space)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `s SUBSET measure_carrier(n:B measure_space) /\
      {x | x IN measure_carrier m /\ (p:A->B) x IN s} IN measure_sets m`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(s:B->bool) IN measure_sets n` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
       `{x | x IN measure_carrier m /\ (p:A->B) x IN s}`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:A->B`; `s:B->bool`;
       `restrict_measure m {x | x IN measure_carrier m /\ (p:A->B) x IN s}`]
       PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [SIMP_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`n:B measure_space`; `s:B->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_SPACE_EQ THEN REWRITE_TAC[EXTENSION] THEN
    CONJ_TAC THENL
     [ALL_TAC; CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[FUN_EQ_THM]]] THEN
    X_GEN_TAC `t:B->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(t:B->bool) SUBSET s` THEN ASM_REWRITE_TAC[] THEN
    (SUBGOAL_THEN
     `t SUBSET measure_carrier(n:B measure_space) /\
      {x | (x IN measure_carrier m /\ (p:A->B) x IN s) /\ p x IN t} =
      {x | x IN measure_carrier m /\ p x IN t} /\
      {x | x IN measure_carrier m /\ (p:A->B) x IN t} SUBSET
      {x | x IN measure_carrier m /\ p x IN s}`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]])) in
  let pre39_l = prove
   (`!(m:A measure_space) (n:B measure_space) (p:A->B) (s:B->bool).
       (!x. x IN measure_carrier m ==> p x IN measure_carrier n) /\
       pushforward_measure p (measure_carrier n) m = n /\
       s IN measure_sets n
       ==> {x | x IN measure_carrier m /\ p x IN s} IN measure_sets m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:A->B`; `measure_carrier(n:B measure_space)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(s:B->bool) IN measure_sets n` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]) in
  let mres39_l = prove
   (`!(m:A measure_space) (e:A->bool) (f:A->real^N).
       e IN measure_sets m /\ measure_measurable m f
       ==> measure_measurable (restrict_measure m e) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RESTRICT_MEASURE) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
    UNDISCH_TAC `measure_measurable (m:A measure_space) (f:A->real^N)` THEN
    ASM_REWRITE_TAC[measure_measurable; IN_ELIM_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN e /\ (f:A->real^N) x IN u} =
      e INTER {x | x IN measure_carrier m /\ f x IN u}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[MEASURE_SETS_INTER; INTER_SUBSET]]) in
  let rr39_l = prove
   (`!(m:A measure_space) (s:A->bool) (t:A->bool).
       s IN measure_sets m /\ t IN measure_sets m /\ s SUBSET t
       ==> restrict_measure (restrict_measure m t) s = restrict_measure m s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->bool) IN measure_sets(restrict_measure m t)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SPACE_EQ THEN REWRITE_TAC[EXTENSION] THEN
    CONJ_TAC THENL
     [ALL_TAC; CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[FUN_EQ_THM]]] THEN
    X_GEN_TAC `u:A->bool` THEN ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(u:A->bool) SUBSET s` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:A->bool) SUBSET t` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[SUBSET_TRANS]) in
  let nd39_l = prove
   (`!(k:A ring) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       number_field k /\ x IN group_carrier (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ y IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       ==> idele_norm k (ring_matrix_det (adele_ring k)
                          (ring_matrix_mul (adele_ring k) x y)) =
           idele_norm k (ring_matrix_det (adele_ring k) x) *
           idele_norm k (ring_matrix_det (adele_ring k) y)`,
    REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; IDELE_NORM_MUL]) in
  let lp2c_l =
    prove
       (`!(m:A measure_space) (f:A->complex).
            f IN measure_lp m (&2) <=>
            measure_measurable m f /\ measure_real_integrable m (\x. norm(f x)
                pow
              2)`,
        REWRITE_TAC[measure_lp; IN_ELIM_THM; RPOW_POW]) in
  let rsmono_l = prove
   (`!(m:A measure_space) (s:A->bool) (t:A->bool) (f:A->real).
       s IN measure_sets m /\ t IN measure_sets m /\ s SUBSET t /\
       measure_real_integrable (restrict_measure m t) f
       ==> measure_real_integrable (restrict_measure m s) f`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    REWRITE_TAC[measure_real_integrable; measure_measurable] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; o_THM;
      SET_RULE `!(s:A->bool) P. {x | x IN s /\ P x} SUBSET s`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!r:real. &0 < r
               ==> {x:A | x IN s /\ r < abs(f x)} IN measure_finite m /\
                   {x:A | x IN s /\ r < abs(f x)} IN measure_sets m`
    ASSUME_TAC THENL
     [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `{x:A | x IN s /\ (r:real) < abs(f x)} =
                    {x | x IN t /\ r < abs(f x)} INTER s` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `{x:A | x IN t /\ (r:real) < abs(f x)} IN measure_finite m`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `{x:A | x IN t /\ (r:real) < abs(f x)} INTER s
        IN measure_sets m`
      ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_SETS_INTER THEN
        ASM_SMT_TAC[MEASURE_FINITE_SUBSET_SETS; SUBSET]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `{x:A | x IN t /\ (r:real) < abs(f x)}` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `u:real^1->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `{x:A | x IN s /\ lift(f x) IN u} =
                    {x | x IN t /\ lift(f x) IN u} INTER s` SUBST1_TAC THENL
       [ASM SET_TAC[]; MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_INTEGRABLE_DECREASING_POS_BOUND THEN
      EXISTS_TAC `\r:real. measure_value m {x:A | x IN t /\ r < abs(f x)}` THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC MEASURE_VALUE_MONO THEN
        SUBGOAL_THEN `&0 < (y:real)` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        ASM_SMT_TAC[REAL_LET_TRANS];
        ASM_SMT_TAC[MEASURE_VALUE_POS];
        MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_SIMP_TAC[] THEN
        ASM SET_TAC[]]]) in
  let rsunion_l = prove
   (`!(m:A measure_space) (s:A->bool) (t:A->bool) (f:A->real).
       s IN measure_sets m /\ t IN measure_sets m /\
       measure_real_integrable (restrict_measure m s) f /\
       measure_real_integrable (restrict_measure m t) f
       ==> measure_real_integrable (restrict_measure m (s UNION t)) f`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
        THEN
    SUBGOAL_THEN `(s:A->bool) UNION t IN measure_sets m` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_SETS_UNION]; ALL_TAC] THEN
    REWRITE_TAC[measure_real_integrable; measure_measurable] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; o_THM;
      SET_RULE `!(s:A->bool) P. {x | x IN s /\ P x} SUBSET s`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!r:real. &0 < r
               ==> {x:A | x IN s UNION t /\ r < abs(f x)} =
                   {x | x IN s /\ r < abs(f x)} UNION
                   {x | x IN t /\ r < abs(f x)} /\
                   {x:A | x IN s UNION t /\ r < abs(f x)} IN measure_finite m /\
                   {x:A | x IN s UNION t /\ r < abs(f x)} IN measure_sets m`
    (LABEL_TAC "U") THENL
     [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (b ==> c) ==> a /\ b /\ c`) THEN
      REPEAT CONJ_TAC THENL
       [SET_TAC[];
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC MEASURE_FINITE_UNION THEN
        ASM_SIMP_TAC[];
        MESON_TAC[MEASURE_FINITE_SUBSET_SETS; SUBSET]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `u:real^1->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `{x:A | x IN s UNION t /\ lift(f x) IN u} =
                    {x | x IN s /\ lift(f x) IN u} UNION
                    {x | x IN t /\ lift(f x) IN u}` SUBST1_TAC THENL
       [SET_TAC[]; MATCH_MP_TAC MEASURE_SETS_UNION THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_INTEGRABLE_DECREASING_POS_BOUND THEN
      EXISTS_TAC `\r:real. measure_value m {x:A | x IN s /\ r < abs(f x)} +
                           measure_value m {x:A | x IN t /\ r < abs(f x)}` THEN
      BETA_TAC THEN REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `&0 < (b:real)` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        USE_THEN "U" (fun th -> MP_TAC(MP (SPEC `b:real` th)
          (ASSUME `&0 < (b:real)`))) THEN
        DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
        USE_THEN "U" (fun th -> MP_TAC(MP (SPEC `a:real` th)
          (ASSUME `&0 < (a:real)`))) THEN
        DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
        MATCH_MP_TAC MEASURE_VALUE_MONO THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        X_GEN_TAC `r:real` THEN DISCH_TAC THEN REWRITE_TAC[MEASURE_VALUE_POS]
            THEN
        USE_THEN "U" (fun th -> MP_TAC(MP (SPEC `r:real` th)
          (ASSUME `&0 < (r:real)`))) THEN
        DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
        MATCH_MP_TAC MEASURE_VALUE_SUBADDITIVE THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC REAL_INTEGRABLE_ADD THEN ASM_REWRITE_TAC[]]]) in
  let rsunions_l = prove
   (`!(m:A measure_space) (c:(A->bool)->bool) (f:A->real).
       FINITE c /\
       (!s. s IN c ==> s IN measure_sets m /\
                       measure_real_integrable (restrict_measure m s) f)
       ==> UNIONS c IN measure_sets m /\
           measure_real_integrable (restrict_measure m (UNIONS c)) f`,
    GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[UNIONS_0; MEASURE_SETS_EMPTY] THEN
      REWRITE_TAC[measure_real_integrable; measure_measurable] THEN
      SIMP_TAC[RESTRICT_MEASURE; MEASURE_SETS_EMPTY; NOT_IN_EMPTY; IN_ELIM_THM;
               EMPTY_GSPEC; MEASURE_FINITE_EMPTY; EMPTY_SUBSET;
               MEASURE_VALUE_EMPTY; REAL_INTEGRABLE_0];
      MAP_EVERY X_GEN_TAC [`s:A->bool`; `c:(A->bool)->bool`] THEN
      REWRITE_TAC[UNIONS_INSERT; FORALL_IN_INSERT] THEN STRIP_TAC THEN
      X_GEN_TAC `f:A->real` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `f:A->real`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[MEASURE_SETS_UNION];
        MATCH_MP_TAC rsunion_l THEN ASM_REWRITE_TAC[]]]) in
  let ltim_l = prove
   (`!(G:A group) (m:A measure_space) (a:A) (X:A->bool).
       left_invariant_measure G m /\ a IN group_carrier G /\ X IN measure_sets m
       ==> IMAGE (group_mul G a) X IN measure_sets m /\
           {x | x IN group_carrier G /\ group_mul G a x IN X} IN measure_sets
               m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ASSUME `left_invariant_measure G (m:A measure_space)`) THEN
    REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!b:A. b IN group_carrier G
            ==> {x | x IN group_carrier G /\ group_mul G b x IN X} IN
                measure_sets m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                     `group_mul G (b:A)`; `X:A->bool`] pre39_l) THEN
      ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(X:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `X:A->bool`]
        MEASURE_SETS_SUBSET_CARRIER) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (group_mul G a) X =
      {x:A | x IN group_carrier G /\ group_mul G (group_inv G a) x IN X}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                     GROUP_INV];
        STRIP_TAC THEN EXISTS_TAC `group_mul G (group_inv G a) (y:A)` THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID;
                     GROUP_INV]];
      ASM_SIMP_TAC[GROUP_INV]]) in
  let fdin_l = prove
   (`!(G:A group) (m:A measure_space) (gam:A->bool) (S:A->bool)
     (s:A->bool) (E:A->bool).
     left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
     S IN measure_sets m /\
     (!z x. z IN gam /\ x IN S ==> group_mul G z x IN S) /\
     fundamental_domain gam (group_mul G) (restrict_measure m S) s /\
     E IN measure_sets m /\
     (!x. x IN s ==> ?z. z IN gam /\ group_mul G z x IN E)
     ==> ?t. t SUBSET E INTER S /\
             fundamental_domain gam (group_mul G) (restrict_measure m S) t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `S:A->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ASSUME `fundamental_domain gam (group_mul G) (restrict_measure m S)
                     (s:A->bool)`) THEN
    REWRITE_TAC[fundamental_domain] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(S:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; left_invariant_measure];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN s ==> x IN group_carrier G /\ x IN S`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(s:A->bool) SUBSET S` THEN
      UNDISCH_TAC `(S:A->bool) SUBSET group_carrier G` THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ASSUME `(gam:A->bool) subgroup_of G`) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `gam:A->bool` COUNTABLE_AS_IMAGE) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `group_id G:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:num->A` (fun th ->
      SUBGOAL_THEN `(!i. (R:num->A) i IN gam) /\
                    (!z. z IN gam ==> ?i. (R:num->A) i = z)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[th; IN_IMAGE; IN_UNIV] THEN MESON_TAC[]; ALL_TAC])) THEN
    SUBGOAL_THEN `!i. (R:num->A) i IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ABBREV_TAC `si = \i. {x:A | x IN s /\ group_mul G ((R:num->A) i) x IN E /\
                               !j. j < i ==> ~(group_mul G (R j) x IN E)}` THEN
    SUBGOAL_THEN `!i x. x IN (si:num->A->bool) i <=>
          x IN s /\ group_mul G ((R:num->A) i) x IN E /\
          !j. j < i ==> ~(group_mul G (R j) x IN E)` ASSUME_TAC THENL
     [EXPAND_TAC "si" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. (si:num->A->bool) i IN measure_sets m` ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN
      SUBGOAL_THEN
       `(si:num->A->bool) i =
        (s INTER {x | x IN group_carrier G /\ group_mul G ((R:num->A) i) x IN
            E})
        DIFF UNIONS (IMAGE (\j. {x | x IN group_carrier G /\
                                     group_mul G ((R:num->A) j) x IN E})
                           {j | j < i})`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_DIFF; IN_UNIONS; EXISTS_IN_IMAGE;
                    IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
        ASM_CASES_TAC `(x:A) IN s` THEN ASM_SIMP_TAC[] THEN MESON_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_SETS_DIFF THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_SIMP_TAC[ltim_l];
        MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
        SIMP_TAC[COUNTABLE_IMAGE; FINITE_IMP_COUNTABLE; FINITE_NUMSEG_LT] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[ltim_l]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. IMAGE (group_mul G ((R:num->A) i)) (si i) IN measure_sets m /\
          IMAGE (group_mul G (R i)) (si i) SUBSET E INTER S`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN ASM_SIMP_TAC[ltim_l] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `UNIONS {IMAGE (group_mul G ((R:num->A) i)) (si i) | i IN (:num)}` THEN
    SUBGOAL_THEN
     `UNIONS {IMAGE (group_mul G ((R:num->A) i)) (si i) | i IN (:num)}
        SUBSET E INTER S /\
      UNIONS {IMAGE (group_mul G ((R:num->A) i)) (si i) | i IN (:num)}
        SUBSET S /\
      UNIONS {IMAGE (group_mul G ((R:num->A) i)) (si i) | i IN (:num)}
        IN measure_sets m`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN
        ASM_SMT_TAC[SUBSET_INTER];
        MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
        REWRITE_TAC[SIMPLE_IMAGE; SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
        ASM_SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x:A. ?z. z IN gam /\ group_mul G z x IN s` THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(z:A) IN group_carrier G /\ (x:A) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      MP_TAC(fst(EQ_IMP_RULE(ISPEC
        `\k. group_mul G ((R:num->A) k) (group_mul G z x) IN E` num_WOP))) THEN
      BETA_TAC THEN ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `group_mul G ((R:num->A) i) z` THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_UNIV] THEN
      EXISTS_TAC `i:num` THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`z:A`; `w:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G /\ (w:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j u v. u IN (si:num->A->bool) i /\ v IN si j /\
        group_mul G z (group_mul G ((R:num->A) i) u) =
        group_mul G w (group_mul G (R j) v) /\
        group_mul G z (R i) = group_mul G w (R j) ==> F`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `u:A`; `v:A`] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(u:A) IN group_carrier G /\ (v:A) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `u:A = v` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `group_mul G z (group_mul G ((R:num->A) i) u) =
                     group_mul G w (group_mul G (R j) v)` THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LCANCEL; GROUP_MUL];
        ALL_TAC] THEN
      ASM_CASES_TAC `i:num = j` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        UNDISCH_TAC `group_mul G z ((R:num->A) j) = group_mul G w (R j)` THEN
        ASM_SIMP_TAC[GROUP_MUL_RCANCEL];
        FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
          (ARITH_RULE `~(i:num = j) ==> i < j \/ j < i`)) THEN
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y i j u v. u IN (si:num->A->bool) i /\ v IN si j /\
        y = group_mul G z (group_mul G ((R:num->A) i) u) /\
        y = group_mul G w (group_mul G (R j) v)
        ==> y IN (if group_mul G z (R i) = group_mul G w (R j) then {}
                  else IMAGE (group_mul G (group_mul G z (R i))) s INTER
                       IMAGE (group_mul G (group_mul G w (R j))) s)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(u:A) IN s /\ (v:A) IN s /\ u IN group_carrier G /\
                    v IN group_carrier G` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_INTER; IN_IMAGE] THEN CONJ_TAC THENL
       [EXISTS_TAC `u:A`; EXISTS_TAC `v:A`] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `UNIONS {UNIONS {(if group_mul G z ((R:num->A) i) = group_mul G w (R j)
                       then {}
                       else IMAGE (group_mul G (group_mul G z (R i))) s INTER
                            IMAGE (group_mul G (group_mul G w (R j))) s) |
                      j IN (:num)} | i IN (:num)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `i:num` THEN
      MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `j:num` THEN
      COND_CASES_TAC THEN REWRITE_TAC[MEASURE_NULL_EMPTY] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_UNIONS; EXISTS_IN_GSPEC;
                  IN_UNIV] THEN
      ASM_SMT_TAC[]]) in
  let cvtr_l = prove
   (`!(G:A group) (m:A measure_space) (gam:A->bool) (S:A->bool)
     (s:A->bool) (E:A->bool) (f:A->real).
     left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
     S IN measure_sets m /\
     (!z x. z IN gam /\ x IN S ==> group_mul G z x IN S) /\
     fundamental_domain gam (group_mul G) (restrict_measure m S) s /\
     E IN measure_sets m /\
     (!x. x IN s ==> ?z. z IN gam /\ group_mul G z x IN E) /\
     measure_measurable (restrict_measure m S) (lift o f) /\
     (!z x. z IN gam /\ x IN S ==> f(group_mul G z x) = f x) /\
     measure_real_integrable (restrict_measure m E) f
     ==> measure_real_integrable (restrict_measure m s) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `gam:A->bool`;
                   `S:A->bool`; `s:A->bool`; `E:A->bool`] fdin_l) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ASSUME `left_invariant_measure G (m:A measure_space)`) THEN
    REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC THEN
    MP_TAC(ASSUME `(gam:A->bool) subgroup_of G`) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(S:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `s IN measure_sets m /\ (s:A->bool) SUBSET S /\
      t IN measure_sets m /\ (t:A->bool) SUBSET S`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                       (restrict_measure m S) (s:A->bool)`) THEN
      MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                       (restrict_measure m S) (t:A->bool)`) THEN
      REWRITE_TAC[fundamental_domain] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_action (subgroup_generated G gam) (S:A->bool) (group_mul G)`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_action] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[SUBGROUP_GENERATED] THEN
      REPEAT STRIP_TAC THEN
      ASM_SMT_TAC[SUBSET; GROUP_MUL_LID; GROUP_MUL_ASSOC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated G (gam:A->bool)`; `group_mul(G:A group)`;
       `restrict_measure m (S:A->bool)`; `s:A->bool`; `t:A->bool`;
       `f:A->real`] fdr39_l) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RESTRICT_MEASURE;
                 rr39_l] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                     `group_mul G (z:A)`; `S:A->bool`] pfr39_l) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A` THEN EQ_TAC THENL [ASM_SMT_TAC[SUBSET]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `x = group_mul G (group_inv G z) (group_mul G z (x:A))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                     GROUP_INV];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC rsmono_l THEN EXISTS_TAC `E:A->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET_INTER]) in
  let mtr_l = prove
   (`!(G:A group) (m:A measure_space) (D:A->bool) (S:A->bool)
       (idx:B->bool) (tr:B->A) (c:B->complex) (ff:A->complex).
       left_invariant_measure G m /\ D IN measure_sets m /\
       S IN measure_sets m /\ measure_measurable (restrict_measure m D) ff /\
       COUNTABLE idx /\ (!i. i IN idx ==> tr i IN group_carrier G) /\
       (!i x. i IN idx /\ x IN group_carrier G
              ==> ff x = c i * ff(group_mul G (tr i) x)) /\
       (!x. x IN S ==> ?i. i IN idx /\ group_mul G (tr i) x IN D)
       ==> measure_measurable (restrict_measure m S) ff`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(S:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; left_invariant_measure];
      ALL_TAC] THEN
    UNDISCH_TAC `measure_measurable (restrict_measure m D) (ff:A->complex)` THEN
    ASM_SIMP_TAC[measure_measurable; RESTRICT_MEASURE; IN_ELIM_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `u:complex->bool` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    SUBGOAL_THEN
     `{x | x IN S /\ (ff:A->complex) x IN u} =
      UNIONS {S INTER {x | x IN group_carrier G /\ group_mul G ((tr:B->A) i) x
          IN
                         {y | y IN D /\ c i * ff y IN u}} | i IN idx}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_GSPEC; IN_INTER;
                  IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN EQ_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ASM_SMT_TAC[SUBSET]];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
    ASM_SIMP_TAC[SIMPLE_IMAGE; COUNTABLE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `i:B` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `{y | y IN D /\ (c:B->complex) i * (ff:A->complex) y IN u}
                  IN measure_sets m` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `{w:complex | (c:B->complex) i * w IN u}`)
         THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `w:complex` THEN MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN
        REWRITE_TAC[CONTINUOUS_CONST; CONTINUOUS_AT_ID];
        SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ltim_l]) in
  let itr_l = prove
   (`!(G:A group) (m:A measure_space) (D:A->bool) (a:A) (b:real) (ff:A->real).
       left_invariant_measure G m /\ a IN group_carrier G /\
       D IN measure_sets m /\
       measure_real_integrable (restrict_measure m D) ff /\
       (!x. x IN group_carrier G ==> ff x = b * ff(group_mul G a x))
       ==> {x | x IN group_carrier G /\ group_mul G a x IN D} IN measure_sets
           m /\
           measure_real_integrable
            (restrict_measure m
               {x | x IN group_carrier G /\ group_mul G a x IN D}) ff`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `{x | x IN group_carrier G /\ group_mul G a x IN D} IN
                  measure_sets (m:A measure_space)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ltim_l]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `D:A->bool`;
       `{x | x IN group_carrier G /\ group_mul G a x IN (D:A->bool)}`;
       `ff:A->real`] ltr39_l) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o SPEC `b:real` o
      MATCH_MP MEASURE_REAL_INTEGRAL_LMUL) THEN BETA_TAC THEN
    MP_TAC(ISPECL
      [`restrict_measure m
          {x | x IN group_carrier G /\ group_mul G a x IN (D:A->bool)}`;
       `\x. b * (ff:A->real)(group_mul G (a:A) x)`; `ff:A->real`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`;
        `{x | x IN group_carrier G /\ group_mul G a x IN (D:A->bool)}`]
        RESTRICT_MEASURE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN BETA_TAC THEN
      ASM_MESON_TAC[];
      SMT_TAC[]]) in
  let core33_l = prove
   (`!(G:A group) (m:A measure_space) (gam:A->bool) (S:A->bool) (s:A->bool)
       (D:A->bool) (n:C->bool) (sc:C->A) (ch:C->complex) (ph:A->complex).
       left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
       S IN measure_sets m /\
       (!z x. z IN gam /\ x IN S ==> group_mul G z x IN S) /\
       fundamental_domain gam (group_mul G) (restrict_measure m S) s /\
       D IN measure_sets m /\ FINITE n /\
       (!z. z IN n ==> sc z IN group_carrier G) /\
       (!z x. z IN n /\ x IN group_carrier G
              ==> ch z * ph(group_mul G (sc z) x) = ph x) /\
       (!q x. q IN gam /\ x IN group_carrier G ==> ph(group_mul G q x) = ph x)
           /\
       (!x. x IN S ==> ?q z. q IN gam /\ z IN n /\
                             group_mul G (sc z) (group_mul G q x) IN D) /\
       measure_measurable (restrict_measure m D) ph /\
       measure_real_integrable (restrict_measure m D) (\x. norm(ph x) pow 2)
       ==> measure_measurable (restrict_measure m s) ph /\
           measure_real_integrable (restrict_measure m s)
             (\x. norm(ph x) pow 2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ASSUME `(gam:A->bool) subgroup_of G`) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(S:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; left_invariant_measure];
      ALL_TAC] THEN
    SUBGOAL_THEN `(!q:A. q IN gam ==> q IN group_carrier G) /\
                  (!x:A. x IN S ==> x IN group_carrier G)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `S:A->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `s IN measure_sets m /\ (s:A->bool) SUBSET S`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                       (restrict_measure m S) (s:A->bool)`) THEN
      REWRITE_TAC[fundamental_domain] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable (restrict_measure m S) (ph:A->complex)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(INST_TYPE [`:A#C`,`:B`] mtr_l) THEN
      MAP_EVERY EXISTS_TAC
       [`G:A group`; `D:A->bool`; `(gam:A->bool) CROSS (n:C->bool)`;
        `\p:A#C. group_mul G ((sc:C->A)(SND p)) (FST p)`;
        `\p:A#C. (ch:C->complex)(SND p)`] THEN
      REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS; FST; SND] THEN
      ASM_SIMP_TAC[COUNTABLE_CROSS; FINITE_IMP_COUNTABLE; GROUP_MUL] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `D:A->bool`)) (concl th) &&
          can (find_term ((=) `(sc:C->A)`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `q:A` (X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC))
            THEN
        MAP_EVERY EXISTS_TAC [`q:A`; `z:C`] THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable (restrict_measure m s) (ph:A->complex)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`restrict_measure m (S:A->bool)`; `s:A->bool`;
                     `ph:A->complex`] mres39_l) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; rr39_l];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
       `{{x | x IN group_carrier G /\ group_mul G ((sc:C->A) z) x IN D} |
         z IN n}`;
       `\x:A. norm((ph:A->complex) x) pow 2`] rsunions_l) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:C` THEN DISCH_TAC THEN
      MATCH_MP_TAC itr_l THEN EXISTS_TAC `norm((ch:C->complex) z) pow 2` THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(ph:A->complex) x = ch(z:C) * ph(group_mul G (sc z) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL]];
      STRIP_TAC] THEN
    MATCH_MP_TAC cvtr_l THEN
    MAP_EVERY EXISTS_TAC
     [`G:A group`; `gam:A->bool`; `S:A->bool`;
      `UNIONS {{x | x IN group_carrier G /\ group_mul G ((sc:C->A) z) x IN D} |
               z IN n}`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `D:A->bool`)) (concl th) &&
        can (find_term ((=) `(sc:C->A)`)) (concl th))) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:A` (X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC))
          THEN
      EXISTS_TAC `q:A` THEN
      ASM_REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_ELIM_THM] THEN
      EXISTS_TAC `z:C` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[];
      SUBGOAL_THEN `lift o (\x:A. norm((ph:A->complex) x) pow 2) =
                    (\w. lift(norm w pow 2)) o ph` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      MATCH_MP_TAC CONTINUOUS_LIFT_POW THEN
      REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_AT_LIFT_NORM];
      MAP_EVERY X_GEN_TAC [`q:A`; `x:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[]]) in
  let rtim_l = prove
   (`!(G:A group) (m:A measure_space) (a:A) (X:A->bool).
       right_invariant_measure G m /\ a IN group_carrier G /\
       X IN measure_sets m
       ==> IMAGE (\x. group_mul G x a) X IN measure_sets m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ASSUME `right_invariant_measure G (m:A measure_space)`) THEN
    REWRITE_TAC[right_invariant_measure] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(X:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
       `\x. group_mul G x (group_inv G (a:A))`; `X:A->bool`] pre39_l) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    MATCH_MP_TAC(MESON[] `(s:A->bool) = t ==> s IN (u:(A->bool)->bool) ==> t
        IN u`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `group_mul (G:A group) (y:A) (group_inv G
         (a:A))` THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID]]) in
  let dsm_l = prove
   (`!(k:A ring) (c:real) (u:real) (d1:real) (d2:real) t.
       number_field k /\ &0 < c /\ &0 < d1 /\ FINITE t /\
       t SUBSET group_carrier(general_linear_group(adele_ring k))
       ==> siegel_union k t c u d1 d2 IN
           measure_sets (@m. haar_measure (general_linear_group(adele_ring k))
             (general_linear_topology (adele_ring k) (adele_topology k)) m)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `H = @m. haar_measure (general_linear_group(adele_ring (k:A
        ring)):
      ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
             (general_linear_topology (adele_ring k) (adele_topology k)) m` THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
             (general_linear_topology (adele_ring k) (adele_topology k)) H`
    ASSUME_TAC THENL
     [EXPAND_TAC "H" THEN CONV_TAC SELECT_CONV THEN
      MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[siegel_union] THEN MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
    ASM_SIMP_TAC[SIMPLE_IMAGE; COUNTABLE_IMAGE; FINITE_IMP_COUNTABLE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC rtim_l THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ADELE_GL2_HAAR_RIGHT_INVARIANT THEN ASM_REWRITE_TAC[];
      ASM SET_TAC[];
      MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN
      MATCH_MP_TAC CENTRE_CUT_SIEGEL_SET_HAAR_FINITE THEN ASM_REWRITE_TAC[]]) in
  let cen33_l = prove
   (`!(r:A ring) (xi:A->complex) (ph:A^N^N->complex) (z:A) (x:A^N^N).
       ring_unit r z /\ x IN group_carrier(general_linear_group r) /\
       (!a g. ring_unit r a /\ g IN group_carrier(general_linear_group r)
              ==> ph(ring_matrix_mul r (ring_matrix_scalar r a) g) = xi a * ph
                  g)
       ==> ring_matrix_scalar r (ring_inv r z) IN
             group_carrier(general_linear_group r:(A^N^N)group) /\
           xi z * ph(ring_matrix_mul r (ring_matrix_scalar r (ring_inv r z))
               x) =
           ph x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `z IN ring_carrier r /\ ring_unit r (ring_inv r z) /\
                  ring_inv r z IN ring_carrier (r:A ring)` STRIP_ASSUME_TAC
                      THENL
     [ASM_SMT_TAC[ring_unit; RING_UNIT_INV; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_scalar r z IN
        group_carrier(general_linear_group r:(A^N^N)group) /\
      ring_matrix_scalar r (ring_inv r z) IN
        group_carrier(general_linear_group r:(A^N^N)group)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (r:A ring) (ring_matrix_scalar r z)
        (ring_matrix_mul r (ring_matrix_scalar r (ring_inv r z)) x) =
      (x:A^N^N)`
    MP_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
         THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
      REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_MUL_RINV;
          RING_MATRIX_SCALAR_1] THEN
      REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
          THEN
      ASM_SIMP_TAC[GROUP_MUL_LID];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
      GENERAL_LINEAR_GROUP)))]) in
  prove(`
   !(k:A ring) (c:real) (u:real) (d1:real) (d2:real) t (alpha:real)
       (beta:real) s xi f.
    number_field k /\ &0 < c /\ &0 < d1 /\ FINITE t /\ t SUBSET
        group_carrier(general_linear_group(adele_ring k)) /\
    (d1:real) < d2 /\ covers_mod_centre k (siegel_union k t c u d1 d2) /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
        xi /\ &0 < alpha /\
    s SUBSET det_norm_slab k alpha beta /\
    fundamental_domain
      (IMAGE (ring_matrix_map (adele_map k))
             (group_carrier(general_linear_group k:(A^2^2)group)))
      (\a g. ring_matrix_mul (adele_ring k) a g)
      (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
           (general_linear_topology (adele_ring k) (adele_topology k)) m)
               (det_norm_slab k alpha beta)) s /\
    automorphic_function k (@m. haar_measure (general_linear_group(adele_ring
        k))
           (general_linear_topology (adele_ring k) (adele_topology k)) m)
               (siegel_union k t c u d1 d2) {x | ring_unit (adele_ring k) x}
               xi f
    ==> automorphic_function k (@m. haar_measure
        (general_linear_group(adele_ring k))
           (general_linear_topology (adele_ring k) (adele_topology k)) m) s {x
               | ring_unit (adele_ring k) x} xi f`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[automorphic_function; lp2c_l; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `haar_measure (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       (general_linear_topology (adele_ring k) (adele_topology k))
       (@m. haar_measure (general_linear_group(adele_ring k):
         ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
         (general_linear_topology (adele_ring k) (adele_topology k)) m)`
    ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. q IN group_carrier(general_linear_group k:(A^2^2)group)
          ==> ring_matrix_map (adele_map k) q IN group_carrier
              (general_linear_group(adele_ring (k:A ring)):
               ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP (INST_TYPE [`:2`,`:N`]
        GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\a g. ring_matrix_mul (adele_ring k) a g):
       (((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->(((A->complex)->
           complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
      ring_matrix_mul (adele_ring (k:A ring))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:real`; `u:real`; `d1:real`; `d2:real`;
                   `t:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `alpha:real`; `beta:real`]
      cov33_l) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool`
           STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
      `@m. haar_measure (general_linear_group(adele_ring (k:A ring)):
         ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
         (general_linear_topology (adele_ring k) (adele_topology k)) m`;
      `IMAGE (ring_matrix_map (adele_map k))
             (group_carrier(general_linear_group k:(A^2^2)group))`;
      `det_norm_slab (k:A ring) alpha beta`; `s:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `siegel_union (k:A ring) t c u d1 d2`; `n:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool`;
      `\z:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)). ring_matrix_scalar
           (adele_ring k)
         (ring_inv (adele_ring (k:A ring)) z):(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `xi:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex`;
           `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
           core33_l) THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[haar_measure];
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `general_linear_group k:(A^2^2)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
                   CARRIER_SUBGROUP_OF];
      MATCH_MP_TAC COUNTABLE_IMAGE THEN ASM_SIMP_TAC[sv_countable_gl2];
      MATCH_MP_TAC slab_sets_l THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN
      X_GEN_TAC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[nd39_l; IDELE_NORM_DET_GLOBAL_POINTS; REAL_MUL_LID] THEN
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
      THEN ASM_SIMP_TAC[GROUP_MUL];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[dsm_l];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR; RING_UNIT_INV];
      MAP_EVERY X_GEN_TAC [`z:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
           `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
           THEN
      MP_TAC(ISPECL [`adele_ring(k:A ring)`; `xi:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex`;
        `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
           `z:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
           `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] cen33_l) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
           THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
           ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:A^2^2`
        (X_CHOOSE_THEN `z:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` STRIP_ASSUME_TAC))
           THEN
      EXISTS_TAC `ring_matrix_map (adele_map k)
          (q:A^2^2):(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      EXISTS_TAC `z:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
           ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]);;
