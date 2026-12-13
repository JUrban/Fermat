(* ========================================================================= *)
(* The congruence relation after reduction: lemmas.                          *)
(*                                                                           *)
(* Two homomorphisms from the divisors of a curve with divisible Pic0 into   *)
(* a free abelian group, which agree on a set of divisors that generates     *)
(* the principal divisors, agree on all divisors of degree 0                 *)
(* (CURVE_DIVISOR_HOMS_EQ_OF_AGREE): their difference kills the principal    *)
(* divisors, a divisor d of degree 0 is n e modulo principal divisors for    *)
(* every n, so every coefficient of the difference at d is divisible by      *)
(* every n.                                                                  *)
(* ========================================================================= *)

let mg_red_hecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_red_norm.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/qexpresfield_int.ml";;
type_invention_error := false;;
needs "FLT/qexpresfield_gauss.ml";;
type_invention_error := false;;
needs "FLT/mg_ffk_gaussrp.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_red_span.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ops_diamond.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_red_diaratio.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_red_diainv.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/modcurve_charlplace.ml";;
type_invention_error := false;;
needs "FLT/ecssjperfect.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/xhdrdiamondfrob.ml";;
type_invention_error := false;;
needs "FLT/mg_dia_sep.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/mf_frickedenom.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
needs "Multivariate/poisson_summation.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "Multivariate/qseries.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_theta2.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "Modular/modular_group.ml";;
type_invention_error := false;;
needs "Multivariate/periodic_holomorphic.ml";;
type_invention_error := false;;
needs "Modular/modular_forms.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/mellin.ml";;
type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
type_invention_error := false;;
needs "Modular/eisenstein.ml";;
type_invention_error := false;;
needs "Modular/discriminant.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
needs "Library/dedekind_sums.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "Modular/eta.ml";;
type_invention_error := false;;
needs "FLT/modcurve_siegelfun.ml";;
type_invention_error := false;;
needs "FLT/mg_siegel.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mg_siegel_qexp.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
needs "FLT/mf_siegelunit_bernoulli.ml";;
type_invention_error := false;;
needs "FLT/mf_siegelunit_exponent.ml";;
type_invention_error := false;;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
needs "FLT/mf_eisbernoulli.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mg_siegel_forms.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_qorder.ml";;
type_invention_error := false;;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
needs "FLT/mf_peakedaux.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mg_qexp_cusps.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/xhbasechange.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_x0full.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_dia_modl.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_red_gen.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_lambdacoeffred.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenconj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigendesc.ml";;
type_invention_error := true;;

let mg_red_hecke_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemma.                                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_HOMS_EQ_OF_AGREE = prove
 (`!k l (h:A->B) (q:C->bool) (f1:(B->bool)frag->C frag) f2 s.
        field l /\
        curve_principal_divisors (k,l) h SUBSET
        group_carrier (subgroup_generated (free_abelian_group {w | curve_place
            (k,l) (h:A->B) w}) s) /\
        group_homomorphism (free_abelian_group {w | curve_place (k,l) (h:A->B)
            w},free_abelian_group q) f1 /\
        group_homomorphism (free_abelian_group {w | curve_place (k,l) (h:A->B)
            w},free_abelian_group q) f2 /\
        (!d. d IN group_carrier (free_abelian_group {w | curve_place (k,l)
            (h:A->B) w}) /\ d IN s ==> f1 d = f2 d) /\
        (!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h)
               ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                       group_pow (curve_pic0 (k,l) h) y n = x)
        ==> !d. d IN group_carrier (free_abelian_group {w | curve_place (k,l)
            (h:A->B) w}) /\
                curve_divisor_degree (k,l) h d = &0
                ==> f1 d = f2 d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW (ASSUME
   `group_homomorphism (free_abelian_group {w | curve_place (k,l) (h:A->B)
       w},free_abelian_group (q:C->bool)) (f1:(B->bool)frag->C frag)`)) THEN
  MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW (ASSUME
   `group_homomorphism (free_abelian_group {w | curve_place (k,l) (h:A->B)
       w},free_abelian_group (q:C->bool)) (f2:(B->bool)frag->C frag)`)) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP_POW] THEN DISCH_TAC THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; CONJUNCT2 FREE_ABELIAN_GROUP] o
    GEN_REWRITE_RULE I [group_homomorphism])) THEN
  SUBGOAL_THEN
   `!d. d IN curve_principal_divisors (k,l) (h:A->B) ==> (f1:(B->bool)frag->C
       frag) d = f2 d`
  (LABEL_TAC "prin") THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    MATCH_MP_TAC(MESON[]
     `(!x:A. Q x ==> R x) ==> (!x. P x ==> Q x) ==> (!x. P x ==> R x)`) THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT_STRONG THEN
    ASM_SIMP_TAC[CONJUNCT2 FREE_ABELIAN_GROUP];
    ALL_TAC] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
  REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN X_GEN_TAC `c:C` THEN
  ONCE_REWRITE_TAC[GSYM INT_SUB_0] THEN
  MATCH_MP_TAC INT_EQ_0_OF_ALL_NUM_DIVIDES THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`n:num`;
    `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      (curve_principal_divisors (k,l) h INTER
       {e | curve_divisor_degree (k,l) h e = &0}) d`]) THEN
  ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(B->bool)frag->bool` MP_TAC) THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `e:(B->bool)frag` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "yeq")) MP_TAC) THEN
  USE_THEN "yeq" SUBST1_TAC THEN
  ASM_SIMP_TAC[CURVE_PIC0_POW_COSET] THEN
  SUBGOAL_THEN
   `frag_cmul (&n) e IN group_carrier(free_abelian_group {w | curve_place (k,l)
       (h:A->B) w}) /\
    frag_neg d IN group_carrier(free_abelian_group {w | curve_place (k,l)
        (h:A->B) w})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
         `e:(B->bool)frag`; `n:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_POW];
      MP_TAC(ISPECL [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
          `d:(B->bool)frag`] GROUP_INV) THEN
      ASM_REWRITE_TAC[CONJUNCT2 FREE_ABELIAN_GROUP]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ; CURVE_PIC0_SUBGROUP] THEN
  REWRITE_TAC[group_div; CONJUNCT2 FREE_ABELIAN_GROUP; IN_INTER] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> USE_THEN "prin" (MP_TAC o C MATCH_MP th)) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x:C frag. dest_frag x c`) THEN
  REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_NEG; DEST_FRAG_CMUL] THEN
  DISCH_TAC THEN REWRITE_TAC[int_divides] THEN
  EXISTS_TAC
   `dest_frag ((f1:(B->bool)frag->C frag) e) c - dest_frag
       ((f2:(B->bool)frag->C frag) e) c` THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The q-twist by a unit c of v whose class in the residue field is 1 does   *)
(* not change the reduction of a series with coefficients in v.              *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_QTWIST_ONE_UNIT = prove
 (`!(k:B ring) v m c (u:((1->num)->B)#((1->num)->B)->bool).
        field k /\ valuation_subring k v /\ maximal_ideal (subring_generated
            (k:B ring) v) m /\
        c IN v /\ ring_inv k c IN v /\ ~(c = ring_0 k) /\
        ring_coset (subring_generated (k:B ring) v) m c = ring_1 (quotient_ring
            (subring_generated (k:B ring) v) m) /\ u IN laurent_integral_coeffs
            (k:B ring) v
        ==> laurent_qtwist k c u IN laurent_integral_coeffs (k:B ring) v /\
            laurent_coeffmap (k:B ring,quotient_ring (subring_generated k v) m)
                (ring_coset (subring_generated k v) m) (laurent_qtwist k c u) =
                laurent_coeffmap (k:B ring,quotient_ring (subring_generated k
                v) m) (ring_coset (subring_generated k v) m) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated (k:B ring) v) = v` ASSUME_TAC
      THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (k:B ring) v) m` ASSUME_TAC THENL
   [UNDISCH_TAC `maximal_ideal (subring_generated (k:B ring) v) m` THEN
    SIMP_TAC[maximal_ideal; proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated (k:B ring) v) m)`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated (k:B ring) v,quotient_ring
      (subring_generated (k:B ring) v) m) (ring_coset (subring_generated (k:B
      ring) v) m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated (k:B ring) v) m (ring_1 k) = ring_1
       (quotient_ring (subring_generated (k:B ring) v) m) /\
    (!a. a IN v ==> ring_coset (subring_generated (k:B ring) v) m a IN
        ring_carrier (quotient_ring (subring_generated (k:B ring) v) m))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(subring_generated (k:B ring) v,quotient_ring
         (subring_generated (k:B ring) v) m) (ring_coset (subring_generated
         (k:B ring) v) m)`)) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated (k:B ring) v` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coset (subring_generated (k:B ring) v) m (ring_inv k c) =
      ring_1 (quotient_ring (subring_generated (k:B ring) v) m)` ASSUME_TAC
      THENL
   [MP_TAC(ISPECL [`c:B`; `ring_inv k (c:B)`]
     (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
         `ring_homomorphism(subring_generated (k:B ring) v,quotient_ring
         (subring_generated (k:B ring) v) m) (ring_coset (subring_generated
         (k:B ring) v) m)`))) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED; FIELD_MUL_RINV; RING_MUL_LID]
    THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. group_zpow (unit_group (k:B ring)) c i IN v /\ ring_coset
       (subring_generated (k:B ring) v) m (group_zpow (unit_group (k:B ring)) c
       i) = ring_1 (quotient_ring (subring_generated (k:B ring) v) m)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[group_zpow; UNIT_GROUP; UNIT_GROUP_POW] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_INV_POW; IN_SUBRING_POW] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
        `ring_homomorphism(subring_generated (k:B ring) v,quotient_ring
        (subring_generated (k:B ring) v) m) (ring_coset (subring_generated (k:B
        ring) v) m)`)) THEN
    REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[RING_POW_ONE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] o
    check (fun th -> free_in `u:((1->num)->B)#((1->num)->B)->bool` (concl th)))
        THEN
  MP_TAC(ISPECL [`k:B ring`; `c:B`; `u:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_COEFF_QTWIST) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `laurent_qtwist k c (u:((1->num)->B)#((1->num)->B)->bool) IN
      laurent_integral_coeffs (k:B ring) v` ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:((1->num)->B)#((1->num)->B)->bool) IN
      laurent_integral_coeffs (k:B ring) v` ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_UNIQUE THEN
  EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:B ring`; `quotient_ring (subring_generated (k:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (k:B ring) v) m`;
      `u:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:int` THEN
  MP_TAC(ISPECL [`group_zpow (unit_group (k:B ring)) c i`; `laurent_coeff k i
      (u:((1->num)->B)#((1->num)->B)->bool)`]
   (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME `ring_homomorphism(subring_generated
       (k:B ring) v,quotient_ring (subring_generated (k:B ring) v) m)
       (ring_coset (subring_generated (k:B ring) v) m)`))) THEN
  ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of the norm identity. If nn(q^l) is the product of the      *)
(* twists of u by the powers of an l-th root of unity zeta, times y(q^(l^2)) *)
(* (u, y with coefficients in v, the residue field of characteristic l),     *)
(* then nn has coefficients in v and its reduction is the coefficientwise    *)
(* l-th power of the reduction of u times the reduction of y at q^l: zeta    *)
(* is a unit of v with class 1.                                              *)
(* ------------------------------------------------------------------------- *)

let HECKE_NORM_IDENTITY_REDUCTION = prove
 (`!(k:B ring) v m l1 zeta (y:((1->num)->B)#((1->num)->B)->bool)
     (u:((1->num)->B)#((1->num)->B)->bool)
     (nn:((1->num)->B)#((1->num)->B)->bool).
        field k /\ valuation_subring k v /\ maximal_ideal (subring_generated
            (k:B ring) v) m /\
        prime (SUC l1) /\ ring_char (quotient_ring (subring_generated (k:B
            ring) v) m) = SUC l1 /\
        zeta IN ring_carrier k /\ ring_pow k zeta (SUC l1) = ring_1 k /\
        y IN laurent_integral_coeffs (k:B ring) v /\ u IN
            laurent_integral_coeffs (k:B ring) v /\ nn IN
            ring_carrier(laurent_field (k:B ring)) /\
        laurent_qexpand k (SUC l1) nn =
        ring_mul (laurent_field (k:B ring)) (ring_product (laurent_field (k:B
            ring)) (0..l1) (\b. laurent_qtwist k (ring_pow k zeta b)
            (u:((1->num)->B)#((1->num)->B)->bool))) (laurent_qexpand k (SUC l1)
            (laurent_qexpand k (SUC l1) y))
        ==> nn IN laurent_integral_coeffs (k:B ring) v /\
            laurent_coeffmap (k:B ring,quotient_ring (subring_generated k v) m)
                (ring_coset (subring_generated k v) m) nn =
            ring_mul (laurent_field (quotient_ring (subring_generated (k:B
                ring) v) m))
             (laurent_coeffmap (quotient_ring (subring_generated (k:B ring) v)
                 m,quotient_ring (subring_generated (k:B ring) v) m) (\c.
                 ring_pow (quotient_ring (subring_generated (k:B ring) v) m) c
                 (SUC l1)) (laurent_coeffmap (k:B ring,quotient_ring
                 (subring_generated k v) m) (ring_coset (subring_generated k v)
                 m) u))
             (laurent_qexpand (quotient_ring (subring_generated (k:B ring) v)
                 m) (SUC l1) (laurent_coeffmap (k:B ring,quotient_ring
                 (subring_generated k v) m) (ring_coset (subring_generated k v)
                 m) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `l = SUC l1` THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated (k:B ring) v) = v` ASSUME_TAC
      THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (k:B ring) v) m` ASSUME_TAC THENL
   [UNDISCH_TAC `maximal_ideal (subring_generated (k:B ring) v) m` THEN
    SIMP_TAC[maximal_ideal; proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated (k:B ring) v) m)`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated (k:B ring) v,quotient_ring
      (subring_generated (k:B ring) v) m) (ring_coset (subring_generated (k:B
      ring) v) m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field (k:B ring)) /\ field(laurent_field
      (quotient_ring (subring_generated (k:B ring) v) m))` STRIP_ASSUME_TAC
      THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`] LAURENT_INTEGRAL_COEFFS_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x. x IN laurent_integral_coeffs (k:B ring) v ==> x IN
      ring_carrier(laurent_field (k:B ring))` ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coset (subring_generated (k:B ring) v) m (ring_1 k) =
      ring_1 (quotient_ring (subring_generated (k:B ring) v) m)` ASSUME_TAC
      THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
       `ring_homomorphism(subring_generated (k:B ring) v,quotient_ring
       (subring_generated (k:B ring) v) m) (ring_coset (subring_generated (k:B
       ring) v) m)`)) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k (zeta:B) (ring_pow k zeta l1) = ring_1 k`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_pow k (zeta:B) l = ring_1 k` THEN EXPAND_TAC "l" THEN
    REWRITE_TAC[ring_pow];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(zeta:B = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_mul k (zeta:B) (ring_pow k zeta l1) = ring_1 k` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; RING_0] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (zeta:B) = ring_pow k zeta l1` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `(zeta:B) IN v /\ ring_pow k zeta l1 IN v`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `zeta:B` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `zeta = ring_pow k (ring_pow k (zeta:B) l1) l1`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `zeta:B`] RING_INV_INV) THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
      ASM_SIMP_TAC[RING_INV_POW];
      ASM_SIMP_TAC[IN_SUBRING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coset (subring_generated (k:B ring) v) m zeta = ring_1
      (quotient_ring (subring_generated (k:B ring) v) m)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `quotient_ring (subring_generated (k:B ring) v) m`
       RING_MONOMORPHISM_FROBENIUS) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_1; RING_POW_ONE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
         `subring_generated (k:B ring) v` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`zeta:B`; `l:num`]
       (MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
           `ring_homomorphism(subring_generated (k:B ring) v,quotient_ring
           (subring_generated (k:B ring) v) m) (ring_coset (subring_generated
           (k:B ring) v) m)`))) THEN
      ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. laurent_qtwist k (ring_pow k zeta b)
       (u:((1->num)->B)#((1->num)->B)->bool) IN laurent_integral_coeffs (k:B
       ring) v /\
        laurent_coeffmap (k:B ring,quotient_ring (subring_generated k v) m)
            (ring_coset (subring_generated k v) m) (laurent_qtwist k (ring_pow
            k zeta b) u) = laurent_coeffmap (k:B ring,quotient_ring
            (subring_generated k v) m) (ring_coset (subring_generated k v) m)
            u`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_QTWIST_ONE_UNIT THEN
    ASM_SIMP_TAC[IN_SUBRING_POW; FIELD_POW_EQ_0; RING_INV_POW] THEN
    MP_TAC(ISPECL [`zeta:B`; `b:num`]
     (MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
         `ring_homomorphism(subring_generated (k:B ring) v,quotient_ring
         (subring_generated (k:B ring) v) m) (ring_coset (subring_generated
         (k:B ring) v) m)`))) THEN
    ASM_SIMP_TAC[RING_POW_SUBRING_GENERATED; RING_POW_ONE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `quotient_ring (subring_generated (k:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (k:B ring) v) m`;
      `u:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:B ring`; `quotient_ring (subring_generated (k:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (k:B ring) v) m`;
      `y:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!n. ring_product (laurent_field (k:B ring)) (0..n) (\b. laurent_qtwist k
       (ring_pow k zeta b) (u:((1->num)->B)#((1->num)->B)->bool)) IN
       laurent_integral_coeffs (k:B ring) v /\
        laurent_coeffmap (k:B ring,quotient_ring (subring_generated k v) m)
            (ring_coset (subring_generated k v) m) (ring_product (laurent_field
            (k:B ring)) (0..n) (\b. laurent_qtwist k (ring_pow k zeta b)
            (u:((1->num)->B)#((1->num)->B)->bool))) = ring_pow (laurent_field
            (quotient_ring (subring_generated (k:B ring) v) m))
            (laurent_coeffmap (k:B ring,quotient_ring (subring_generated k v)
            m) (ring_coset (subring_generated k v) m) u) (SUC n)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [SUBGOAL_THEN
       `ring_product (laurent_field (k:B ring)) (0..0) (\b. laurent_qtwist k
           (ring_pow k zeta b) (u:((1->num)->B)#((1->num)->B)->bool)) =
           laurent_qtwist k (ring_pow k zeta 0) u`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_PRODUCT_CLAUSES_NUMSEG] THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_pow] THEN
        ASM_SIMP_TAC[RING_MUL_RID]];
      POP_ASSUM STRIP_ASSUME_TAC THEN
      SUBGOAL_THEN
       `ring_product (laurent_field (k:B ring)) (0..SUC n) (\b. laurent_qtwist
           k (ring_pow k zeta b) (u:((1->num)->B)#((1->num)->B)->bool)) =
        ring_mul (laurent_field (k:B ring)) (ring_product (laurent_field (k:B
            ring)) (0..n) (\b. laurent_qtwist k (ring_pow k zeta b)
            (u:((1->num)->B)#((1->num)->B)->bool))) (laurent_qtwist k (ring_pow
            k zeta (SUC n)) u)`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_PRODUCT_CLAUSES_NUMSEG; LE_0] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:B ring`; `quotient_ring (subring_generated (k:B ring) v) m`;
           `v:B->bool`; `ring_coset (subring_generated (k:B ring) v) m`;
        `ring_product (laurent_field (k:B ring)) (0..n) (\b. laurent_qtwist k
            (ring_pow k zeta b) (u:((1->num)->B)#((1->num)->B)->bool))`;
        `laurent_qtwist k (ring_pow k zeta (SUC n))
            (u:((1->num)->B)#((1->num)->B)->bool)`]
       LAURENT_COEFFMAP_INTEGRAL_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [ring_pow] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k l (laurent_qexpand k l
       (y:((1->num)->B)#((1->num)->B)->bool)) IN laurent_integral_coeffs (k:B
       ring) v /\
    laurent_coeffmap (k:B ring,quotient_ring (subring_generated k v) m)
        (ring_coset (subring_generated k v) m) (laurent_qexpand k l
        (laurent_qexpand k l (y:((1->num)->B)#((1->num)->B)->bool))) =
        laurent_qexpand (quotient_ring (subring_generated (k:B ring) v) m) l
        (laurent_qexpand (quotient_ring (subring_generated (k:B ring) v) m) l
        (laurent_coeffmap (k:B ring,quotient_ring (subring_generated k v) m)
        (ring_coset (subring_generated k v) m) y))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `laurent_qexpand k l (y:((1->num)->B)#((1->num)->B)->bool) IN
       laurent_integral_coeffs (k:B ring) v` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_INTEGRAL_COEFFS]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_INTEGRAL_COEFFS;
                 LAURENT_COEFFMAP_INTEGRAL_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_qexpand k l (nn:((1->num)->B)#((1->num)->B)->bool) IN
      laurent_integral_coeffs (k:B ring) v` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. laurent_coeff k (&l * i) (laurent_qexpand k l
       (nn:((1->num)->B)#((1->num)->B)->bool)) = laurent_coeff k i nn`
  (LABEL_TAC "cf") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `l:num`; `nn:((1->num)->B)#((1->num)->B)->bool`]
        LAURENT_QEXPAND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    SIMP_TAC[INTEGER_RULE `!a b:int. a divides a * b`] THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nn:((1->num)->B)#((1->num)->B)->bool) IN
      laurent_integral_coeffs (k:B ring) v` ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
    USE_THEN "cf" (SUBST1_TAC o SYM o SPEC `i:int`) THEN
    UNDISCH_TAC `laurent_qexpand k l (nn:((1->num)->B)#((1->num)->B)->bool) IN
        laurent_integral_coeffs (k:B ring) v` THEN
    SIMP_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:B ring`; `quotient_ring (subring_generated (k:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (k:B ring) v) m`;
      `nn:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_homomorphism (quotient_ring (subring_generated (k:B ring)
      v) m,quotient_ring (subring_generated (k:B ring) v) m) (\c. ring_pow
      (quotient_ring (subring_generated (k:B ring) v) m) c l)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `quotient_ring (subring_generated (k:B ring) v) m`
       RING_MONOMORPHISM_FROBENIUS) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (quotient_ring (subring_generated (k:B ring) v)
       m,quotient_ring (subring_generated (k:B ring) v) m) (\c. ring_pow
       (quotient_ring (subring_generated (k:B ring) v) m) c l)
       (laurent_coeffmap (k:B ring,quotient_ring (subring_generated k v) m)
       (ring_coset (subring_generated k v) m)
       (u:((1->num)->B)#((1->num)->B)->bool)) IN ring_carrier(laurent_field
       (quotient_ring (subring_generated (k:B ring) v) m)) /\
    laurent_qexpand (quotient_ring (subring_generated (k:B ring) v) m) l
        (laurent_coeffmap (k:B ring,quotient_ring (subring_generated k v) m)
        (ring_coset (subring_generated k v) m)
        (y:((1->num)->B)#((1->num)->B)->bool)) IN ring_carrier(laurent_field
        (quotient_ring (subring_generated (k:B ring) v) m))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
         `quotient_ring (subring_generated (k:B ring) v) m`; `\c. ring_pow
         (quotient_ring (subring_generated (k:B ring) v) m) c l`;
         `laurent_coeffmap (k:B ring,quotient_ring (subring_generated k v) m)
         (ring_coset (subring_generated k v) m)
         (u:((1->num)->B)#((1->num)->B)->bool)`]
        LAURENT_COEFFMAP) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[LAURENT_QEXPAND]];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_QEXPAND_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`quotient_ring (subring_generated (k:B ring) v) m`;
      `l:num`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `quotient_ring (subring_generated (k:B ring) v) m`;
       `v:B->bool`; `ring_coset (subring_generated (k:B ring) v) m`; `l:num`;
       `nn:((1->num)->B)#((1->num)->B)->bool`]
   LAURENT_COEFFMAP_INTEGRAL_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `quotient_ring (subring_generated (k:B ring) v) m`;
       `v:B->bool`; `ring_coset (subring_generated (k:B ring) v) m`;
       `ring_product (laurent_field (k:B ring)) (0..l1) (\b. laurent_qtwist k
       (ring_pow k zeta b) (u:((1->num)->B)#((1->num)->B)->bool))`;
       `laurent_qexpand k l (laurent_qexpand k l
       (y:((1->num)->B)#((1->num)->B)->bool))`]
   LAURENT_COEFFMAP_INTEGRAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_MUL; LAURENT_QEXPAND_COEFFMAP_FROBENIUS]);;

the_interface := mg_red_hecke_saved_interface;;
type_invention_error := mg_red_hecke_saved_tie;;
