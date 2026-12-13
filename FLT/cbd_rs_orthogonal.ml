(* ========================================================================= *)
(* Orthogonality of class spaces and the bound of the Rankin-Selberg         *)
(* integral (Langlands-Tunnell). FLT/cbd_rs_inequality.ml derives the        *)
(* statements RS_INEQUALITY and RS_ORTH.                                     *)
(*                                                                           *)
(*   RS_CENTRAL_PARAMETER   for a nonzero member of a class space with the   *)
(*       central character xc and a prime P outside the bad set,             *)
(*       b P = N(P) * xc(uniformizer_idele k P).                             *)
(*   RS_HECKE_ORTHOGONAL    two members (any levels, one central character   *)
(*       of modulus md) whose tables have different eigenvalues a1 P, a2 P   *)
(*       at a prime P outside both bad sets are orthogonal for the weighted  *)
(*       pairing spectrum_pairing k s0 md on a slab fundamental domain.      *)
(*   RS_TABLES_ORTHOGONAL   the same for two central characters that agree   *)
(*       on the ideles and two tables that do not agree away from a finite   *)
(*       set of primes.                                                      *)
(*   RS_INTEGRAL_BOUNDED    the Rankin-Selberg integral (the pairing of      *)
(*       y1 times the Eisenstein series of a pair of Gaussian tensors with   *)
(*       y2) is bounded for the exponents 1 < x <= 2, if the two members     *)
(*       are orthogonal whenever their central characters agree on the       *)
(*       ideles.                                                             *)
(*                                                                           *)
(* Route.                                                                    *)
(*  (1) RS_CENTRAL_PARAMETER: the clause of the scalar matrix in the class   *)
(*      space and the central character at one point where the member is     *)
(*      not 0; the determinant of the Hecke generator is the uniformizer     *)
(*      idele (GPSD_HECKE_GENERATOR_DET).                                    *)
(*  (2) RS_HECKE_ORTHOGONAL: U1 INTER U2 is a level for s1 UNION s2          *)
(*      (RSR_LEVEL_INTER_UNION) and both members are members at that level   *)
(*      (GPS_SHRINK). There the Hecke operator of a coset system has the     *)
(*      adjoint N(P)^(-md) * inv(xc(det gen)) times itself (GPS_HECKE_       *)
(*      ADJOINT) and does not depend on the system on invariant functions    *)
(*      (HECKE_COSET_SYSTEM_SUM_EQ): applied to (y2,y1) and to (y2,y2),      *)
(*      with the positivity of the norm of a nonzero member (GPSD_MEMBER_    *)
(*      NORM_POS), this gives (a2 P - a1 P) * <y1,y2> = 0. The Hecke         *)
(*      equation with explicit representatives is not needed.                *)
(*  (3) RS_TABLES_ORTHOGONAL: the class spaces of two characters that agree  *)
(*      on the ideles are equal (RSR_CLASS_SPACE_CHARACTER); b1 = b2 off     *)
(*      the bad sets by (1), so a1 P and a2 P differ at some P: (2).         *)
(*  (4) RS_INTEGRAL_BOUNDED: on a Siegel union that covers the slab domain   *)
(*      (RS_SLAB_INTEGRAL_SIEGEL_BOUND) the members decay faster than every  *)
(*      power of the height (GPS_DECAY) and the Eisenstein series minus its  *)
(*      polar term vp * |det|^(x-1) / (2x-2) is bounded by a power of the    *)
(*      height, uniformly in x (RS_EIS_BOUND_POLAR; without polar term if    *)
(*      the character is not trivial, RS_EIS_BOUND_NONTRIVIAL). On the slab  *)
(*      the polar term differs from the constant q = vp / (2x-2) by a        *)
(*      bounded amount (RPOW_ABS_SUB_1_LE), so the integral of y1 * (E - q)  *)
(*      * cnj y2 * |det|^(-1) is bounded by domination (RSR_SLAB_INTEGRAL_   *)
(*      DOMINATED); and q times the integral of y1 * cnj y2 * |det|^(-1) is  *)
(*      0: either vp = 0, or the characters agree on the ideles and the      *)
(*      members are orthogonal.                                              *)
(*                                                                           *)
(* The file uses RS_PAIR_CHARACTER, RS_EIS_LEFT_INVARIANT, RS_EIS_CONTINUOUS *)
(* (FLT/cbd_rs_eisenstein.ml). Numeral priorities are pinned for the text    *)
(* and the interface is restored at the end; type_invention_error is on for  *)
(* the text. The first section holds general lemmas.                         *)
(* ========================================================================= *)

let cbd_rs_orthogonal_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcarrier.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/siegelvolume.ml";;
type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "FLT/archgl2.ml";;
type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "FLT/cfunspectral.ml";;
type_invention_error := false;;
needs "FLT/thetawhittaker.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
needs "FLT/archcomplex.ml";;
type_invention_error := false;;
needs "FLT/archcasimir.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
(* General lemmas on members of class spaces, the weighted measure and the   *)
(* Hecke operators (GPSD_..., GPS_HECKE_ADJOINT, GPS_WEIGHTED_INTEGRAL,      *)
(* GPS_SHRINK), and GPS_DECAY.                                               *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
(* RS_SLAB_INTEGRAL_SIEGEL_BOUND.                                            *)
type_invention_error := false;;
needs "FLT/cbd_rs_unfold.ml";;
(* RS_EIS_BOUND_POLAR, RS_EIS_BOUND_NONTRIVIAL.                              *)
type_invention_error := false;;
needs "FLT/cbd_rs_eisbound.ml";;
(* RS_PAIR_CHARACTER, RS_EIS_LEFT_INVARIANT, RS_EIS_CONTINUOUS (rsea).       *)
type_invention_error := false;;
needs "FLT/cbd_rs_eisenstein.ml";;
type_invention_error := true;;

let cbd_rs_orthogonal_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Abbreviations of two types, for this file only (removed at its end): the  *)
(* adeles of k and the finite adeles of its ring of integers.                *)

new_type_abbrev("rsr_ad",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("rsr_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;

(* ========================================================================= *)
(* General lemmas (no notion of this proof).                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* |exp x - 1| <= |x| exp |x|, and hence for a base y between two positive   *)
(* bounds and an exponent 0 <= t <= 1 the power y^t differs from 1 by at     *)
(* most t times a constant that depends on the bounds only.                  *)
(* ------------------------------------------------------------------------- *)

let REAL_ABS_EXP_SUB_1_LE = prove
 (`!x. abs(exp x - &1) <= abs x * exp(abs x)`,
  GEN_TAC THEN
  MP_TAC(SPEC `x:real` REAL_EXP_LE_X) THEN
  MP_TAC(SPEC `--x:real` REAL_EXP_LE_X) THEN
  MP_TAC(SPEC `x:real` REAL_EXP_POS_LT) THEN
  MP_TAC(SPEC `x:real` REAL_EXP_NEG_MUL) THEN
  DISJ_CASES_TAC(REAL_ARITH `&0 <= x \/ x < &0`) THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`&1 + --x`; `exp(--x)`; `exp x`] REAL_LE_RMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_ARITH `x < &0 ==> abs x = --x`] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= exp(--x)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`exp x`; `&1`; `exp(--x)`] REAL_LE_LMUL) THEN
    MP_TAC(SPECL [`--x:real`; `&1`; `exp(--x)`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ARITH `x < &0 ==> &0 <= --x`] THEN
    ASM_REAL_ARITH_TAC]);;

let RPOW_ABS_SUB_1_LE = prove
 (`!a b y t. &0 < a /\ a <= y /\ y <= b /\ &0 <= t /\ t <= &1
             ==> abs(y rpow t - &1) <=
                 t * ((abs(log a) + abs(log b)) *
                      exp(abs(log a) + abs(log b)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[rpow] THEN
  MP_TAC(SPECL [`a:real`; `y:real`] LOG_MONO_LE_IMP) THEN
  MP_TAC(SPECL [`y:real`; `b:real`] LOG_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `l = abs(log a) + abs(log b)` THEN
  SUBGOAL_THEN `&0 <= l /\ abs(log y) <= l` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(t * log y) <= t * l /\ t * l <= l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 <= t ==> abs t = t`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`t:real`; `&1`; `l:real`] REAL_LE_RMUL) THEN
      ASM_REWRITE_TAC[REAL_MUL_LID]];
    ALL_TAC] THEN
  MP_TAC(SPEC `t * log y` REAL_ABS_EXP_SUB_1_LE) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN
  ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* The central parameter of a nonzero member of a class space.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A character with a modulus does not vanish on the ideles.                 *)
(* ------------------------------------------------------------------------- *)

let RSR_MODULUS_NONZERO = prove
 (`!(k:A ring) (xc:rsr_ad->complex) md z.
        number_field k /\ has_modulus k xc md /\
        ring_unit (adele_ring k) z
        ==> ~(xc z = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_modulus] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:rsr_ad`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN
  MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke generator at a nonzero prime: it lies in GL2 of the adeles, its *)
(* determinant is an idele and the norm of the prime is positive.            *)
(* ------------------------------------------------------------------------- *)

let RSR_HECKE_GENERATOR_FACTS = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> hecke_generator k P IN
            group_carrier(general_linear_group(adele_ring k)) /\
            ring_unit (adele_ring k)
              (ring_matrix_det (adele_ring k) (hecke_generator k P)) /\
            &0 < &(ideal_norm (ring_of_integers k) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `hecke_generator (k:A ring) P IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring))
      (ring_matrix_det (adele_ring k) (hecke_generator k P))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `hecke_generator (k:A ring) P IN
      group_carrier(general_linear_group(adele_ring k))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)`]
   IDELE_NORM_POS) THEN
  ASM_SIMP_TAC[GPSD_HECKE_GENERATOR_DET_NORM; REAL_LT_INV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* RS_CENTRAL_PARAMETER: b P = N(P) * xc(uniformizer) for a nonzero member.  *)
(* The scalar matrix of the determinant of the Hecke generator acts by       *)
(* inv(N(P)) * b P (last clause of the class space) and by the central       *)
(* character; the determinant is uniformizer_idele k P.                      *)
(* ------------------------------------------------------------------------- *)

let RS_CENTRAL_PARAMETER = prove
 (`!(k:A ring) alpha beta s0 xc U s chis N a b chi ac f P.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s U /\
     f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
     ~(f = (\gx. Cx(&0))) /\
     (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
     ~(P IN s)
     ==> b P = Cx(&(ideal_norm (ring_of_integers k) P)) *
               xc(uniformizer_idele k P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `uniformizer_idele (k:A ring) P =
    ring_matrix_det (adele_ring k) (hecke_generator k P)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GPSD_HECKE_GENERATOR_DET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSR_HECKE_GENERATOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:rsr_ad^2^2->bool`; `xc:rsr_ad->complex`;
    `U:rsr_ad^2^2->bool`; `s:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `chi:(A->real)->complex^2^2->complex`;
    `ac:(((A->complex)->complex)^2^2->complex)->complex`;
    `f:rsr_ad^2^2->complex`] GPSD_CLASS_FACTS) THEN
  ASM_REWRITE_TAC[GPSD_CONT_MEMBERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `~((f:rsr_ad^2^2->complex) = (\gx. Cx(&0)))` THEN
  REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `y0:rsr_ad^2^2`) THEN
  SUBGOAL_THEN
   `(y0:rsr_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((f:rsr_ad^2^2->complex) y0 = Cx(&0))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P)) = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `~((f:rsr_ad^2^2->complex) y0 = Cx(&0))` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y0:rsr_ad^2^2` o check (fun th ->
    free_in `ring_matrix_scalar (adele_ring (k:A ring))
              (ring_matrix_det (adele_ring k) (hecke_generator k P))
             :rsr_ad^2^2` (concl th))) THEN
  UNDISCH_TAC
   `is_ls_xi_function (k:A ring) {x | ring_unit (adele_ring k) x} xc f` THEN
  REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)`;
    `y0:rsr_ad^2^2`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* Orthogonality of members with different Hecke eigenvalues.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The intersection of two levels is a level for the union of the bad sets.  *)
(* ------------------------------------------------------------------------- *)

let RSR_LEVEL_INTER_UNION = prove
 (`!(k:A ring) s1 s2 (U1:rsr_ad^2^2->bool) U2.
        cbd_level k s1 U1 /\ cbd_level k s2 U2
        ==> cbd_level k (s1 UNION s2) (U1 INTER U2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `is_integral_level (k:A ring) (U1:rsr_ad^2^2->bool)` THEN
    REWRITE_TAC[is_integral_level; IN_INTER] THEN MESON_TAC[];
    MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[FINITE_UNION];
    REWRITE_TAC[IN_UNION] THEN GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN_INTER; IN_UNION] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC
     `\p:A->bool.
        {m:((num->A->bool)#(num->A->bool)->bool)^2^2 |
         (p IN s1 ==> m IN Up p) /\ (p IN s2 ==> m IN Up' p)}` THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl))) THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_UNION] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two members at ONE level with different eigenvalues at a prime outside    *)
(* the bad set are orthogonal. With J(u,v) the integral of cnj u * v for the *)
(* weighted measure and T the Hecke operator of a coset system of y2:        *)
(* cnj(a2) * J(y2,y1) = J(T y2,y1) = c * J(y2,T y1) = c * a1 * J(y2,y1) and  *)
(* cnj(a2) * J(y2,y2) = c * a2 * J(y2,y2), with c = N(P)^(-md) *             *)
(* inv(xc(det gen)) not 0 and J(y2,y2) not 0 for y2 not 0.                   *)
(* ------------------------------------------------------------------------- *)

let RSR_HECKE_ORTHOGONAL_LEVEL = prove
 (`!(k:A ring) alpha beta s0 xc md (U:rsr_ad^2^2->bool) s chis
    N1 a1 b1 chi1 ac1 N2 a2 b2 chi2 ac2 y1 y2 P.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s U /\
        y1 IN cbd_class_space k s0 xc U s chis ((N1,a1,b1),chi1,ac1) /\
        y2 IN cbd_class_space k s0 xc U s chis ((N2,a2,b2),chi2,ac2) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\ ~(a1 P = a2 P)
        ==> spectrum_pairing k s0 md y1 y2 = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(y2:rsr_ad^2^2->complex) = (\x. Cx(&0))` THENL
   [ASM_REWRITE_TAC[spectrum_pairing; CNJ_CX; COMPLEX_MUL_LZERO;
                    COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `spectrum_pairing (k:A ring) s0 md y1 y2 =
    measure_integral (weighted_measure k s0 md)
      (\x. cnj((y2:rsr_ad^2^2->complex) x) * (y1:rsr_ad^2^2->complex) x)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
      `md:real`;
      `\x:rsr_ad^2^2. cnj((y2:rsr_ad^2^2->complex) x) *
                      (y1:rsr_ad^2^2->complex) x`]
     GPS_WEIGHTED_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[spectrum_pairing] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSR_HECKE_GENERATOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(U:rsr_ad^2^2->bool) subgroup_of
    general_linear_group(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s U` THEN SIMP_TAC[cbd_level];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:rsr_ad^2^2->bool`; `xc:rsr_ad->complex`;
    `U:rsr_ad^2^2->bool`; `s:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `N1:A->bool`; `a1:(A->bool)->complex`; `b1:(A->bool)->complex`;
    `chi1:(A->real)->complex^2^2->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `y1:rsr_ad^2^2->complex`] GPSD_CLASS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `P:A->bool` o CONJUNCT1))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `reps1:num->rsr_ad^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:rsr_ad^2^2->bool`; `xc:rsr_ad->complex`;
    `U:rsr_ad^2^2->bool`; `s:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `N2:A->bool`; `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
    `chi2:(A->real)->complex^2^2->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `y2:rsr_ad^2^2->complex`] GPSD_CLASS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `P:A->bool` o CONJUNCT1))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `reps2:num->rsr_ad^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `cbd_hecke_op (k:A ring) P reps2 (y1:rsr_ad^2^2->complex) =
    (\x. a1 P * y1 x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `cbd_hecke_op (k:A ring) P reps1 (y1:rsr_ad^2^2->complex)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[cbd_hecke_op; FUN_EQ_THM] THEN X_GEN_TAC `x:rsr_ad^2^2` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(rsr_ad^2^2)group`;
      `U:rsr_ad^2^2->bool`; `hecke_generator (k:A ring) P`;
      `0..ideal_norm (ring_of_integers (k:A ring)) P`;
      `reps1:num->rsr_ad^2^2`;
      `0..ideal_norm (ring_of_integers (k:A ring)) P`;
      `reps2:num->rsr_ad^2^2`; `y1:rsr_ad^2^2->complex`; `x:rsr_ad^2^2`]
     HECKE_COSET_SYSTEM_SUM_EQ) THEN
    ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    TRY(DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `xc:rsr_ad->complex`; `md:real`; `y2:rsr_ad^2^2->complex`]
   GPSD_MEMBER_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `xc:rsr_ad->complex`; `md:real`; `y2:rsr_ad^2^2->complex`]
   GPSD_MEMBER_NORM_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(measure_integral (weighted_measure (k:A ring) s0 md)
        (\x. cnj((y2:rsr_ad^2^2->complex) x) * y2 x) = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    ASM_REWRITE_TAC[RE_CX; REAL_POW_EQ_0; ARITH_EQ] THEN
    UNDISCH_TAC
     `&0 < measure_lnorm (weighted_measure (k:A ring) s0 md) (&2)
             (y2:rsr_ad^2^2->complex)` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P) rpow (--md)) =
      Cx(&0)) /\
    ~((xc:rsr_ad->complex)
        (ring_matrix_det (adele_ring k) (hecke_generator k P)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `xc:rsr_ad->complex`; `md:real`;
        `ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)`]
       RSR_MODULUS_NONZERO) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `xc:rsr_ad->complex`; `md:real`; `s:(A->bool)->bool`;
    `U:rsr_ad^2^2->bool`; `P:A->bool`; `reps2:num->rsr_ad^2^2`;
    `y2:rsr_ad^2^2->complex`; `y1:rsr_ad^2^2->complex`]
   GPS_HECKE_ADJOINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `xc:rsr_ad->complex`; `md:real`; `s:(A->bool)->bool`;
    `U:rsr_ad^2^2->bool`; `P:A->bool`; `reps2:num->rsr_ad^2^2`;
    `y2:rsr_ad^2^2->complex`; `y2:rsr_ad^2^2->complex`]
   GPS_HECKE_ADJOINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(\x. cnj((a2:(A->bool)->complex) P * (y2:rsr_ad^2^2->complex) x) *
         y2 x) =
    (\x. cnj(a2 P) * (cnj(y2 x) * y2 x)) /\
    (\x. cnj((y2:rsr_ad^2^2->complex) x) *
         (a2:(A->bool)->complex) P * y2 x) =
    (\x. a2 P * (cnj(y2 x) * y2 x)) /\
    (\x. cnj((a2:(A->bool)->complex) P * (y2:rsr_ad^2^2->complex) x) *
         (y1:rsr_ad^2^2->complex) x) =
    (\x. cnj(a2 P) * (cnj(y2 x) * y1 x)) /\
    (\x. cnj((y2:rsr_ad^2^2->complex) x) *
         (a1:(A->bool)->complex) P * (y1:rsr_ad^2^2->complex) x) =
    (\x. a1 P * (cnj(y2 x) * y1 x))`
  (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; CNJ_MUL] THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  UNDISCH_TAC `~((a1:(A->bool)->complex) P = a2 P)` THEN
  UNDISCH_TAC
   `~((xc:rsr_ad->complex)
        (ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)) =
      Cx(&0))` THEN
  UNDISCH_TAC
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P) rpow (--md)) =
      Cx(&0))` THEN
  UNDISCH_TAC
   `~(measure_integral (weighted_measure (k:A ring) s0 md)
        (\x. cnj((y2:rsr_ad^2^2->complex) x) * y2 x) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* RS_HECKE_ORTHOGONAL: the same for two levels; both members are members    *)
(* at the intersection of the levels (GPS_SHRINK).                           *)
(* ------------------------------------------------------------------------- *)

let RS_HECKE_ORTHOGONAL = prove
 (`!(k:A ring) alpha beta s0 xc md U1 s1 U2 s2 chis N1 a1 b1 chi1 ac1
    N2 a2 b2 chi2 ac2 y1 y2 P.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\
     cbd_level k s1 U1 /\ cbd_level k s2 U2 /\
     y1 IN cbd_class_space k s0 xc U1 s1 chis ((N1,a1,b1),chi1,ac1) /\
     y2 IN cbd_class_space k s0 xc U2 s2 chis ((N2,a2,b2),chi2,ac2) /\
     (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
     ~(P IN s1) /\ ~(P IN s2) /\ ~(a1 P = a2 P)
     ==> spectrum_pairing k s0 (md) (y1) (y2) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`; `s2:(A->bool)->bool`;
    `U1:rsr_ad^2^2->bool`; `U2:rsr_ad^2^2->bool`]
   RSR_LEVEL_INTER_UNION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `xc:rsr_ad->complex`; `md:real`;
    `(U1:rsr_ad^2^2->bool) INTER U2`; `(s1:(A->bool)->bool) UNION s2`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `N1:A->bool`; `a1:(A->bool)->complex`; `b1:(A->bool)->complex`;
    `chi1:(A->real)->complex^2^2->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `N2:A->bool`; `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
    `chi2:(A->real)->complex^2^2->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `y1:rsr_ad^2^2->complex`; `y2:rsr_ad^2^2->complex`; `P:A->bool`]
   RSR_HECKE_ORTHOGONAL_LEVEL) THEN
  ASM_REWRITE_TAC[IN_UNION] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
      `xc:rsr_ad->complex`; `U1:rsr_ad^2^2->bool`; `s1:(A->bool)->bool`;
      `(U1:rsr_ad^2^2->bool) INTER U2`; `(s1:(A->bool)->bool) UNION s2`;
      `chis:((A->real)->complex^2^2->complex)->bool`;
      `((N1:A->bool,a1:(A->bool)->complex,b1:(A->bool)->complex),
        chi1:(A->real)->complex^2^2->complex,
        ac1:(((A->complex)->complex)^2^2->complex)->complex)`]
     GPS_SHRINK) THEN
    ASM_REWRITE_TAC[INTER_SUBSET; SUBSET_UNION] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
      `xc:rsr_ad->complex`; `U2:rsr_ad^2^2->bool`; `s2:(A->bool)->bool`;
      `(U1:rsr_ad^2^2->bool) INTER U2`; `(s1:(A->bool)->bool) UNION s2`;
      `chis:((A->real)->complex^2^2->complex)->bool`;
      `((N2:A->bool,a2:(A->bool)->complex,b2:(A->bool)->complex),
        chi2:(A->real)->complex^2^2->complex,
        ac2:(((A->complex)->complex)^2^2->complex)->complex)`]
     GPS_SHRINK) THEN
    ASM_REWRITE_TAC[INTER_SUBSET; SUBSET_UNION] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Orthogonality of the class spaces of two tables that do not agree.        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The central character enters a class space through its values on the      *)
(* ideles only: the three clauses in which it occurs, and the class spaces   *)
(* of two characters that agree on the ideles.                               *)
(* ------------------------------------------------------------------------- *)

let RSR_CHARACTER_CLAUSES = prove
 (`!(k:A ring) (xc1:rsr_ad->complex) xc2.
      (!u. ring_unit (adele_ring k) u ==> xc1 u = xc2 u)
      ==> ((!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
                  ==> xc1(ring_mul (adele_ring k) x y) = xc1 x * xc1 y) <=>
           (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
                  ==> xc2(ring_mul (adele_ring k) x y) = xc2 x * xc2 y)) /\
          ((!x. ring_unit (adele_ring k) x ==> ~(xc1 x = Cx(&0))) <=>
           (!x. ring_unit (adele_ring k) x ==> ~(xc2 x = Cx(&0)))) /\
          (!f:rsr_ad^2^2->complex.
             (!a gx. ring_unit (adele_ring k) a /\
                     gx IN group_carrier(general_linear_group(adele_ring k))
                     ==> f(ring_matrix_mul (adele_ring k)
                            (ring_matrix_scalar (adele_ring k) a) gx) =
                         xc1 a * f gx) <=>
             (!a gx. ring_unit (adele_ring k) a /\
                     gx IN group_carrier(general_linear_group(adele_ring k))
                     ==> f(ring_matrix_mul (adele_ring k)
                            (ring_matrix_scalar (adele_ring k) a) gx) =
                         xc2 a * f gx))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  ASM_MESON_TAC[RING_UNIT_MUL]);;

let RSR_CLASS_SPACE_CHARACTER = prove
 (`!(k:A ring) s0 xc1 xc2 (U:rsr_ad^2^2->bool) s chis N a b chi ac.
        (!u. ring_unit (adele_ring k) u ==> xc1 u = xc2 u)
        ==> cbd_class_space k s0 xc1 U s chis ((N,a,b),chi,ac) =
            cbd_class_space k s0 xc2 U s chis ((N,a,b),chi,ac)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP RSR_CHARACTER_CLAUSES) THEN
  REWRITE_TAC[EXTENSION; cbd_class_space; IN_ELIM_THM; production_pins_of;
              isotypic_cusp_form_at; adelic_cusp_form;
              automorphic_function] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* RS_TABLES_ORTHOGONAL. If one of the members is 0 the pairing is 0.        *)
(* Otherwise b1 P = b2 P at the primes outside both bad sets                 *)
(* (RS_CENTRAL_PARAMETER for the character xc1, which is also the central    *)
(* character of y2), so a1 P and a2 P differ at such a prime.                *)
(* ------------------------------------------------------------------------- *)

let RS_TABLES_ORTHOGONAL = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 md U1 s1 U2 s2 chis N1 a1 b1 chi1 ac1
    N2 a2 b2 chi2 ac2 y1 y2.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc1 /\ has_modulus k xc1 md /\
     hecke_character k xc2 /\
     (!u. ring_unit (adele_ring k) u ==> xc1 u = xc2 u) /\
     cbd_level k s1 U1 /\ cbd_level k s2 U2 /\
     y1 IN cbd_class_space k s0 xc1 U1 s1 chis ((N1,a1,b1),chi1,ac1) /\
     y2 IN cbd_class_space k s0 xc2 U2 s2 chis ((N2,a2,b2),chi2,ac2) /\
     ~(agrees_away_from_finite k (N1,a1,b1) (N2,a2,b2))
     ==> spectrum_pairing k s0 (md) (y1) (y2) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(y2:rsr_ad^2^2->complex) IN
    cbd_class_space (k:A ring) s0 xc1 U2 s2 chis ((N2,a2,b2),chi2,ac2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `s0:rsr_ad^2^2->bool`; `xc1:rsr_ad->complex`;
      `xc2:rsr_ad->complex`; `U2:rsr_ad^2^2->bool`; `s2:(A->bool)->bool`;
      `chis:((A->real)->complex^2^2->complex)->bool`;
      `N2:A->bool`; `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
      `chi2:(A->real)->complex^2^2->complex`;
      `ac2:(((A->complex)->complex)^2^2->complex)->complex`]
     RSR_CLASS_SPACE_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(y1:rsr_ad^2^2->complex) = (\x. Cx(&0))` THENL
   [ASM_REWRITE_TAC[spectrum_pairing; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `(y2:rsr_ad^2^2->complex) = (\x. Cx(&0))` THENL
   [ASM_REWRITE_TAC[spectrum_pairing; CNJ_CX; COMPLEX_MUL_LZERO;
                    COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (s1:(A->bool)->bool) /\ FINITE (s2:(A->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s1 (U1:rsr_ad^2^2->bool)` THEN
    UNDISCH_TAC `cbd_level (k:A ring) s2 (U2:rsr_ad^2^2->bool)` THEN
    REWRITE_TAC[cbd_level] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(agrees_away_from_finite (k:A ring)
        (N1:A->bool,a1:(A->bool)->complex,b1:(A->bool)->complex)
        (N2:A->bool,a2:(A->bool)->complex,b2:(A->bool)->complex))` THEN
  REWRITE_TAC[agrees_away_from_finite; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `(s1:(A->bool)->bool) UNION s2`) THEN
  ASM_REWRITE_TAC[FINITE_UNION; NOT_FORALL_THM; NOT_IMP; IN_UNION;
                  TAUT `~(p \/ q) <=> ~p /\ ~q`] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `xc1:rsr_ad->complex`; `U1:rsr_ad^2^2->bool`; `s1:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `N1:A->bool`; `a1:(A->bool)->complex`; `b1:(A->bool)->complex`;
    `chi1:(A->real)->complex^2^2->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `y1:rsr_ad^2^2->complex`; `P:A->bool`] RS_CENTRAL_PARAMETER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `xc1:rsr_ad->complex`; `U2:rsr_ad^2^2->bool`; `s2:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `N2:A->bool`; `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
    `chi2:(A->real)->complex^2^2->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `y2:rsr_ad^2^2->complex`; `P:A->bool`] RS_CENTRAL_PARAMETER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((a1:(A->bool)->complex) P = a2 P)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `~((a1:(A->bool)->complex) P = a2 P /\
        (b1:(A->bool)->complex) P = b2 P)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `xc1:rsr_ad->complex`; `md:real`;
    `U1:rsr_ad^2^2->bool`; `s1:(A->bool)->bool`;
    `U2:rsr_ad^2^2->bool`; `s2:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `N1:A->bool`; `a1:(A->bool)->complex`; `b1:(A->bool)->complex`;
    `chi1:(A->real)->complex^2^2->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `N2:A->bool`; `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
    `chi2:(A->real)->complex^2^2->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `y1:rsr_ad^2^2->complex`; `y2:rsr_ad^2^2->complex`; `P:A->bool`]
   RS_HECKE_ORTHOGONAL) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The bound of the Rankin-Selberg integral.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two lemmas of real arithmetic. The polar term vp * y^(x-1) / (2x-2) of    *)
(* the Eisenstein series differs from the constant vp / (2x-2) by a bounded  *)
(* amount when y lies between two positive bounds and 1 < x <= 2; and the    *)
(* product of the four factors of the integrand is bounded.                  *)
(* ------------------------------------------------------------------------- *)

let RSR_POLAR_BOUND = prove
 (`!a b vp y x.
        &0 < a /\ a <= y /\ y <= b /\ &1 < x /\ x <= &2
        ==> abs(vp * y rpow (x - &1) / (&2 * x - &2) -
                vp / (&2 * x - &2)) <=
            abs vp *
            ((abs(log a) + abs(log b)) * exp(abs(log a) + abs(log b))) /
            &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `y:real`; `x - &1`]
    RPOW_ABS_SUB_1_LE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `kb = (abs(log a) + abs(log b)) * exp(abs(log a) + abs(log b))` THEN
  ABBREV_TAC `nx = y rpow (x - &1)` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `vp * nx / (&2 * x - &2) - vp / (&2 * x - &2) =
    (vp / &2) * ((nx - &1) / (x - &1))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&1 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NUM] THEN
  SUBGOAL_THEN `abs(nx - &1) / abs(x - &1) <= kb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ;
                 REAL_ARITH `&1 < x ==> &0 < abs(x - &1)`] THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 < x ==> abs(x - &1) = x - &1`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs vp / &2` ASSUME_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`abs vp / &2`; `abs(nx - &1) / abs(x - &1)`; `kb:real`]
    REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`abs(nx - &1) / abs(x - &1)`,`qv:real`) THEN
  SPEC_TAC(`abs vp`,`av:real`) THEN REAL_ARITH_TAC);;

let RSR_PRODUCT_BOUND = prove
 (`!a1 a2 tn w hr bd b0 c1 c1' c2' vk wb.
        &0 <= a1 /\ &0 <= a2 /\ &0 <= tn /\ &0 <= w /\ &0 <= hr /\
        &0 <= vk /\ &0 <= b0 /\ bd <= b0 /\
        a1 * hr <= c1 /\ a1 <= c1' /\ a2 <= c2' /\
        tn <= bd * hr + vk /\ w <= wb
        ==> a1 * tn * a2 * w <= (b0 * c1 + c1' * vk) * c2' * wb`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= a1 * hr /\ &0 <= a1 * tn /\ &0 <= a2 * w`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `bd * (a1 * hr) <= b0 * (a1 * hr)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `b0 * (a1 * hr) <= b0 * c1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `a1 * vk <= c1' * vk` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `a1 * tn <= a1 * (bd * hr + vk)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `a1 * tn <= b0 * c1 + c1' * vk` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `a2 * w <= c2' * wb` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`a1 * tn`; `b0 * c1 + c1' * vk`; `a2 * w`; `c2' * wb`]
   REAL_LE_MUL2) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Domination on the slab domain. Let sw be a set of finite Haar measure     *)
(* with the property of RS_SLAB_INTEGRAL_SIEGEL_BOUND (the integral over s0  *)
(* of a nonnegative invariant Borel function is at most its integral over    *)
(* sw). A continuous function that is left invariant under GL2(k) and        *)
(* bounded by bm on sw is integrable on s0, and the norm of its integral is  *)
(* at most bm times the measure of sw.                                       *)
(* ------------------------------------------------------------------------- *)

let RSR_SLAB_INTEGRAL_DOMINATED = prove
 (`!(k:A ring) alpha beta s0 (sw:rsr_ad^2^2->bool)
    (hh:rsr_ad^2^2->complex) bm.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        sw IN measure_finite
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m) /\
        (!ft:rsr_ad^2^2->real.
            borel_measurable_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean) (lift o ft) /\
            (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
                  ==> &0 <= ft gx) /\
            (!(q:A^2^2) gx.
                q IN group_carrier(general_linear_group k) /\
                gx IN group_carrier(general_linear_group(adele_ring k))
                ==> ft(ring_matrix_mul (adele_ring k)
                         (ring_matrix_map (adele_map k) q) gx) = ft gx) /\
            measure_real_integrable
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                sw) ft
            ==> measure_real_integrable
                  (restrict_measure
                    (@m. haar_measure (general_linear_group(adele_ring k))
                           (general_linear_topology (adele_ring k)
                                                    (adele_topology k)) m)
                    s0) ft /\
                measure_real_integral
                  (restrict_measure
                    (@m. haar_measure (general_linear_group(adele_ring k))
                           (general_linear_topology (adele_ring k)
                                                    (adele_topology k)) m)
                    s0) ft <=
                measure_real_integral
                  (restrict_measure
                    (@m. haar_measure (general_linear_group(adele_ring k))
                           (general_linear_topology (adele_ring k)
                                                    (adele_topology k)) m)
                    sw) ft) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) hh /\
        (!(q:A^2^2) gx.
            q IN group_carrier(general_linear_group k) /\
            gx IN group_carrier(general_linear_group(adele_ring k))
            ==> hh(ring_matrix_mul (adele_ring k)
                     (ring_matrix_map (adele_map k) q) gx) = hh gx) /\
        (!gx. gx IN sw ==> norm(hh gx) <= bm)
        ==> measure_integrable
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) hh /\
            norm(measure_integral
                  (restrict_measure
                    (@m. haar_measure (general_linear_group(adele_ring k))
                           (general_linear_topology (adele_ring k)
                                                    (adele_topology k)) m)
                    s0) hh) <=
            bm * measure_value
                  (@m. haar_measure (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                                                  (adele_topology k)) m)
                  sw`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `hm = @m:(rsr_ad^2^2)measure_space.
            haar_measure (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring k) (adele_topology k))
              m` THEN
  MP_TAC(ISPEC `k:A ring` GPSD_HAAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`; `&1`]
   SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o CONJUNCT1))) THEN
  SUBGOAL_THEN `(sw:rsr_ad^2^2->bool) IN measure_sets hm` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`hm:(rsr_ad^2^2)measure_space`; `sw:rsr_ad^2^2->bool`]
    RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(rsr_ad^2^2)topology`;
    `hm:(rsr_ad^2^2)measure_space`; `hh:rsr_ad^2^2->complex`]
   RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_measurable (hm:(rsr_ad^2^2)measure_space)
      (lift o (\x. norm((hh:rsr_ad^2^2->complex) x)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `lift o (\x. norm((hh:rsr_ad^2^2->complex) x)) = (lift o norm) o hh`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable
      (restrict_measure (hm:(rsr_ad^2^2)measure_space) sw)
      (lift o (\x. norm((hh:rsr_ad^2^2->complex) x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE_EQ_ON THEN
    EXISTS_TAC `lift o (\x. norm((hh:rsr_ad^2^2->complex) x))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `borel_measurable_map
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology k),
       euclidean)
      (lift o (\x. norm((hh:rsr_ad^2^2->complex) x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `euclideanreal` THEN REWRITE_TAC[CONTINUOUS_MAP_LIFT] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`restrict_measure (hm:(rsr_ad^2^2)measure_space) sw`;
    `\x:rsr_ad^2^2. norm((hh:rsr_ad^2^2->complex) x)`; `bm:real`]
   MEASURE_REAL_INTEGRABLE_BOUNDED) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL; REAL_ABS_NORM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `\x:rsr_ad^2^2. norm((hh:rsr_ad^2^2->complex) x)`) THEN
  ASM_SIMP_TAC[NORM_POS_LE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`restrict_measure (hm:(rsr_ad^2^2)measure_space) sw`; `bm:real`]
   MEASURE_REAL_INTEGRAL_CONST) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`restrict_measure (hm:(rsr_ad^2^2)measure_space) sw`;
    `\x:rsr_ad^2^2. norm((hh:rsr_ad^2^2->complex) x)`;
    `\x:rsr_ad^2^2. (bm:real)`]
   MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_integrable (restrict_measure (hm:(rsr_ad^2^2)measure_space) s0)
      (hh:rsr_ad^2^2->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRABLE_OF_NORM_INTEGRABLE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE_EQ_ON THEN
    EXISTS_TAC `hh:rsr_ad^2^2->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `measure_real_integral
      (restrict_measure (hm:(rsr_ad^2^2)measure_space) s0)
      (\x. norm((hh:rsr_ad^2^2->complex) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NORM_MEASURE_INTEGRAL_LE_INTEGRAL_NORM THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `measure_real_integral
        (restrict_measure (hm:(rsr_ad^2^2)measure_space) sw)
        (\x. norm((hh:rsr_ad^2^2->complex) x))` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two helpers. If the character xc1 * cnj xc2 * |.|^(-2) of the Eisenstein  *)
(* series is 1 at an idele and xc2 has modulus 1 then xc1 and xc2 agree      *)
(* there; and a product of four continuous complex functions is continuous.  *)
(* ------------------------------------------------------------------------- *)

let RSR_PAIR_CHARACTER_TRIVIAL = prove
 (`!(k:A ring) (xc1:rsr_ad->complex) xc2 u.
        number_field k /\ has_modulus k xc2 (&1) /\
        ring_unit (adele_ring k) u /\
        xc1 u * cnj(xc2 u) * Cx(idele_norm k u rpow (-- &2)) = Cx(&1)
        ==> xc1 u = xc2 u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_modulus] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:rsr_ad`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:rsr_ad`] IDELE_NORM_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `(xc2:rsr_ad->complex) u` COMPLEX_MUL_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  UNDISCH_TAC
   `(xc1:rsr_ad->complex) u * cnj(xc2 u) *
    Cx(idele_norm (k:A ring) u rpow (-- &2)) = Cx(&1)` THEN
  REWRITE_TAC[RPOW_NEG; RPOW_POW; CX_INV; CX_POW] THEN
  SUBGOAL_THEN `~(Cx(idele_norm (k:A ring) u) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

let RSR_CONTINUOUS_MAP_COMPLEX_MUL4 = prove
 (`!(top:B topology) (f1:B->complex) f2 f3 f4.
        continuous_map (top,euclidean) f1 /\
        continuous_map (top,euclidean) f2 /\
        continuous_map (top,euclidean) f3 /\
        continuous_map (top,euclidean) f4
        ==> continuous_map (top,euclidean)
              (\x. f1 x * f2 x * f3 x * f4 x)`,
  REPEAT STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC) THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The bound of the Rankin-Selberg integral, for tables written as triples.  *)
(* With E the Eisenstein series at the exponent x, q = vp / (2x-2) and       *)
(* hx = y1 * (E - q) * cnj y2 * |det|^(-1), the integrand of the pairing is  *)
(* hx + q * (y1 * cnj y2 * |det|^(-1)) and q times the pairing of y1 and y2  *)
(* is 0 (vp = 0, or the pairing is 0). On the Siegel union inside the slab   *)
(* the norm of hx is at most a constant that does not depend on x            *)
(* (GPS_DECAY, the bound of E minus its polar term, RSR_POLAR_BOUND,         *)
(* RSR_PRODUCT_BOUND), so RSR_SLAB_INTEGRAL_DOMINATED bounds its integral.   *)
(* ------------------------------------------------------------------------- *)

let RSR_INTEGRAL_BOUNDED_TABLES = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 s1 U2 s2
    N1 a1 b1 chi1 ac1 N2 a2 b2 chi2 ac2 y1 y2 mi dom c d v1 v2.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc1 /\ has_modulus k xc1 (&1) /\
     hecke_character k xc2 /\ has_modulus k xc2 (&1) /\
     cbd_level k s1 U1 /\ cbd_level k s2 U2 /\
     chi1 IN (cbd_ktypes k) /\ chi2 IN (cbd_ktypes k) /\
     y1 IN cbd_class_space k s0 xc1 U1 s1 (cbd_ktypes k)
             ((N1,a1,b1),chi1,ac1) /\
     y2 IN cbd_class_space k s0 xc2 U2 s2 (cbd_ktypes k)
             ((N2,a2,b2),chi2,ac2) /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
       mi dom /\
     &0 < c /\ ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     v1 IN ring_carrier (finite_adele_ring(ring_of_integers k)) /\
     v2 IN ring_carrier (finite_adele_ring(ring_of_integers k)) /\
     ((!u. ring_unit (adele_ring k) u ==> xc1 u = xc2 u)
      ==> spectrum_pairing k s0 (&1) (y1) (y2) = Cx(&0))
     ==> ?bd. !x. &1 < x /\ x <= &2
                  ==> norm(spectrum_pairing k s0 (&1)
                        (\gx. y1 gx *
                              cbd_rs_eis k mi dom
                                ((cbd_rs_tensor k c d v1 v2))
                                ((\u:rsr_ad.
                                    xc1 u * cnj(xc2 u) *
                                    Cx(idele_norm k u rpow (-- &2))))
                                (x) gx)
                        (y2)) <= bd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* 1. the character of the Eisenstein series *)
  MP_TAC(ISPECL
   [`k:A ring`; `xc1:rsr_ad->complex`; `xc2:rsr_ad->complex`]
   RS_PAIR_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `et = \u:rsr_ad. (xc1:rsr_ad->complex) u * cnj(xc2 u) *
                    Cx(idele_norm (k:A ring) u rpow (-- &2))` THEN
  STRIP_TAC THEN
  (* 2. the Siegel union that covers the slab domain *)
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`]
   RS_SLAB_INTEGRAL_SIEGEL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ts:rsr_ad^2^2->bool` (X_CHOOSE_THEN `c0:real`
   (X_CHOOSE_THEN `u0:real` (X_CHOOSE_THEN `d1:real`
     (X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC))))) THEN
  (* 3. the Eisenstein series minus its polar term on the Siegel union *)
  SUBGOAL_THEN
   `?vp bd r.
        (!gx x. gx IN siegel_union (k:A ring) ts c0 u0 d1 d2 /\
                &1 < x /\ x <= &2
                ==> norm(cbd_rs_eis k mi dom (cbd_rs_tensor k c d v1 v2)
                           et x gx -
                         Cx(vp * idele_norm k
                                   (ring_matrix_det (adele_ring k) gx)
                                 rpow (x - &1) / (&2 * x - &2))) <=
                    bd * adelic_height k gx rpow r) /\
        (vp = &0 \/ spectrum_pairing k s0 (&1) y1 y2 = Cx(&0))`
  (X_CHOOSE_THEN `vp:real` (X_CHOOSE_THEN `bd:real` (X_CHOOSE_THEN `r:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vpz"))))) THENL
   [ASM_CASES_TAC
     `!u. ring_unit (adele_ring (k:A ring)) u
          ==> (et:rsr_ad->complex) u = Cx(&1)`
    THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `mi:rsr_ad measure_space`; `dom:rsr_ad->bool`;
        `c:real`; `d:rsr_fa`; `v1:rsr_fa`; `v2:rsr_fa`;
        `et:rsr_ad->complex`; `ts:rsr_ad^2^2->bool`; `c0:real`; `u0:real`;
        `d1:real`; `d2:real`] RS_EIS_BOUND_POLAR) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_imp(concl th) && is_eq(rand(concl th)))) THEN
      X_GEN_TAC `u:rsr_ad` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `xc1:rsr_ad->complex`; `xc2:rsr_ad->complex`;
        `u:rsr_ad`] RSR_PAIR_CHARACTER_TRIVIAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC
       `!u. ring_unit (adele_ring (k:A ring)) u
            ==> (et:rsr_ad->complex) u = Cx(&1)` THEN
      DISCH_THEN(MP_TAC o SPEC `u:rsr_ad`) THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "et" THEN REWRITE_TAC[];
      SUBGOAL_THEN
       `?u. ring_unit (adele_ring (k:A ring)) u /\
            ~((et:rsr_ad->complex) u = Cx(&1))`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `~(!u. ring_unit (adele_ring (k:A ring)) u
                ==> (et:rsr_ad->complex) u = Cx(&1))` THEN
        REWRITE_TAC[NOT_FORALL_THM; NOT_IMP];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `mi:rsr_ad measure_space`; `dom:rsr_ad->bool`;
        `c:real`; `d:rsr_fa`; `v1:rsr_fa`; `v2:rsr_fa`;
        `et:rsr_ad->complex`; `ts:rsr_ad^2^2->bool`; `c0:real`; `u0:real`;
        `d1:real`; `d2:real`] RS_EIS_BOUND_NONTRIVIAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `bd:real` (X_CHOOSE_THEN `r:real`
        ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`&0`; `bd:real`; `r:real`] THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_SUB_RZERO]];
    ALL_TAC] THEN
  (* 4. the decay of the two members on the Siegel union *)
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `xc1:rsr_ad->complex`; `&1`; `U1:rsr_ad^2^2->bool`;
    `s1:(A->bool)->bool`;
    `(N1:A->bool,a1:(A->bool)->complex,b1:(A->bool)->complex)`;
    `chi1:(A->real)->complex^2^2->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `y1:rsr_ad^2^2->complex`; `ts:rsr_ad^2^2->bool`; `c0:real`; `u0:real`;
    `d1:real`; `d2:real`; `r:real`] GPS_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `cy1:real`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `xc1:rsr_ad->complex`; `&1`; `U1:rsr_ad^2^2->bool`;
    `s1:(A->bool)->bool`;
    `(N1:A->bool,a1:(A->bool)->complex,b1:(A->bool)->complex)`;
    `chi1:(A->real)->complex^2^2->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `y1:rsr_ad^2^2->complex`; `ts:rsr_ad^2^2->bool`; `c0:real`; `u0:real`;
    `d1:real`; `d2:real`; `&0`] GPS_DECAY) THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_MUL_RID] THEN
  DISCH_THEN(X_CHOOSE_TAC `cz1:real`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `xc2:rsr_ad->complex`; `&1`; `U2:rsr_ad^2^2->bool`;
    `s2:(A->bool)->bool`;
    `(N2:A->bool,a2:(A->bool)->complex,b2:(A->bool)->complex)`;
    `chi2:(A->real)->complex^2^2->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `y2:rsr_ad^2^2->complex`; `ts:rsr_ad^2^2->bool`; `c0:real`; `u0:real`;
    `d1:real`; `d2:real`; `&0`] GPS_DECAY) THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_MUL_RID] THEN
  DISCH_THEN(X_CHOOSE_TAC `cz2:real`) THEN
  (* 5. the two members: continuous members, left invariant, continuous *)
  MP_TAC(ISPECL
   [`k:A ring`; `s0:rsr_ad^2^2->bool`; `xc1:rsr_ad->complex`;
    `U1:rsr_ad^2^2->bool`; `s1:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
    `N1:A->bool`; `a1:(A->bool)->complex`; `b1:(A->bool)->complex`;
    `chi1:(A->real)->complex^2^2->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `y1:rsr_ad^2^2->complex`] GPSD_CLASS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:rsr_ad^2^2->bool`; `xc2:rsr_ad->complex`;
    `U2:rsr_ad^2^2->bool`; `s2:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
    `N2:A->bool`; `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
    `chi2:(A->real)->complex^2^2->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `y2:rsr_ad^2^2->complex`] GPSD_CLASS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:rsr_ad^2^2->bool`; `xc1:rsr_ad->complex`;
    `y1:rsr_ad^2^2->complex`] GPSD_CONT_MEMBERS) THEN
  ASM_REWRITE_TAC[is_ls_xi_function] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1)
                             (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:rsr_ad^2^2->bool`; `xc2:rsr_ad->complex`;
    `y2:rsr_ad^2^2->complex`] GPSD_CONT_MEMBERS) THEN
  ASM_REWRITE_TAC[is_ls_xi_function] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1)
                             (ASSUME_TAC o CONJUNCT1)) THEN
  (* 6. the integrand of the pairing of y1 and y2 is integrable on s0 *)
  SUBGOAL_THEN
   `measure_integrable
      (restrict_measure
        (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring k) (adele_topology k))
               m)
        s0)
      (\gx. (y1:rsr_ad^2^2->complex) gx * cnj((y2:rsr_ad^2^2->complex) gx) *
            Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
               rpow (-- &1)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
      `xc1:rsr_ad->complex`; `&1`; `y1:rsr_ad^2^2->complex`]
     GPSD_MEMBER_NORM) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
      `xc2:rsr_ad->complex`; `&1`; `y2:rsr_ad^2^2->complex`]
     GPSD_MEMBER_NORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`weighted_measure (k:A ring) s0 (&1)`; `y2:rsr_ad^2^2->complex`;
      `y1:rsr_ad^2^2->complex`] MEASURE_LP_2_CNJ_MUL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`; `&1`;
      `\gx:rsr_ad^2^2. cnj((y2:rsr_ad^2^2->complex) gx) *
                       (y1:rsr_ad^2^2->complex) gx`]
     GPS_WEIGHTED_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  (* 7. the constants *)
  SUBGOAL_THEN `&0 < alpha` ASSUME_TAC THENL
   [UNDISCH_TAC `is_slab_fundamental_domain (k:A ring) alpha beta s0` THEN
    SIMP_TAC[is_slab_fundamental_domain];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= abs vp *
          ((abs(log alpha) + abs(log beta)) *
           exp(abs(log alpha) + abs(log beta))) / &2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `vk = abs vp *
         ((abs(log alpha) + abs(log beta)) *
          exp(abs(log alpha) + abs(log beta))) / &2` THEN
  EXISTS_TAC
   `((abs bd * abs cy1 + abs cz1 * vk) * abs cz2 * inv alpha) *
    measure_value
      (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
             (general_linear_topology (adele_ring k) (adele_topology k)) m)
      (siegel_union k ts c0 u0 d1 d2 INTER det_norm_slab k alpha beta)` THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  ABBREV_TAC `qx = vp / (&2 * x - &2)` THEN
  ABBREV_TAC
   `hz = \gx:rsr_ad^2^2.
            (y1:rsr_ad^2^2->complex) gx * cnj((y2:rsr_ad^2^2->complex) gx) *
            Cx(idele_norm (k:A ring) (ring_matrix_det (adele_ring k) gx)
               rpow (-- &1))` THEN
  ABBREV_TAC
   `hx = \gx:rsr_ad^2^2.
            (y1:rsr_ad^2^2->complex) gx *
            (cbd_rs_eis (k:A ring) mi dom (cbd_rs_tensor k c d v1 v2) et x
               gx - Cx qx) *
            cnj((y2:rsr_ad^2^2->complex) gx) *
            Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
               rpow (-- &1))` THEN
  (* 8. hx is integrable on s0 and its integral is bounded *)
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `siegel_union (k:A ring) ts c0 u0 d1 d2 INTER
     det_norm_slab k alpha beta`;
    `hx:rsr_ad^2^2->complex`;
    `(abs bd * abs cy1 + abs cz1 * vk) * abs cz2 * inv alpha`]
   RSR_SLAB_INTEGRAL_DOMINATED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(* continuity *)
      EXPAND_TAC "hx" THEN
      MP_TAC(ISPECL
       [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
         :(rsr_ad^2^2)topology`;
        `y1:rsr_ad^2^2->complex`;
        `\gx:rsr_ad^2^2.
            cbd_rs_eis (k:A ring) mi dom (cbd_rs_tensor k c d v1 v2) et x
              gx - Cx qx`;
        `\gx:rsr_ad^2^2. cnj((y2:rsr_ad^2^2->complex) gx)`;
        `\gx:rsr_ad^2^2.
            Cx(idele_norm (k:A ring) (ring_matrix_det (adele_ring k) gx)
               rpow (-- &1))`]
       RSR_CONTINUOUS_MAP_COMPLEX_MUL4) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
        REWRITE_TAC[CONTINUOUS_MAP_VECTOR_CONST; ETA_AX] THEN
        MATCH_MP_TAC RS_EIS_CONTINUOUS THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN ASM_REWRITE_TAC[ETA_AX];
        MATCH_MP_TAC CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW THEN
        ASM_REWRITE_TAC[]];
      (* left invariance under GL2(k) *)
      MAP_EVERY X_GEN_TAC [`q:A^2^2`; `gx:rsr_ad^2^2`] THEN STRIP_TAC THEN
      EXPAND_TAC "hx" THEN
      SUBGOAL_THEN
       `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
        group_carrier(general_linear_group(adele_ring k))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GPSD_GLOBAL_POINTS_IN_GL THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `mi:rsr_ad measure_space`; `dom:rsr_ad->bool`;
        `c:real`; `d:rsr_fa`; `v1:rsr_fa`; `v2:rsr_fa`;
        `et:rsr_ad->complex`; `x:real`; `q:A^2^2`; `gx:rsr_ad^2^2`]
       RS_EIS_LEFT_INVARIANT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[IDELE_NORM_DET_RING_MATRIX_MUL;
                   IDELE_NORM_DET_GLOBAL_POINTS; REAL_MUL_LID];
      (* the bound on the Siegel union inside the slab *)
      X_GEN_TAC `gx:rsr_ad^2^2` THEN
      REWRITE_TAC[IN_INTER; det_norm_slab; IN_ELIM_THM] THEN STRIP_TAC THEN
      EXPAND_TAC "hx" THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX] THEN
      MP_TAC(ISPECL
       [`norm((y1:rsr_ad^2^2->complex) gx)`;
        `norm((y2:rsr_ad^2^2->complex) gx)`;
        `norm(cbd_rs_eis (k:A ring) mi dom (cbd_rs_tensor k c d v1 v2) et x
                gx - Cx qx)`;
        `abs(idele_norm (k:A ring)
               (ring_matrix_det (adele_ring k) (gx:rsr_ad^2^2))
             rpow (-- &1))`;
        `adelic_height (k:A ring) gx rpow r`; `bd:real`; `abs bd`;
        `abs cy1`; `abs cz1`; `abs cz2`; `vk:real`; `inv alpha`]
       RSR_PRODUCT_BOUND) THEN
      REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS; REAL_ABS_LE] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
        MATCH_MP_TAC ADELIC_HEIGHT_POS THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(REAL_ARITH `x <= c ==> x <= abs c`) THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(REAL_ARITH `x <= c ==> x <= abs c`) THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(REAL_ARITH `x <= c ==> x <= abs c`) THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(NORM_ARITH
         `!(e:complex) a q b1 b2.
            norm(e - a) <= b1 /\ norm(a - q) <= b2
            ==> norm(e - q) <= b1 + b2`) THEN
        EXISTS_TAC
         `Cx(vp * idele_norm (k:A ring)
                    (ring_matrix_det (adele_ring k) (gx:rsr_ad^2^2))
                  rpow (x - &1) / (&2 * x - &2))` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          EXPAND_TAC "qx" THEN REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN
          EXPAND_TAC "vk" THEN MATCH_MP_TAC RSR_POLAR_BOUND THEN
          ASM_REWRITE_TAC[]];
        REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1; REAL_ABS_INV] THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]];
    STRIP_TAC] THEN
  (* 9. the integrand of the pairing is hx + qx * hz *)
  SUBGOAL_THEN
   `spectrum_pairing (k:A ring) s0 (&1)
      (\gx. (y1:rsr_ad^2^2->complex) gx *
            cbd_rs_eis k mi dom (cbd_rs_tensor k c d v1 v2) et x gx) y2 =
    measure_integral
      (restrict_measure
        (@m. haar_measure (general_linear_group(adele_ring k))
               (general_linear_topology (adele_ring k) (adele_topology k))
               m)
        s0)
      (\gx. (hx:rsr_ad^2^2->complex) gx + Cx qx * hz gx)`
  SUBST1_TAC THENL
   [REWRITE_TAC[spectrum_pairing] THEN AP_TERM_TAC THEN
    MAP_EVERY EXPAND_TAC ["hx"; "hz"] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  (* 10. linearity of the integral *)
  MP_TAC(ISPECL
   [`restrict_measure
      (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
             (general_linear_topology (adele_ring k) (adele_topology k)) m)
      (s0:rsr_ad^2^2->bool)`;
    `hz:rsr_ad^2^2->complex`; `Cx qx`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`restrict_measure
      (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
             (general_linear_topology (adele_ring k) (adele_topology k)) m)
      (s0:rsr_ad^2^2->bool)`;
    `hx:rsr_ad^2^2->complex`;
    `\gx:rsr_ad^2^2. Cx qx * (hz:rsr_ad^2^2->complex) gx`]
   MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  (* 11. qx times the pairing of y1 and y2 is 0 *)
  SUBGOAL_THEN
   `Cx qx *
    measure_integral
      (restrict_measure
        (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring k) (adele_topology k))
               m)
        s0)
      (hz:rsr_ad^2^2->complex) = Cx(&0)`
  SUBST1_TAC THENL
   [REMOVE_THEN "vpz" (DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC) THENL
     [EXPAND_TAC "qx" THEN
      REWRITE_TAC[real_div; REAL_MUL_LZERO; COMPLEX_MUL_LZERO];
      ASM_REWRITE_TAC[spectrum_pairing] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* RS_INTEGRAL_BOUNDED: the same with the two eigensystems as                *)
(* variables.                                                                *)
(* ------------------------------------------------------------------------- *)

let RS_INTEGRAL_BOUNDED = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 s1 U2 s2 ev1 chi1 ac1
    ev2 chi2 ac2 y1 y2 mi dom c d v1 v2.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc1 /\ has_modulus k xc1 (&1) /\
     hecke_character k xc2 /\ has_modulus k xc2 (&1) /\
     cbd_level k s1 U1 /\ cbd_level k s2 U2 /\
     chi1 IN (cbd_ktypes k) /\ chi2 IN (cbd_ktypes k) /\
     y1 IN cbd_class_space k s0 xc1 U1 s1 (cbd_ktypes k) (ev1,chi1,ac1) /\
     y2 IN cbd_class_space k s0 xc2 U2 s2 (cbd_ktypes k) (ev2,chi2,ac2) /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
       mi dom /\
     &0 < c /\ ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     v1 IN ring_carrier (finite_adele_ring(ring_of_integers k)) /\
     v2 IN ring_carrier (finite_adele_ring(ring_of_integers k)) /\
     ((!u. ring_unit (adele_ring k) u ==> xc1 u = xc2 u)
      ==> spectrum_pairing k s0 (&1) (y1) (y2) = Cx(&0))
     ==> ?bd. !x. &1 < x /\ x <= &2
                  ==> norm(spectrum_pairing k s0 (&1)
                        (\gx. y1 gx *
                              cbd_rs_eis k mi dom
                                ((cbd_rs_tensor k c d v1 v2))
                                ((\u:rsr_ad.
                                    xc1 u * cnj(xc2 u) *
                                    Cx(idele_norm k u rpow (-- &2))))
                                (x) gx)
                        (y2)) <= bd`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsr_ad^2^2->bool`;
    `xc1:rsr_ad->complex`; `xc2:rsr_ad->complex`;
    `U1:rsr_ad^2^2->bool`; `s1:(A->bool)->bool`;
    `U2:rsr_ad^2^2->bool`; `s2:(A->bool)->bool`;
    `FST(ev1:(A->bool)#((A->bool)->complex)#((A->bool)->complex))`;
    `FST(SND(ev1:(A->bool)#((A->bool)->complex)#((A->bool)->complex)))`;
    `SND(SND(ev1:(A->bool)#((A->bool)->complex)#((A->bool)->complex)))`;
    `chi1:(A->real)->complex^2^2->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `FST(ev2:(A->bool)#((A->bool)->complex)#((A->bool)->complex))`;
    `FST(SND(ev2:(A->bool)#((A->bool)->complex)#((A->bool)->complex)))`;
    `SND(SND(ev2:(A->bool)#((A->bool)->complex)#((A->bool)->complex)))`;
    `chi2:(A->real)->complex^2^2->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `y1:rsr_ad^2^2->complex`; `y2:rsr_ad^2^2->complex`;
    `mi:rsr_ad measure_space`; `dom:rsr_ad->bool`; `c:real`; `d:rsr_fa`;
    `v1:rsr_fa`; `v2:rsr_fa`]
   RSR_INTEGRAL_BOUNDED_TABLES) THEN
  REWRITE_TAC[PAIR] THEN TRY(DISCH_THEN ACCEPT_TAC));;

remove_type_abbrev "rsr_ad";;
remove_type_abbrev "rsr_fa";;
the_interface := cbd_rs_orthogonal_saved_interface;;
type_invention_error := cbd_rs_orthogonal_saved_tie;;
