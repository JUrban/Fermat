(* ========================================================================= *)
(* Adjoint of right convolution and right convolution of cuspidal members:   *)
(* the weighted pairing of right convolution by g with v equals the          *)
(* pairing with right convolution by the flat adjoint of g, and right        *)
(* convolution by a factorizable test function preserves the cuspidal        *)
(* member submodule of a slab fundamental domain; with measure and Haar      *)
(* measure lemmas on adelic GL2 used by both.                                *)
(*                                                                           *)
(* No new definitions, overloads, infix or priority changes.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/complexes.ml";;
needs "FLT/spectralcarrier.ml";;
needs "FLT/exactfundomain.ml";;
needs "FLT/idelecharnorm.ml";;
needs "FLT/lsxi.ml";;
needs "FLT/spectralcusp.ml";;
needs "FLT/spectralcuspops.ml";;
needs "FLT/cuspconvolution.ml";;

(* ------------------------------------------------------------------------- *)
(* A continuous complex function on the product of two second countable      *)
(* spaces is measurable for the product of sigma-finite measures whose       *)
(* carriers are the topspaces and whose measurable sets contain the open     *)
(* sets.                                                                     *)
(* ------------------------------------------------------------------------- *)

let PROD_MEASURE_MEASURABLE_CONTINUOUS_MAP =
  prove
   (`
   !(top1:A topology) (top2:B topology) (m1:A measure_space)
       (m2:B measure_space) (h:A#B->complex).
        second_countable top1 /\ second_countable top2 /\
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_carrier m1 = topspace top1 /\
        measure_carrier m2 = topspace top2 /\
        (!u. open_in top1 u ==> u IN measure_sets m1) /\
        (!v. open_in top2 v ==> v IN measure_sets m2) /\
        continuous_map (prod_topology top1 top2,euclidean) h
        ==> measure_measurable (prod_measure m1 m2) h`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
    X_GEN_TAC `w:complex->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
    MAP_EVERY EXISTS_TAC [`top1:A topology`; `top2:B topology`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; GSYM TOPSPACE_PROD_TOPOLOGY] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONTINUOUS_MAP]) THEN
    ASM_SMT_TAC[OPEN_IN]);;

(* ------------------------------------------------------------------------- *)
(* For &0 < a <= t <= b, t rpow e lies between the minimum and the           *)
(* maximum of a rpow e and b rpow e, and the minimum is positive.            *)
(* ------------------------------------------------------------------------- *)

let RPOW_MIN_MAX_BOUNDS =
  prove
   (`
   !a b t e. &0 < a /\ a <= t /\ t <= b
        ==> &0 < min (a rpow e) (b rpow e) /\
            min (a rpow e) (b rpow e) <= t rpow e /\
            t rpow e <= max (a rpow e) (b rpow e)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    DISJ_CASES_TAC(REAL_ARITH `&0 <= (e:real) \/ &0 <= --e`) THENL
     [SUBGOAL_THEN `&0 < a rpow e /\ a rpow e <= t rpow e /\
                    t rpow e <= b rpow e` MP_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC RPOW_LE2) THEN
        TRY(MATCH_MP_TAC RPOW_POS_LT) THEN ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      SUBGOAL_THEN `!x. x rpow e = inv(x rpow --e)`
        (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[GSYM RPOW_NEG; REAL_NEG_NEG]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < a rpow --e /\ a rpow --e <= t rpow --e /\
                    t rpow --e <= b rpow --e` STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC RPOW_LE2) THEN
        TRY(MATCH_MP_TAC RPOW_POS_LT) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < inv(b rpow --e) /\
                    inv(b rpow --e) <= inv(t rpow --e) /\
                    inv(t rpow --e) <= inv(a rpow --e)` MP_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
        REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The restriction of a measure to a measurable subset s of the topspace     *)
(* has the topspace of the subtopology on s as carrier, and its open sets    *)
(* are measurable when those of the whole space are.                         *)
(* ------------------------------------------------------------------------- *)

let RESTRICT_MEASURE_SUBTOPOLOGY_OPEN_SETS =
  prove
   (`
   !(top:A topology) (mu:A measure_space) s.
        s IN measure_sets mu /\ s SUBSET topspace top /\
        (!u. open_in top u ==> u IN measure_sets mu)
        ==> measure_carrier (restrict_measure mu s) =
            topspace (subtopology top s) /\
            (!u. open_in (subtopology top s) u
                 ==> u IN measure_sets (restrict_measure mu s))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; TOPSPACE_SUBTOPOLOGY; IN_ELIM_THM] THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_IN_SUBTOPOLOGY]) THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A real function r with Cx o r measurable has lift o r measurable.         *)
(* ------------------------------------------------------------------------- *)

let MEASURE_MEASURABLE_CX_LIFT =
  prove
   (`
   !(m:A measure_space) (r:A->real).
        measure_measurable m (\x. Cx(r x)) ==> measure_measurable m (lift o r)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `lift o (r:A->real) = (\z:complex. lift(z$1)) o (\x. Cx(r x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; GSYM RE_DEF; RE_CX]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_LIFT_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* A measurable function stays measurable for the restriction of the         *)
(* measure to a measurable set.                                              *)
(* ------------------------------------------------------------------------- *)

let MEASURE_MEASURABLE_RESTRICT_MEASURE =
  prove
   (`
   !(m:A measure_space) s (f:A->real^N).
        s IN measure_sets m /\ measure_measurable m f
        ==> measure_measurable (restrict_measure m s) f`,
    REPEAT GEN_TAC THEN REWRITE_TAC[measure_measurable] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
    X_GEN_TAC `w:real^N->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `s SUBSET measure_carrier (m:A measure_space)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    SUBGOAL_THEN `{x:A | x IN s /\ (f:A->real^N) x IN w} =
                  s INTER {x | x IN measure_carrier m /\ f x IN w}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A continuous map into euclidean space is measurable for a Radon           *)
(* measure.                                                                  *)
(* It repeats a local lemma of spectralcuspops.ml.                           *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP =
  prove
   (`
   !(top:C topology) (m:C measure_space) (f:C->real^N).
        radon_measure top m /\ continuous_map (top,euclidean) f
        ==> measure_measurable m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_IMP_BOREL_MEASURABLE_MAP) THEN
    REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN; measure_measurable;
                GSYM OPEN_IN] THEN
    STRIP_TAC THEN X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[radon_measure]) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The idele norm of the determinant to the power t is a continuous          *)
(* function on adelic GL2.                                                   *)
(* It repeats a local lemma of spectralcuspops.ml.                           *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW =
  prove
   (`
   !(k:A ring) (t:real).
        number_field k
        ==> continuous_map ((general_linear_topology (adele_ring (k:A ring))
            (adele_topology k):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->
            bool))^2^2)topology),euclidean)
             (\g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(idele_norm k
            (ring_matrix_det (adele_ring k) g)
                           rpow t))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(idele_norm
           (k:A ring) (ring_matrix_det (adele_ring k) g)
                   rpow t)) =
      (\w:real^1. Cx(drop w rpow t)) o
      (\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. lift(idele_norm
           k (ring_matrix_det (adele_ring k) g)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology euclidean (IMAGE lift {x:real | &0 < x})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. lift(idele_norm
           (k:A ring)
                      (ring_matrix_det (adele_ring k) g))) =
          lift o (\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. idele_norm k
           (ring_matrix_det (adele_ring k) g))`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `euclideanreal` THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_LIFT; CONTINUOUS_MAP_IDELE_NORM_DET];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]
        THEN X_GEN_TAC `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
           THEN
        REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
        EXISTS_TAC `idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
                      (g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC IDELE_NORM_POS THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)` THEN
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
      REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN] THEN
      SUBGOAL_THEN
       `(\w:real^1. Cx(drop w rpow t)) =
        (\w:real^1. Cx(drop w)) o (lift o (\x. x rpow t) o drop)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM REAL_CONTINUOUS_ON] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
        REWRITE_TAC[IN_ELIM_THM; REAL_LT_REFL];
        MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
        REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; COMPLEX_CMUL;
                    CX_MUL]]]);;

(* ------------------------------------------------------------------------- *)
(* The chosen Haar measure of adelic GL2 is a Radon measure, right           *)
(* translation by Y preserves continuity, and for continuous u and v the     *)
(* product of u, the conjugate of the translate of v by Y and the idele      *)
(* norm of the determinant of x Y to the power t is measurable.              *)
(* It repeats a local lemma of spectralcuspops.ml.                           *)
(* ------------------------------------------------------------------------- *)

let HAAR_GL2_MEASURABLE_RIGHT_TRANSLATE_WEIGHTED =
  prove
   (`
   !(k:A ring) (u:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
            (v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
            (Y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) (t:real).
        number_field k /\ Y IN group_carrier (general_linear_group(adele_ring
            (k:A ring)):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
        continuous_map ((general_linear_topology (adele_ring (k:A ring))
            (adele_topology k):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->
            bool))^2^2)topology),euclidean) u /\
        continuous_map ((general_linear_topology (adele_ring (k:A ring))
            (adele_topology k):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->
            bool))^2^2)topology),euclidean) v
        ==> radon_measure (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) (@m.
            haar_measure (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m) /\
            (!h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex.
            continuous_map ((general_linear_topology (adele_ring (k:A ring))
            (adele_topology k):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->
            bool))^2^2)topology),euclidean) h
                ==> continuous_map ((general_linear_topology (adele_ring (k:A
                    ring)) (adele_topology k):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->
            bool))^2^2)topology),euclidean)
                      (\x. h(ring_matrix_mul (adele_ring k) x Y))) /\
            measure_measurable (@m. haar_measure
                (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)
             (\x. u x * cnj(v(ring_matrix_mul (adele_ring k) x Y)) *
                  Cx(idele_norm k (ring_matrix_det (adele_ring k)
                       (ring_matrix_mul (adele_ring k) x Y)) rpow t))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) (@m.
           haar_measure (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m)`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN
     `continuous_map ((general_linear_topology (adele_ring (k:A ring))
         (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),(general_linear_topology (adele_ring (k:A
           ring)) (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology))
        (\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. ring_matrix_mul
           (adele_ring (k:A ring)) x Y)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. ring_matrix_mul
           (adele_ring (k:A ring)) x Y) =
        (\x. group_mul (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) x Y)`
           SUBST1_TAC THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex.
           continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean) h
        ==> continuous_map ((general_linear_topology (adele_ring (k:A ring))
            (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology),euclidean)
              (\x. h(ring_matrix_mul (adele_ring (k:A ring)) x Y))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           (h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
          (ring_matrix_mul (adele_ring (k:A ring)) x Y)) =
        h o (\x. ring_matrix_mul (adele_ring k) x Y)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
          (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
           ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN EXISTS_TAC
        `(general_linear_topology (adele_ring
        (k:A ring)) (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
           ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_CNJ_EUCLIDEAN THEN FIRST_X_ASSUM
         MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC
       `\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(idele_norm
           (k:A ring) (ring_matrix_det (adele_ring k) g)
                     rpow t)`) THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW]]);;

(* ------------------------------------------------------------------------- *)
(* For a continuous Ls-xi function u with modulus sg that is L2 on a         *)
(* slab fundamental domain s, the integral over s of the squared norm of     *)
(* the translate of u by y is bounded by the ratio of the largest and the    *)
(* smallest of alpha, beta to the power --sg, times the idele norm of        *)
(* det y to the power sg, times the integral of the squared norm of u.       *)
(* The local lemma l202_gdm_measurable_mul_cnj repeats a local lemma of      *)
(* spectralcuspops.ml.                                                       *)
(* ------------------------------------------------------------------------- *)

let RIGHT_TRANSLATE_NORM_POW_2_INTEGRAL_LE_SLAB =
  let l57_lsxi_tr = prove
   (`!(k:A ring)
      (z:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)
         ->bool)
      (xi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)
          ->complex)
      (f:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex)
      (y:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       number_field k /\ (!x. x IN z ==> ring_unit (adele_ring k) x) /\
       is_ls_xi_function k z xi f /\
       y IN group_carrier(general_linear_group(adele_ring k))
       ==> is_ls_xi_function k z xi (\x. f(ring_matrix_mul (adele_ring k) x
           y))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[is_ls_xi_function] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!g:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix (adele_ring k) g /\
            ring_matrix_mul (adele_ring k) g y IN
              group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC `(g:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
           group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
        MP_TAC(ISPECL
         [`general_linear_group(adele_ring (k:A ring)):
             ((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
          `g:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
          `y:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
         GROUP_MUL) THEN
        ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP]];
      ALL_TAC] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN BETA_TAC THENL
     [SUBGOAL_THEN
       `ring_matrix_map (adele_map k) (q:A^2^2) IN
          group_carrier(general_linear_group(adele_ring (k:A ring)))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP;
                      RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) q)
            (g:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
                 (y:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
        ring_matrix_mul (adele_ring (k:A ring))
          (ring_matrix_map (adele_map k) (q:A^2^2))
          (ring_matrix_mul (adele_ring k) g y)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
        ASM_SMT_TAC[];
        ASM_SMT_TAC[]];
      SUBGOAL_THEN
       `ring_matrix_scalar (adele_ring k) x IN
          group_carrier(general_linear_group(adele_ring (k:A ring))):
          ((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k)
            (ring_matrix_scalar (adele_ring k) x:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                 (g:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
          (y:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
        ring_matrix_mul (adele_ring (k:A ring))
          (ring_matrix_scalar (adele_ring k) x)
          (ring_matrix_mul (adele_ring k) g y)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
        ASM_SMT_TAC[];
        ASM_SMT_TAC[]]]) in
  let l57_wtr = prove
   (`!(m:A measure_space) (f:A->complex) (h:A->complex) (w:A->real)
      (m0:real) (M0:real) (c:real).
       &0 < m0 /\ (!x. x IN measure_carrier m ==> m0 <= w x /\ w x <= M0) /\
       f IN measure_lp m (&2) /\ h IN measure_lp m (&2) /\
       measure_real_integrable m (\x. norm(f x) pow 2 * w x) /\
       measure_real_integrable m (\x. norm(h x) pow 2 * w x) /\ &0 <= c /\
       measure_real_integral m (\x. norm(f x) pow 2 * w x) =
       c * measure_real_integral m (\x. norm(h x) pow 2 * w x)
       ==> measure_real_integral m (\x. norm(f x) pow 2) <=
           (M0 / m0) * c * measure_real_integral m (\x. norm(h x) pow 2)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_MEASURE_LP_2_COMPLEX] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `m0 * measure_real_integral (m:A measure_space)
        (\x. norm((f:A->complex) x) pow 2) <=
        measure_real_integral m (\x. norm(f x) pow 2 * w x)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `\x. norm((f:A->complex) x) pow 2`;
                     `m0:real`] MEASURE_REAL_INTEGRAL_LMUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; BETA_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integral (m:A measure_space)
        (\x. norm((h:A->complex) x) pow 2 * w x) <=
        M0 * measure_real_integral m (\x. norm(h x) pow 2)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `\x. norm((h:A->complex) x) pow 2`;
                     `M0:real`] MEASURE_REAL_INTEGRAL_LMUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; BETA_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `m0 * measure_real_integral (m:A measure_space)
        (\x. norm((f:A->complex) x) pow 2) <=
        c * (M0 * measure_real_integral m (\x. norm((h:A->complex) x) pow 2))`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC
       `c * measure_real_integral (m:A measure_space)
          (\x. norm((h:A->complex) x) pow 2 * w x)` THEN
      CONJ_TAC THENL [ASM_MESON_TAC[REAL_LE_REFL]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_FIELD `&0 < m0 ==> (M0 / m0) * c * B =
                                         (c * (M0 * B)) / m0`;
                 REAL_LE_RDIV_EQ] THEN
    REAL_ARITH_TAC) in
  let l202_gdm_measurable_mul_cnj = prove
     (`!(m:A measure_space) (f:A->complex) (g:A->complex).
            measure_measurable m f /\ measure_measurable m g
            ==> measure_measurable m (\x. f x * cnj(g x))`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(\x:A. (f:A->complex) x * cnj((g:A->complex) x)) =
        (\p:real^(2,2)finite_sum. fstcart p * cnj(sndcart p)) o
        (\x:A. pastecart ((f:A->complex) x) ((g:A->complex) x))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
        ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_PASTECART] THEN
      X_GEN_TAC `y:real^(2,2)finite_sum` THEN
      MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC THENL
       [SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART];
        MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
        SUBGOAL_THEN `(\p:real^(2,2)finite_sum. cnj(sndcart p)) = cnj o sndcart`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM];
          MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_CNJ;
            LINEAR_SNDCART]]]) in
  prove(`
   !(k:A ring) (alpha:real) (beta:real) s xi (sg:real) u y. number_field k /\
     &0 < alpha /\ s SUBSET det_norm_slab k alpha beta /\ fundamental_domain
     (IMAGE (ring_matrix_map (adele_map k)) (group_carrier(general_linear_group
     k:(A^2^2)group))) (\a g. ring_matrix_mul (adele_ring k) a g)
     (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k)) m)
     (det_norm_slab k alpha beta)) s /\ group_homomorphism
         (unit_group(adele_ring
     k),unit_group complex_ring) xi /\ has_modulus k xi sg /\
         is_ls_xi_function k
     {x | ring_unit (adele_ring k) x} xi u /\ continuous_map
     (general_linear_topology (adele_ring k) (adele_topology
     k),(euclidean:(complex)topology)) u /\ u IN measure_lp (restrict_measure
     (@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k)) m) s) (&2) /\ y
     IN group_carrier(general_linear_group(adele_ring k)) ==>
     measure_real_integral (restrict_measure (@m. haar_measure
     (general_linear_group(adele_ring k)) (general_linear_topology (adele_ring
         k)
     (adele_topology k)) m) s) (\x. norm(u(ring_matrix_mul (adele_ring k) x y))
     pow 2) <= (max (alpha rpow --sg) (beta rpow --sg) / min (alpha rpow --sg)
     (beta rpow --sg)) * idele_norm k (ring_matrix_det (adele_ring k) y) rpow sg
     * measure_real_integral (restrict_measure (@m. haar_measure
     (general_linear_group(adele_ring k)) (general_linear_topology (adele_ring
         k)
     (adele_topology k)) m) s) (\x. norm(u x) pow 2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN measure_sets (@m.
        haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)) m)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool) IN measure_sets (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)` ASSUME_TAC THENL
     [SUBGOAL_THEN
         `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool) IN measure_sets (restrict_measure (@m.
         haar_measure (general_linear_group(adele_ring (k:A ring)))
         (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)) m)
        (det_norm_slab (k:A ring) alpha beta))` MP_TAC THENL
       [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)) =
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN s ==>
        x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        alpha <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
        idele_norm k (ring_matrix_det (adele_ring k) x) <= beta`
    ASSUME_TAC THENL
     [UNDISCH_TAC
         `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool) SUBSET det_norm_slab (k:A ring) alpha beta`
      THEN REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
        `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex`;
        `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex`;
      `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2`; `--sg:real`]
          HAAR_GL2_MEASURABLE_RIGHT_TRANSLATE_WEIGHTED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
        `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool`;
      `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))->complex`; `sg:real`;
          `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
          `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
      `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2`]
          RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `is_ls_xi_function (k:A ring) {x | ring_unit (adele_ring k) x}
      xi (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2.
          (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring k) x y))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC l57_lsxi_tr THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map ((general_linear_topology (adele_ring (k:A
        ring)) (adele_topology k)),(euclidean:(complex)topology))
      (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2.
          (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring k) x y))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
        `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool`;
      `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))->complex`; `sg:real`;
          `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
      `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2.
          (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring))
          x y)`;
      `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2`]
          RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o BETA_RULE o last o CONJUNCTS) THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN s ==> ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_mul (adele_ring k) x
          (group_inv (general_linear_group (adele_ring k)) y)) y = x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `!a
          b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2. ring_matrix_mul (adele_ring (k:A ring)) a b =
        group_mul (general_linear_group (adele_ring k)) a b`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integral (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool))
        (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2.
        (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) x *
        cnj (u (ring_matrix_mul (adele_ring (k:A ring))
          (ring_matrix_mul (adele_ring k) x
            (group_inv (general_linear_group (adele_ring k)) y)) y)) *
        Cx (idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg)) =
      measure_integral (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)
          (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool)) (\x. u x * cnj (u x) *
        Cx (idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `!(m:B measure_space) (f:B->complex) g. (!x. x IN measure_carrier m ==>
           f x = g x)
        ==> measure_integral m f = measure_integral m g`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `!f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex. measure_integral (restrict_measure (@m.
        haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)) (\x. f x * cnj (f x) *
        Cx (idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x) rpow
            --sg)) =
      Cx(measure_real_integral (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)
          (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool)) (\x. norm (f x) pow 2 *
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg))`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM MEASURE_INTEGRAL_CX] THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; CX_MUL;
          CX_POW];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN DISCH_TAC THEN
    ASM_CASES_TAC `alpha:real <= beta` THENL
     [ALL_TAC;
      SUBGOAL_THEN
          `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2. ~(x IN s)` ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
      SUBGOAL_THEN
          `!r:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->real. measure_real_integral (restrict_measure
          (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)
          (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool)) r = &0`
       (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO; REAL_LE_REFL]) THEN
      GEN_TAC THEN MP_TAC(ISPECL [`(restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)
          (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool))`;
          `r:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->real`]
        MEASURE_REAL_INTEGRAL_ZERO_ON) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]] THEN
    SUBGOAL_THEN `&0 < min (alpha rpow --sg) (beta rpow --sg)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LT THEN
      ASM_SMT_TAC[REAL_LTE_TRANS];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN measure_carrier (restrict_measure (@m.
        haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)) ==>
        min (alpha rpow --sg) (beta rpow --sg) <=
          idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x) rpow --sg /\
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg <=
          max (alpha rpow --sg) (beta rpow --sg)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`alpha:real`; `beta:real`;
        `idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
            (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))`;
        `--sg:real`] RPOW_MIN_MAX_BOUNDS) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool))
        (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2.
        Cx(idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x) rpow --sg))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN ASM_REWRITE_TAC[]
         THEN MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
      EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
          (adele_topology
          k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)topology` THEN
          ASM_SIMP_TAC[CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `!f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex. f IN measure_lp (restrict_measure (@m.
        haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)) (&2) ==>
        measure_real_integrable (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
            (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool)) (\x. norm (f x) pow 2 *
          idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x) rpow --sg)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRABLE_POS_MONO]
       `!(m:B measure_space) f g. measure_measurable m (lift o f) /\
          measure_real_integrable m g /\
          (!x. x IN measure_carrier m ==> &0 <= f x /\ f x <= g x)
          ==> measure_real_integrable m f`) THEN
      EXISTS_TAC
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2. max (alpha rpow --sg) (beta rpow --sg) *
        norm((f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex) x) pow 2` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_CX_LIFT THEN BETA_TAC THEN
        SUBGOAL_THEN
            `(\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2.
            Cx(norm((f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2->complex) x) pow 2 *
            idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x) rpow
                --sg)) =
          (\x. (f x * cnj (f x)) *
            cnj(Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg)))`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; CNJ_CX; COMPLEX_MUL_CNJ; CX_MUL; CX_POW];
          ALL_TAC] THEN
        MATCH_MP_TAC l202_gdm_measurable_mul_cnj THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC l202_gdm_measurable_mul_cnj THEN
        ASM_SMT_TAC[IN_MEASURE_LP_2_COMPLEX];
        MP_TAC(ISPECL [`(restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
            (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool))`;
            `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2.
            norm((f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2->complex) x) pow 2`;
          `max (alpha rpow --sg) (beta rpow --sg)`]
          MEASURE_REAL_INTEGRAL_LMUL) THEN
        BETA_TAC THEN ASM_SMT_TAC[IN_MEASURE_LP_2_COMPLEX];
        X_GEN_TAC
            `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2` THEN DISCH_TAC THEN BETA_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC
            `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2`) THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC
            `norm((f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2->complex) x)` REAL_LE_POW_2) THEN
        FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
          `&0 < min (alpha rpow --sg) (beta rpow --sg)`)) THEN
        SPEC_TAC(`idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
          (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2)) rpow --sg`, `w:real`) THEN
        SPEC_TAC(`norm((f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2->complex) x) pow 2`, `a:real`) THEN
        SPEC_TAC(`min (alpha rpow --sg) (beta rpow --sg)`, `m0:real`) THEN
        SPEC_TAC(`max (alpha rpow --sg) (beta rpow --sg)`, `M0:real`) THEN
        REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC(REAL_ARITH
           `&0 <= (a:real) * ((M0:real) - (w:real)) ==> a * w <= M0 * a`) THEN
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    MATCH_MP_TAC l57_wtr THEN
    EXISTS_TAC
        `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. idele_norm (k:A ring) (ring_matrix_det (adele_ring
        k) x)
      rpow --sg` THEN
    BETA_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
        `(y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
      (k:A ring)))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A real function h with Cx o h continuous that vanishes off a compact      *)
(* closed set is integrable for a Radon measure.                             *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRABLE_RADON_COMPACT_SUPPORT =
  prove
   (`
   !(top:B topology) (m:B measure_space) (h:B->real) (c:B->bool).
        radon_measure top m /\ closed_in top c /\ compact_in top c /\
        continuous_map (top,euclidean) (\x. Cx(h x)) /\
        (!x. x IN topspace top /\ ~(x IN c) ==> h x = &0)
        ==> measure_real_integrable m h`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:B->bool) IN measure_sets m` ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[radon_measure]) THEN
      ASM_SMT_TAC[CLOSED_IMP_BOREL_IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:B measure_space`; `c:B->bool`; `h:B->real`]
      MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `measure_real_integrable m (\x:B. if x IN c then h x else &0)
      <=> measure_real_integrable m h` SUBST1_TAC THENL
     [MATCH_MP_TAC(SMT[MEASURE_REAL_INTEGRAL_EQ_ON]
       `!(m:B measure_space) f g. (!x. x IN measure_carrier m ==> f x = g x)
        ==> (measure_real_integrable m f <=> measure_real_integrable m g)`) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[radon_measure]) THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`top:B topology`; `restrict_measure (m:B measure_space) c`;
      `\x:B. Cx(h x)`; `c:B->bool`] MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT)
          THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; SUBSET_REFL; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[radon_measure]) THEN ASM_SMT_TAC[];
        X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN
        CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
        SUBGOAL_THEN `{x:B | x IN c /\ x IN u} = c INTER u` SUBST1_TAC THENL
         [SET_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
          REWRITE_RULE[radon_measure]) THEN MATCH_MP_TAC BOREL_IN_INTER THEN
        ASM_SIMP_TAC[CLOSED_IMP_BOREL_IN; OPEN_IMP_BOREL_IN]];
      REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN
      DISCH_THEN(MP_TAC o SPEC `1`) THEN
      REWRITE_TAC[ARITH; GSYM RE_DEF; RE_CX; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* For a continuous function g with compact support on adelic GL2, the       *)
(* norm of g times the idele norm of the determinant to the power t is       *)
(* Haar integrable.                                                          *)
(* ------------------------------------------------------------------------- *)

let HAAR_GL2_INTEGRABLE_NORM_IDELE_NORM_DET_RPOW =
  prove
   (`
   !(k:A ring)
       (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex) (t:real).
        number_field k /\ continuous_map ((general_linear_topology (adele_ring
            (k:A ring)) (adele_topology k)),euclidean) g /\
        compact_in (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) ((general_linear_topology (adele_ring (k:A
            ring)) (adele_topology k)) closure_of
          {x | x IN topspace (general_linear_topology (adele_ring (k:A ring))
              (adele_topology k)) /\ ~(g x = Cx(&0))})
        ==> measure_real_integrable (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
              (\y. norm(g y) * idele_norm k (ring_matrix_det (adele_ring k) y)
                  rpow t)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC
        MEASURE_REAL_INTEGRABLE_RADON_COMPACT_SUPPORT THEN
    EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
        (adele_topology
        k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)topology` THEN
    EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
        (adele_topology k)) closure_of
      {x | x IN topspace (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k)) /\
          ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) x = Cx(&0))}` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`;
         `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->complex`;
         `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->complex`;
        `group_id(general_linear_group(adele_ring (k:A
            ring))):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2`; `t:real`]
        HAAR_GL2_MEASURABLE_RIGHT_TRANSLATE_WEIGHTED) THEN
      ASM_SIMP_TAC[GROUP_ID];
      REWRITE_TAC[CX_MUL] THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW] THEN MATCH_MP_TAC
          CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[];
      X_GEN_TAC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2` THEN STRIP_TAC THEN
      SUBGOAL_THEN
          `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) x = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_NORM_0; REAL_MUL_LZERO]) THEN
      SUBGOAL_THEN `{x | x IN topspace (general_linear_topology (adele_ring
          (k:A ring)) (adele_topology k)) /\
          ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) x = Cx(&0))}
        SUBSET (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) closure_of
        {x | x IN topspace (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) /\
            ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex) x = Cx(&0))}` MP_TAC
      THENL [MATCH_MP_TAC CLOSURE_OF_SUBSET THEN SET_TAC[]; ASM SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The restriction of a sigma-finite measure to a measurable set is          *)
(* sigma-finite.                                                             *)
(* ------------------------------------------------------------------------- *)

let SIGMA_FINITE_MEASURE_RESTRICT =
  prove
   (`
   !(m:A measure_space) s.
        sigma_finite_measure m /\ s IN measure_sets m
        ==> sigma_finite_measure (restrict_measure m s)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[sigma_finite_measure] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:(A->bool)->bool`
        STRIP_ASSUME_TAC)
      ASSUME_TAC) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
    EXISTS_TAC `IMAGE (\t:A->bool. t INTER s) c` THEN
    ASM_SIMP_TAC[COUNTABLE_IMAGE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_INTER] THEN
      X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN SIMP_TAC[] THEN
      SUBGOAL_THEN `(t:A->bool) IN measure_finite m` ASSUME_TAC THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[MEASURE_FINITE_INTER]];
      FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
      UNDISCH_TAC `UNIONS c = measure_carrier (m:A measure_space)` THEN
      REWRITE_TAC[EXTENSION; SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_INTER] THEN
      MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Right convolution by a continuous function g with compact support         *)
(* maps a continuous Ls-xi function u with modulus sg that is L2 on a        *)
(* slab fundamental domain s to a function that is L2 on s.                  *)
(* The local lemmas afp_nrm and mi_norm_le repeat local lemmas of            *)
(* spectralcuspops.ml.                                                       *)
(* ------------------------------------------------------------------------- *)

let CONV_OP_IN_MEASURE_LP_2_SLAB_FUNDAMENTAL_DOMAIN =
  let l57_cm1 = prove
   (`!(top:A topology) (m:A measure_space) (f:A->real^N).
       measure_carrier m = topspace top /\
       (!u. open_in top u ==> u IN measure_sets m) /\
       continuous_map (top,euclidean) f
       ==> measure_measurable m f`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
    X_GEN_TAC `w:real^N->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONTINUOUS_MAP]) THEN
    DISCH_THEN(MP_TAC o SPEC `w:real^N->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[GSYM OPEN_IN] THEN ASM_SIMP_TAC[]) in
  let afp_nrm = prove
   (`!m (f:A->real^N).
       measure_integrable m f ==> measure_real_integrable m (\x. norm(f x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `measure_measurable m (f:A->real^N)` ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `t:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o REWRITE_RULE[measure_integrable])
        THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
      REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. n <= dimindex(:N)
          ==> measure_real_integrable m
               (\x. sum(1..n) (\i. abs((f:A->real^N) x$i)))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_EQ; MEASURE_REAL_INTEGRAL_ZERO];
        DISCH_TAC THEN REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC
          n`] THEN
        MP_TAC(ISPECL [`m:A measure_space`;
                       `\x:A. sum(1..n) (\i. abs((f:A->real^N) x$i))`;
                       `\x:A. abs((f:A->real^N) x$(SUC n))`]
                      MEASURE_REAL_INTEGRAL_ADD) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPEC `SUC n` o REWRITE_RULE[measure_integrable])
          THEN
        ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC n`] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2 o
                   ONCE_REWRITE_RULE[MEASURE_REAL_INTEGRABLE_ABS_EQ]) THEN
        REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x. norm((f:A->real^N) x)))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `lift o (\x. norm((f:A->real^N) x)) = (lift o norm) o f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. norm((f:A->real^N) x)`;
                   `\x:A. sum(1..dimindex(:N)) (\i. abs((f:A->real^N) x$i))`]
                  MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[LE_REFL; NORM_POS_LE; NORM_LE_L1]) in
  let mi_norm_le = prove
   (`!m (h:A->complex).
       measure_integrable m h
       ==> norm(measure_integral m h) <=
           measure_real_integral m (\x. norm(h x))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP afp_nrm) THEN
    ABBREV_TAC `c = measure_integral m (h:A->complex)` THEN
    ASM_CASES_TAC `c = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x:A. &0:real`;
                     `\x:A. norm((h:A->complex) x)`]
        MEASURE_REAL_INTEGRAL_LE_AE) THEN
      REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `h:A->complex`;
                   `cnj c / Cx(norm(c:complex))`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. cnj c / Cx(norm(c:complex)) * (h:A->complex) x`;
                   `1`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `measure_real_integral m
                 (\x:A. (cnj c / Cx(norm(c:complex)) * (h:A->complex) x)$1)`
                     THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      SUBGOAL_THEN `cnj c / Cx(norm(c:complex)) * c = Cx(norm c)`
       (fun th -> REWRITE_TAC[th; GSYM RE_DEF; RE_CX]) THEN
      REWRITE_TAC[complex_div;
        COMPLEX_RING `(a * b) * c:complex = (a * c) * b`] THEN
      REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_INV; GSYM CX_MUL;
          CX_INJ] THEN
      ASM_SIMP_TAC[COMPLEX_NORM_ZERO; REAL_POW_2;
        REAL_FIELD `!x:real. ~(x = &0) ==> (x * x) * inv x = x`];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM RE_DEF] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(cnj c / Cx(norm(c:complex)) * (h:A->complex) x)` THEN
    CONJ_TAC THENL
     [MESON_TAC[COMPLEX_NORM_GE_RE_IM; REAL_ABS_LE; REAL_LE_TRANS];
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ;
                  COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
      ASM_SIMP_TAC[REAL_DIV_REFL; COMPLEX_NORM_ZERO; REAL_MUL_LID;
                   REAL_LE_REFL]]) in
  let l57_disc = prove
   (`!(P:real) (Q:real) (R:real).
       &0 <= R /\ (!t:real. &0 <= P - &2 * t * Q + t pow 2 * R)
       ==> Q pow 2 <= P * R`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `R:real = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
      ASM_CASES_TAC `Q:real = &0` THENL
       [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `((P:real) + &1) / (&2 * Q)`) THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
      SUBGOAL_THEN `&2 * (((P:real) + &1) / (&2 * Q)) * Q = P + &1`
       SUBST1_TAC THENL
       [UNDISCH_TAC `~(Q:real = &0)` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o SPEC `(Q:real) / R`) THEN
      SUBGOAL_THEN `(P:real) - &2 * (Q / R) * Q + (Q / R) pow 2 * R =
        (P * R - Q pow 2) / R` SUBST1_TAC THENL
       [UNDISCH_TAC `~(R:real = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < (R:real)` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC]) in
  let l57_wcs = prove
   (`!(m:B measure_space) (a:B->real) (h:B->real).
       (!x. x IN measure_carrier m ==> &0 <= h x) /\
       measure_real_integrable m (\x. a x pow 2 * h x) /\
       measure_real_integrable m h /\
       measure_real_integrable m (\x. a x * h x)
       ==> measure_real_integral m (\x. a x * h x) pow 2 <=
           measure_real_integral m (\x. a x pow 2 * h x) *
           measure_real_integral m h`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC l57_disc THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `t:real`] THEN
    MP_TAC(ISPECL [`m:B measure_space`; `\x:B. (a:B->real) x * h x`;
      `&2 * (t:real)`] MEASURE_REAL_INTEGRAL_LMUL) THEN
    MP_TAC(ISPECL [`m:B measure_space`; `h:B->real`; `(t:real) pow 2`]
      MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:B measure_space`; `\x:B. (a:B->real) x pow 2 * h x`;
      `\x:B. (&2 * (t:real)) * ((a:B->real) x * h x)`]
      MEASURE_REAL_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:B measure_space`;
      `\x:B. (a:B->real) x pow 2 * h x - (&2 * (t:real)) * (a x * h x)`;
      `\x:B. (t:real) pow 2 * (h:B->real) x`]
      MEASURE_REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:B measure_space`;
      `\x:B. ((a:B->real) x pow 2 * h x - (&2 * (t:real)) * (a x * h x)) +
             t pow 2 * h x`] MEASURE_REAL_INTEGRAL_POS_LE) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN ANTS_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_RING `((a:real) pow 2 * h - (&2 * t) * (a * h)) +
        t pow 2 * h = (a - t) pow 2 * h`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_POW_2];
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]) in
  let l57_nint = prove
   (`!(m:A measure_space) (f:A->complex).
       measure_measurable m f /\ measure_real_integrable m (\x. norm(f x))
       ==> measure_integrable m f`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x:A. (f:A->complex) x$i))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      UNDISCH_TAC `measure_measurable m (f:A->complex)` THEN
      REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->complex) x$i)`;
      `\x:A. norm((f:A->complex) x)`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (f:A->complex) x$i`]
        MEASURE_MEASURABLE_REAL_ABS) THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN
      REWRITE_TAC[REAL_ABS_POS; COMPONENT_LE_NORM]]) in
  let l57_pgi = prove
   (`!(k:A ring)
       (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex)
       (p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex).
       number_field k /\ continuous_map ((general_linear_topology (adele_ring
           (k:A ring)) (adele_topology k)),euclidean) g /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) p /\
       compact_in (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) ((general_linear_topology (adele_ring (k:A
           ring)) (adele_topology k)) closure_of
         {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) /\ ~(g z = Cx(&0))})
       ==> measure_real_integrable (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m) (\y. norm(p y) * norm(g y))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC
        MEASURE_REAL_INTEGRABLE_RADON_COMPACT_SUPPORT THEN
    EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
        (adele_topology
        k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)topology` THEN
    EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
        (adele_topology k)) closure_of
      {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k)) /\
          ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) z = Cx(&0))}` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`;
         `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->complex`;
         `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->complex`;
        `group_id(general_linear_group(adele_ring (k:A
            ring))):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2`; `&0:real`]
        HAAR_GL2_MEASURABLE_RIGHT_TRANSLATE_WEIGHTED) THEN
      ASM_SIMP_TAC[GROUP_ID];
      REWRITE_TAC[CX_MUL] THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
      CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[];
      X_GEN_TAC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2` THEN STRIP_TAC THEN
      SUBGOAL_THEN
          `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) x = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_NORM_0; REAL_MUL_RZERO]) THEN
      SUBGOAL_THEN `{z | z IN topspace (general_linear_topology (adele_ring
          (k:A ring)) (adele_topology k)) /\
          ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) z = Cx(&0))}
        SUBSET (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) closure_of
        {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) /\
            ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex) z = Cx(&0))}` MP_TAC
      THENL [MATCH_MP_TAC CLOSURE_OF_SUBSET THEN SET_TAC[]; ASM SET_TAC[]]]) in
  let l57_cvb = prove
   (`!(k:A ring)
       (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex)
       (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex)
       (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2).
       number_field k /\ continuous_map ((general_linear_topology (adele_ring
           (k:A ring)) (adele_topology k)),euclidean) g /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) u /\
       compact_in (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) ((general_linear_topology (adele_ring (k:A
           ring)) (adele_topology k)) closure_of
         {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) /\ ~(g z = Cx(&0))}) /\
       x IN group_carrier(general_linear_group(adele_ring k))
       ==> norm(conv_op k g u x) pow 2 <=
           measure_real_integral (@m. haar_measure
               (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k)) m)
             (\y. norm(u(ring_matrix_mul (adele_ring k) x y)) pow 2 * norm(g
                 y)) *
           measure_real_integral (@m. haar_measure
               (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k)) m) (\y. norm(g y))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)group)
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN `continuous_map ((general_linear_topology (adele_ring (k:A
        ring)) (adele_topology k)),euclidean)
      (\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2.
          (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring))
          x y))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
         `(\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2.
         (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring)) x
         y)) =
        u o (\y. group_mul (general_linear_group(adele_ring k)) x y)`
            SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
          (adele_topology
          k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[conv_op; right_convolution] THEN
    SUBGOAL_THEN
        `!y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. group_mul (general_linear_group(adele_ring (k:A
        ring))) x y =
      ring_matrix_mul (adele_ring k) x y` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `measure_real_integral (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
      (\y. norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
          ring)) x y)) *
           norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2->complex) y)) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      MP_TAC(ISPECL [`(@m. haar_measure (general_linear_group(adele_ring (k:A
          ring))) (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k))
          m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)measure_space`;
          `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2.
          (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring))
          x y) *
        (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex) y`] mi_norm_le) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC l57_nint THEN CONJ_TAC THENL
       [MATCH_MP_TAC l57_cm1 THEN EXISTS_TAC `(general_linear_topology
           (adele_ring (k:A ring)) (adele_topology
           k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2)topology` THEN
        RULE_ASSUM_TAC(REWRITE_RULE[radon_measure]) THEN
        ASM_SIMP_TAC[OPEN_IMP_BOREL_IN; CONTINUOUS_MAP_COMPLEX_MUL];
        REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC l57_pgi THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC l57_wcs THEN REWRITE_TAC[NORM_POS_LE] THEN REPEAT CONJ_TAC
          THENL
       [MP_TAC(ISPECL [`k:A ring`;
           `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->complex`;
          `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2.
              (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
              ring)) x y) *
                     u(ring_matrix_mul (adele_ring k) x y)`] l57_pgi) THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_MUL; COMPLEX_NORM_MUL; REAL_POW_2];
        MP_TAC(ISPECL [`k:A ring`;
            `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
            `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2. Cx(&1)`]
          l57_pgi) THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                        COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_LID; ETA_AX];
        MATCH_MP_TAC l57_pgi THEN ASM_REWRITE_TAC[]]]) in
  let l57_rmul = prove
   (`!(m:A measure_space) f c. measure_real_integrable m f
       ==> measure_real_integrable m (\x. f x * c) /\
           measure_real_integral m (\x. f x * c) = measure_real_integral m f *
               c`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]) in
  let l57_ab = prove
   (`!(a:real) (b:real) (n:real). &0 <= a /\ a <= b /\ &0 <= n
     ==> &0 <= a * n /\ a * n <= n * b`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
    SUBST1_TAC(ISPECL [`n:real`; `b:real`] REAL_MUL_SYM) THEN
    ASM_SIMP_TAC[REAL_LE_RMUL]) in
  let l57_tk = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (s:A->bool)
      (u:A->complex) (g:A->complex) (b:A->real).
       topological_group G top /\ topspace top = group_carrier G /\
       second_countable top /\ radon_measure top m /\ sigma_finite_measure m /\
       s IN measure_sets m /\
       continuous_map (top,euclidean) u /\ continuous_map (top,euclidean) g /\
       measure_real_integrable m (\y. norm(g y) * b y) /\
       (!y. y IN group_carrier G
            ==> measure_real_integrable (restrict_measure m s)
                  (\x. norm(u(group_mul G x y)) pow 2) /\
                measure_real_integral (restrict_measure m s)
                  (\x. norm(u(group_mul G x y)) pow 2) <= b y)
       ==> measure_real_integrable (restrict_measure m s)
             (\x. measure_real_integral m
                    (\y. norm(u(group_mul G x y)) pow 2 * norm(g y)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `sigma_finite_measure (restrict_measure (m:A measure_space)
        s)` ASSUME_TAC THENL
     [MATCH_MP_TAC SIGMA_FINITE_MEASURE_RESTRICT THEN ASM_REWRITE_TAC[];
         ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN `!w. open_in top w ==> w IN measure_sets (m:A measure_space)`
    ASSUME_TAC THENL [ASM_SMT_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (restrict_measure (m:A measure_space) s) =
        topspace (subtopology top s) /\
       (!w. open_in (subtopology top s) w ==> w IN measure_sets
           (restrict_measure (m:A measure_space) s))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC RESTRICT_MEASURE_SUBTOPOLOGY_OPEN_SETS THEN
         ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map (prod_topology top (subtopology top
        s),euclidean)
         (\z:A#A. (u:A->complex)(group_mul G (SND z) (FST z))) /\
       continuous_map (prod_topology top (subtopology top s),euclidean)
         (\z:A#A. (g:A->complex)(FST z))` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `(\z:A#A. (u:A->complex)(group_mul G (SND z) (FST z))) =
           u o (\z. group_mul G (SND z) (FST z))` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology`
            THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_INTO_FULLTOPOLOGY THEN
        EXISTS_TAC `s:A->bool` THEN REWRITE_TAC[CONTINUOUS_MAP_SND];
        SUBGOAL_THEN `(\z:A#A. (g:A->complex)(FST z)) = g o FST` SUBST1_TAC
            THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology`
            THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_FST]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable (prod_measure (m:A measure_space)
        (restrict_measure (m:A measure_space) s))
        (lift o (\z:A#A. norm((u:A->complex)(group_mul G (SND z) (FST z))) pow
            2 *
                  norm((g:A->complex)(FST z))))` ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_CX_LIFT THEN MATCH_MP_TAC
         PROD_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `subtopology top (s:A->bool)`]
          THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY] THEN
      REWRITE_TAC[CX_MUL; REAL_POW_2] THEN
      REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC) THEN
      MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(restrict_measure (m:A measure_space)
        s)`; `(\z:A#A. norm((u:A->complex)(group_mul G (SND z) (FST z))) pow 2 *
                  norm((g:A->complex)(FST z)))`] PROD_TONELLI) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2; NORM_POS_LE];
        MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[l57_rmul];
        MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRABLE_POS_MONO]
         `!m (f:A->real) g. measure_measurable m (lift o f) /\
            measure_real_integrable m g /\
            (!x. x IN measure_carrier m ==> &0 <= f x /\ f x <= g x)
            ==> measure_real_integrable m f`) THEN
        EXISTS_TAC `\y:A. norm((g:A->complex) y) * (b:A->real) y` THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`m:A measure_space`; `(restrict_measure (m:A
             measure_space) s)`; `(\z:A#A. norm((u:A->complex)(group_mul G
             (SND z) (FST z))) pow 2 *
                  norm((g:A->complex)(FST z)))`]
            PROD_SECTION_INTEGRAL_MEASURABLE) THEN
          ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
           [SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2; NORM_POS_LE]; SIMP_TAC[]];
          X_GEN_TAC `y:A` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
           [ASM_MESON_TAC[]; ALL_TAC] THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
          STRIP_TAC THEN REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[l57_rmul] THEN
          MATCH_MP_TAC l57_ab THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
          MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
          ASM_REWRITE_TAC[REAL_LE_POW_2]]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(restrict_measure (m:A measure_space)
        s)`; `(\z:A#A. norm((u:A->complex)(group_mul G (SND z) (FST z))) pow 2 *
                  norm((g:A->complex)(FST z)))`] PROD_FUBINI_POS_SWAP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2; NORM_POS_LE]; ALL_TAC] THEN
    REWRITE_TAC[FST; SND] THEN SIMP_TAC[]) in
  prove
   (`
   !(k:A ring) (alpha:real) (beta:real)
       (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool)
       (xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))->complex)
       (sg:real)
           (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->complex)
           (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->complex).
        number_field k /\ &0 < alpha /\ s SUBSET det_norm_slab k alpha beta /\
        fundamental_domain
          (IMAGE (ring_matrix_map (adele_map k))
             (group_carrier(general_linear_group k:(A^2^2)group)))
          (\a g. ring_matrix_mul (adele_ring k) a g)
          (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
              (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
              (adele_topology k)) m) (det_norm_slab k alpha beta)) s /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
            xi /\
        has_modulus k xi sg /\
        is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
        continuous_map ((general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)),euclidean) u /\ u IN measure_lp
            (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
            (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool)) (&2) /\
        continuous_map ((general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)),euclidean) g /\
        compact_in (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) ((general_linear_topology (adele_ring (k:A
            ring)) (adele_topology k)) closure_of
          {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
              (adele_topology k)) /\ ~(g z = Cx(&0))})
        ==> conv_op k g u IN measure_lp (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
            (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool)) (&2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN measure_sets (@m.
        haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)) m)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool) IN measure_sets (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)` ASSUME_TAC THENL
     [SUBGOAL_THEN
         `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool) IN measure_sets (restrict_measure (@m.
         haar_measure (general_linear_group(adele_ring (k:A ring)))
         (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)) m)
        (det_norm_slab (k:A ring) alpha beta))` MP_TAC THENL
       [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)) =
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN s ==>
        x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        alpha <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
        idele_norm k (ring_matrix_det (adele_ring k) x) <= beta`
    ASSUME_TAC THENL
     [UNDISCH_TAC
         `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool) SUBSET det_norm_slab (k:A ring) alpha beta`
      THEN REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)group)
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)` ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN `second_countable ((general_linear_topology (adele_ring (k:A
        ring)) (adele_topology
        k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)topology)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY]; ALL_TAC]
         THEN
    SUBGOAL_THEN `sigma_finite_measure ((@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k))
        m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)measure_space)` ASSUME_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
      MAP_EVERY EXISTS_TAC
       [`general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
           A->bool)->bool))^2^2)group`;
        `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)topology`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x
        y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. group_mul (general_linear_group(adele_ring (k:A ring))) x
        y =
      ring_matrix_mul (adele_ring k) x y` ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN topspace (general_linear_topology (adele_ring
        (k:A ring)) (adele_topology k)) /\ ~(x IN (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) closure_of
        {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) /\
            ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex) z = Cx(&0))})
        ==> g x = Cx(&0)` ASSUME_TAC THENL
     [X_GEN_TAC
         `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2` THEN STRIP_TAC THEN
      SUBGOAL_THEN `{z | z IN topspace (general_linear_topology (adele_ring
          (k:A ring)) (adele_topology k)) /\
          ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) z = Cx(&0))}
        SUBSET (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) closure_of
        {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) /\
            ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex) z = Cx(&0))}` MP_TAC
      THENL [MATCH_MP_TAC CLOSURE_OF_SUBSET THEN SET_TAC[]; ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map ((general_linear_topology (adele_ring (k:A
        ring)) (adele_topology k)),euclidean)
      (right_convolution (general_linear_group(adele_ring (k:A ring))) (@m.
          haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)
         (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2->complex)
             (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2->complex))` ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_RIGHT_CONVOLUTION THEN
      EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
          (adele_topology k)) closure_of
        {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) /\
            ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex) z = Cx(&0))}` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN s ==>
      right_convolution (general_linear_group(adele_ring (k:A ring))) (@m.
          haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)
         (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2->complex)
             (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2->complex) x = conv_op k g u x`
    ASSUME_TAC THENL
     [X_GEN_TAC
         `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
          `(x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
        (k:A ring)))` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[conv_op]; ALL_TAC] THEN
    SUBGOAL_THEN
        `!y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. y IN group_carrier(general_linear_group(adele_ring
        (k:A ring))) ==>
        measure_real_integrable (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
            (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool))
          (\x. norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
              k) x y)) pow 2) /\
        measure_real_integral (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
            (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool))
          (\x. norm(u(ring_matrix_mul (adele_ring k) x y)) pow 2) <= (max
              (alpha rpow --sg) (beta rpow --sg) / min (alpha rpow --sg) (beta
              rpow --sg)) *
          idele_norm (k:A ring) (ring_matrix_det (adele_ring k) y) rpow sg *
          measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)) m)
              (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool)) (\x.
              norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x) pow 2)`
    ASSUME_TAC THENL
     [X_GEN_TAC
         `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
           `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool`;
          `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))->complex`; `sg:real`;
              `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->complex`;
              `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->complex`;
          `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2`]
              RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION)
              THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN SIMP_TAC[IN_MEASURE_LP_2_COMPLEX];
        MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
            `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool`;
          `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))->complex`; `sg:real`;
              `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->complex`;
              `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2`] RIGHT_TRANSLATE_NORM_POW_2_INTEGRAL_LE_SLAB)
              THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable ((@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k))
        m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)measure_space)
        (\y. norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2->complex) y) * (max (alpha rpow --sg)
            (beta rpow --sg) / min (alpha rpow --sg) (beta rpow --sg)) *
          idele_norm (k:A ring) (ring_matrix_det (adele_ring k) y) rpow sg *
          measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)) m)
              (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool)) (\x.
              norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x) pow 2))` ASSUME_TAC THENL
     [SUBGOAL_THEN
         `(\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2.
         norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->complex) y) * (max (alpha rpow --sg) (beta rpow
         --sg) / min (alpha rpow --sg) (beta rpow --sg)) *
          idele_norm (k:A ring) (ring_matrix_det (adele_ring k) y) rpow sg *
          measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)) m)
              (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool)) (\x.
              norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x) pow 2)) =
        (\y. ((max (alpha rpow --sg) (beta rpow --sg) / min (alpha rpow --sg)
            (beta rpow --sg)) * measure_real_integral (restrict_measure (@m.
            haar_measure (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
            (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool)) (\x.
            norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2->complex) x) pow 2)) *
             (norm(g y) * idele_norm k (ring_matrix_det (adele_ring k) y) rpow
                 sg))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_LMUL]
       `!m (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->real) c. measure_real_integrable m f
          ==> measure_real_integrable m (\x. c * f x)`) THEN
      MATCH_MP_TAC HAAR_GL2_INTEGRABLE_NORM_IDELE_NORM_DET_RPOW THEN
          ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_MEASURE_LP_2_COMPLEX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
      EXISTS_TAC `right_convolution (general_linear_group(adele_ring (k:A
          ring)))
        (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
            (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex)
            (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN
           ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN EXISTS_TAC
            `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)topology` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(SMT[MEASURE_REAL_INTEGRABLE_POS_MONO]
     `!m (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->real) g. measure_measurable m (lift o f) /\
        measure_real_integrable m g /\
        (!x. x IN measure_carrier m ==> &0 <= f x /\ f x <= g x)
        ==> measure_real_integrable m f`) THEN
    EXISTS_TAC
        `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. measure_real_integral (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (\y. norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
            (k:A ring)) x y)) pow 2 *
             norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2->complex) y)) *
        measure_real_integral (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m) (\y. norm(g y))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
      EXISTS_TAC `lift o
          (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2. norm(right_convolution
        (general_linear_group(adele_ring (k:A ring))) (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
        (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex)
            (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex) x) pow 2)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN
           ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_MEASURABLE_CX_LIFT THEN
        MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN EXISTS_TAC
            `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)topology` THEN
        ASM_REWRITE_TAC[REAL_POW_2; CX_MUL] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THEN
        MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
        MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
        TRY(CONV_TAC(RAND_CONV ETA_CONV)) THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[o_THM]];
      MATCH_MP_TAC(MESON[l57_rmul]
       `!m (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->real) c. measure_real_integrable m f
          ==> measure_real_integrable m (\x. f x * c)`) THEN
      MP_TAC(ISPECL [`general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2)group`;
        `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)topology`; `(@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k))
            m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)measure_space`;
            `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool`;
        `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
            `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
            `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2. (max (alpha rpow --sg) (beta rpow --sg) / min
            (alpha rpow --sg) (beta rpow --sg)) *
          idele_norm (k:A ring) (ring_matrix_det (adele_ring k) y) rpow sg *
          measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)) m)
              (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool)) (\x.
              norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x) pow 2)`] l57_tk) THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      X_GEN_TAC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC l57_cvb THEN
      ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The adjoint of right convolution for the weighted pairing: for a          *)
(* continuous Ls-xi function u with modulus sg that is L2 on a slab          *)
(* fundamental domain s, an L2 function v and a continuous g with compact    *)
(* support, conv_op k g u and conv_op k (spectrum_flat k sg g) v are L2      *)
(* on s, and the pairing of conv_op k g u with v weighted by the idele       *)
(* norm of the determinant to the power --sg equals the weighted pairing     *)
(* of u with conv_op k (spectrum_flat k sg g) v.                             *)
(* ------------------------------------------------------------------------- *)

let ADJOINT_RIGHT_CONV_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION =
  let l57_cfub = prove
   (`!(m1:A measure_space) (m2:B measure_space) (kf:A#B->complex) (c:A->real).
       sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
       measure_measurable (prod_measure m1 m2) kf /\
       (!a. a IN measure_carrier m1
            ==> measure_real_integrable m2 (\b. norm(kf(a,b))) /\
                measure_real_integral m2 (\b. norm(kf(a,b))) <= c a) /\
       measure_real_integrable m1 c
       ==> measure_integrable (prod_measure m1 m2) kf /\
           measure_integral m1 (\a. measure_integral m2 (\b. kf(a,b))) =
           measure_integral m2 (\b. measure_integral m1 (\a. kf(a,b)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_measurable (prod_measure (m1:A measure_space)
        (m2:B measure_space)) (lift o (\z. norm((kf:A#B->complex) z)))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `lift o (\z. norm((kf:A#B->complex) z)) =
                    (lift o norm) o kf` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable (prod_measure (m1:A measure_space)
        (m2:B measure_space)) (\z. norm((kf:A#B->complex) z))` ASSUME_TAC THENL
     [MATCH_MP_TAC PROD_TONELLI THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRABLE_POS_MONO]
         `!m (f:A->real) g. measure_measurable m (lift o f) /\
            measure_real_integrable m g /\
            (!x. x IN measure_carrier m ==> &0 <= f x /\ f x <= g x)
            ==> measure_real_integrable m f`) THEN
        EXISTS_TAC `c:A->real` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
             `\z. norm((kf:A#B->complex) z)`]
                 PROD_SECTION_INTEGRAL_MEASURABLE) THEN
          ASM_REWRITE_TAC[NORM_POS_LE] THEN SIMP_TAC[];
          REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
          ASM_SIMP_TAC[NORM_POS_LE]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable (prod_measure (m1:A measure_space)
        (m2:B measure_space)) (kf:A#B->complex)` ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `lift o (\x. (kf:A#B->complex) x$i) =
                    (\z:complex. lift(z$i)) o kf` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_LIFT_COMPONENT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `kf:A#B->complex`] PROD_FUBINI_VECTOR) THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `kf:A#B->complex`] PROD_FUBINI_VECTOR_SWAP) THEN
    ASM_SIMP_TAC[]) in
  let l57_ccnj = prove
   (`!(tp:B topology) f.
       continuous_map (tp,euclidean) f
       ==> continuous_map (tp,euclidean) (\x. cnj(f x))`,
    (* Multivariate/canal.ml *)
    MATCH_ACCEPT_TAC CONTINUOUS_MAP_CNJ) in
  let l57_flc = prove
   (`!(k:A ring) (sg:real)
       (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex).
       number_field k /\ continuous_map ((general_linear_topology (adele_ring
           (k:A ring)) (adele_topology k)),euclidean) g /\
       compact_in (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) ((general_linear_topology (adele_ring (k:A
           ring)) (adele_topology k)) closure_of
         {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) /\ ~(g z = Cx(&0))})
       ==> continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) (spectrum_flat k sg g) /\
           compact_in (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k)) ((general_linear_topology (adele_ring (k:A
               ring)) (adele_topology k)) closure_of
             {z | z IN topspace (general_linear_topology (adele_ring (k:A
                 ring)) (adele_topology k)) /\ ~(spectrum_flat k sg g z =
                 Cx(&0))})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)group)
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)` MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN `continuous_map ((general_linear_topology (adele_ring (k:A
        ring)) (adele_topology k)),(general_linear_topology (adele_ring (k:A
        ring)) (adele_topology k)))
      (\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2. group_inv (general_linear_group(adele_ring (k:A ring)))
          y)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC
          `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2.
          cnj((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)
        (group_inv (general_linear_group(adele_ring (k:A ring))) y)) *
        Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow --sg)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; spectrum_flat] THEN
        SIMP_TAC[];
        MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
            ASM_SIMP_TAC[CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW] THEN
        MATCH_MP_TAC l57_ccnj THEN
        SUBGOAL_THEN
            `(\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2.
            (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex)
            (group_inv (general_linear_group(adele_ring (k:A ring))) y)) =
          g o (\y. group_inv (general_linear_group(adele_ring k)) y)`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
            (adele_topology
            k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)topology` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `IMAGE
        (\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. group_inv (general_linear_group(adele_ring
      (k:A ring))) y) ((general_linear_topology (adele_ring (k:A ring))
          (adele_topology k)) closure_of
         {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) /\
             ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
             A->bool)->bool))^2^2->complex) z = Cx(&0))})` THEN
    REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    SUBGOAL_THEN `compact_in (general_linear_topology (adele_ring (k:A ring))
        (adele_topology k)) (IMAGE
        (\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. group_inv
      (general_linear_group(adele_ring (k:A ring))) y)
          ((general_linear_topology (adele_ring (k:A ring)) (adele_topology
          k)) closure_of
         {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) /\
             ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
             A->bool)->bool))^2^2->complex) z = Cx(&0))}))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
          (adele_topology
          k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)topology` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC
        `z:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN
        `(z:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
      (k:A ring)))` ASSUME_TAC THENL
     [ASM_SMT_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]; ALL_TAC] THEN
    EXISTS_TAC `group_inv (general_linear_group(adele_ring (k:A ring)))
        (z:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)` THEN
    ASM_SIMP_TAC[GROUP_INV_INV] THEN
    SUBGOAL_THEN `{z | z IN topspace (general_linear_topology (adele_ring (k:A
        ring)) (adele_topology k)) /\
        ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) z = Cx(&0))}
        SUBSET (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) closure_of
        {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) /\
            ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex) z = Cx(&0))}` MP_TAC
    THENL [MATCH_MP_TAC CLOSURE_OF_SUBSET THEN SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    UNDISCH_TAC `~(spectrum_flat (k:A ring) sg
        (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) z = Cx(&0))` THEN
    ASM_REWRITE_TAC[spectrum_flat] THEN
    ASM_CASES_TAC
        `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) (group_inv (general_linear_group(adele_ring
      (k:A ring))) z) = Cx(&0)` THEN
    ASM_REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO]) in
  let l57_p2 = prove
   (`!(k:A ring) (alpha:real) (beta:real)
       (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool)
       (xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))->complex)
      (sg:real)
          (v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)
          (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex).
       number_field k /\ &0 < alpha /\ s SUBSET det_norm_slab k alpha beta /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
            (group_carrier(general_linear_group k:(A^2^2)group)))
         (\a g. ring_matrix_mul (adele_ring k) a g)
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) m) (det_norm_slab k alpha beta)) s /\
       group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
           xi /\
       has_modulus k xi sg /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi v /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) v /\ v IN measure_lp
           (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool)) (&2) /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) g /\
       compact_in (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) ((general_linear_topology (adele_ring (k:A
           ring)) (adele_topology k)) closure_of
         {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) /\ ~(g z = Cx(&0))})
       ==> conv_op k (spectrum_flat k sg g) v IN measure_lp (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool)) (&2)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `sg:real`;
        `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex`] l57_flc) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC
        CONV_OP_IN_MEASURE_LP_2_SLAB_FUNDAMENTAL_DOMAIN THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`;
        `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))->complex`; `sg:real`] THEN
    ASM_REWRITE_TAC[]) in
  let l57_cinv = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->real^N).
       haar_measure G top m /\ second_countable top /\
       right_invariant_measure G m
       ==> (measure_integrable m (\x. f(group_inv G x)) <=>
            measure_integrable m f) /\
           measure_integral m (\x. f(group_inv G x)) = measure_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(GEN `i:num` (ISPECL [`G:A group`; `top:A topology`; `m:A
        measure_space`;
      `\x:A. (f:A->real^N) x$i`] HAAR_MEASURE_REAL_INTEGRAL_INV)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[measure_integrable; measure_integral]) in
  let l57_kx = prove
   (`!(k:A ring) (alpha:real) (beta:real)
       (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool)
       (xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))->complex)
      (sg:real)
          (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)
          (v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)
          (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2).
       number_field k /\ &0 < alpha /\ s SUBSET det_norm_slab k alpha beta /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
            (group_carrier(general_linear_group k:(A^2^2)group)))
         (\a g. ring_matrix_mul (adele_ring k) a g)
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) m) (det_norm_slab k alpha beta)) s /\
       group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
           xi /\
       has_modulus k xi sg /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) u /\ u IN measure_lp
           (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool)) (&2) /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) v /\ v IN measure_lp
           (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool)) (&2) /\
       y IN group_carrier(general_linear_group(adele_ring k))
       ==> measure_real_integrable (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool))
           (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2.
           norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
           A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
           ring))
           (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2)
           (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2))) *
           norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
           A->bool)->bool))^2^2->complex) x) *
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg) /\
           measure_real_integral (restrict_measure (@m. haar_measure
               (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k)) m)
               (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2->bool))
               (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2.
               norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
               (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul
               (adele_ring (k:A ring))
               (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2)
               (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2))) *
               norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
               (num->A->bool)->bool))^2^2->complex) x) *
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg) <= (max
            (alpha rpow --sg) (beta rpow --sg) / &2) * ((max (alpha rpow --sg)
            (beta rpow --sg) / min (alpha rpow --sg) (beta rpow --sg)) *
          idele_norm (k:A ring) (ring_matrix_det (adele_ring k) y) rpow sg *
          measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)) m)
              (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool)) (\x.
              norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x) pow 2) +
              measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)) m)
              (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool)) (\x.
              norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x) pow 2))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN measure_sets (@m.
        haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)) m)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool) IN measure_sets (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)` ASSUME_TAC THENL
     [SUBGOAL_THEN
         `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool) IN measure_sets (restrict_measure (@m.
         haar_measure (general_linear_group(adele_ring (k:A ring)))
         (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)) m)
        (det_norm_slab (k:A ring) alpha beta))` MP_TAC THENL
       [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)) =
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN s ==>
        x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        alpha <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
        idele_norm k (ring_matrix_det (adele_ring k) x) <= beta`
    ASSUME_TAC THENL
     [UNDISCH_TAC
         `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool) SUBSET det_norm_slab (k:A ring) alpha beta`
      THEN REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
        `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool`;
      `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))->complex`; `sg:real`;
          `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
          `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
      `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2`]
          RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_MEASURE_LP_2_COMPLEX]
        THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
        `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool`;
      `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))->complex`; `sg:real`;
          `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
          `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2`] RIGHT_TRANSLATE_NORM_POW_2_INTEGRAL_LE_SLAB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    UNDISCH_TAC
        `(v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) IN measure_lp (restrict_measure (@m.
        haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)) (&2)` THEN
    REWRITE_TAC[IN_MEASURE_LP_2_COMPLEX] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex`;
        `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex`;
      `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2`; `--sg:real`]
          HAAR_GL2_MEASURABLE_RIGHT_TRANSLATE_WEIGHTED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `&0 <= max (alpha rpow --sg) (beta rpow --sg) / &2`
        ASSUME_TAC THENL
     [MP_TAC(ISPECL [`alpha:real`; `--sg:real`] RPOW_POS_LT) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool))
        (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. (max (alpha rpow --sg) (beta rpow --sg) / &2) *
        (norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
            ring))
            (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)
            (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) pow 2 +
            norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2->complex) x) pow 2))` ASSUME_TAC THENL
     [MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_LMUL]
       `!m (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->real) c. measure_real_integrable m f
          ==> measure_real_integrable m (\x. c * f x)`) THEN
      MP_TAC(ISPECL [`(restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)
          (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool)):((((A->complex)->complex)#((A->bool)->
          (num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2.
          norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
          ring))
          (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)
          (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))) pow 2`;
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2.
          norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex) x) pow 2`]
        MEASURE_REAL_INTEGRAL_ADD) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN s ==> &0 <=
        norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring))
        (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)
        (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) *
        norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) x) *
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg /\
            norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
            ring))
            (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)
            (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) *
            norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2->complex) x) *
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg <= (max
            (alpha rpow --sg) (beta rpow --sg) / &2) *
        (norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
            ring))
            (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)
            (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) pow 2 +
            norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2->complex) x) pow 2)`
    ASSUME_TAC THENL
     [X_GEN_TAC
         `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
          `(x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2) IN s`)) THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`alpha:real`; `beta:real`;
        `idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
            (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))`;
        `--sg:real`] RPOW_MIN_MAX_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC
          `((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring))
        (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)
            (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))` NORM_POS_LE) THEN
      MP_TAC(ISPEC
          `((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) x)` NORM_POS_LE) THEN
      SPEC_TAC(`norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
          (k:A ring))
        (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)
            (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))`, `a:real`) THEN
      SPEC_TAC(`norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2->complex) x)`, `b:real`) THEN
      SPEC_TAC(`idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
          (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))
        rpow --sg`, `w:real`) THEN
      SPEC_TAC(`max (alpha rpow --sg) (beta rpow --sg)`, `M:real`) THEN
      REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `&0 <= (w:real) /\ &0 <= (M:real) - w /\ &0 <= M`
          STRIP_ASSUME_TAC
      THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= (a:real) * b` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= (a:real) * b * w` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= ((a:real) * b) * ((M:real) - w)` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= (M:real) * ((a:real) - b) pow 2` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool))
        (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2.
        norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring))
        (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)
        (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) *
        norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) x) *
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg)` ASSUME_TAC
            THENL
     [MATCH_MP_TAC(SMT[MEASURE_REAL_INTEGRABLE_POS_MONO]
       `!m (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->real) g. measure_measurable m (lift o f) /\
          measure_real_integrable m g /\
          (!x. x IN measure_carrier m ==> &0 <= f x /\ f x <= g x)
          ==> measure_real_integrable m f`) THEN
      EXISTS_TAC
          `(\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2. (max (alpha rpow --sg) (beta rpow --sg) / &2) *
        (norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
            ring))
            (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)
            (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) pow 2 +
            norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2->complex) x) pow 2))` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN ASM_REWRITE_TAC[]
          THEN MATCH_MP_TAC MEASURE_MEASURABLE_CX_LIFT THEN
      MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN EXISTS_TAC
          `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
          k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)topology` THEN
      ASM_REWRITE_TAC[CX_MUL] THEN
      REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `measure_real_integral (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool))
        (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. (max (alpha rpow --sg) (beta rpow --sg) / &2) *
        (norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
            ring))
            (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)
            (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) pow 2 +
            norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2->complex) x) pow 2))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`(restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)
          (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool)):((((A->complex)->complex)#((A->bool)->
          (num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2.
          norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
          ring))
          (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)
          (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))) pow 2`;
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2.
          norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex) x) pow 2`]
        MEASURE_REAL_INTEGRAL_ADD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`(restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)
          (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool)):((((A->complex)->complex)#((A->bool)->
          (num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
        `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2.
            norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
            ring))
           (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
               bool)->bool))^2^2)
               (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2))) pow 2 +
               norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
               (num->A->bool)->bool))^2^2->complex) x) pow 2`; `max (alpha
               rpow --sg) (beta rpow --sg) / &2`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]
          THEN
      ASM_REAL_ARITH_TAC]) in
  let l57_kb = prove
   (`!(k:A ring) (alpha:real) (beta:real)
       (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool)
       (xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))->complex)
      (sg:real)
          (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)
          (v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)
          (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex).
       number_field k /\ &0 < alpha /\ s SUBSET det_norm_slab k alpha beta /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
            (group_carrier(general_linear_group k:(A^2^2)group)))
         (\a g. ring_matrix_mul (adele_ring k) a g)
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) m) (det_norm_slab k alpha beta)) s /\
       group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
           xi /\
       has_modulus k xi sg /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) u /\ u IN measure_lp
           (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool)) (&2) /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) v /\ v IN measure_lp
           (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool)) (&2) /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) g /\
       compact_in (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) ((general_linear_topology (adele_ring (k:A
           ring)) (adele_topology k)) closure_of
         {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) /\ ~(g z = Cx(&0))})
       ==> ?c. measure_real_integrable (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m) c /\
               !y. y IN group_carrier(general_linear_group(adele_ring k))
                   ==> measure_real_integrable (restrict_measure (@m.
                       haar_measure (general_linear_group(adele_ring (k:A
                       ring))) (general_linear_topology (adele_ring (k:A
                       ring)) (adele_topology k)) m)
                       (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2->bool))
                       (\x:(((A->complex)->complex)#((A->bool)->(num->A->
                       bool)#(num->A->bool)->bool))^2^2.
                       norm((u:(((A->complex)->complex)#((A->bool)->(num->A->
                       bool)#(num->A->bool)->bool))^2^2->
                       complex)(ring_matrix_mul (adele_ring (k:A ring))
                       (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)
                       (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2))) *
                       norm((g:(((A->complex)->complex)#((A->bool)->(num->A->
                       bool)#(num->A->bool)->bool))^2^2->complex) y) *
                       norm((v:(((A->complex)->complex)#((A->bool)->(num->A->
                       bool)#(num->A->bool)->bool))^2^2->complex) x) *
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg) /\
                       measure_real_integral (restrict_measure (@m.
                           haar_measure (general_linear_group(adele_ring (k:A
                           ring))) (general_linear_topology (adele_ring (k:A
                           ring)) (adele_topology k)) m)
                           (s:(((A->complex)->complex)#((A->bool)->(num->A->
                           bool)#(num->A->bool)->bool))^2^2->bool))
                           (\x:(((A->complex)->complex)#((A->bool)->(num->A->
                           bool)#(num->A->bool)->bool))^2^2.
                           norm((u:(((A->complex)->complex)#((A->bool)->(num->
                           A->bool)#(num->A->bool)->bool))^2^2->
                           complex)(ring_matrix_mul (adele_ring (k:A ring))
                           (x:(((A->complex)->complex)#((A->bool)->(num->A->
                           bool)#(num->A->bool)->bool))^2^2)
                           (y:(((A->complex)->complex)#((A->bool)->(num->A->
                           bool)#(num->A->bool)->bool))^2^2))) *
                           norm((g:(((A->complex)->complex)#((A->bool)->(num->
                           A->bool)#(num->A->bool)->bool))^2^2->complex) y) *
                           norm((v:(((A->complex)->complex)#((A->bool)->(num->
                           A->bool)#(num->A->bool)->bool))^2^2->complex) x) *
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg) <= c y`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC
        `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2.
        norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) y) * ((max (alpha rpow --sg) (beta rpow
        --sg) / &2) * ((max (alpha rpow --sg) (beta rpow --sg) / min (alpha
        rpow --sg) (beta rpow --sg)) *
          idele_norm (k:A ring) (ring_matrix_det (adele_ring k) y) rpow sg *
          measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)) m)
              (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool)) (\x.
              norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x) pow 2) +
              measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)) m)
              (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool)) (\x.
              norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x) pow 2)))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
         `(\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2.
         norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->complex) y) * ((max (alpha rpow --sg) (beta rpow
         --sg) / &2) * ((max (alpha rpow --sg) (beta rpow --sg) / min (alpha
         rpow --sg) (beta rpow --sg)) *
          idele_norm (k:A ring) (ring_matrix_det (adele_ring k) y) rpow sg *
          measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)) m)
              (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool)) (\x.
              norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x) pow 2) +
              measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)) m)
              (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool)) (\x.
              norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x) pow 2)))) =
        (\y. ((max (alpha rpow --sg) (beta rpow --sg) / &2) * (max (alpha rpow
            --sg) (beta rpow --sg) / min (alpha rpow --sg) (beta rpow --sg)) *
          measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)) m)
              (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool)) (\x.
              norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x) pow 2)) * (norm(g y) *
              idele_norm (k:A ring) (ring_matrix_det (adele_ring k) y) rpow
              sg) +
          ((max (alpha rpow --sg) (beta rpow --sg) / &2) *
              measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)) m)
              (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool)) (\x.
              norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x) pow 2)) *
          (norm(g y) * idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
              y) rpow &0))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; RPOW_0] THEN BETA_TAC THEN GEN_TAC THEN
           REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_ADD]
       `!(m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2)measure_space)
           (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->real)
           (h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->real).
          measure_real_integrable m f /\ measure_real_integrable m h
          ==> measure_real_integrable m (\x. f x + h x)`) THEN
      CONJ_TAC THEN
      MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_LMUL]
       `!(m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2)measure_space)
           (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->real) (c:real).
          measure_real_integrable m f
          ==> measure_real_integrable m (\x. c * f x)`) THEN
      MATCH_MP_TAC HAAR_GL2_INTEGRABLE_NORM_IDELE_NORM_DET_RPOW THEN
          ASM_REWRITE_TAC[];
      X_GEN_TAC
          `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
          `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool`;
        `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))->complex`; `sg:real`;
            `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
            `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
        `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2`] l57_kx) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(BETA_RULE(ISPECL [`(restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)
          (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool))`;
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2.
          norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
          ring))
          (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)
          (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))) *
          norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex) x) *
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg`;
            `norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2->complex) y)`]
            MEASURE_REAL_INTEGRAL_LMUL)) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
          `(\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2.
          norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
          ring))
          (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)
          (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))) *
          norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex) y) *
          norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex) x) *
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg) =
        (\x. norm(g y) * norm(u(ring_matrix_mul (adele_ring k) x y)) * norm(v
            x) *
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg)` SUBST1_TAC
            THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN GEN_TAC THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]]) in
  let l57_km = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (s:A->bool)
      (u:A->complex) (g:A->complex) (v:A->complex) (w:A->complex).
       topological_group G top /\ topspace top = group_carrier G /\
       second_countable top /\ radon_measure top m /\ sigma_finite_measure m /\
       s IN measure_sets m /\
       continuous_map (top,euclidean) u /\ continuous_map (top,euclidean) g /\
       continuous_map (top,euclidean) v /\ continuous_map (top,euclidean) w
       ==> measure_measurable (prod_measure m (restrict_measure m s))
             (\z:A#A. (u(group_mul G (SND z) (FST z)) * g(FST z)) *
                      (cnj(v(SND z)) * w(SND z))) /\
           measure_measurable (prod_measure m (restrict_measure m s))
             (\z:A#A. u(SND z) *
                      (cnj(v(group_mul G (SND z) (FST z)) * g(FST z)) *
                       w(SND z)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `sigma_finite_measure (restrict_measure (m:A measure_space) s)`
    ASSUME_TAC THENL [MATCH_MP_TAC SIGMA_FINITE_MEASURE_RESTRICT THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN `!t. open_in top t ==> t IN measure_sets (m:A measure_space)`
    ASSUME_TAC THENL [ASM_MESON_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (restrict_measure (m:A measure_space) s) =
       topspace (subtopology top s) /\
       (!t. open_in (subtopology top s) t
            ==> t IN measure_sets (restrict_measure (m:A measure_space) s))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC RESTRICT_MEASURE_SUBTOPOLOGY_OPEN_SETS THEN
         ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `!f:A->complex. continuous_map (top,euclidean) f
       ==> continuous_map (prod_topology top (subtopology top s),euclidean)
             (\z:A#A. f(group_mul G (SND z) (FST z))) /\
           continuous_map (prod_topology top (subtopology top s),euclidean)
             (\z:A#A. f(FST z)) /\
           continuous_map (prod_topology top (subtopology top s),euclidean)
             (\z:A#A. f(SND z))` ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `(\z:A#A. (f:A->complex)(group_mul G (SND z) (FST z))) =
           f o (\z. group_mul G (SND z) (FST z))` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology`
            THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_INTO_FULLTOPOLOGY THEN
        EXISTS_TAC `s:A->bool` THEN REWRITE_TAC[CONTINUOUS_MAP_SND];
        SUBGOAL_THEN `(\z:A#A. (f:A->complex)(FST z)) = f o FST` SUBST1_TAC
            THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology`
            THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
        SUBGOAL_THEN `(\z:A#A. (f:A->complex)(SND z)) = f o SND` SUBST1_TAC
            THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology`
            THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_INTO_FULLTOPOLOGY
            THEN
        EXISTS_TAC `s:A->bool` THEN REWRITE_TAC[CONTINUOUS_MAP_SND]];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC PROD_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `subtopology top (s:A->bool)`] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY] THEN
    REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC) ORELSE
           MATCH_MP_TAC l57_ccnj) THEN
    ASM_SIMP_TAC[]) in
  let l57_icnj = prove
   (`!(m:A measure_space) (f:A->complex).
       cnj(measure_integral m f) = measure_integral m (\x. cnj(f x))`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `!h:A->real. measure_real_integrable m (\x. --(h x)) <=>
                              measure_real_integrable m h` ASSUME_TAC THENL
     [GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
       [MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`; `\x:A. --((h:A->real) x)`;
          `--(&1:real)`] MEASURE_REAL_INTEGRAL_LMUL));
        MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`; `h:A->real`;
            `--(&1:real)`]
          MEASURE_REAL_INTEGRAL_LMUL))] THEN
      ASM_REWRITE_TAC[REAL_MUL_LNEG; REAL_MUL_LID; REAL_NEG_NEG; ETA_AX] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable m (\x. cnj((f:A->complex) x)) <=>
                  measure_integrable m f` ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2;
        ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`] THEN
      REWRITE_TAC[MESON[] `(!i. i = 1 \/ i = 2 ==> P i) <=> P 1 /\ P 2`] THEN
      REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `measure_integrable m (f:A->complex)` THEN
    ASM_REWRITE_TAC[measure_integral] THENL
     [ALL_TAC; REWRITE_TAC[COMPLEX_VEC_0; CNJ_CX]] THEN
    SUBGOAL_THEN `measure_real_integrable m (\x. Im((f:A->complex) x))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `measure_integrable m (f:A->complex)` THEN
      REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN
      DISCH_THEN(MP_TAC o SPEC `2`) THEN REWRITE_TAC[IM_DEF] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_CNJ; IM_CNJ] THEN REWRITE_TAC[RE_DEF; IM_DEF]
        THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
    MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`; `\x:A. Im((f:A->complex) x)`;
      `--(&1:real)`] MEASURE_REAL_INTEGRAL_LMUL)) THEN
    ASM_REWRITE_TAC[REAL_MUL_LNEG; REAL_MUL_LID] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let l57_lhs = prove
   (`!(k:A ring) (alpha:real) (beta:real)
       (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool)
       (xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))->complex)
      (sg:real)
          (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)
          (v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)
          (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex).
       number_field k /\ &0 < alpha /\ s SUBSET det_norm_slab k alpha beta /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
            (group_carrier(general_linear_group k:(A^2^2)group)))
         (\a g. ring_matrix_mul (adele_ring k) a g)
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) m) (det_norm_slab k alpha beta)) s /\
       group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
           xi /\
       has_modulus k xi sg /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi v /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) u /\ continuous_map
           ((general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)),euclidean) v /\
       u IN measure_lp (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool)) (&2) /\ v IN measure_lp (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool)) (&2) /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) g /\
       compact_in (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) ((general_linear_topology (adele_ring (k:A
           ring)) (adele_topology k)) closure_of
         {x | x IN topspace (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) /\ ~(g x = Cx(&0))})
       ==> measure_integral (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool))
           (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2. conv_op k g u x * cnj(v x) *
             Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg)) =
           measure_integral (@m. haar_measure (general_linear_group(adele_ring
               (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k)) m)
               (\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2. measure_integral (restrict_measure (@m.
               haar_measure (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k)) m)
               (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2->bool))
               (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2.
             ((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                 bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring k) x
                 y) *
                 (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool))^2^2->complex) y) *
             (cnj((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2->complex) x) * Cx(idele_norm k
                 (ring_matrix_det (adele_ring k) x) rpow --sg))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN measure_sets (@m.
        haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)) m)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool) IN measure_sets (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)` ASSUME_TAC THENL
     [SUBGOAL_THEN
         `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool) IN measure_sets (restrict_measure (@m.
         haar_measure (general_linear_group(adele_ring (k:A ring)))
         (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)) m)
        (det_norm_slab (k:A ring) alpha beta))` MP_TAC THENL
       [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)) =
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN s ==>
        x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        alpha <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
        idele_norm k (ring_matrix_det (adele_ring k) x) <= beta`
    ASSUME_TAC THENL
     [UNDISCH_TAC
         `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool) SUBSET det_norm_slab (k:A ring) alpha beta`
      THEN REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)group)
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)` ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN `second_countable ((general_linear_topology (adele_ring (k:A
        ring)) (adele_topology
        k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)topology)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY]; ALL_TAC]
         THEN
    SUBGOAL_THEN `sigma_finite_measure ((@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k))
        m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)measure_space)` ASSUME_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
      MAP_EVERY EXISTS_TAC
       [`general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
           A->bool)->bool))^2^2)group`;
        `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)topology`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x
        y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. group_mul (general_linear_group(adele_ring (k:A ring))) x
        y =
      ring_matrix_mul (adele_ring k) x y` ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN `sigma_finite_measure ((restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)):((((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2)measure_space)` ASSUME_TAC THENL
     [MATCH_MP_TAC SIGMA_FINITE_MEASURE_RESTRICT THEN ASM_REWRITE_TAC[];
         ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `measure_integral (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool))
        (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. measure_integral (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2.
             ((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                 bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
                 ring)) x y) *
                 (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool))^2^2->complex) y) *
             (cnj((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2->complex) x) * Cx(idele_norm k
                 (ring_matrix_det (adele_ring k) x) rpow --sg))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
       `!(m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2)measure_space)
           (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->complex) h.
          (!x. x IN measure_carrier m ==> f x = h x)
          ==> measure_integral m f = measure_integral m h`) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
          `(x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
          (k:A ring)))`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[conv_op] THEN BETA_TAC THEN
          ASM_REWRITE_TAC[right_convolution] THEN
      ONCE_REWRITE_TAC[COMPLEX_RING `a * b * c:complex = (b * c) * a`] THEN
      REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN s ==>
      &0 <= idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x) rpow --sg`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN
      SUBGOAL_THEN `alpha <= idele_norm (k:A ring) (ring_matrix_det
          (adele_ring k)
          (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `&0 < (alpha:real)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
        `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool`;
      `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))->complex`; `sg:real`;
          `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
          `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
      `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2->complex`] l57_kb) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kb"))) THEN
    MP_TAC(REWRITE_RULE[FST; SND] (BETA_RULE (ISPECL [`(@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k))
        m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)measure_space`; `(restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool))`;
      `\z:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2.
          ((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring))
          (SND z) (FST z)) *
         (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2->complex)(FST z)) *
             (cnj((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))^2^2->complex)(SND z)) *
         Cx(idele_norm k (ring_matrix_det (adele_ring k) (SND z)) rpow --sg))`;
      `c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2->real`] l57_cfub))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(BETA_RULE(ISPECL
         [`general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))^2^2)group`;
          `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
              A->bool)->bool))^2^2)topology`; `(@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k))
              m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
              A->bool)->bool))^2^2)measure_space`;
              `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool`;
          `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->complex`;
              `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->complex`;
              `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->complex`;
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2. Cx(idele_norm (k:A ring) (ring_matrix_det
              (adele_ring k) x) rpow --sg)`]
         l57_km)) THEN
        ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
            CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW] THEN SIMP_TAC[];
        ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        X_GEN_TAC
            `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2` THEN DISCH_TAC THEN
        USE_THEN "kb" (MP_TAC o SPEC
            `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2`) THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`(restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
            (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool))`;
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2.
              norm(((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
              (k:A ring)) x y) *
             (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                 bool)->bool))^2^2->complex) y) *
                 (cnj((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2->complex) x) *
             Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg)))`;
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2.
              norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
              (k:A ring)) x y)) *
             norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2->complex) y) *
                 norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2->complex) x) *
             idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg`]
          MEASURE_REAL_INTEGRAL_EQ_ON) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN X_GEN_TAC
             `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2` THEN DISCH_TAC THEN
          REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX] THEN
          ASM_SIMP_TAC[REAL_ARITH `&0 <= (w:real) ==> abs w = w`] THEN
              REAL_ARITH_TAC;
          DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
          USE_THEN "kb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT2)]) in
  let l57_dinv = prove
   (`!(k:A ring) (sg:real)
       (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2).
       number_field k /\ y IN group_carrier(general_linear_group(adele_ring k))
       ==> idele_norm k (ring_matrix_det (adele_ring k)
              (group_inv (general_linear_group(adele_ring k)) y)) =
           inv(idele_norm k (ring_matrix_det (adele_ring k) y)) /\
           idele_norm k (ring_matrix_det (adele_ring k)
              (group_inv (general_linear_group(adele_ring k)) y)) rpow sg =
           idele_norm k (ring_matrix_det (adele_ring k) y) rpow --sg`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_DET_INV] THEN
    MATCH_MP_TAC(MESON[RPOW_INV; RPOW_NEG]
     `a = inv b ==> a = inv b /\ a rpow sg = b rpow --sg`) THEN
    SUBGOAL_THEN `idele_norm k (ring_1 (adele_ring (k:A ring))) = &1`
        ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_1 (adele_ring (k:A ring))`;
        `ring_1 (adele_ring (k:A ring))`] IDELE_NORM_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_1 (adele_ring (k:A ring))`]
          IDELE_NORM_POS) THEN
      ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1] THEN
      MESON_TAC[REAL_RING `~((x:real) = &0) /\ x = x * x ==> x = &1`;
          REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_MUL_RINV_UNIQ THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_matrix_det (adele_ring (k:A ring))
        (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)`;
      `ring_inv (adele_ring (k:A ring)) (ring_matrix_det (adele_ring k)
          (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))`]
      IDELE_NORM_MUL) THEN
    ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_RINV] THEN REAL_ARITH_TAC) in
  let l57_rhs = prove
   (`!(k:A ring) (alpha:real) (beta:real)
       (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool)
       (xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))->complex)
      (sg:real)
          (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)
          (v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)
          (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex).
       number_field k /\ &0 < alpha /\ s SUBSET det_norm_slab k alpha beta /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
            (group_carrier(general_linear_group k:(A^2^2)group)))
         (\a g. ring_matrix_mul (adele_ring k) a g)
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) m) (det_norm_slab k alpha beta)) s /\
       group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
           xi /\
       has_modulus k xi sg /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi v /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) u /\ continuous_map
           ((general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)),euclidean) v /\
       u IN measure_lp (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool)) (&2) /\ v IN measure_lp (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool)) (&2) /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) g /\
       compact_in (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) ((general_linear_topology (adele_ring (k:A
           ring)) (adele_topology k)) closure_of
         {x | x IN topspace (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) /\ ~(g x = Cx(&0))})
       ==> measure_integral (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool))
           (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2. u x * cnj(conv_op k (spectrum_flat k sg g) v x) *
             Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg)) =
           measure_integral (@m. haar_measure (general_linear_group(adele_ring
               (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k)) m)
               (\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2. measure_integral (restrict_measure (@m.
               haar_measure (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k)) m)
               (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2->bool))
               (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2.
             (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                 bool)->bool))^2^2->complex) x *
                 (cnj((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul
                 (adele_ring k) x y) *
             spectrum_flat k sg
                 (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool))^2^2->complex) y) * Cx(idele_norm k
                 (ring_matrix_det (adele_ring k) x) rpow --sg))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN measure_sets (@m.
        haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)) m)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool) IN measure_sets (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)` ASSUME_TAC THENL
     [SUBGOAL_THEN
         `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool) IN measure_sets (restrict_measure (@m.
         haar_measure (general_linear_group(adele_ring (k:A ring)))
         (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)) m)
        (det_norm_slab (k:A ring) alpha beta))` MP_TAC THENL
       [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)) =
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN s ==>
        x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        alpha <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
        idele_norm k (ring_matrix_det (adele_ring k) x) <= beta`
    ASSUME_TAC THENL
     [UNDISCH_TAC
         `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool) SUBSET det_norm_slab (k:A ring) alpha beta`
      THEN REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)group)
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)` ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN `second_countable ((general_linear_topology (adele_ring (k:A
        ring)) (adele_topology
        k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)topology)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY]; ALL_TAC]
         THEN
    SUBGOAL_THEN `sigma_finite_measure ((@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k))
        m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)measure_space)` ASSUME_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
      MAP_EVERY EXISTS_TAC
       [`general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
           A->bool)->bool))^2^2)group`;
        `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)topology`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x
        y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. group_mul (general_linear_group(adele_ring (k:A ring))) x
        y =
      ring_matrix_mul (adele_ring k) x y` ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN `sigma_finite_measure ((restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)):((((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2)measure_space)` ASSUME_TAC THENL
     [MATCH_MP_TAC SIGMA_FINITE_MEASURE_RESTRICT THEN ASM_REWRITE_TAC[];
         ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `measure_integral (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool))
        (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. measure_integral (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2.
             (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                 bool)->bool))^2^2->complex) x *
                 (cnj((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul
                 (adele_ring (k:A ring)) x y) *
             spectrum_flat k sg
                 (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool))^2^2->complex) y) * Cx(idele_norm k
                 (ring_matrix_det (adele_ring k) x) rpow --sg))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
       `!(m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2)measure_space)
           (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->complex) h.
          (!x. x IN measure_carrier m ==> f x = h x)
          ==> measure_integral m f = measure_integral m h`) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
          `(x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
          (k:A ring)))`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[conv_op] THEN BETA_TAC THEN
          ASM_REWRITE_TAC[right_convolution] THEN
      REWRITE_TAC[l57_icnj] THEN BETA_TAC THEN
      ONCE_REWRITE_TAC[COMPLEX_RING `a * b * c:complex = (a * c) * b`] THEN
      REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN s ==>
      &0 <= idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x) rpow --sg`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN
      SUBGOAL_THEN `alpha <= idele_norm (k:A ring) (ring_matrix_det
          (adele_ring k)
          (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `&0 < (alpha:real)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `sg:real`;
        `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex`] l57_flc) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
        `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool`;
      `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))->complex`; `sg:real`;
          `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
          `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
      `spectrum_flat (k:A ring) sg
          (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)`] l57_kb) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kb"))) THEN
    MP_TAC(REWRITE_RULE[FST; SND] (BETA_RULE (ISPECL [`(@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k))
        m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)measure_space`; `(restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool))`;
      `\z:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2#(((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2.
          (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)(SND z) *
          (cnj((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
          ring)) (SND z) (FST z)) *
         spectrum_flat k sg
             (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2->complex)(FST z)) *
         Cx(idele_norm k (ring_matrix_det (adele_ring k) (SND z)) rpow --sg))`;
      `c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2->real`] l57_cfub))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(BETA_RULE(ISPECL
         [`general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))^2^2)group`;
          `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
              A->bool)->bool))^2^2)topology`; `(@m. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring (k:A ring)) (adele_topology
              k))
              m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
              A->bool)->bool))^2^2)measure_space`;
              `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->bool`;
          `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->complex`; `spectrum_flat (k:A ring) sg
              (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->complex)`;
              `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->complex`;
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2. Cx(idele_norm (k:A ring) (ring_matrix_det
              (adele_ring k) x) rpow --sg)`]
         l57_km)) THEN
        ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
            CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW] THEN SIMP_TAC[];
        ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        X_GEN_TAC
            `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2` THEN DISCH_TAC THEN
        USE_THEN "kb" (MP_TAC o SPEC
            `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2`) THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`(restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
            (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool))`;
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2.
              norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex) x *
              (cnj((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
              (k:A ring)) x y) *
             spectrum_flat k sg
                 (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool))^2^2->complex) y) *
             Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg)))`;
          `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2.
              norm((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
              (k:A ring)) x y)) *
             norm(spectrum_flat k sg
                 (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool))^2^2->complex) y) *
                 norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2->complex) x) *
             idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg`]
          MEASURE_REAL_INTEGRAL_EQ_ON) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN X_GEN_TAC
             `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2` THEN DISCH_TAC THEN
          REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX] THEN
          ASM_SIMP_TAC[REAL_ARITH `&0 <= (w:real) ==> abs w = w`] THEN
              REAL_ARITH_TAC;
          DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
          USE_THEN "kb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT2)]) in
  let l57_mid = prove
   (`!(k:A ring) (alpha:real) (beta:real)
       (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool)
       (xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))->complex)
      (sg:real)
          (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)
          (v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)
          (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex).
       number_field k /\ &0 < alpha /\ s SUBSET det_norm_slab k alpha beta /\
       fundamental_domain
         (IMAGE (ring_matrix_map (adele_map k))
            (group_carrier(general_linear_group k:(A^2^2)group)))
         (\a g. ring_matrix_mul (adele_ring k) a g)
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) m) (det_norm_slab k alpha beta)) s /\
       group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
           xi /\
       has_modulus k xi sg /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
       is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi v /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) u /\ continuous_map
           ((general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)),euclidean) v /\
       u IN measure_lp (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool)) (&2) /\ v IN measure_lp (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool)) (&2) /\
       continuous_map ((general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)),euclidean) g /\
       compact_in (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) ((general_linear_topology (adele_ring (k:A
           ring)) (adele_topology k)) closure_of
         {x | x IN topspace (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) /\ ~(g x = Cx(&0))})
       ==> measure_integral (@m. haar_measure (general_linear_group(adele_ring
           (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) m)
           (\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2. measure_integral (restrict_measure (@m.
           haar_measure (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring (k:A ring)) (adele_topology
           k)) m)
           (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool))
           (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2.
             ((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                 bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring k) x
                 y) *
                 (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool))^2^2->complex) y) *
             (cnj((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2->complex) x) * Cx(idele_norm k
                 (ring_matrix_det (adele_ring k) x) rpow --sg)))) =
           measure_integral (@m. haar_measure (general_linear_group(adele_ring
               (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k)) m)
               (\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2. measure_integral (restrict_measure (@m.
               haar_measure (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k)) m)
               (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2->bool))
               (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))^2^2.
             (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                 bool)->bool))^2^2->complex) x *
                 (cnj((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul
                 (adele_ring k) x y) *
             spectrum_flat k sg
                 (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool))^2^2->complex) y) * Cx(idele_norm k
                 (ring_matrix_det (adele_ring k) x) rpow --sg))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN measure_sets (@m.
        haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)) m)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool) IN measure_sets (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)` ASSUME_TAC THENL
     [SUBGOAL_THEN
         `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool) IN measure_sets (restrict_measure (@m.
         haar_measure (general_linear_group(adele_ring (k:A ring)))
         (general_linear_topology (adele_ring (k:A ring)) (adele_topology k)) m)
        (det_norm_slab (k:A ring) alpha beta))` MP_TAC THENL
       [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)) =
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
    SUBGOAL_THEN
        `!x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. x IN s ==>
        x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        alpha <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
        idele_norm k (ring_matrix_det (adele_ring k) x) <= beta`
    ASSUME_TAC THENL
     [UNDISCH_TAC
         `(s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool) SUBSET det_norm_slab (k:A ring) alpha beta`
      THEN REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)group)
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m)` ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN `second_countable ((general_linear_topology (adele_ring (k:A
        ring)) (adele_topology
        k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)topology)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY]; ALL_TAC]
         THEN
    SUBGOAL_THEN `sigma_finite_measure ((@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k))
        m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)measure_space)` ASSUME_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
      MAP_EVERY EXISTS_TAC
       [`general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
           A->bool)->bool))^2^2)group`;
        `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)topology`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x
        y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. group_mul (general_linear_group(adele_ring (k:A ring))) x
        y =
      ring_matrix_mul (adele_ring k) x y` ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN `sigma_finite_measure ((restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool)):((((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2)measure_space)` ASSUME_TAC THENL
     [MATCH_MP_TAC SIGMA_FINITE_MEASURE_RESTRICT THEN ASM_REWRITE_TAC[];
         ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m) =
      group_carrier(general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
        ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `measure_integral (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m)
        (\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2.
        (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) y * (Cx(idele_norm (k:A ring)
        (ring_matrix_det (adele_ring k) y) rpow sg) *
        measure_integral (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
            (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool))
            (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2.
            (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex) x *
            cnj((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring k) x
          (group_inv (general_linear_group (adele_ring k)) y))) *
              Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow
              --sg))))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
       `!(m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2)measure_space)
           (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->complex) h.
          (!x. x IN measure_carrier m ==> f x = h x)
          ==> measure_integral m f = measure_integral m h`) THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN X_GEN_TAC
          `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2` THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[COMPLEX_RING `(a * b) * c:complex = b * (a * c)`] THEN
      REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
      MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
          `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool`;
        `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))->complex`; `sg:real`;
            `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
            `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
        `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2`]
            RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)group`;
      `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
          k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)topology`; `(@m. haar_measure
          (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)measure_space`;
          `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2.
          (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) y * (Cx(idele_norm (k:A ring)
          (ring_matrix_det (adele_ring k) y) rpow sg) *
        measure_integral (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)
            (s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool))
            (\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2.
            (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex) x *
            cnj((v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring k) x
          (group_inv (general_linear_group (adele_ring k)) y))) *
              Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow
              --sg)))`] l57_cinv) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[ADELE_GL2_HAAR_RIGHT_INVARIANT]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
       `!(m:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2)measure_space)
           (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->complex) h.
          (!x. x IN measure_carrier m ==> f x = h x)
          ==> measure_integral m f = measure_integral m h`) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN X_GEN_TAC
        `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_INV] THEN
    MP_TAC(ISPECL [`k:A ring`; `sg:real`;
        `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2`] l57_dinv) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    ASM_REWRITE_TAC[spectrum_flat; CNJ_MUL; CNJ_CNJ; CNJ_CX] THEN
    ONCE_REWRITE_TAC[COMPLEX_RING `a * (b * c) * d:complex = c * (a * b * d)`]
        THEN
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; COMPLEX_MUL_ASSOC]) in
  prove
   (`
   !(k:A ring) (alpha:real) (beta:real) s xi (sg:real) u v g.
    number_field k /\ &0 < alpha /\ s SUBSET det_norm_slab k alpha beta /\
    fundamental_domain
      (IMAGE (ring_matrix_map (adele_map k))
             (group_carrier(general_linear_group k:(A^2^2)group)))
      (\a g. ring_matrix_mul (adele_ring k) a g)
      (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
           (general_linear_topology (adele_ring k) (adele_topology k)) m)
               (det_norm_slab k alpha beta)) s /\
    group_homomorphism (unit_group(adele_ring k),unit_group complex_ring) xi /\
        has_modulus k xi sg /\
    is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
        is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi v /\
    continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       (euclidean:(complex)topology)) u /\
    continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       (euclidean:(complex)topology)) v /\
    u IN measure_lp
      (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
           (general_linear_topology (adele_ring k) (adele_topology k)) m) s)
               (&2) /\
    v IN measure_lp
      (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
           (general_linear_topology (adele_ring k) (adele_topology k)) m) s)
               (&2) /\
    continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       (euclidean:(complex)topology)) g /\
    compact_in (general_linear_topology (adele_ring k) (adele_topology k))
      ((general_linear_topology (adele_ring k) (adele_topology k)) closure_of
       {x | x IN topspace(general_linear_topology (adele_ring k) (adele_topology
           k)) /\ ~(g x = Cx(&0))})
    ==> conv_op k g u IN measure_lp
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             k))
           (general_linear_topology (adele_ring k) (adele_topology k)) m) s)
               (&2) /\
        conv_op k (spectrum_flat k sg g) v IN measure_lp
         (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
             k))
           (general_linear_topology (adele_ring k) (adele_topology k)) m) s)
               (&2) /\
        measure_integral (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring k))
           (general_linear_topology (adele_ring k) (adele_topology k)) m) s)
         (\x. conv_op k g u x * cnj(v x) * Cx(idele_norm k (ring_matrix_det
             (adele_ring k) x) rpow --sg)) =
        measure_integral (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring k))
           (general_linear_topology (adele_ring k) (adele_topology k)) m) s)
         (\x. u x * cnj(conv_op k (spectrum_flat k sg g) v x) *
              Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
         `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`;
        `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))->complex`; `sg:real`;
            `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
            `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`]
        CONV_OP_IN_MEASURE_LP_2_SLAB_FUNDAMENTAL_DOMAIN) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
          `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool`;
        `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))->complex`; `sg:real`;
            `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
            `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`]
        l57_p2) THEN ASM_REWRITE_TAC[];
      MAP_EVERY (fun th -> MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
        `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool`;
            `xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))->complex`; `sg:real`;
            `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
        `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
            `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`] th)) [l57_lhs; l57_mid; l57_rhs] THEN
      ASM_REWRITE_TAC[] THEN SMT_TAC[]]);;
