(* ========================================================================= *)
(* Langlands-Tunnell: SPHERICAL.                                             *)
(* The scalar by which the companion of an element a acts on the class of a  *)
(* cuspidal spherical table, and its nonvanishing: the statements            *)
(* ANN_ACCEPTED_WITNESS, ANN_WAVE_CASIMIR_SCALAR, ANN_COMP_SCALAR_VALUE and  *)
(* ANN_COMP_NONZERO.                                                         *)
(*                                                                           *)
(* ANN_WAVE_CASIMIR_SCALAR. For a table ((nt,ea,eb),chi,chv) with a class    *)
(* space that is not zero, chv fa * u gx is the integral of u(gx * y) * fa y *)
(* over GL2 of the infinite adeles for a member u (2a): chv is linear on the *)
(* values on that group and bounded by majorants. Every accepted factor is   *)
(* there a finite sum of pure tensors of bi-U(2)-invariant test functions on *)
(* GL2(C) (2b), so chv is not zero on some pure tensor T(ft) unless it       *)
(* vanishes on all accepted factors (2f). The ratio lemma through the level  *)
(* units (the route of FLT/cbd_ann_companion.ml) gives chv(W fa) * chv       *)
(* fb = chv(W fb) * chv fa for the wave operator W in one variable (2c); the *)
(* scaling of the variable at v by r acts by xc at the idele inv r at v (2d, *)
(* with ANN_ARCH_TRANSLATION of FLT/cbd_ann_companion_kernel.ml). So         *)
(* the functional lf ph = chv(T(ft with ph at v)) on the bi-U(2)-invariant   *)
(* test functions on GL2(C) is an eigenfunctional of the wave operators      *)
(* cbd_real_wave c and of the Casimir operator local_casimir_hol with the    *)
(* scalar lam (cbd_table_casimir and ANN_ARCH_CASIMIR_TENSOR: the left       *)
(* Casimir operator of a pure tensor acts on the factor at v;                *)
(* FLT/cbd_ann_cutoff.ml), it                                                *)
(* is linear, bounded below majorants, and not zero (2g). The local theorem  *)
(* CBDANN6_SPH_CORE (section 3) then gives the scalars cexp(c w) + cexp(-(c  *)
(* w)), w^2 = 1 - 4 lam. Its proof: the composition rule CR_WAVE_COMPOSE     *)
(* gives d'Alembert's equation nu c * nu c' = nu(c + c') + nu(c - c'); on    *)
(* twisted split transforms the wave operator W_h is the sum of the two      *)
(* translates by h along the hyperbolas a1 * a2 = const, and 1 - 4 Cas is    *)
(* the second derivative there (RT2_K5_IV_TWISTED_CASIMIR), so the transform *)
(* of D_h = W_h ph - 2 ph - h^2 (ph - 4 Cas ph) is a second difference minus *)
(* h^2 times the second derivative; the profile formula                      *)
(* CR_TWISTED_SPLIT_U2_PROFILE turns a Lipschitz bound of the transform in   *)
(* a1 + a2 into a pointwise bound of the function (CBDANN6_PROFILE_BOUND),   *)
(* which gives |D_h| <= bd |h|^3 with supports in a fixed compact set, hence *)
(* nu h = 2 + h^2 (1 - 4 lam) + O(h^3); and d'Alembert's equation with this  *)
(* expansion forces the exponential form (COMPLEX_DALEMBERT_CEXP: no         *)
(* continuity of nu is needed).                                              *)
(*                                                                           *)
(* ANN_COMP_SCALAR_VALUE. For lam = 1/4 the wave operators act by 2 times xc *)
(* at an idele; xc is positive on the ideles with finite part 1, so the      *)
(* piece of i at infinity acts by 2^(number of places) R^i (5a, 5b), the     *)
(* Satake power sums at the multiples of h_p are 2 (-1)^i (1b), and the sum  *)
(* over the compositions is the sum of Newton's recursion for 2^n equal      *)
(* roots -th, th = gam * R > 0: (1 + th)^(2^n) (1a, with                     *)
(* COMPLEX_ORBIT_NORM_NEWTON of FLT/cbd_ann_algebra.ml and                   *)
(* RING_NEWTON_RECURSION_COMPOSITIONS of FLT/cbd_ann_companion.ml).          *)
(* ANN_COMP_NONZERO follows; ANN_ACCEPTED_WITNESS is the definition of       *)
(* cbd_table_spherical unfolded.                                             *)
(*                                                                           *)
(* 1. General lemmas. 2. The character of a class space on pure              *)
(* tensors. 3. The local theorem on GL2(C). 4.                               *)
(* ANN_WAVE_CASIMIR_SCALAR. 5. The value of the scalar.                      *)
(*                                                                           *)
(* The file uses ANN_ARCH_WAVE_ACCEPTED, _CONVOLUTION, _TENSOR of            *)
(* cbd_ann_complex.ml; ANN_ARCH_CASIMIR_CUTOFF, ANN_ARCH_CASIMIR_TENSOR of   *)
(* cbd_ann_cutoff.ml; STF_LEVEL_UNIT_PURE, STF_CONVOLUTION_CONV_OP of        *)
(* cbd_stf_testfn.ml; STF_CONV_PURE of cbd_stf_convolution.ml;               *)
(* GPS_CLASS_LEVEL_UNIT of cbd_gps_class.ml; LS_ARCH_TENSOR                  *)
(* (FLT/cbd_split_tensors.ml).                                               *)
(*                                                                           *)
(* Loading: the closure of FLT/cbd_defs.ml (about 90 minutes) through        *)
(* FLT/cbd_ann_defs.ml, and the files named in the needs lines.              *)
(* The file sets type_invention_error off before every needs line and on for *)
(* its own text and puts the entry value back at the end; it pins the        *)
(* numeral priorities after the needs lines and restores the interface at    *)
(* the end; the type abbreviations ann6_ga, ann6_gi, ann6_ad are removed at  *)
(* the end. No new constant, no axiom.                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 83 of the 84 theorems of this file are kept.  *)

let cbd_ann_spherical_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_ann_defs.ml";;
type_invention_error := false;;
needs "Library/symmetric_sums.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_algebra.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_wave.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
type_invention_error := false;;
needs "FLT/orbscalar.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspintegral.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_companion.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_unit.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_companion_kernel.ml";;
(* ANN_ARCH_WAVE_TENSOR, ANN_ARCH_WAVE_ACCEPTED, ANN_ARCH_WAVE_CONVOLUTION.  *)
type_invention_error := false;;
needs "FLT/cbd_ann_complex.ml";;
(* ANN_ARCH_CASIMIR_CUTOFF, ANN_ARCH_CASIMIR_TENSOR.                         *)
type_invention_error := false;;
needs "FLT/cbd_ann_cutoff.ml";;
(* STF_CONV_PURE (cbd_stf_convolution.ml), GPS_CLASS_LEVEL_UNIT              *)
(* (cbd_gps_class.ml); STF_LEVEL_UNIT_PURE and STF_CONVOLUTION_CONV_OP are   *)
(* theorems of FLT/cbd_stf_testfn.ml above.                                  *)
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
(* LS_ARCH_TENSOR.                                                           *)
type_invention_error := false;;
needs "FLT/cbd_split_tensors.ml";;
type_invention_error := true;;

let cbd_ann_spherical_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Abbreviations, for this file only (removed at the end), of the types of   *)
(* the matrices of GL2 of the adeles and of the infinite adeles of a field   *)
(* on the type A, and of the type of its adeles.                             *)

new_type_abbrev("ann6_ga",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;
new_type_abbrev("ann6_gi",`:((A->complex)->complex)^2^2`);;
new_type_abbrev("ann6_ad",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;


(* ========================================================================= *)
(* 1. GENERAL LEMMAS.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 1a. Newton's recursion over the compositions, for complex numbers.        *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_NEWTON_RECURSION_COMPOSITIONS = prove
 (`!(q:num->complex).
      vsum {l:num list | ALL (\i. 1 <= i) l /\ ITLIST (\i n. i + n) l 0 = 0}
           (\l. FST(ITLIST
                     (\i cs. (inv(Cx(&(i + SND cs))) * q i * FST cs,
                              i + SND cs))
                     l (Cx(&1),0))) = Cx(&1) /\
      (!m. 1 <= m
           ==> Cx(&m) *
               vsum {l:num list | ALL (\i. 1 <= i) l /\
                                  ITLIST (\i n. i + n) l 0 = m}
                    (\l. FST(ITLIST
                              (\i cs. (inv(Cx(&(i + SND cs))) * q i * FST cs,
                                       i + SND cs))
                              l (Cx(&1),0))) =
               vsum (1..m)
                    (\j. q j *
                         vsum {l:num list | ALL (\i. 1 <= i) l /\
                                            ITLIST (\i n. i + n) l 0 = m - j}
                              (\l. FST(ITLIST
                                        (\i cs. (inv(Cx(&(i + SND cs))) *
                                                 q i * FST cs,
                                                 i + SND cs))
                                        l (Cx(&1),0)))))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!nb. !i. 1 <= i /\ i <= nb
             ==> (q:num->complex) i IN ring_carrier complex_ring /\
                 ring_unit complex_ring (ring_of_num complex_ring i)`
  ASSUME_TAC THENL
   [SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
             COMPLEX_RING_OF_NUM; CX_INJ; REAL_OF_NUM_EQ] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      MATCH_MP RING_NEWTON_RECURSION_COMPOSITIONS o SPEC `0`) THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_COMPOSITIONS; COMPLEX_RING_CLAUSES;
             COMPLEX_RING_OF_NUM; COMPLEX_RING_INV; COMPLEX_MUL_ASSOC];
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o CONJUNCT2 o
      MATCH_MP RING_NEWTON_RECURSION_COMPOSITIONS o SPEC `m:num`) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_COMPOSITIONS; FINITE_NUMSEG;
             COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM; COMPLEX_RING_INV;
             COMPLEX_MUL_ASSOC]]);;

(* A solution d of Newton's recursion for the power sums 2^n (-t)^j (those   *)
(* of 2^n equal roots -t), with the signs of the recursion over the          *)
(* compositions, has the sum (1 + t)^(2^n) up to 2^n: the orbit norm lemma   *)
(* for n pairs of roots 1, 1 and the constant -t.                            *)

let COMPLEX_NEWTON_EQUAL_ROOTS_SUM = prove
 (`!(n:num) (t:complex) (d:num->complex).
        d 0 = Cx(&1) /\
        (!m. 1 <= m
             ==> Cx(&m) * d m =
                 vsum (1..m)
                      (\j. (--Cx(&(2 EXP n)) * (--t) pow j) * d(m - j)))
        ==> vsum (0..2 EXP n) d = (Cx(&1) + t) pow (2 EXP n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{j:num | j < n}`; `\v:num. Cx(&1)`; `\v:num. Cx(&1)`; `--t:complex`;
    `\m:num. (--Cx(&1)) pow m * (d:num->complex) m`]
   COMPLEX_ORBIT_NORM_NEWTON) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; complex_pow;
                  COMPLEX_MUL_LID; COMPLEX_POW_ONE] THEN
  SUBGOAL_THEN `Cx(&1) + Cx(&1) = Cx(&2)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CX_ADD] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SIMP_TAC[CPRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_RING
     `Cx(&m) * p * (dm:complex) = p * (Cx(&m) * dm)`] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(--Cx(&1)) pow m =
      --((--Cx(&1)) pow (i - 1) * (--Cx(&1)) pow (m - i))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN
      SUBGOAL_THEN `m = SUC((i - 1) + (m - i))`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
      THENL [ASM_ARITH_TAC; REWRITE_TAC[complex_pow]] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[GSYM REAL_OF_NUM_POW; CX_POW] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:num->bool. cproduct u (\v. Cx(&1)) = Cx(&1)`
   (fun th -> REWRITE_TAC[th])
  THENL [GEN_TAC THEN MATCH_MP_TAC CPRODUCT_EQ_1 THEN REWRITE_TAC[];
         ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_RING `Cx(&1) - --t = Cx(&1) + t`] THEN
  SIMP_TAC[CPRODUCT_CONST; FINITE_POWERSET; FINITE_NUMSEG_LT; CARD_POWERSET;
           CARD_NUMSEG_LT] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM COMPLEX_POW_MUL; COMPLEX_NEG_MUL2;
              COMPLEX_MUL_LID; COMPLEX_POW_ONE; ETA_AX]);;

(* The sum over the compositions of the numbers <= 2^n of the terms of       *)
(* Newton's recursion for the power sums of 2^n equal roots -t.              *)

let COMPLEX_NEWTON_COMPOSITIONS_EQUAL_ROOTS = prove
 (`!(n:num) (t:complex).
        vsum {l:num list | ALL (\i. 1 <= i) l /\
                           ITLIST (\i n. i + n) l 0 <= 2 EXP n}
             (\l. FST(ITLIST
                       (\i cs. (inv(Cx(&(i + SND cs))) *
                                (--Cx(&(2 EXP n)) * (--t) pow i) * FST cs,
                                i + SND cs))
                       l (Cx(&1),0))) =
        (Cx(&1) + t) pow (2 EXP n)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`\l:num list. ITLIST (\i n. i + n) l 0`;
    `\l:num list.
        FST(ITLIST
             (\i cs. (inv(Cx(&(i + SND cs))) *
                      (--Cx(&(2 EXP n)) * (--t) pow i) * FST cs,
                      i + SND cs))
             l (Cx(&1),0))`;
    `{l:num list | ALL (\i. 1 <= i) l /\
                   ITLIST (\i n. i + n) l 0 <= 2 EXP n}`;
    `0..2 EXP n`] VSUM_GROUP) THEN
  REWRITE_TAC[REWRITE_RULE[HAS_SIZE] COMPOSITIONS_UPTO_HAS_SIZE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`n:num`; `t:complex`;
    `\m:num. vsum {l:num list | ALL (\i. 1 <= i) l /\
                                ITLIST (\i n. i + n) l 0 = m}
               (\l. FST(ITLIST
                         (\i cs. (inv(Cx(&(i + SND cs))) *
                                  (--Cx(&(2 EXP n)) * (--t) pow i) * FST cs,
                                  i + SND cs))
                         l (Cx(&1),0)))`]
   COMPLEX_NEWTON_EQUAL_ROOTS_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPEC `\i:num. --Cx(&(2 EXP n)) * (--t) pow i`
      COMPLEX_NEWTON_RECURSION_COMPOSITIONS) THEN
    REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `l:num list` THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 1b. A sum over the positions of the list of a finite set; the Satake      *)
(* power sums at the multiples of h when the h-th power sum is -2 and the    *)
(* h-th power of the second parameter is 1.                                  *)
(* ------------------------------------------------------------------------- *)

let VSUM_EL_LIST_OF_SET = prove
 (`!(s:A->bool) (f:A->real^N).
        FINITE s
        ==> vsum {j | j < CARD s} (\j. f(EL j (list_of_set s))) = vsum s f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\j:num. EL j (list_of_set (s:A->bool))`; `f:A->real^N`;
    `{j:num | j < CARD(s:A->bool)}`] VSUM_IMAGE) THEN
  REWRITE_TAC[IN_ELIM_THM; o_DEF; FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~(i < j) /\ ~(j < i) ==> i:num = j`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`s:A->bool`; `i:num`; `j:num`]
        LIST_OF_SET_EL_INJECTIVE);
      MP_TAC(ISPECL [`s:A->bool`; `j:num`; `i:num`]
        LIST_OF_SET_EL_INJECTIVE)] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN
  MP_TAC(ISPECL [`list_of_set (s:A->bool)`; `x:A`] MEM_EXISTS_EL) THEN
  ASM_SIMP_TAC[MEM_LIST_OF_SET; LENGTH_LIST_OF_SET] THEN MESON_TAC[]);;

let COMPLEX_SATAKE_POW_MULTIPLE = prove
 (`!(h:num) (s1:complex) (s2:complex).
        satake_pow complex_ring h s1 s2 = --Cx(&2) /\ s2 pow h = Cx(&1)
        ==> !i. satake_pow complex_ring (i * h) s1 s2 =
                Cx(&2) * (--Cx(&1)) pow i`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `?za zb:complex. s1 = za + zb /\ s2 = za * zb`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`(s1 + csqrt(s1 pow 2 - Cx(&4) * s2)) / Cx(&2)`;
      `(s1 - csqrt(s1 pow 2 - Cx(&4) * s2)) / Cx(&2)`] THEN
    MP_TAC(SPEC `s1 pow 2 - Cx(&4) * s2` CSQRT) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. satake_pow complex_ring n (za + zb) (za * zb) =
        za pow n + zb pow n`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `za:complex`; `zb:complex`; `n:num`]
      SATAKE_POW_ADD_POW) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_MUL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `za pow h = --Cx(&1) /\ zb pow h = --Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN
    SPEC_TAC(`(zb:complex) pow h`,`y:complex`) THEN
    SPEC_TAC(`(za:complex) pow h`,`x:complex`) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  GEN_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* 1c. Two lemmas on integrals of products h * f for a measure space: linear *)
(* combinations of the second factor, and a majorant for it.                 *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_COMPLEX_MUL_COMBINATION = prove
 (`!(m:A measure_space) (h:A->complex) fa fb f3 c1 c2.
        measure_integrable m (\y. h y * fa y) /\
        measure_integrable m (\y. h y * fb y) /\
        (!y. y IN measure_carrier m ==> f3 y = c1 * fa y + c2 * fb y)
        ==> measure_integral m (\y. h y * f3 y) =
            c1 * measure_integral m (\y. h y * fa y) +
            c2 * measure_integral m (\y. h y * fb y)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `measure_integral m
      (\y:A. c1 * (h:A->complex) y * fa y + c2 * h y * fb y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> f x = g1 x)
      ==> measure_integral m (f:A->complex) = measure_integral m g1`) THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    MP_TAC(ISPECL [`m:A measure_space`; `\y:A. (h:A->complex) y * fa y`;
                   `c1:complex`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\y:A. (h:A->complex) y * fb y`;
                   `c2:complex`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\y:A. c1 * (h:A->complex) y * fa y`;
                   `\y:A. c2 * (h:A->complex) y * fb y`]
      MEASURE_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let MEASURE_INTEGRAL_COMPLEX_MUL_MAJORANT = prove
 (`!(m:A measure_space) (h:A->complex) f3 f4 e.
        measure_integrable m (\y. h y * f3 y) /\
        measure_integrable m (\y. h y * f4 y) /\
        (!y. y IN measure_carrier m ==> norm(f3 y) <= e * norm(f4 y))
        ==> norm(measure_integral m (\y. h y * f3 y)) <=
            e * measure_real_integral m (\y. norm(h y * f4 y))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `measure_real_integral m (\y:A. norm((h:A->complex) y * f3 y))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\y:A. (h:A->complex) y * f3 y`]
      NORM_MEASURE_INTEGRAL_LE_INTEGRAL_NORM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\y:A. norm((h:A->complex) y * f4 y)`; `e:real`]
    MEASURE_REAL_INTEGRAL_LMUL) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\y:A. (h:A->complex) y * f4 y`]
      MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN STRIP_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\y:A. (h:A->complex) y * f3 y`]
      MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `e * a * b:real = a * e * b`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* 1d. D'Alembert's functional equation with a second order expansion at 0:  *)
(* a function nu on the reals with nu c * nu c' = nu(c + c') + nu(c - c')    *)
(* and nu h = 2 + h^2 w^2 + O(h^3) at 0 is c |-> cexp(c w) + cexp(-(c w)).   *)
(* No continuity is assumed: the two functions have the same doubling rule,  *)
(* their difference d satisfies d(2 x) = d x * (nu x + nw x), and an         *)
(* estimate d h = O(h^3) improves itself by the factor 3/4 on a small        *)
(* interval.                                                                 *)
(* ------------------------------------------------------------------------- *)

let REAL_LE_0_OF_GEOMETRIC_BOUNDS = prove
 (`!a b. (!n. a <= b * (&3 / &4) pow n) ==> a <= &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[real_pow; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&3 / &4`; `a / b`] REAL_ARCH_POW_INV) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_RDIV_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REAL_ARITH_TAC);;

let COMPLEX_DOUBLING_UNIQUE =
  let lemma = prove
   (`!p a q. &0 <= p /\ &0 <= a /\ q <= &1
             ==> (p * a / &8) * (&4 + q / &4) <= (p * &3 / &4) * a`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN
    SUBGOAL_THEN
     `(p * &3 / &4) * a - (p * a / &8) * (&4 + q / &4) =
      (p * a) * (&1 / &4 - q / &32)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
    ASM_REAL_ARITH_TAC) in
  prove
 (`!(nu:real->complex) (nw:real->complex) (ca:real) (c3:real).
      &0 <= ca /\ &0 <= c3 /\
      (!x. nu(&2 * x) = nu x * nu x - Cx(&2)) /\
      (!x. nw(&2 * x) = nw x * nw x - Cx(&2)) /\
      (!h. abs h <= &1 ==> norm(nu h - nw h) <= c3 * abs h pow 3) /\
      (!h. abs h <= &1 ==> norm(nu h + nw h) <= &4 + ca * h pow 2)
      ==> !c. nu c = nw c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dn") (CONJUNCTS_THEN2 (LABEL_TAC "dm")
     (CONJUNCTS_THEN2 (LABEL_TAC "d3") (LABEL_TAC "sm")))))) THEN
  SUBGOAL_THEN
   `!x:real. (nu:real->complex)(&2 * x) - nw(&2 * x) =
             (nu x - nw x) * (nu x + nw x)`
  (LABEL_TAC "dbl") THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ABBREV_TAC `r = inv(&1 + ca)` THEN
  SUBGOAL_THEN `&0 < r /\ r <= &1 /\ ca * r pow 2 <= &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < r /\ r <= &1 /\ (&1 + ca) * r = &1`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ca * r pow 2 = r - r pow 2` SUBST1_TAC THENL
     [UNDISCH_TAC `(&1 + ca) * r = &1` THEN CONV_TAC REAL_RING;
      MP_TAC(SPEC `r:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. abs x <= r
          ==> norm((nu:real->complex) x - nw x) <=
              (c3 * (&3 / &4) pow n) * abs x pow 3`
  (LABEL_TAC "geo") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[real_pow; REAL_MUL_RID] THEN REPEAT STRIP_TAC THEN
      USE_THEN "d3" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    USE_THEN "dbl" (MP_TAC o SPEC `x / &2`) THEN
    REWRITE_TAC[REAL_ARITH `&2 * x / &2 = x`] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x / &2`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    USE_THEN "sm" (MP_TAC o SPEC `x / &2`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `((c3 * (&3 / &4) pow n) * abs(x / &2) pow 3) *
      (&4 + ca * (x / &2) pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `ca * x pow 2 <= &1` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `ca * r pow 2` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `abs(x / &2) pow 3 = abs x pow 3 / &8 /\
      ca * (x / &2) pow 2 = (ca * x pow 2) / &4`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NUM] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(c3 * (&3 / &4) pow (SUC n)) * abs x pow 3 =
      ((c3 * (&3 / &4) pow n) * &3 / &4) * abs x pow 3`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. abs x <= r ==> (nu:real->complex) x = nw x`
  (LABEL_TAC "small") THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ a <= &0 ==> a = &0`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_0_OF_GEOMETRIC_BOUNDS THEN
    EXISTS_TAC `c3 * abs x pow 3` THEN X_GEN_TAC `n:num` THEN
    USE_THEN "geo" (MP_TAC o SPECL [`n:num`; `x:real`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m x. abs x <= &2 pow m * r ==> (nu:real->complex) x = nw x`
  (LABEL_TAC "ext") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
      USE_THEN "small" ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN REWRITE_TAC[real_pow] THEN DISCH_TAC THEN
    SUBGOAL_THEN `x = &2 * x / &2` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "dn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "dm" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x / &2`) THEN
    ANTS_TAC THENL
     [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `c:real` THEN
  MP_TAC(SPEC `abs c / r` REAL_ARCH_POW2) THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  USE_THEN "ext" MATCH_MP_TAC THEN EXISTS_TAC `m:num` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let COMPLEX_CEXP_SECOND_ORDER = prove
 (`!z. norm(cexp z + cexp(--z) - Cx(&2) - z pow 2) <=
       exp(norm z) * norm z pow 3`,
  let lemma = prove
   (`!z. norm(cexp z - (Cx(&1) + z + z pow 2 / Cx(&2))) <=
         exp(abs(Re z)) * norm z pow 3 / &2`,
    GEN_TAC THEN MP_TAC(SPECL [`2`; `z:complex`] TAYLOR_CEXP) THEN
    SIMP_TAC[num_CONV `2`; num_CONV `1`; VSUM_CLAUSES_NUMSEG; LE_0;
             ARITH_RULE `0 <= SUC n`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[complex_pow; COMPLEX_POW_1; COMPLEX_DIV_1;
                COMPLEX_POW_2] THEN
    REWRITE_TAC[COMPLEX_ADD_ASSOC]) in
  GEN_TAC THEN
  MP_TAC(SPEC `z:complex` lemma) THEN MP_TAC(SPEC `--z:complex` lemma) THEN
  REWRITE_TAC[NORM_NEG; RE_NEG; REAL_ABS_NEG] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `cexp z + cexp(--z) - Cx(&2) - z pow 2 =
    (cexp(--z) - (Cx(&1) + --z + (--z) pow 2 / Cx(&2))) +
    (cexp z - (Cx(&1) + z + z pow 2 / Cx(&2)))`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN
   `exp(abs(Re z)) * norm z pow 3 <= exp(norm z) * norm(z:complex) pow 3`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_POW_LE; NORM_POS_LE; REAL_EXP_MONO_LE;
             COMPLEX_NORM_GE_RE_IM];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `norm(a + b:complex) <= norm a + norm b /\ norm a + norm b <= y
    ==> norm(a + b) <= y`) THEN
  REWRITE_TAC[NORM_TRIANGLE] THEN ASM_REAL_ARITH_TAC);;

let COMPLEX_CEXP_SECOND_ORDER_REAL = prove
 (`!(w:complex) (h:real).
      abs h <= &1
      ==> norm(cexp(Cx h * w) + cexp(--(Cx h * w)) - Cx(&2) -
               Cx(h pow 2) * w pow 2) <=
          (exp(norm w) * norm w pow 3) * abs h pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Cx h * w` COMPLEX_CEXP_SECOND_ORDER) THEN
  REWRITE_TAC[COMPLEX_POW_MUL; GSYM CX_POW; COMPLEX_NORM_MUL;
              COMPLEX_NORM_CX; REAL_POW_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN
   `exp(abs h * norm w) * abs h pow 3 * norm(w:complex) pow 3 =
    (exp(abs h * norm w) * norm w pow 3) * abs h pow 3`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  SIMP_TAC[REAL_POW_LE; REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  SIMP_TAC[REAL_POW_LE; NORM_POS_LE; REAL_EXP_MONO_LE] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]);;

let COMPLEX_DALEMBERT_CEXP = prove
 (`!(nu:real->complex) (w:complex) (mc:real).
      (!c c'. nu c * nu c' = nu(c + c') + nu(c - c')) /\
      (!h. abs h <= &1
           ==> norm(nu h - Cx(&2) - Cx(h pow 2) * w pow 2) <=
               mc * abs h pow 3)
      ==> !c. nu c = cexp(Cx c * w) + cexp(--(Cx c * w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dal") (LABEL_TAC "nb")) THEN
  MP_TAC(ISPECL
   [`nu:real->complex`; `\c:real. cexp(Cx c * w) + cexp(--(Cx c * w))`;
    `abs mc + exp(norm w) * norm(w:complex) pow 3 + &2 * norm w pow 2`;
    `abs mc + exp(norm w) * norm(w:complex) pow 3`]
   COMPLEX_DOUBLING_UNIQUE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `&0 <= exp(norm w) * norm(w:complex) pow 3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[REAL_EXP_POS_LE; REAL_POW_LE; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nu:real->complex)(&0) = Cx(&2)` (LABEL_TAC "n0") THENL
   [USE_THEN "nb" (MP_TAC o SPEC `&0`) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
                NORM_LE_0; COMPLEX_VEC_0; COMPLEX_SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. abs h <= &1
        ==> abs h pow 3 <= h pow 2 /\
            mc * abs h pow 3 <= abs mc * h pow 2 /\
            (exp(norm w) * norm(w:complex) pow 3) * abs h pow 3 <=
            (exp(norm w) * norm w pow 3) * h pow 2`
  (LABEL_TAC "t3") THENL
   [X_GEN_TAC `h:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs h pow 3 <= h pow 2` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ARITH `abs h pow 3 = abs h * abs h pow 2`] THEN
      REWRITE_TAC[REAL_POW2_ABS] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL] THEN
    TRANS_TAC REAL_LE_TRANS `abs mc * abs h pow 3` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_POW_LE; REAL_ABS_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `norm(w:complex)` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    GEN_TAC THEN USE_THEN "dal" (MP_TAC o SPECL [`x:real`; `x:real`]) THEN
    USE_THEN "n0" (fun th ->
      REWRITE_TAC[th; REAL_SUB_REFL; GSYM REAL_MUL_2]) THEN
    CONV_TAC COMPLEX_RING;
    GEN_TAC THEN
    REWRITE_TAC[CX_MUL; COMPLEX_NEG_ADD; CEXP_ADD;
                COMPLEX_RING `(Cx(&2) * a) * w = a * w + a * w`] THEN
    MP_TAC(SPEC `Cx x * w` CEXP_NEG_RMUL) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `h:real` THEN DISCH_TAC THEN
  USE_THEN "nb" (MP_TAC o SPEC `h:real`) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THEN
  MP_TAC(SPECL [`w:complex`; `h:real`] COMPLEX_CEXP_SECOND_ORDER_REAL) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THEN
  USE_THEN "t3" (MP_TAC o SPEC `h:real`) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THENL
   [SUBGOAL_THEN
     `(nu:real->complex) h - (cexp(Cx h * w) + cexp(--(Cx h * w))) =
      (nu h - Cx(&2) - Cx(h pow 2) * w pow 2) +
      --(cexp(Cx h * w) + cexp(--(Cx h * w)) - Cx(&2) -
         Cx(h pow 2) * w pow 2)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `norm(a + --b:complex) <= norm a + norm b /\ norm a + norm b <= y
      ==> norm(a + --b) <= y`) THEN
    CONJ_TAC THENL [CONV_TAC NORM_ARITH; ALL_TAC] THEN
    SUBGOAL_THEN `mc * abs h pow 3 <= abs mc * abs h pow 3` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_POW_LE; REAL_ABS_POS] THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN
     `(nu:real->complex) h + (cexp(Cx h * w) + cexp(--(Cx h * w))) =
      ((nu h - Cx(&2) - Cx(h pow 2) * w pow 2) +
       (cexp(Cx h * w) + cexp(--(Cx h * w)) - Cx(&2) -
        Cx(h pow 2) * w pow 2)) +
      (Cx(&4) + Cx(&2) * Cx(h pow 2) * w pow 2)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(Cx(&4) + Cx(&2) * Cx(h pow 2) * w pow 2) <=
      &4 + &2 * h pow 2 * norm(w:complex) pow 2`
    MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `norm(a:complex) = x /\ norm(b:complex) = y /\
        norm(a + b) <= norm a + norm b ==> norm(a + b) <= x + y`) THEN
      REWRITE_TAC[NORM_TRIANGLE; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                  COMPLEX_NORM_POW; REAL_ABS_NUM; REAL_ABS_POW;
                  REAL_POW2_ABS];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `norm((a + b) + c:complex) <= norm a + norm b + norm c /\
      (norm c <= z ==> norm a + norm b + z <= y)
      ==> norm c <= z ==> norm((a + b) + c) <= y`) THEN
    CONJ_TAC THENL [CONV_TAC NORM_ARITH; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* 1e. One variable calculus for functions real^1 -> complex: a Taylor       *)
(* estimate of the third order from a bound of the third derivative and the  *)
(* second difference; the derivative of an even function at 0; 2 s <= exp s  *)
(* - exp(-s); an even function with a bounded second derivative is           *)
(* Lipschitz in exp t + exp(-t); the quantitative form of                    *)
(* CONTINUOUS_EQ_0_OF_TAIL_INTEGRALS_EQ_0.                                   *)
(* ------------------------------------------------------------------------- *)

let VECTOR_TAYLOR_THIRD_ORDER = prove
 (`!(q0:real^1->complex) q1 q2 q3 bd x h.
      (!t. (q0 has_vector_derivative q1 t) (at t)) /\
      (!t. (q1 has_vector_derivative q2 t) (at t)) /\
      (!t. (q2 has_vector_derivative q3 t) (at t)) /\
      (!t. norm(q3 t) <= bd)
      ==> norm(q0(x + h) - q0 x - Cx(drop h) * q1 x -
               Cx(drop h pow 2 / &2) * q2 x) <=
          bd * abs(drop h) pow 3`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = segment[x:real^1,x + h]` THEN
  SUBGOAL_THEN `convex(s:real^1->bool) /\ x IN s /\ x + h IN s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[CONVEX_SEGMENT; ENDS_IN_SEGMENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:real^1. y IN s ==> norm(y - x) <= abs(drop h)`
  (LABEL_TAC "seg") THENL
   [EXPAND_TAC "s" THEN X_GEN_TAC `y:real^1` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_BOUND) THEN
    REWRITE_TAC[VECTOR_ARITH `(x + h) - x:real^1 = h`; NORM_1] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= bd` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:real^1. y IN s
               ==> norm((q2:real^1->complex) y - q2 x) <=
                   bd * abs(drop h)`
  (LABEL_TAC "e2") THENL
   [X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `bd * norm(y - x:real^1)` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`q2:real^1->complex`; `q3:real^1->complex`; `s:real^1->bool`;
        `bd:real`] VECTOR_DIFFERENTIABLE_BOUND) THEN
      ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_AT_WITHIN];
      ASM_SIMP_TAC[REAL_LE_LMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:real^1. y IN s
               ==> norm((q1:real^1->complex) y - q1 x -
                        (Cx(drop y) - Cx(drop x)) * q2 x) <=
                   (bd * abs(drop h)) * abs(drop h)`
  (LABEL_TAC "e1") THENL
   [X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\y:real^1. (q1:real^1->complex) y -
                  (Cx(drop y) - Cx(drop(x:real^1))) * q2 x`;
      `\y:real^1. (q2:real^1->complex) y - q2 x`; `s:real^1->bool`;
      `bd * abs(drop(h:real^1))`] VECTOR_DIFFERENTIABLE_BOUND) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(INST
       [`\z:complex. (z - Cx(drop(x:real^1))) * (q2:real^1->complex) x`,
        `f:complex->complex`;
        `(q2:real^1->complex) x`,`f':complex`; `t:real^1`,`a:real^1`]
       HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`y:real^1`; `x:real^1`]) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO;
                    COMPLEX_SUB_RZERO] THEN
    DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `(bd * abs(drop h)) * norm(y - x:real^1)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_binary "real_le" o concl)) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y:real^1. (q0:real^1->complex) y -
                ((Cx(drop y) - Cx(drop(x:real^1))) * q1 x +
                 (Cx(drop y) - Cx(drop x)) pow 2 / Cx(&2) * q2 x)`;
    `\y:real^1. (q1:real^1->complex) y -
                (q1 x + (Cx(drop y) - Cx(drop(x:real^1))) * q2 x)`;
    `s:real^1->bool`; `(bd * abs(drop(h:real^1))) * abs(drop h)`]
   VECTOR_DIFFERENTIABLE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `t:real^1` THEN DISCH_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(INST
       [`\z:complex.
            (z - Cx(drop(x:real^1))) * (q1:real^1->complex) x +
            (z - Cx(drop x)) pow 2 / Cx(&2) * (q2:real^1->complex) x`,
        `f:complex->complex`;
        `(q1:real^1->complex) x +
         (Cx(drop t) - Cx(drop(x:real^1))) * (q2:real^1->complex) x`,
        `f':complex`; `t:real^1`,`a:real^1`]
       HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_FIELD;
      USE_THEN "e1" (MP_TAC o SPEC `t:real^1`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`x + h:real^1`; `x:real^1`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a = a' /\ b = b' ==> a <= b ==> a' <= b'`) THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[DROP_ADD; CX_ADD; CX_DIV; CX_POW] THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[VECTOR_ARITH `(x + h) - x:real^1 = h`; NORM_1] THEN
    REAL_ARITH_TAC]);;

let VECTOR_SECOND_DIFFERENCE_BOUND = prove
 (`!(q0:real^1->complex) q1 q2 q3 bd x h.
      (!t. (q0 has_vector_derivative q1 t) (at t)) /\
      (!t. (q1 has_vector_derivative q2 t) (at t)) /\
      (!t. (q2 has_vector_derivative q3 t) (at t)) /\
      (!t. norm(q3 t) <= bd)
      ==> norm(q0(x + h) + q0(x - h) - Cx(&2) * q0 x -
               Cx(drop h pow 2) * q2 x) <=
          &2 * bd * abs(drop h) pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`q0:real^1->complex`; `q1:real^1->complex`; `q2:real^1->complex`;
    `q3:real^1->complex`; `bd:real`; `x:real^1`; `h:real^1`]
   VECTOR_TAYLOR_THIRD_ORDER) THEN
  MP_TAC(ISPECL
   [`q0:real^1->complex`; `q1:real^1->complex`; `q2:real^1->complex`;
    `q3:real^1->complex`; `bd:real`; `x:real^1`; `--h:real^1`]
   VECTOR_TAYLOR_THIRD_ORDER) THEN
  ASM_REWRITE_TAC[DROP_NEG; REAL_ABS_NEG; REAL_POW_NEG; ARITH;
                  VECTOR_ARITH `x + --h:real^1 = x - h`] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(q0:real^1->complex)(x + h) + q0(x - h) - Cx(&2) * q0 x -
    Cx(drop h pow 2) * (q2:real^1->complex) x =
    (q0(x - h) - q0 x - Cx(--(drop h)) * (q1:real^1->complex) x -
     Cx(drop h pow 2 / &2) * q2 x) +
    (q0(x + h) - q0 x - Cx(drop h) * q1 x -
     Cx(drop h pow 2 / &2) * q2 x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_NEG; CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `norm(a + b:complex) <= norm a + norm b /\ norm a + norm b <= y
    ==> norm(a + b) <= y`) THEN
  REWRITE_TAC[NORM_TRIANGLE] THEN ASM_REAL_ARITH_TAC);;

let VECTOR_DERIVATIVE_EVEN_AT_0 = prove
 (`!(f:real^1->real^N) f'.
      (!t. f(--t) = f t) /\ (f has_vector_derivative f') (at (vec 0))
      ==> f' = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. --t`; `f:real^1->real^N`; `--(vec 1):real^1`; `f':real^N`;
    `vec 0:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[VECTOR_NEG_0; o_DEF] THEN ASM_REWRITE_TAC[ETA_AX] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`\x:real^1. x`; `vec 1:real^1`; `at(vec 0:real^1)`]
      HAS_VECTOR_DERIVATIVE_NEG) THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[DROP_NEG; DROP_VEC] THEN DISCH_TAC THEN
  SUBGOAL_THEN `-- &1 % f':real^N = f'` MP_TAC THENL
   [MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC [`f:real^1->real^N`; `vec 0:real^1`] THEN
    ASM_REWRITE_TAC[];
    VECTOR_ARITH_TAC]);;

let REAL_EXP_SUB_EXP_NEG_LOWER = prove
 (`!s. &0 <= s ==> &2 * s <= exp s - exp(--s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\s. exp s - exp(--s) - &2 * s`; `\s. exp s + exp(--s) - &2`;
    `(:real)`; `&0`; `s:real`] HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  ASM_REWRITE_TAC[IS_REALINTERVAL_UNIV; IN_UNIV; REAL_NEG_0; REAL_EXP_0] THEN
  ANTS_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `x:real` THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    REAL_DIFF_TAC THEN REAL_ARITH_TAC;
    MP_TAC(SPEC `x:real` REAL_EXP_LE_X) THEN
    MP_TAC(SPEC `--x:real` REAL_EXP_LE_X) THEN REAL_ARITH_TAC]);;

(* An even function with a bounded second derivative is Lipschitz in the     *)
(* variable exp t + exp(-t) (twice cosh).                                    *)
let VECTOR_EVEN_COSH_LIPSCHITZ = prove
 (`!(tf:real^1->complex) uf vf mb.
      (!t. tf(--t) = tf t) /\
      (!t. (tf has_vector_derivative uf t) (at t)) /\
      (!t. (uf has_vector_derivative vf t) (at t)) /\
      (!t. norm(vf t) <= mb)
      ==> !x y. norm(tf y - tf x) <=
                mb / &2 *
                abs((exp(drop y) + exp(--(drop y))) -
                    (exp(drop x) + exp(--(drop x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ev")
   (CONJUNCTS_THEN2 (LABEL_TAC "du")
     (CONJUNCTS_THEN2 (LABEL_TAC "dv") (LABEL_TAC "bv")))) THEN
  SUBGOAL_THEN `&0 <= mb` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `norm((vf:real^1->complex)(vec 0))` THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(uf:real^1->complex)(vec 0) = vec 0` ASSUME_TAC THENL
   [MATCH_MP_TAC VECTOR_DERIVATIVE_EVEN_AT_0 THEN
    EXISTS_TAC `tf:real^1->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real^1. norm((uf:real^1->complex) t) <= mb * abs(drop t)`
  (LABEL_TAC "bu") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`uf:real^1->complex`; `vf:real^1->complex`; `(:real^1)`; `mb:real`]
     VECTOR_DIFFERENTIABLE_BOUND) THEN
    ASM_REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN
    DISCH_THEN(MP_TAC o SPECL [`t:real^1`; `vec 0:real^1`]) THEN
    ASM_REWRITE_TAC[VECTOR_SUB_RZERO; NORM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. &0 <= a /\ a <= b
          ==> norm((tf:real^1->complex)(lift b) - tf(lift a)) <=
              mb / &2 * ((exp b + exp(--b)) - (exp a + exp(--a)))`
  (LABEL_TAC "pos") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`tf:real^1->complex`; `uf:real^1->complex`; `lift a`; `lift b`]
     FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    ASM_SIMP_TAC[LIFT_DROP; HAS_VECTOR_DERIVATIVE_AT_WITHIN] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\t:real^1. lift(mb / &2 * (exp(drop t) + exp(--(drop t))))`;
      `\t:real^1. lift(mb / &2 * (exp(drop t) - exp(--(drop t))))`;
      `lift a`; `lift b`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
     [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MP_TAC(INST
       [`\s:real. mb / &2 * (exp s + exp(--s))`,`f:real->real`;
        `mb / &2 * (exp(drop t) - exp(--(drop(t:real^1))))`,`f':real`;
        `drop(t:real^1)`,`x:real`] HAS_REAL_VECTOR_DERIVATIVE_AT) THEN
      REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REAL_DIFF_TAC THEN REAL_ARITH_TAC;
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`uf:real^1->complex`;
      `\t:real^1. lift(mb / &2 * (exp(drop t) - exp(--(drop t))))`;
      `interval[lift a,lift b]`] INTEGRAL_NORM_BOUND_INTEGRAL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HAS_INTEGRAL_INTEGRABLE THEN
        EXISTS_TAC `(tf:real^1->complex)(lift b) - tf(lift a)` THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC HAS_INTEGRAL_INTEGRABLE THEN
        EXISTS_TAC
         `lift(mb / &2 * (exp b + exp(--b))) -
          lift(mb / &2 * (exp a + exp(--a)))` THEN
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `t:real^1` THEN
        REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
        TRANS_TAC REAL_LE_TRANS `mb * abs(drop(t:real^1))` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `drop(t:real^1)` REAL_EXP_SUB_EXP_NEG_LOWER) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
        SUBGOAL_THEN `abs(drop(t:real^1)) = drop t` SUBST1_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH
         `mb / &2 * (&2 * d) <= mb / &2 * e ==> mb * d <= mb / &2 * e`) THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral (interval[lift a,lift b]) (uf:real^1->complex) =
      tf(lift b) - tf(lift a) /\
      integral (interval[lift a,lift b])
        (\t:real^1. lift(mb / &2 * (exp(drop t) - exp(--(drop t))))) =
      lift(mb / &2 * (exp b + exp(--b))) -
      lift(mb / &2 * (exp a + exp(--a)))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[DROP_SUB; LIFT_DROP] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real^1. (tf:real^1->complex) t = tf(lift(abs(drop t))) /\
               exp(drop t) + exp(--(drop t)) =
               exp(abs(drop t)) + exp(--(abs(drop t)))`
  (LABEL_TAC "abs") THENL
   [GEN_TAC THEN ASM_CASES_TAC `&0 <= drop(t:real^1)` THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 <= d ==> abs d = d`; LIFT_DROP];
      ASM_SIMP_TAC[REAL_ARITH `~(&0 <= d) ==> abs d = --d`; LIFT_NEG;
                   LIFT_DROP; REAL_NEG_NEG] THEN
      MATCH_ACCEPT_TAC REAL_ADD_SYM];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  USE_THEN "abs" (fun th -> ONCE_REWRITE_TAC[th]) THEN
  DISJ_CASES_TAC(REAL_ARITH
   `abs(drop(x:real^1)) <= abs(drop(y:real^1)) \/
    abs(drop y) <= abs(drop x)`)
  THENL
   [USE_THEN "pos" (MP_TAC o SPECL
     [`abs(drop(x:real^1))`; `abs(drop(y:real^1))`]);
    USE_THEN "pos" (MP_TAC o SPECL
     [`abs(drop(y:real^1))`; `abs(drop(x:real^1))`])] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC]) THEN
  MATCH_MP_TAC(REAL_ARITH
   `n' = n /\ c * d <= c * e ==> n <= c * d ==> n' <= c * e`) THEN
  (CONJ_TAC THENL
    [REFL_TAC ORELSE MATCH_ACCEPT_TAC NORM_SUB;
     MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]));;

(* A continuous function of bounded support on the line whose integrals over *)
(* the half lines beyond t0 are Lipschitz with the constant kb in the lower  *)
(* limit is bounded by kb beyond t0 (the quantitative form of                *)
(* CONTINUOUS_EQ_0_OF_TAIL_INTEGRALS_EQ_0 of FLT/cbd_real_twisted.ml).       *)
let CONTINUOUS_BOUND_OF_TAIL_INTEGRALS = prove
 (`!(c:real^1->complex) (t0:real) (kb:real).
     c continuous_on (:real^1) /\
     (?b. !t. b <= abs(drop t) ==> c t = Cx(&0)) /\
     (!tt tt'. t0 <= tt /\ tt <= tt'
               ==> norm(integral {t | tt < drop t} c -
                        integral {t | tt' < drop t} c) <=
                   kb * (tt' - tt))
     ==> !t. t0 <= drop t ==> norm(c t) <= kb`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:real`) (LABEL_TAC "tail"))) THEN
  ABBREV_TAC `rr = max b t0 + &1` THEN
  SUBGOAL_THEN `t0 < rr /\ b <= rr` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rr" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real^1. rr <= drop t ==> (c:real^1->complex) t = Cx(&0)`
  (LABEL_TAC "supp") THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= kb` ASSUME_TAC THENL
   [USE_THEN "tail" (MP_TAC o SPECL [`t0:real`; `t0 + &1`]) THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= n ==> n <= kb * ((t0 + &1) - t0) ==> &0 <= kb`) THEN
    REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:real^1. (c:real^1->complex) integrable_on interval[a,b]`
  (LABEL_TAC "itg") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!tt tt'. t0 <= tt /\ tt <= tt' /\ tt' <= rr
             ==> norm(integral (interval[lift tt,lift tt'])
                               (c:real^1->complex)) <=
                 kb * (tt' - tt)`
  (LABEL_TAC "int") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `tt <= rr` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "tail" (MP_TAC o SPECL [`tt:real`; `tt':real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`c:real^1->complex`; `tt:real`; `rr:real`]
      INTEGRAL_HALFLINE_EQ_INTERVAL) THEN
    MP_TAC(ISPECL [`c:real^1->complex`; `tt':real`; `rr:real`]
      INTEGRAL_HALFLINE_EQ_INTERVAL) THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`c:real^1->complex`; `lift tt`; `lift rr`; `lift tt'`]
      INTEGRAL_COMBINE) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  ASM_CASES_TAC `rr <= drop(t:real^1)` THENL
   [ASM_SIMP_TAC[COMPLEX_NORM_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:real^1->complex`; `lift t0`; `lift rr`]
    INTEGRAL_HAS_VECTOR_DERIVATIVE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:real^1`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[HAS_VECTOR_DERIVATIVE_WITHIN_1D] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `at (t:real^1) within interval[lift t0,lift rr]`
    LIM_NORM_UBOUND) THEN
  EXISTS_TAC
   `\y:real^1. inv(drop(y - t)) %
               (integral(interval[lift t0,y]) (c:real^1->complex) -
                integral(interval[lift t0,t]) c)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`interval[lift t0,lift rr]`; `t:real^1`]
      TRIVIAL_LIMIT_WITHIN_CONVEX) THEN
    REWRITE_TAC[CONVEX_INTERVAL; IN_INTERVAL_1; LIFT_DROP] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
     `(s:real^1->bool) = {a} ==> !x y. x IN s /\ y IN s ==> x = y`)) THEN
    DISCH_THEN(MP_TAC o SPECL [`lift t0`; `lift rr`]) THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; LIFT_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_WITHIN] THEN EXISTS_TAC `&1` THEN
  REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `y:real^1` THEN
  REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DIST_REAL; GSYM drop] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `norm(integral(interval[lift t0,y]) (c:real^1->complex) -
         integral(interval[lift t0,t]) c) <=
    kb * abs(drop y - drop t)`
  ASSUME_TAC THENL
   [DISJ_CASES_TAC(REAL_ARITH
     `drop(t:real^1) <= drop(y:real^1) \/ drop y <= drop t`)
    THENL
     [MP_TAC(ISPECL [`c:real^1->complex`; `lift t0`; `y:real^1`;
                     `t:real^1`] INTEGRAL_COMBINE) THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[COMPLEX_RING `(a + b) - a:complex = b`] THEN
      SUBGOAL_THEN `abs(drop(y:real^1) - drop(t:real^1)) = drop y - drop t`
      SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      USE_THEN "int" (MP_TAC o SPECL
       [`drop(t:real^1)`; `drop(y:real^1)`]) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:real^1->complex`; `lift t0`; `t:real^1`;
                     `y:real^1`] INTEGRAL_COMBINE) THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[COMPLEX_RING `a - (a + b):complex = --b`; NORM_NEG] THEN
      SUBGOAL_THEN `abs(drop(y:real^1) - drop(t:real^1)) = drop t - drop y`
      SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      USE_THEN "int" (MP_TAC o SPECL
       [`drop(y:real^1)`; `drop(t:real^1)`]) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_INV; DROP_SUB] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* 1f. The Euler operator a1 d/da1 - a2 d/da2 on smooth functions of two     *)
(* variables: for gf smooth on real^2 and zero off a closed set ks the       *)
(* function gf1 = v1 d1 gf - v2 d2 gf is smooth, zero off ks, it is the      *)
(* inner operator of torus_euler_sq, and it is the derivative of gf along    *)
(* the hyperbolas t |-> (d exp t, d exp(-t)); its iterates; the derivative   *)
(* of a translate.                                                           *)
(* ------------------------------------------------------------------------- *)

let SMOOTH_ON_TORUS_EULER_STEP = prove
 (`!(gf:real^2->complex) ks.
      smooth_on (:real^2) gf /\ closed ks /\
      (!v. ~(v IN ks) ==> gf v = Cx(&0))
      ==> ?gf1. smooth_on (:real^2) gf1 /\
                (!v. ~(v IN ks) ==> gf1 v = Cx(&0)) /\
                (!b1 b2.
                    Cx b1 * vector_derivative
                              (\t:real^1. gf(vector[drop t; b2]))
                              (at (lift b1)) -
                    Cx b2 * vector_derivative
                              (\t:real^1. gf(vector[b1; drop t]))
                              (at (lift b2)) =
                    gf1(vector[b1; b2])) /\
                (!d t. ((\t:real^1. gf(vector[d * exp(drop t);
                                              d * exp(--(drop t))]))
                        has_vector_derivative
                        gf1(vector[d * exp(drop t); d * exp(--(drop t))]))
                       (at t))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\v:real^2. drop(lift(v$1)) % higher_partial [1] (gf:real^2->complex) v +
               drop(lift(--(v$2))) % higher_partial [2] gf v` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `smooth_on (:real^2) (higher_partial [1] (gf:real^2->complex)) /\
    smooth_on (:real^2) (higher_partial [2] (gf:real^2->complex))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
    ASM_REWRITE_TAC[ALL; DIMINDEX_2] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l v. ~(v IN ks)
          ==> higher_partial l (gf:real^2->complex) v = Cx(&0)`
  (LABEL_TAC "van") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`gf:real^2->complex`; `(:real^2) DIFF ks`; `l:num list`]
     HIGHER_PARTIAL_EQ_0_ON_OPEN) THEN
    ASM_SIMP_TAC[GSYM closed; IN_DIFF; IN_UNIV; COMPLEX_VEC_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_DROP_MUL_UNIV THEN ASM_REWRITE_TAC[ETA_AX] THEN
    SMOOTH_ON_LIFT_UNIV_TAC;
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_CMUL; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID];
    MP_TAC(SPEC `gf:real^2->complex`
      SMOOTH_ON_PARTIAL_VECTOR_DERIVATIVES_2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2")) THEN
    REPEAT GEN_TAC THEN
    USE_THEN "p1" (fun th ->
      REWRITE_TAC[MATCH_MP VECTOR_DERIVATIVE_AT (SPEC_ALL th)]) THEN
    USE_THEN "p2" (fun th ->
      REWRITE_TAC[MATCH_MP VECTOR_DERIVATIVE_AT (SPEC_ALL th)]) THEN
    REWRITE_TAC[VECTOR_2; LIFT_DROP; COMPLEX_CMUL; CX_NEG] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`d:real`; `t:real^1`] THEN
  SUBGOAL_THEN
   `((\t:real^1. vector[d * exp(drop t); d * exp(--(drop t))]:real^2)
     has_vector_derivative
     (vector[d * exp(drop t); --(d * exp(--(drop t)))]:real^2)) (at t)`
  (LABEL_TAC "cv") THENL
   [GEN_REWRITE_TAC I [HAS_VECTOR_DERIVATIVE_COMPONENTWISE_AT] THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    CONJ_TAC THENL
     [MP_TAC(INST
       [`\s:real. d * exp s`,`f:real->real`;
        `d * exp(drop(t:real^1))`,`f':real`;
        `drop(t:real^1)`,`x:real`] HAS_REAL_VECTOR_DERIVATIVE_AT);
      MP_TAC(INST
       [`\s:real. d * exp(--s)`,`f:real->real`;
        `--(d * exp(--(drop(t:real^1))))`,`f':real`;
        `drop(t:real^1)`,`x:real`] HAS_REAL_VECTOR_DERIVATIVE_AT)] THEN
    REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REAL_DIFF_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(:real^2)`; `gf:real^2->complex`;
    `vector[d * exp(drop(t:real^1)); d * exp(--(drop t))]:real^2`]
   SMOOTH_ON_IMP_DIFFERENTIABLE_AT) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN DISCH_THEN(LABEL_TAC "df") THEN
  USE_THEN "df" (LABEL_TAC "lin" o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
  MP_TAC(ISPECL
   [`\t:real^1. vector[d * exp(drop t); d * exp(--(drop t))]:real^2`;
    `gf:real^2->complex`;
    `\h:real^1. drop h %
                (vector[d * exp(drop(t:real^1));
                        --(d * exp(--(drop t)))]:real^2)`;
    `frechet_derivative (gf:real^2->complex)
       (at (vector[d * exp(drop(t:real^1)); d * exp(--(drop t))]))`;
    `t:real^1`] DIFF_CHAIN_AT) THEN
  REWRITE_TAC[GSYM has_vector_derivative; GSYM FRECHET_DERIVATIVE_WORKS] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[has_vector_derivative; o_DEF] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `h:real^1` THEN
  SUBGOAL_THEN
   `vector[d * exp(drop(t:real^1)); --(d * exp(--(drop t)))]:real^2 =
    (d * exp(drop t)) % basis 1 + (--(d * exp(--(drop t)))) % basis 2`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT; VECTOR_2; BASIS_COMPONENT; ARITH] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "lin" (fun th ->
    REWRITE_TAC[MATCH_MP LINEAR_CMUL th; MATCH_MP LINEAR_ADD th]) THEN
  REWRITE_TAC[higher_partial; VECTOR_2; LIFT_DROP]);;

(* The iterates of the Euler operator (by recursion with a choice).          *)
let SMOOTH_ON_TORUS_EULER_CHAIN = prove
 (`!(gf:real^2->complex) ks.
      smooth_on (:real^2) gf /\ closed ks /\
      (!v. ~(v IN ks) ==> gf v = Cx(&0))
      ==> ?gs:num->real^2->complex.
             gs 0 = gf /\
             !n. smooth_on (:real^2) (gs n) /\
                 (!v. ~(v IN ks) ==> gs n v = Cx(&0)) /\
                 (!b1 b2.
                     Cx b1 * vector_derivative
                               (\t:real^1. gs n (vector[drop t; b2]))
                               (at (lift b1)) -
                     Cx b2 * vector_derivative
                               (\t:real^1. gs n (vector[b1; drop t]))
                               (at (lift b2)) =
                     gs (SUC n) (vector[b1; b2])) /\
                 (!d t. ((\t:real^1. gs n (vector[d * exp(drop t);
                                                  d * exp(--(drop t))]))
                         has_vector_derivative
                         gs (SUC n) (vector[d * exp(drop t);
                                            d * exp(--(drop t))]))
                        (at t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`gf:real^2->complex`;
    `\(g0:real^2->complex) (n:num).
        @g1:real^2->complex.
           smooth_on (:real^2) g1 /\
           (!v. ~(v IN ks) ==> g1 v = Cx(&0)) /\
           (!b1 b2.
               Cx b1 * vector_derivative
                         (\t:real^1. g0(vector[drop t; b2]))
                         (at (lift b1)) -
               Cx b2 * vector_derivative
                         (\t:real^1. g0(vector[b1; drop t]))
                         (at (lift b2)) =
               g1(vector[b1; b2])) /\
           (!d t. ((\t:real^1. g0(vector[d * exp(drop t);
                                         d * exp(--(drop t))]))
                   has_vector_derivative
                   g1(vector[d * exp(drop t); d * exp(--(drop t))]))
                  (at t))`]
   num_RECURSION) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `gs:num->real^2->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rec")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. smooth_on (:real^2) ((gs:num->real^2->complex) n) /\
        (!v. ~(v IN ks) ==> gs n v = Cx(&0))
        ==> smooth_on (:real^2) (gs (SUC n)) /\
            (!v. ~(v IN ks) ==> gs (SUC n) v = Cx(&0)) /\
            (!b1 b2.
                Cx b1 * vector_derivative
                          (\t:real^1. gs n (vector[drop t; b2]))
                          (at (lift b1)) -
                Cx b2 * vector_derivative
                          (\t:real^1. gs n (vector[b1; drop t]))
                          (at (lift b2)) =
                gs (SUC n) (vector[b1; b2])) /\
            (!d t. ((\t:real^1. gs n (vector[d * exp(drop t);
                                             d * exp(--(drop t))]))
                    has_vector_derivative
                    gs (SUC n) (vector[d * exp(drop t);
                                       d * exp(--(drop t))]))
                   (at t))`
  (LABEL_TAC "step") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "rec" (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC SMOOTH_ON_TORUS_EULER_STEP THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REMOVE_THEN "rec" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!n. smooth_on (:real^2) ((gs:num->real^2->complex) n) /\
        (!v. ~(v IN ks) ==> gs n v = Cx(&0))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[];
      USE_THEN "step" (MP_TAC o SPEC `n:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  USE_THEN "step" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let HAS_VECTOR_DERIVATIVE_TRANSLATION_ALL = prove
 (`!(q:real^1->real^N) q' c.
      (!t. (q has_vector_derivative q' t) (at t))
      ==> !t. ((\t. q(t + c)) has_vector_derivative q'(t + c)) (at t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. t + c`; `q:real^1->real^N`; `vec 1:real^1`;
    `(q':real^1->real^N)(t + c)`; `t:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF; DROP_VEC; VECTOR_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^1. x`; `vec 1:real^1`; `\x:real^1. (c:real^1)`;
    `vec 0:real^1`; `at (t:real^1)`] HAS_VECTOR_DERIVATIVE_ADD) THEN
  REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST;
              VECTOR_ADD_RID]);;

(* ========================================================================= *)
(* 2. THE CHARACTER OF A CLASS SPACE ON PURE TENSORS: the reduction of       *)
(* ANN_WAVE_CASIMIR_SCALAR to a functional on GL2(C).                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 2a. The character of a class space as an integral. For a member v of a    *)
(* class space and gx in GL2 of the adeles, ch fa * v gx is the integral of  *)
(* v(gx * y) * fa y over GL2 of the infinite adeles; so ch is linear on the  *)
(* values on GL2 of the infinite adeles and bounded by a majorant.           *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_ARCH_INTEGRABLE = prove
 (`!(k:A ring) v gx fa.
        number_field k /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) v /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        is_arch_test_factor k fa
        ==> measure_integrable (arch_haar_gl2 k)
              (\y. v(ring_matrix_mul (adele_ring k) gx
                       (arch_gl_embedding k y)) * fa y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  MATCH_MP_TAC RADON_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`;
    `c:((A->complex)->complex)^2^2->bool`] THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CR_ARCH_HAAR_GL2) THEN
    SIMP_TAC[haar_measure];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GPSU_TRANSLATE_CONTINUOUS THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

let CBDANN6_CLASS_INTEGRAL = prove
 (`!(k:A ring) s0 xc ul s chis ev chi cht v fa gx.
        v IN cbd_class_space k s0 xc ul s chis (ev,chi,cht) /\
        fa IN cbd_arch_algebra k chis /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integral (arch_haar_gl2 k)
              (\y. v(ring_matrix_mul (adele_ring k) gx
                       (arch_gl_embedding k y)) * fa y) =
            cht fa * v gx`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `fa:((A->complex)->complex)^2^2->complex` o
    CONJUNCT2 o CONJUNCT2 o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  ASM_REWRITE_TAC[cbd_arch_conv; FUN_EQ_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
   `gx:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  ASM_REWRITE_TAC[]);;

(* What is used of a nonzero member: continuity, a point of GL2 of the       *)
(* adeles where it is not 0, integrability against the algebra.              *)

let CBDANN6_CLASS_FACTS = prove
 (`!(k:A ring) s0 xc ul s chis ev chi cht v g0.
        number_field k /\
        v IN cbd_class_space k s0 xc ul s chis (ev,chi,cht) /\
        ~(v g0 = Cx(&0))
        ==> g0 IN group_carrier(general_linear_group(adele_ring k)) /\
            (!fa. fa IN cbd_arch_algebra k chis
                  ==> measure_integrable (arch_haar_gl2 k)
                        (\y. v(ring_matrix_mul (adele_ring k) g0
                                 (arch_gl_embedding k y)) * fa y) /\
                      measure_integral (arch_haar_gl2 k)
                        (\y. v(ring_matrix_mul (adele_ring k) g0
                                 (arch_gl_embedding k y)) * fa y) =
                      cht fa * v g0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  X_GEN_TAC `fa:((A->complex)->complex)^2^2->complex` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN6_ARCH_INTEGRABLE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `chis:((A->real)->complex^2^2->complex)->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CBDANN6_CLASS_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC
     [`s0:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `xc:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `ul:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `s:(A->bool)->bool`;
      `chis:((A->real)->complex^2^2->complex)->bool`;
      `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
      `chi:(A->real)->complex^2^2->complex`] THEN
    ASM_REWRITE_TAC[]]);;

let CBDANN6_CHARACTER_LINEAR = prove
 (`!(k:A ring) s0 xc ul s chis ev chi cht v g0 c1 c2 fa fb f3.
        number_field k /\
        v IN cbd_class_space k s0 xc ul s chis (ev,chi,cht) /\
        ~(v g0 = Cx(&0)) /\
        fa IN cbd_arch_algebra k chis /\ fb IN cbd_arch_algebra k chis /\
        f3 IN cbd_arch_algebra k chis /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> f3 y = c1 * fa y + c2 * fb y)
        ==> cht f3 = c1 * cht fa + c2 * cht fb`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `s0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `xc:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `ul:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `s:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(((A->complex)->complex)^2^2->complex)->complex`;
    `v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `g0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   CBDANN6_CLASS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "int")) THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    `\y. (v:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
         (ring_matrix_mul (adele_ring (k:A ring)) g0 (arch_gl_embedding k y))`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `fb:((A->complex)->complex)^2^2->complex`;
    `f3:((A->complex)->complex)^2^2->complex`;
    `c1:complex`; `c2:complex`] MEASURE_INTEGRAL_COMPLEX_MUL_COMBINATION) THEN
  ASM_SIMP_TAC[CR_ARCH_HAAR_GL2_CARRIER] THEN
  UNDISCH_TAC
   `~((v:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      g0 = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let CBDANN6_CHARACTER_BOUND = prove
 (`!(k:A ring) s0 xc ul s chis ev chi cht v g0 e f3 f4.
        number_field k /\
        v IN cbd_class_space k s0 xc ul s chis (ev,chi,cht) /\
        ~(v g0 = Cx(&0)) /\
        f3 IN cbd_arch_algebra k chis /\ f4 IN cbd_arch_algebra k chis /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> norm(f3 y) <= e * norm(f4 y))
        ==> norm(cht f3) * norm(v g0) <=
            e * measure_real_integral (arch_haar_gl2 k)
                  (\y. norm(v(ring_matrix_mul (adele_ring k) g0
                                (arch_gl_embedding k y)) * f4 y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `s0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `xc:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `ul:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `s:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(((A->complex)->complex)^2^2->complex)->complex`;
    `v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `g0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   CBDANN6_CLASS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "int")) THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    `\y. (v:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
         (ring_matrix_mul (adele_ring (k:A ring)) g0 (arch_gl_embedding k y))`;
    `f3:((A->complex)->complex)^2^2->complex`;
    `f4:((A->complex)->complex)^2^2->complex`;
    `e:real`] MEASURE_INTEGRAL_COMPLEX_MUL_MAJORANT) THEN
  ASM_SIMP_TAC[CR_ARCH_HAAR_GL2_CARRIER; COMPLEX_NORM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* 2b. Pure tensors: a pure tensor of smooth, compactly supported, U(2)      *)
(* bi-invariant functions is accepted (LS_ARCH_TENSOR); its value with one   *)
(* factor replaced; every accepted factor is, on GL2 of the infinite adeles, *)
(* a finite sum of such tensors (for one infinite place: the tensor of its   *)
(* function on GL2(C)).                                                      *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_TENSOR_ACCEPTED = prove
 (`!(k:A ring) (ft:(A->real)->complex^2^2->complex).
        number_field k /\ real_infinite_places k = {} /\
        (!w. w IN infinite_places k
             ==> smooth_compact_gl2c (ft w) /\
                 cbd_real_u2_bi_invariant (ft w))
        ==> cbd_arch_pure_tensor k ft IN cbd_arch_accepted k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ft:(A->real)->complex^2^2->complex`]
    LS_ARCH_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN DISJ2_TAC THEN
  REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`1`; `\j:num. (ft:(A->real)->complex^2^2->complex)`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `{j:num | j < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
    REWRITE_TAC[VSUM_SING; ETA_AX]]);;

let CBDANN6_TENSOR_SLOT = prove
 (`!(k:A ring) (v:A->real) (ft:(A->real)->complex^2^2->complex) ph x.
        number_field k /\ v IN infinite_places k /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> cbd_arch_pure_tensor k (\w. if w = v then ph else ft w) x =
            ph((lambda i j. (x$i$j) (infinite_place_embedding k v))
               :complex^2^2) *
            cproduct (infinite_places k DELETE v)
              (\w. ft w ((lambda i j. (x$i$j) (infinite_place_embedding k w))
                         :complex^2^2))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[cbd_arch_pure_tensor] THEN
  SUBGOAL_THEN
   `infinite_places (k:A ring) = v INSERT (infinite_places k DELETE v)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th])
  THENL [ASM_MESON_TAC[INSERT_DELETE]; ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; FINITE_DELETE; FINITE_INFINITE_PLACES;
               IN_DELETE] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_DELETE]);;

(* ------------------------------------------------------------------------- *)
(* 2c. The ratio lemma (the route of FLT/cbd_ann_companion.ml through        *)
(* the level units, for any pair of accepted factors fa1, fb1 with fa1 *     *)
(* fb = fa * fb1 for the convolution): on a class space that is not 0, ch    *)
(* fa1 * ch fb = ch fb1 * ch fa. For fa1, fb1 the images of fa, fb under     *)
(* the wave operator in one variable.                                        *)
(* ------------------------------------------------------------------------- *)

let cbdann6_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("cbdann6_fv: no free variable "^name);;

let CBDANN6_CONV_OP_CMUL = prove
 (`!(k:A ring) f c v.
        conv_op k f (\x. c * v x) = (\x. c * conv_op k f v x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[conv_op; right_convolution; FUN_EQ_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; GSYM COMPLEX_MUL_ASSOC;
              MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

let CBDANN6_LEVEL_UNIT_CONVOLUTION = prove
 (`!(k:A ring) s ul fa fb fa1 fb1.
       number_field k /\ cbd_level k s ul /\
       fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
       fa1 IN cbd_arch_accepted k /\ fb1 IN cbd_arch_accepted k /\
       (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> cbd_arch_convolution k fa1 fb x =
                cbd_arch_convolution k fa fb1 x)
       ==> cbd_convolution k (cbd_level_unit k ul fa1)
                             (cbd_level_unit k ul fb) =
           cbd_convolution k (cbd_level_unit k ul fa)
                             (cbd_level_unit k ul fb1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` STF_CONV_PURE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "cp"))) THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_level] th) in
    LABEL_TAC "fin" (el 3 cs) THEN LABEL_TAC "pr" (el 4 cs)) THEN
  SUBGOAL_THEN
   `!fc. fc IN cbd_arch_accepted (k:A ring)
         ==> ?fq. is_unit_factorization k s (cbd_level_unit k ul fc) fc fq
                    (\p x. if x IN IMAGE (local_at k p) ul
                           then Cx(&1) else Cx(&0))`
  (LABEL_TAC "lu") THENL
   [REPEAT STRIP_TAC THEN
    W(fun gl -> let v = cbdann6_fv gl in
      MP_TAC(SPECL [v "k"; v "s"; v "ul"; v "fc"] STF_LEVEL_UNIT_PURE)) THEN
    ASM_SIMP_TAC[CBDANN5_ACCEPTED_IN_ALGEBRA];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC
   `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  ASM_CASES_TAC
   `(y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  THENL [ALL_TAC; ASM_REWRITE_TAC[cbd_convolution]] THEN
  REMOVE_THEN "lu" (fun th ->
    MP_TAC(SPEC `fb1:((A->complex)->complex)^2^2->complex` th) THEN
    MP_TAC(SPEC `fa:((A->complex)->complex)^2^2->complex` th) THEN
    MP_TAC(SPEC `fb:((A->complex)->complex)^2^2->complex` th) THEN
    MP_TAC(SPEC `fa1:((A->complex)->complex)^2^2->complex` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `q1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (LABEL_TAC "e1")) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `q2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (LABEL_TAC "e2")) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `q3:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (LABEL_TAC "e3")) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `q4:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (LABEL_TAC "e4")) THEN
  USE_THEN "cp" (fun cp -> USE_THEN "fin" (fun fin -> USE_THEN "pr" (fun pr ->
    USE_THEN "e1" (fun e1 -> USE_THEN "e2" (fun e2 ->
    USE_THEN "e3" (fun e3 -> USE_THEN "e4" (fun e4 ->
      MP_TAC(MATCH_MP cp (CONJ fin (CONJ pr (CONJ e3 e4)))) THEN
      MP_TAC(MATCH_MP cp (CONJ fin (CONJ pr (CONJ e1 e2)))))))))))
  THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ql:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (LABEL_TAC "fl")) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `qr:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (LABEL_TAC "fr")) THEN
  USE_THEN "fl" (fun fl -> USE_THEN "fr" (fun fr ->
    MP_TAC(MATCH_MP
     (ONCE_REWRITE_RULE[TAUT
        `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c /\ d ==> e`]
        CBDANN5_UNIT_FACTORIZATION_UNIQUE) (CONJ fl fr)))) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CBDANN6_OPERATOR_RATIO = prove
 (`!(k:A ring) s0 xc ul s ev chi cht fa fb fa1 fb1 v y0.
       number_field k /\ cbd_level k s ul /\
       fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
       fa1 IN cbd_arch_accepted k /\ fb1 IN cbd_arch_accepted k /\
       (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> cbd_arch_convolution k fa1 fb x =
                cbd_arch_convolution k fa fb1 x) /\
       v IN cbd_class_space k s0 xc ul s (cbd_ktypes k) (ev,chi,cht) /\
       ~(v y0 = Cx(&0))
       ==> cht fa1 * cht fb = cht fb1 * cht fa`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  SUBGOAL_THEN
   `!fc. fc IN cbd_arch_accepted (k:A ring)
         ==> continuous_map
               (general_linear_topology (adele_ring k) (adele_topology k),
                euclidean) (cbd_level_unit k ul fc) /\
             (?cpt. compact_in
                      (general_linear_topology (adele_ring k)
                         (adele_topology k)) cpt /\
                    !gx. ~(gx IN cpt) ==> cbd_level_unit k ul fc gx = Cx(&0))`
  (LABEL_TAC "cc") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CBDANN5_PURE_CC THEN
    W(fun gl -> let v = cbdann6_fv gl in
      MAP_EVERY EXISTS_TAC [`cbd_ktypes (k:A ring)`; v "ul"; v "s"] THEN
      MP_TAC(SPECL [v "k"; v "s"; v "ul"; v "fc"] STF_LEVEL_UNIT_PURE)) THEN
    ASM_SIMP_TAC[CBDANN5_ACCEPTED_IN_ALGEBRA];
    ALL_TAC] THEN
  W(fun gl -> let v = cbdann6_fv gl in
    MP_TAC(SPECL [v "k"; v "s"; v "ul"] GPS_CLASS_LEVEL_UNIT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lv"))) THEN
  SUBGOAL_THEN
   `conv_op (k:A ring) (cbd_level_unit k ul fa1)
      (conv_op k (cbd_level_unit k ul fb) v) =
    conv_op k (cbd_level_unit k ul fa)
      (conv_op k (cbd_level_unit k ul fb1) v)`
  MP_TAC THENL
   [W(fun gl -> let v = cbdann6_fv gl in
      MP_TAC(ISPECL
       [v "k"; `cbd_level_unit (k:A ring) ul fa`;
        `cbd_level_unit (k:A ring) ul fb1`; v "v"]
       STF_CONVOLUTION_CONV_OP) THEN
      MP_TAC(ISPECL
       [v "k"; `cbd_level_unit (k:A ring) ul fa1`;
        `cbd_level_unit (k:A ring) ul fb`; v "v"]
       STF_CONVOLUTION_CONV_OP)) THEN
    REPLICATE_TAC 2
     (ANTS_TAC THENL
       [ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CBDANN6_LEVEL_UNIT_CONVOLUTION THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!fc. fc IN cbd_arch_accepted (k:A ring)
         ==> conv_op k (cbd_level_unit k ul fc) v =
             (\x. Cx c0 * cht fc * v x)`
   (fun th -> ASM_SIMP_TAC[th; CBDANN6_CONV_OP_CMUL])
  THENL
   [REPEAT STRIP_TAC THEN USE_THEN "lv" MATCH_MP_TAC THEN
    W(fun gl -> let v = cbdann6_fv gl in
      MAP_EVERY EXISTS_TAC [v "s0"; v "xc"; v "ev"; v "chi"]) THEN
    ASM_SIMP_TAC[CBDANN5_ACCEPTED_IN_ALGEBRA];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
   `y0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(c = Cx(&0)) /\ ~(w = Cx(&0))
    ==> c * b * c * a1 * w = c * b1 * c * a * w ==> a1 * b = b1 * a`) THEN
  ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]);;

let CBDANN6_WAVE_RATIO = prove
 (`!(k:A ring) (v:A->real) c r s0 xc ul s ev chi cht fa fb u y0.
       number_field k /\ real_infinite_places k = {} /\
       v IN infinite_places k /\ &0 < r /\ cbd_level k s ul /\
       fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
       u IN cbd_class_space k s0 xc ul s (cbd_ktypes k) (ev,chi,cht) /\
       ~(u y0 = Cx(&0))
       ==> cht(cbd_arch_wave k v c r fa) * cht fb =
           cht(cbd_arch_wave k v c r fb) * cht fa`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN6_OPERATOR_RATIO THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MAP_EVERY EXISTS_TAC
     [fv "k"; fv "s0"; fv "xc"; fv "ul"; fv "s"; fv "ev"; fv "chi";
      fv "u"; fv "y0"]) THEN
  ASM_SIMP_TAC[ANN_ARCH_WAVE_ACCEPTED] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `fb:((A->complex)->complex)^2^2->complex`;
    `x:((A->complex)->complex)^2^2`] ANN_ARCH_WAVE_CONVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* 2d. The centre at an infinite place. A member of a class space has the    *)
(* central character xc on all ideles; the scalar matrix r at the place v    *)
(* is the scalar matrix of an idele; a factor read at r times the component  *)
(* at v has the character of the factor times xc at the idele inv r at v.    *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_CLASS_CENTRAL = prove
 (`!(k:A ring) s0 xc ul s chis ev chi cht (v:ann6_ga->complex).
     v IN cbd_class_space k s0 xc ul s chis (ev,chi,cht)
     ==> (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
                ==> xc(ring_mul (adele_ring k) x y) = xc x * xc y) /\
         (!x. ring_unit (adele_ring k) x ==> ~(xc x = Cx(&0))) /\
         (!a gx. ring_unit (adele_ring k) a /\
                gx IN group_carrier(general_linear_group(adele_ring k))
                ==> v(ring_matrix_mul (adele_ring k)
                        (ring_matrix_scalar (adele_ring k) a) gx) =
                    xc a * v gx)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `?ev1 ev2 ev3.
      (ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)) =
      (ev1,ev2,ev3)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[cbd_class_space; production_pins_of;
                  isotypic_cusp_form_at; adelic_cusp_form;
                  automorphic_function; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CBDANN6_CENTRAL_SCALAR = prove
 (`!(k:A ring) (v:A->real) r.
     v IN infinite_places k /\ real_infinite_places k = {} /\ ~(r = &0)
     ==> arch_gl_incl_at k v (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r)) IN
         group_carrier(general_linear_group(adele_ring k)) /\
         ring_unit (adele_ring k)
           ((arch_gl_incl_at k v
              (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r)))$1$1) /\
         arch_gl_incl_at k v (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r)) =
         ring_matrix_scalar (adele_ring k)
           ((arch_gl_incl_at k v
              (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r)))$1$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] ANN_ARCH_TRANSLATION) THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
  DISCH_THEN(MP_TAC o SPECL [`Cx r`; `Cx r`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[CX_INJ] THEN
  SUBGOAL_THEN
   `(arch_gl_incl_at (k:A ring) v
       (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r)))$2$2 =
    (arch_gl_incl_at k v (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r)))$1$1`
  MP_TAC THENL
   [SIMP_TAC[arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2; ARITH;
             RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  ABBREV_TAC
   `za:ann6_ga =
    arch_gl_incl_at (k:A ring) v
      (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r))` THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gl")
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(za:ann6_ga) =
    ring_mat2 (za$1$1) (ring_0(adele_ring (k:A ring)))
              (ring_0(adele_ring k)) (za$1$1)`
  (LABEL_TAC "ex") THENL
   [MP_TAC(ISPECL [`adele_ring (k:A ring)`; `za:ann6_ga`]
      RING_MAT2_DIAGONAL_EXPAND) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "gl" ACCEPT_TAC;
    USE_THEN "gl" MP_TAC THEN
    USE_THEN "ex" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL];
    REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN USE_THEN "ex" ACCEPT_TAC]);;

(* The maps between GL2 of the adeles and GL2 of the infinite adeles.        *)

let CBDANN6_ARCH_FRAME = prove
 (`!k:A ring.
     (!x:ann6_ga. x IN group_carrier(general_linear_group(adele_ring k))
          ==> ring_matrix_map FST x IN
              group_carrier(general_linear_group(infinite_adele_ring k))) /\
     (!a:ann6_gi.
          a IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> arch_gl_embedding k a IN
              group_carrier(general_linear_group(adele_ring k))) /\
     ring_matrix_map FST (ring_matrix_1 (adele_ring k):ann6_ga) =
     ring_matrix_1 (infinite_adele_ring k) /\
     (!x y:ann6_ga.
          x IN group_carrier(general_linear_group(adele_ring k)) /\
          y IN group_carrier(general_linear_group(adele_ring k))
          ==> ring_matrix_map FST (ring_matrix_mul (adele_ring k) x y) =
              ring_matrix_mul (infinite_adele_ring k)
                (ring_matrix_map FST x) (ring_matrix_map FST y)) /\
     (!a b:ann6_gi.
            a IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
            b IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> arch_gl_embedding k
                  (ring_matrix_mul (infinite_adele_ring k) a b) =
                ring_matrix_mul (adele_ring k)
                  (arch_gl_embedding k a) (arch_gl_embedding k b))`,
  GEN_TAC THEN
  MP_TAC(MATCH_MP GROUP_FRAME_CLAUSES
    (ISPEC `k:A ring` ADELE_GL2_GROUP_FRAME_EMBEDDINGS)) THEN
  REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP);
              el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* A scalar matrix of a unit commutes past a factor.                         *)

let CBDANN6_SCALAR_CENTRAL_MUL = prove
 (`!(k:A ring) a (gx:ann6_ga) h.
     ring_unit (adele_ring k) a /\
     gx IN group_carrier(general_linear_group(adele_ring k)) /\
     h IN group_carrier(general_linear_group(adele_ring k))
     ==> ring_matrix_mul (adele_ring k) gx
           (ring_matrix_mul (adele_ring k)
              (ring_matrix_scalar (adele_ring k) a) h) =
         ring_matrix_mul (adele_ring k)
           (ring_matrix_scalar (adele_ring k) a)
           (ring_matrix_mul (adele_ring k) gx h)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring))
      (ring_matrix_scalar (adele_ring k) a:ann6_ga)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_SCALAR THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

(* The scalar matrices r and inv r at the place v in GL2 of the infinite     *)
(* adeles: inverse to each other; the image of the second in GL2 of the      *)
(* adeles.                                                                   *)

let CBDANN6_SCALAR_INFINITE = prove
 (`!(k:A ring) (v:A->real) r.
     v IN infinite_places k /\ real_infinite_places k = {} /\ ~(r = &0)
     ==> arch_inf_gl_incl_at k v
           (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r)) IN
         group_carrier(general_linear_group(infinite_adele_ring k)) /\
         arch_inf_gl_incl_at k v
           (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0)) (Cx(inv r))) IN
         group_carrier(general_linear_group(infinite_adele_ring k)) /\
         (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> ring_matrix_mul (infinite_adele_ring k)
                    (arch_inf_gl_incl_at k v
                       (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r)))
                    (ring_matrix_mul (infinite_adele_ring k)
                       (arch_inf_gl_incl_at k v
                          (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0))
                                     (Cx(inv r)))) x) = x /\
                  arch_gl_embedding k
                    (ring_matrix_mul (infinite_adele_ring k)
                       (arch_inf_gl_incl_at k v
                          (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0))
                                     (Cx(inv r)))) x) =
                  ring_matrix_mul (adele_ring k)
                    (arch_gl_incl_at k v
                       (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0)) (Cx(inv r))))
                    (arch_gl_embedding k x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `r:real`]
    CBDANN6_CENTRAL_SCALAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `inv r:real`]
    CBDANN6_CENTRAL_SCALAR) THEN
  ASM_REWRITE_TAC[REAL_INV_EQ_0] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  STRIP_ASSUME_TAC(ISPEC `k:A ring` CBDANN6_ARCH_FRAME) THEN
  SUBGOAL_THEN
   `!t. arch_inf_gl_incl_at (k:A ring) v
          (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)) =
        ring_matrix_map FST
          (arch_gl_incl_at k v (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))`
  (LABEL_TAC "wdef") THENL
   [REWRITE_TAC[arch_inf_gl_incl_at; ring_matrix_map]; ALL_TAC] THEN
  SUBGOAL_THEN
   `arch_inf_gl_incl_at (k:A ring) v
      (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r)) IN
    group_carrier(general_linear_group(infinite_adele_ring k)) /\
    arch_inf_gl_incl_at k v
      (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0)) (Cx(inv r))) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "wdef" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (infinite_adele_ring (k:A ring))
      (arch_inf_gl_incl_at k v (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r)))
      (arch_inf_gl_incl_at k v
         (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0)) (Cx(inv r)))) =
    ring_matrix_1 (infinite_adele_ring k)`
  ASSUME_TAC THENL
   [USE_THEN "wdef" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(fun th ->
      W(fun (_,w) -> MP_TAC(ISPECL
         [`arch_gl_incl_at (k:A ring) v
             (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r))`;
          `arch_gl_incl_at (k:A ring) v
             (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0)) (Cx(inv r)))`] th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`] ANN_ARCH_TRANSLATION) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)] THEN
      MP_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
    ASM_SIMP_TAC[GSYM CX_MUL; REAL_MUL_RINV] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  REMOVE_THEN "wdef" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:ann6_gi` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_ASSOC] THEN
    MP_TAC(ISPECL
     [`general_linear_group(infinite_adele_ring (k:A ring)):(ann6_gi)group`;
      `x:ann6_gi`] GROUP_MUL_LID) THEN
    ASM_REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP);
                    el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ASM_SIMP_TAC[GPSU_ARCH_GL_EMBEDDING_INCL]]);;

let CBDANN6_CENTRAL_TRANSLATE = prove
 (`!(k:A ring) (v:A->real) r s0 xc ul s chis ev chi cht
    (u:ann6_ga->complex) y0 fa fb.
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\ ~(r = &0) /\
     u IN cbd_class_space k s0 xc ul s chis (ev,chi,cht) /\
     ~(u y0 = Cx(&0)) /\
     fa IN cbd_arch_algebra k chis /\ fb IN cbd_arch_algebra k chis /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fb x =
              fa(ring_matrix_mul (infinite_adele_ring k)
                   (arch_inf_gl_incl_at k v
                      (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r))) x))
     ==> cht fb =
         xc((arch_gl_incl_at k v
              (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0)) (Cx(inv r))))$1$1) *
         cht fa`,
  REPEAT STRIP_TAC THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "s0"; fv "xc"; fv "ul"; fv "s"; fv "chis"; fv "ev";
      fv "chi"; fv "cht"; fv "u"; fv "y0"] CBDANN6_CLASS_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "int")) THEN
  FIRST_ASSUM(LABEL_TAC "cen" o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP CBDANN6_CLASS_CENTRAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `inv r:real`]
    CBDANN6_CENTRAL_SCALAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `r:real`]
    CBDANN6_SCALAR_INFINITE) THEN
  ASM_REWRITE_TAC[REAL_INV_EQ_0] THEN
  ABBREV_TAC
   `wr:ann6_gi =
    arch_inf_gl_incl_at (k:A ring) v
      (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r))` THEN
  ABBREV_TAC
   `wi:ann6_gi =
    arch_inf_gl_incl_at (k:A ring) v
      (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0)) (Cx(inv r)))` THEN
  ABBREV_TAC
   `zi:ann6_ga =
    arch_gl_incl_at (k:A ring) v
      (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0)) (Cx(inv r)))` THEN
  ABBREV_TAC `ida = (zi:ann6_ga)$1$1` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sc"))) THEN
  REMOVE_THEN "sc" SUBST_ALL_TAC THEN
  REMOVE_THEN "int" (fun th ->
    MP_TAC(SPEC `fb:ann6_gi->complex` th) THEN
    MP_TAC(SPEC `fa:ann6_gi->complex` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ia") (LABEL_TAC "ea")) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `measure_integral (arch_haar_gl2 (k:A ring))
      (\y. (u:ann6_ga->complex)
             (ring_matrix_mul (adele_ring k) y0 (arch_gl_embedding k y)) *
           fb y) =
    (xc:ann6_ad->complex) ida *
    measure_integral (arch_haar_gl2 k)
      (\y. u(ring_matrix_mul (adele_ring k) y0 (arch_gl_embedding k y)) *
           fa y)`
  SUBST1_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((u:ann6_ga->complex) y0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (arch_haar_gl2 (k:A ring))
      (\y. (u:ann6_ga->complex)
             (ring_matrix_mul (adele_ring k) y0 (arch_gl_embedding k y)) *
           (fa:ann6_gi->complex)
             (ring_matrix_mul (infinite_adele_ring k) (wr:ann6_gi) y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> f x = g1 x)
      ==> measure_integral m (f:B->complex) = measure_integral m g1`) THEN
    ASM_SIMP_TAC[CR_ARCH_HAAR_GL2_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):(ann6_gi)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(ann6_gi)topology`;
    `arch_haar_gl2 (k:A ring)`;
    `\y. (u:ann6_ga->complex)
           (ring_matrix_mul (adele_ring (k:A ring)) y0
              (arch_gl_embedding k y)) *
         (fa:ann6_gi->complex)
           (ring_matrix_mul (infinite_adele_ring k) (wr:ann6_gi) y)`;
    `wi:ann6_gi`] HAAR_MEASURE_INTEGRAL_LEFT_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[CR_ARCH_HAAR_GL2]; ALL_TAC] THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> f x = g1 x)
    ==> measure_integral m (f:B->complex) = measure_integral m g1`) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP CR_ARCH_HAAR_GL2_CARRIER th]) THEN
  X_GEN_TAC `x:ann6_gi` THEN DISCH_TAC THEN
  REMOVE_THEN "w" (MP_TAC o SPEC `x:ann6_gi`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[CBDANN6_SCALAR_CENTRAL_MUL; CBDANN6_ARCH_FRAME;
               GENERAL_LINEAR_GROUP_MUL_IN] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* 2e. The character on factors that agree on GL2 of the infinite adeles;    *)
(* the wave operator, the scaling of the variable and the left Casimir       *)
(* operator at v on a pure tensor act on the factor at v.                    *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_CHARACTER_EQ = prove
 (`!(k:A ring) s0 xc ul s chis ev chi cht (u:ann6_ga->complex) y0 fa fb.
        number_field k /\
        u IN cbd_class_space k s0 xc ul s chis (ev,chi,cht) /\
        ~(u y0 = Cx(&0)) /\
        fa IN cbd_arch_algebra k chis /\ fb IN cbd_arch_algebra k chis /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> fa y = fb y)
        ==> cht fa = cht fb`,
  REPEAT STRIP_TAC THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "s0"; fv "xc"; fv "ul"; fv "s"; fv "chis"; fv "ev";
      fv "chi"; fv "cht"; fv "u"; fv "y0"; `Cx(&1)`; `Cx(&0)`;
      fv "fb"; fv "fb"; fv "fa"] CBDANN6_CHARACTER_LINEAR)) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]);;

let CBDANN6_SLOT_WAVE = prove
 (`!(k:A ring) (v:A->real) c r (ft:(A->real)->complex^2^2->complex) ph x.
        number_field k /\ real_infinite_places k = {} /\
        v IN infinite_places k /\
        (!w. w IN infinite_places k
             ==> smooth_compact_gl2c (ft w) /\
                 cbd_real_u2_bi_invariant (ft w)) /\
        smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> cbd_arch_wave k v c r
              (cbd_arch_pure_tensor k (\w. if w = v then ph else ft w)) x =
            cbd_arch_pure_tensor k
              (\w. if w = v
                   then (\m. cbd_real_wave c ph
                               ((lambda i j. Cx r * m$i$j):complex^2^2))
                   else ft w) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
    `\w:A->real. if w = v then (ph:complex^2^2->complex) else ft w`;
    `x:ann6_gi`] ANN_ARCH_WAVE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let CBDANN6_SLOT_WAVE_1 = prove
 (`!(k:A ring) (v:A->real) c (ft:(A->real)->complex^2^2->complex) ph x.
        number_field k /\ real_infinite_places k = {} /\
        v IN infinite_places k /\
        (!w. w IN infinite_places k
             ==> smooth_compact_gl2c (ft w) /\
                 cbd_real_u2_bi_invariant (ft w)) /\
        smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> cbd_arch_wave k v c (&1)
              (cbd_arch_pure_tensor k (\w. if w = v then ph else ft w)) x =
            cbd_arch_pure_tensor k
              (\w. if w = v then cbd_real_wave c ph else ft w) x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CBDANN6_SLOT_WAVE] THEN
  SUBGOAL_THEN
   `!m:complex^2^2. (lambda i j. Cx(&1) * m$i$j):complex^2^2 = m`
   (fun th -> REWRITE_TAC[th; ETA_AX]) THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; COMPLEX_MUL_LID]);;

(* The product of the scalar matrix r at the place v with x, read at the     *)
(* embedding of a place w.                                                   *)

let CBDANN6_COMPLEX_SCALAR_MAT2_MUL = prove
 (`!a (m:complex^2^2).
        ring_matrix_mul complex_ring
          (ring_mat2 a (Cx(&0)) (Cx(&0)) a) m =
        (lambda i j. a * m$i$j)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2] THEN
  GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MAT2_COMPONENT;
           RING_MAT2_EQ] THEN
  CONV_TAC COMPLEX_RING);;

let CBDANN6_SCALAR_COMPONENTS = prove
 (`!(k:A ring) (v:A->real) r x w.
     number_field k /\ v IN infinite_places k /\
     real_infinite_places k = {} /\ ~(r = &0) /\ w IN infinite_places k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ring_matrix_map (\z. z (infinite_place_embedding k w))
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k v
                 (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r))) x) =
         if w = v
         then (lambda i j.
                 Cx r *
                 (ring_matrix_map (\z. z (infinite_place_embedding k v)) x
                  :complex^2^2)$i$j):complex^2^2
         else ring_matrix_map (\z. z (infinite_place_embedding k w)) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `r:real`]
    CBDANN6_SCALAR_INFINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `infinite_place_embedding (k:A ring) w IN complex_embeddings k`
  ASSUME_TAC THENL [ASM_MESON_TAC[INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
  ASM_SIMP_TAC[INFINITE_ADELE_EVAL_GL_MUL; ARCH_INF_GL_INCL_AT_COMPONENT] THEN
  ASM_CASES_TAC `w:A->real = v` THEN
  ASM_REWRITE_TAC[CBDANN6_COMPLEX_SCALAR_MAT2_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `v:A->real`]
    INFINITE_PLACE_EMBEDDING_DISTINCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
  REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let CBDANN6_SLOT_SCALE = prove
 (`!(k:A ring) (v:A->real) r (ft:(A->real)->complex^2^2->complex) gg x.
     number_field k /\ v IN infinite_places k /\
     real_infinite_places k = {} /\ ~(r = &0) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_pure_tensor k
           (\w. if w = v
                then (\m. gg((lambda i j. Cx r * m$i$j):complex^2^2))
                else ft w) x =
         cbd_arch_pure_tensor k (\w. if w = v then gg else ft w)
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k v
                 (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r))) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `r:real`]
    CBDANN6_SCALAR_INFINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (infinite_adele_ring (k:A ring))
      (arch_inf_gl_incl_at k v (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r)))
      x IN group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CBDANN6_TENSOR_SLOT; INFINITE_ADELE_MATRIX_LAMBDA_EVAL;
               CBDANN6_SCALAR_COMPONENTS] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
  X_GEN_TAC `w:A->real` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CBDANN6_SCALAR_COMPONENTS]);;

let CBDANN6_SLOT_CASIMIR = prove
 (`!(k:A ring) (v:A->real) (ft:(A->real)->complex^2^2->complex) ph x.
        number_field k /\ real_infinite_places k = {} /\
        v IN infinite_places k /\
        (!w. w IN infinite_places k
             ==> smooth_compact_gl2c (ft w) /\
                 cbd_real_u2_bi_invariant (ft w)) /\
        smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> arch_left_casimir k v
              (cbd_arch_pure_tensor k (\w. if w = v then ph else ft w)) x =
            cbd_arch_pure_tensor k
              (\w. if w = v then local_casimir_hol ph else ft w) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `\w:A->real. if w = v then (ph:complex^2^2->complex) else ft w`;
    `x:ann6_gi`] ANN_ARCH_CASIMIR_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 2f. A pure tensor with one factor replaced is accepted; the character of  *)
(* a finite sum; if the character is not 0 at some accepted factor, it is    *)
(* not 0 at some pure tensor.                                                *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_SLOT_ACCEPTED = prove
 (`!(k:A ring) (v:A->real) (ft:(A->real)->complex^2^2->complex) ph.
        number_field k /\ real_infinite_places k = {} /\
        (!w. w IN infinite_places k
             ==> smooth_compact_gl2c (ft w) /\
                 cbd_real_u2_bi_invariant (ft w)) /\
        smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
        ==> cbd_arch_pure_tensor k (\w. if w = v then ph else ft w) IN
            cbd_arch_accepted k /\
            cbd_arch_pure_tensor k (\w. if w = v then ph else ft w) IN
            cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
  REWRITE_TAC[CBDANN5_ACCEPTED_IN_ALGEBRA] THEN
  MATCH_MP_TAC CBDANN6_TENSOR_ACCEPTED THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let CBDANN6_CHARACTER_VSUM = prove
 (`!(k:A ring) s0 xc ul s chis ev chi cht (u:ann6_ga->complex) y0
    (n:num) (fj:num->ann6_gi->complex) f3.
        number_field k /\
        u IN cbd_class_space k s0 xc ul s chis (ev,chi,cht) /\
        ~(u y0 = Cx(&0)) /\
        f3 IN cbd_arch_algebra k chis /\
        (!j. j < n ==> fj j IN cbd_arch_algebra k chis) /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> f3 y = vsum {j | j < n} (\j. fj j y))
        ==> cht f3 = vsum {j | j < n} (\j. cht(fj j))`,
  REPEAT STRIP_TAC THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "s0"; fv "xc"; fv "ul"; fv "s"; fv "chis"; fv "ev";
      fv "chi"; fv "cht"; fv "u"; fv "y0"] CBDANN6_CLASS_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "int")) THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> measure_integrable (arch_haar_gl2 (k:A ring))
              (\y. (u:ann6_ga->complex)
                     (ring_matrix_mul (adele_ring k) y0
                        (arch_gl_embedding k y)) *
                   (fj:num->ann6_gi->complex) j y) /\
            measure_integral (arch_haar_gl2 k)
              (\y. u(ring_matrix_mul (adele_ring k) y0
                       (arch_gl_embedding k y)) * fj j y) =
            cht(fj j) * u y0`
  (LABEL_TAC "intj") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "int" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!a b w. ~(w = Cx(&0)) /\ a * w = b * w ==> a = b`) THEN
  EXISTS_TAC `(u:ann6_ga->complex) y0` THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (arch_haar_gl2 (k:A ring))
      (\y. (u:ann6_ga->complex)
             (ring_matrix_mul (adele_ring k) y0 (arch_gl_embedding k y)) *
           (f3:ann6_gi->complex) y)` THEN
  CONJ_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (arch_haar_gl2 (k:A ring))
      (\y. vsum {j | j < n}
             (\j. (u:ann6_ga->complex)
                    (ring_matrix_mul (adele_ring k) y0
                       (arch_gl_embedding k y)) *
                  (fj:num->ann6_gi->complex) j y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> f x = g1 x)
      ==> measure_integral m (f:B->complex) = measure_integral m g1`) THEN
    ASM_SIMP_TAC[CR_ARCH_HAAR_GL2_CARRIER; VSUM_COMPLEX_LMUL;
                 FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    `\(j:num) y. (u:ann6_ga->complex)
                   (ring_matrix_mul (adele_ring (k:A ring)) y0
                      (arch_gl_embedding k y)) *
                 (fj:num->ann6_gi->complex) j y`;
    `{j:num | j < n}`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

let CBDANN6_TENSOR_WITNESS = prove
 (`!(k:A ring) s0 xc ul s ev chi cht (u:ann6_ga->complex) y0 fa.
        number_field k /\ real_infinite_places k = {} /\
        u IN cbd_class_space k s0 xc ul s (cbd_ktypes k) (ev,chi,cht) /\
        ~(u y0 = Cx(&0)) /\
        fa IN cbd_arch_accepted k /\ ~(cht fa = Cx(&0))
        ==> ?ft. (!w. w IN infinite_places k
                      ==> smooth_compact_gl2c (ft w) /\
                          cbd_real_u2_bi_invariant (ft w)) /\
                 ~(cht(cbd_arch_pure_tensor k ft) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `fa:ann6_gi->complex`]
    CBDANN3_ACCEPTED_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
    `fam:num->(A->real)->complex^2^2->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "cl") (LABEL_TAC "sum")))) THEN
  SUBGOAL_THEN
   `!j:num. j < n
        ==> cbd_arch_pure_tensor (k:A ring)
              ((fam:num->(A->real)->complex^2^2->complex) j) IN
            cbd_arch_algebra k (cbd_ktypes k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN5_ACCEPTED_IN_ALGEBRA THEN
    MATCH_MP_TAC CBDANN6_TENSOR_ACCEPTED THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    REMOVE_THEN "cl" (MP_TAC o SPECL [`j:num`; `w:A->real`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j:num. j < n /\
        ~((cht:(ann6_gi->complex)->complex)
            (cbd_arch_pure_tensor (k:A ring)
               ((fam:num->(A->real)->complex^2^2->complex) j)) = Cx(&0))`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(fam:num->(A->real)->complex^2^2->complex) j` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    REMOVE_THEN "cl" (MP_TAC o SPECL [`j:num`; `w:A->real`]) THEN
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "s0"; fv "xc"; fv "ul"; fv "s"; `cbd_ktypes (k:A ring)`;
      fv "ev"; fv "chi"; fv "cht"; fv "u"; fv "y0"; fv "n";
      `\j:num. cbd_arch_pure_tensor (k:A ring)
                 ((fam:num->(A->real)->complex^2^2->complex) j)`; fv "fa"]
     CBDANN6_CHARACTER_VSUM)) THEN
  ASM_SIMP_TAC[CBDANN5_ACCEPTED_IN_ALGEBRA] THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC `~((cht:(ann6_gi->complex)->complex) fa = Cx(&0))` THEN
    REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* 2g. The functional ph |-> ch(T(ph)), T(ph) the pure tensor of ft with ph  *)
(* at the place v, on the smooth, compactly supported, U(2) bi-invariant     *)
(* functions on GL2(C): the wave operator acts by a scalar that does not     *)
(* depend on ph, the Casimir operator by lam, it is linear, and it is        *)
(* bounded by a majorant.                                                    *)
(* ------------------------------------------------------------------------- *)

let cbdann6_cls (gl:goal) =
  let fv = cbdann6_fv gl in
  [fv "k"; fv "s0"; fv "xc"; fv "ul"; fv "s"; `cbd_ktypes (k:A ring)`;
   fv "ev"; fv "chi"; fv "cht"; fv "u"; fv "y0"];;

let CBDANN6_SLOT_WAVE_CHARACTER = prove
 (`!(k:A ring) (v:A->real) s0 xc ul s ev chi cht (u:ann6_ga->complex) y0
    (ft:(A->real)->complex^2^2->complex) ph c.
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\ cbd_level k s ul /\
     u IN cbd_class_space k s0 xc ul s (cbd_ktypes k) (ev,chi,cht) /\
     ~(u y0 = Cx(&0)) /\
     (!w. w IN infinite_places k
          ==> smooth_compact_gl2c (ft w) /\ cbd_real_u2_bi_invariant (ft w)) /\
     ~(cht(cbd_arch_pure_tensor k ft) = Cx(&0)) /\
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> cht(cbd_arch_pure_tensor k
               (\w. if w = v then cbd_real_wave c ph else ft w)) =
         cht(cbd_arch_wave k v c (&1) (cbd_arch_pure_tensor k ft)) /
         cht(cbd_arch_pure_tensor k ft) *
         cht(cbd_arch_pure_tensor k (\w. if w = v then ph else ft w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `ft:(A->real)->complex^2^2->complex`;
                 `ph:complex^2^2->complex`] CBDANN6_SLOT_ACCEPTED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ft:(A->real)->complex^2^2->complex`]
    CBDANN6_TENSOR_ACCEPTED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c (cbd_real_wave c ph) /\
    cbd_real_u2_bi_invariant (cbd_real_wave c ph)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:real`; `ph:complex^2^2->complex`] CR_WAVE_CLASS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `ft:(A->real)->complex^2^2->complex`;
                 `cbd_real_wave c ph`] CBDANN6_SLOT_ACCEPTED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cbd_arch_wave (k:A ring) v c (&1)
      (cbd_arch_pure_tensor k (\w. if w = v then ph else ft w)) IN
    cbd_arch_accepted k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ANN_ARCH_WAVE_ACCEPTED THEN ASM_REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cht:(ann6_gi->complex)->complex)
      (cbd_arch_pure_tensor (k:A ring)
         (\w. if w = v then cbd_real_wave c ph else ft w)) =
    cht(cbd_arch_wave k v c (&1)
          (cbd_arch_pure_tensor k (\w. if w = v then ph else ft w)))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    W(fun gl -> MP_TAC(ISPECL (cbdann6_cls gl @
       [`cbd_arch_wave (k:A ring) v c (&1)
           (cbd_arch_pure_tensor k
              (\w. if w = v then (ph:complex^2^2->complex) else ft w))`;
        `cbd_arch_pure_tensor (k:A ring)
           (\w. if w = v then cbd_real_wave c ph else ft w)`])
       CBDANN6_CHARACTER_EQ)) THEN
    ASM_SIMP_TAC[CBDANN5_ACCEPTED_IN_ALGEBRA; CBDANN6_SLOT_WAVE_1];
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(t = Cx(&0)) /\ x * t = w0 * p ==> x = w0 / t * p`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CBDANN6_WAVE_RATIO THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MAP_EVERY EXISTS_TAC
     [fv "s0"; fv "xc"; fv "ul"; fv "s"; fv "ev"; fv "chi"; fv "u";
      fv "y0"]) THEN
  ASM_REWRITE_TAC[REAL_LT_01]);;

let CBDANN6_SLOT_CASIMIR_CHARACTER = prove
 (`!(k:A ring) (v:A->real) s0 xc ul s ev chi cht (u:ann6_ga->complex) y0
    lam (ft:(A->real)->complex^2^2->complex) ph.
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\
     u IN cbd_class_space k s0 xc ul s (cbd_ktypes k) (ev,chi,cht) /\
     ~(u y0 = Cx(&0)) /\
     cbd_table_casimir k (cbd_ktypes k) (ev,chi,cht) lam /\
     (!w. w IN infinite_places k
          ==> smooth_compact_gl2c (ft w) /\ cbd_real_u2_bi_invariant (ft w)) /\
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> cht(cbd_arch_pure_tensor k
               (\w. if w = v then local_casimir_hol ph else ft w)) =
         lam * cht(cbd_arch_pure_tensor k (\w. if w = v then ph else ft w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `ft:(A->real)->complex^2^2->complex`;
                 `ph:complex^2^2->complex`] CBDANN6_SLOT_ACCEPTED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c (local_casimir_hol ph) /\
    cbd_real_u2_bi_invariant (local_casimir_hol ph)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `ph:complex^2^2->complex` CR_CASIMIR_HOL_U2) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `ft:(A->real)->complex^2^2->complex`;
                 `local_casimir_hol ph`] CBDANN6_SLOT_ACCEPTED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`v:A->real`;
    `cbd_arch_pure_tensor (k:A ring)
       (\w. if w = v then (ph:complex^2^2->complex) else ft w)`] o
   GEN_REWRITE_RULE I [cbd_table_casimir]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(fun gl -> MP_TAC(ISPECL (cbdann6_cls gl @
     [`cbd_arch_pure_tensor (k:A ring)
         (\w. if w = v then local_casimir_hol ph else ft w)`;
      `\x. if x IN group_carrier
                     (general_linear_group(infinite_adele_ring (k:A ring)))
           then arch_left_casimir k v
                  (cbd_arch_pure_tensor k
                     (\w. if w = v then (ph:complex^2^2->complex)
                          else ft w)) x
           else Cx(&0)`])
     CBDANN6_CHARACTER_EQ)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`;
      `cbd_arch_pure_tensor (k:A ring)
         (\w. if w = v then (ph:complex^2^2->complex) else ft w)`]
     ANN_ARCH_CASIMIR_CUTOFF) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `y:ann6_gi` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CBDANN6_SLOT_CASIMIR]]);;

let CBDANN6_SLOT_LINEAR_CHARACTER = prove
 (`!(k:A ring) (v:A->real) s0 xc ul s ev chi cht (u:ann6_ga->complex) y0
    (ft:(A->real)->complex^2^2->complex) a b ph ps.
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\
     u IN cbd_class_space k s0 xc ul s (cbd_ktypes k) (ev,chi,cht) /\
     ~(u y0 = Cx(&0)) /\
     (!w. w IN infinite_places k
          ==> smooth_compact_gl2c (ft w) /\ cbd_real_u2_bi_invariant (ft w)) /\
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps
     ==> cht(cbd_arch_pure_tensor k
               (\w. if w = v then (\x. a * ph x + b * ps x) else ft w)) =
         a * cht(cbd_arch_pure_tensor k (\w. if w = v then ph else ft w)) +
         b * cht(cbd_arch_pure_tensor k (\w. if w = v then ps else ft w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `ft:(A->real)->complex^2^2->complex`;
                 `ph:complex^2^2->complex`] CBDANN6_SLOT_ACCEPTED) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `ft:(A->real)->complex^2^2->complex`;
                 `ps:complex^2^2->complex`] CBDANN6_SLOT_ACCEPTED) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `ft:(A->real)->complex^2^2->complex`;
                 `\x:complex^2^2. (a:complex) * ph x + b * ps x`]
    CBDANN6_SLOT_ACCEPTED) THEN
  ASM_SIMP_TAC[CR_SMOOTH_COMPACT_GL2C_LINEAR;
               CR_U2_BI_INVARIANT_LINEAR_COMBINATION] THEN
  REPEAT STRIP_TAC THEN
  W(fun gl -> MP_TAC(ISPECL (cbdann6_cls gl @
     [`a:complex`; `b:complex`;
      `cbd_arch_pure_tensor (k:A ring)
         (\w. if w = v then (ph:complex^2^2->complex) else ft w)`;
      `cbd_arch_pure_tensor (k:A ring)
         (\w. if w = v then (ps:complex^2^2->complex) else ft w)`;
      `cbd_arch_pure_tensor (k:A ring)
         (\w. if w = v then (\x:complex^2^2. (a:complex) * ph x + b * ps x)
              else ft w)`])
     CBDANN6_CHARACTER_LINEAR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `y:ann6_gi` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CBDANN6_TENSOR_SLOT] THEN CONV_TAC COMPLEX_RING);;

let CBDANN6_SLOT_BOUND_CHARACTER = prove
 (`!(k:A ring) (v:A->real) s0 xc ul s ev chi cht (u:ann6_ga->complex) y0
    (ft:(A->real)->complex^2^2->complex) th.
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\
     u IN cbd_class_space k s0 xc ul s (cbd_ktypes k) (ev,chi,cht) /\
     ~(u y0 = Cx(&0)) /\
     (!w. w IN infinite_places k
          ==> smooth_compact_gl2c (ft w) /\ cbd_real_u2_bi_invariant (ft w)) /\
     smooth_compact_gl2c th /\ cbd_real_u2_bi_invariant th
     ==> ?M. !e ph.
               smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
               (!m. norm(ph m) <= e * norm(th m))
               ==> norm(cht(cbd_arch_pure_tensor k
                              (\w. if w = v then ph else ft w))) <= e * M`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `measure_real_integral (arch_haar_gl2 (k:A ring))
      (\y. norm((u:ann6_ga->complex)
                  (ring_matrix_mul (adele_ring k) y0
                     (arch_gl_embedding k y)) *
                cbd_arch_pure_tensor k
                  (\w. if w = v then (th:complex^2^2->complex) else ft w)
                  y)) /
    norm((u:ann6_ga->complex) y0)` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `ft:(A->real)->complex^2^2->complex`;
                 `ph:complex^2^2->complex`] CBDANN6_SLOT_ACCEPTED) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `ft:(A->real)->complex^2^2->complex`;
                 `th:complex^2^2->complex`] CBDANN6_SLOT_ACCEPTED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  W(fun gl -> MP_TAC(ISPECL (cbdann6_cls gl @
     [`e:real`;
      `cbd_arch_pure_tensor (k:A ring)
         (\w. if w = v then (ph:complex^2^2->complex) else ft w)`;
      `cbd_arch_pure_tensor (k:A ring)
         (\w. if w = v then (th:complex^2^2->complex) else ft w)`])
     CBDANN6_CHARACTER_BOUND)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:ann6_gi` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CBDANN6_TENSOR_SLOT; COMPLEX_NORM_MUL] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm((u:ann6_ga->complex) y0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ]);;

(* ========================================================================= *)
(* 3. THE LOCAL THEOREM ON GL2(C).                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 3a. The derivative of a second difference with a correction term; the     *)
(* Lipschitz estimate of the second difference of a function along a         *)
(* hyperbola from a bound of its fifth derivative; a continuous function     *)
(* with compact support is bounded.                                          *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_DIFFERENCE_DERIVATIVE = prove
 (`!(q:real^1->complex) q' p p' hv (c:complex).
      (!t. (q has_vector_derivative q' t) (at t)) /\
      (!t. (p has_vector_derivative p' t) (at t))
      ==> !t. ((\t. q(t + hv) + q(t - hv) - Cx(&2) * q t - c * p t)
               has_vector_derivative
               (q'(t + hv) + q'(t - hv) - Cx(&2) * q' t - c * p' t))
              (at t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VECTOR_ARITH `t - hv:real^1 = t + --hv`] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`q:real^1->complex`; `q':real^1->complex`; `hv:real^1`]
      HAS_VECTOR_DERIVATIVE_TRANSLATION_ALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`q:real^1->complex`; `q':real^1->complex`; `--hv:real^1`]
       HAS_VECTOR_DERIVATIVE_TRANSLATION_ALL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
      ASM_REWRITE_TAC[ETA_AX]];
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
    ASM_REWRITE_TAC[ETA_AX]]);;

let CBDANN6_HYPERBOLA_DIFFERENCE = prove
 (`!(q0:real^1->complex) q1 q2 q3 q4 q5 bd hv.
      (!t. (q0 has_vector_derivative q1 t) (at t)) /\
      (!t. (q1 has_vector_derivative q2 t) (at t)) /\
      (!t. (q2 has_vector_derivative q3 t) (at t)) /\
      (!t. (q3 has_vector_derivative q4 t) (at t)) /\
      (!t. (q4 has_vector_derivative q5 t) (at t)) /\
      (!t. norm(q5 t) <= bd) /\
      (!t. q0(--t + hv) + q0(--t - hv) - Cx(&2) * q0(--t) -
           Cx(drop hv pow 2) * q2(--t) =
           q0(t + hv) + q0(t - hv) - Cx(&2) * q0 t -
           Cx(drop hv pow 2) * q2 t)
      ==> !x y. norm((q0(y + hv) + q0(y - hv) - Cx(&2) * q0 y -
                      Cx(drop hv pow 2) * q2 y) -
                     (q0(x + hv) + q0(x - hv) - Cx(&2) * q0 x -
                      Cx(drop hv pow 2) * q2 x)) <=
                (bd * abs(drop hv) pow 3) *
                abs((exp(drop y) + exp(--(drop y))) -
                    (exp(drop x) + exp(--(drop x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. q0(t + hv) + q0(t - hv) - Cx(&2) * q0 t -
                Cx(drop hv pow 2) * (q2:real^1->complex) t`;
    `\t:real^1. q1(t + hv) + q1(t - hv) - Cx(&2) * q1 t -
                Cx(drop hv pow 2) * (q3:real^1->complex) t`;
    `\t:real^1. q2(t + hv) + q2(t - hv) - Cx(&2) * q2 t -
                Cx(drop hv pow 2) * (q4:real^1->complex) t`;
    `&2 * bd * abs(drop(hv:real^1)) pow 3`]
   VECTOR_EVEN_COSH_LIPSCHITZ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CBDANN6_DIFFERENCE_DERIVATIVE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CBDANN6_DIFFERENCE_DERIVATIVE THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN MATCH_MP_TAC VECTOR_SECOND_DIFFERENCE_BOUND THEN
      MAP_EVERY EXISTS_TAC [`q3:real^1->complex`; `q5:real^1->complex`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&2 * x) / &2 = x`]);;

let CBDANN6_SUPPORT_BOUND = prove
 (`!(gf:real^2->complex) ks.
      gf continuous_on (:real^2) /\ compact ks /\
      (!v. ~(v IN ks) ==> gf v = Cx(&0))
      ==> ?bd. &0 < bd /\ !v. norm(gf v) <= bd`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gf:real^2->complex`; `ks:real^2->bool`]
    COMPACT_CONTINUOUS_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^2)` THEN ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bd:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:real^2` THEN
  ASM_CASES_TAC `(v:real^2) IN ks` THEN ASM_SIMP_TAC[COMPLEX_NORM_0] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* 3b. A test function vanishes at the singular matrices; the quantitative   *)
(* form of CR_TWISTED_SPLIT_INJECTIVE: a bi-U(2)-invariant test function     *)
(* whose twisted split transform is Lipschitz with the constant kb in a1 +   *)
(* a2 along the hyperbola sqrt a1 * sqrt a2 = d, beyond a1 + a2 = t0, is     *)
(* bounded by kb / pi at the matrices with |det| = d and Frobenius norm      *)
(* (squared) at least t0.                                                    *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_SINGULAR_ZERO = prove
 (`!(ph:complex^2^2->complex) m.
      smooth_compact_gl2c ph /\ ring_matrix_det complex_ring m = Cx(&0)
      ==> ph m = Cx(&0)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:complex`; `q:complex`; `r:complex`; `s:complex`] THEN
  REWRITE_TAC[smooth_compact_gl2c] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (X_CHOOSE_THEN `k8:real^8->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "det") (LABEL_TAC "van")))))
   ASSUME_TAC) THEN
  USE_THEN "van" (MP_TAC o SPEC
   `vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im s]:real^8`) THEN
  REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX] THEN DISCH_THEN MATCH_MP_TAC THEN
  DISCH_TAC THEN
  REMOVE_THEN "det" (MP_TAC o SPEC
   `vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im s]:real^8`) THEN
  ASM_REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX]);;

let CBDANN6_PROFILE_BOUND = prove
 (`!(ps:complex^2^2->complex) (d:real) (t0:real) (kb:real).
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps /\ &0 < d /\
     (!a1 a2 b1 b2.
         &0 < a1 /\ &0 < a2 /\ &0 < b1 /\ &0 < b2 /\
         sqrt a1 * sqrt a2 = d /\ sqrt b1 * sqrt b2 = d /\
         t0 <= a1 + a2 /\ a1 + a2 <= b1 + b2
         ==> norm(twisted_split_transform ps a1 a2 -
                  twisted_split_transform ps b1 b2) <=
             kb * ((b1 + b2) - (a1 + a2)))
     ==> !m. norm(ring_matrix_det complex_ring m) = d /\ t0 <= inv_frob_sq m
             ==> pi * norm(ps m) <= kb`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lip")))) THEN
  MP_TAC(ISPECL
   [`\t:real^1. (ps:complex^2^2->complex)
        (ring_mat2
          (Cx((sqrt(drop t + &2 * d) + sqrt(drop t - &2 * d)) / &2))
          (Cx(&0)) (Cx(&0))
          (Cx((sqrt(drop t + &2 * d) - sqrt(drop t - &2 * d)) / &2))) *
        Cx pi`;
    `max t0 (&2 * d)`; `kb:real`] CONTINUOUS_BOUND_OF_TAIL_INTEGRALS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC FIBRE_PROFILE_CONTINUOUS THEN
      ASM_SIMP_TAC[CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_ON];
      MP_TAC(ISPECL [`ps:complex^2^2->complex`; `d:real`]
        FIBRE_PROFILE_SUPPORT) THEN
      ASM_SIMP_TAC[SMOOTH_COMPACT_GL2C_UNIV] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
      MAP_EVERY X_GEN_TAC [`tt:real`; `tt':real`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`d:real`; `tt:real`] CR_SUM_PRODUCT_POS) THEN
      MP_TAC(SPECL [`d:real`; `tt':real`] CR_SUM_PRODUCT_POS) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b1:real` (X_CHOOSE_THEN `b2:real`
        STRIP_ASSUME_TAC)) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a1:real` (X_CHOOSE_THEN `a2:real`
        STRIP_ASSUME_TAC)) THEN
      MP_TAC(SPECL [`ps:complex^2^2->complex`; `a1:real`; `a2:real`]
        CR_TWISTED_SPLIT_U2_PROFILE) THEN
      MP_TAC(SPECL [`ps:complex^2^2->complex`; `b1:real`; `b2:real`]
        CR_TWISTED_SPLIT_U2_PROFILE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "lip" (MP_TAC o SPECL
       [`a1:real`; `a2:real`; `b1:real`; `b2:real`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "bd") THEN
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:complex`; `q:complex`; `r:complex`; `s:complex`] THEN
  STRIP_TAC THEN
  ABBREV_TAC `dt:complex = p * s - q * r` THEN
  SUBGOAL_THEN `~(dt = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `w:complex = cnj dt / Cx(norm dt)` THEN
  SUBGOAL_THEN `norm(w:complex) = &1 /\ w * dt = Cx(norm dt)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN EXPAND_TAC "w" THENL
     [REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX;
                  REAL_ABS_NORM] THEN
      MATCH_MP_TAC REAL_DIV_REFL THEN
      REWRITE_TAC[COMPLEX_NORM_ZERO] THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~(Cx(norm(dt:complex)) = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(SPEC `dt:complex` COMPLEX_MUL_CNJ) THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ps:complex^2^2->complex`; `w:complex`; `p:complex`; `q:complex`;
    `r:complex`; `s:complex`] CR_U2_BI_INVARIANT_DIAG_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`ps:complex^2^2->complex`; `w * p:complex`; `w * q:complex`;
    `r:complex`; `s:complex`; `d:real`] CR_U2_PROFILE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[COMPLEX_RING
     `(w * p) * s - (w * q) * r = w * (p * s - q * r):complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `inv_frob_sq(ring_mat2 (w * p) (w * q) r s) =
    inv_frob_sq(ring_mat2 p q r s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[inv_frob_sq; RING_MAT2_COMPONENT; COMPLEX_NORM_MUL] THEN
    ASM_REWRITE_TAC[REAL_MUL_LID];
    ALL_TAC] THEN
  USE_THEN "bd" (MP_TAC o SPEC
   `lift(inv_frob_sq(ring_mat2 (p:complex) q r s))`) THEN
  REWRITE_TAC[LIFT_DROP; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`p:complex`; `q:complex`; `r:complex`; `s:complex`]
      CR_FROB_GE_DET) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC PI_POS THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* 3c. Arithmetic of the box of the support and of the hyperbolas.           *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_BOX_OUT = prove
 (`!lo hi x1 x2 a1 a2.
      &0 < lo /\ &0 < a1 /\ &0 < a2 /\ x1 * x2 = a1 * a2 /\
      exp(-- &1) * a1 <= x1 /\ exp(-- &1) * a2 <= x2 /\
      (a1 * a2 < lo pow 2 \/ hi pow 2 < a1 * a2 \/
       &2 * hi * exp(&1) + &1 <= a1 + a2)
      ==> ~(lo <= x1 /\ x1 <= hi /\ lo <= x2 /\ x2 <= hi)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "cond"))))))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `lo * lo <= x1 * x2 /\ x1 * x2 <= hi * hi`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "cond" (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `exp(-- &1) * (&2 * hi * exp(&1) + &1) <= exp(-- &1) * (a1 + a2) /\
    exp(-- &1) * (&2 * hi * exp(&1) + &1) = &2 * hi + exp(-- &1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      MP_TAC(SPEC `&1` REAL_EXP_NEG_MUL2) THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  MP_TAC(SPEC `-- &1` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC);;

let CBDANN6_HYPERBOLA_POINT = prove
 (`!d a1 a2.
      &0 < d /\ &0 < a1 /\ &0 < a2 /\ sqrt a1 * sqrt a2 = d
      ==> a1 * a2 = d pow 2 /\
          ?t:real^1. a1 = d * exp(drop t) /\ a2 = d * exp(--(drop t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a1 * a2 = d pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[REAL_POW_MUL] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `lift(log(a1 / d))` THEN
  REWRITE_TAC[LIFT_DROP; REAL_EXP_NEG] THEN
  ASM_SIMP_TAC[EXP_LOG; REAL_LT_DIV] THEN
  UNDISCH_TAC `a1 * a2 = d pow 2` THEN
  UNDISCH_TAC `&0 < a1` THEN UNDISCH_TAC `&0 < d` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* 3d. The second difference of the wave operator: D_h = W_h ph - 2 ph - h^2 *)
(* (ph - 4 Cas ph), written as 1 * W_h ph + (-1) * ((2 + h^2) ph + (-4 h^2)  *)
(* Cas ph) so that the linearity of a functional applies. It is a            *)
(* bi-U(2)-invariant test function and its twisted split transform is the    *)
(* second difference of that of ph along the hyperbolas minus h^2 times      *)
(* torus_euler_sq. The Euler iterates of the transform of ph.                *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_SECOND_DIFFERENCE_CLASS = prove
 (`!(ph:complex^2^2->complex) (h:real).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> smooth_compact_gl2c
           (\m. Cx(&1) * cbd_real_wave h ph m +
                --Cx(&1) * (Cx(&2 + h pow 2) * ph m +
                            --Cx(&4 * h pow 2) * local_casimir_hol ph m)) /\
         cbd_real_u2_bi_invariant
           (\m. Cx(&1) * cbd_real_wave h ph m +
                --Cx(&1) * (Cx(&2 + h pow 2) * ph m +
                            --Cx(&4 * h pow 2) * local_casimir_hol ph m)) /\
         (!a1 a2.
             &0 < a1 /\ &0 < a2
             ==> twisted_split_transform
                   (\m. Cx(&1) * cbd_real_wave h ph m +
                        --Cx(&1) *
                        (Cx(&2 + h pow 2) * ph m +
                         --Cx(&4 * h pow 2) * local_casimir_hol ph m))
                   a1 a2 =
                 twisted_split_transform ph (a1 * exp h) (a2 * exp(--h)) +
                 twisted_split_transform ph (a1 * exp(--h)) (a2 * exp h) -
                 Cx(&2) * twisted_split_transform ph a1 a2 -
                 Cx(h pow 2) *
                 torus_euler_sq (twisted_split_transform ph) a1 a2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `ph:complex^2^2->complex`] CR_WAVE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w"))) THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` CR_CASIMIR_HOL_U2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c
     (\m. Cx(&2 + h pow 2) * (ph:complex^2^2->complex) m +
          --Cx(&4 * h pow 2) * local_casimir_hol ph m) /\
    cbd_real_u2_bi_invariant
     (\m. Cx(&2 + h pow 2) * (ph:complex^2^2->complex) m +
          --Cx(&4 * h pow 2) * local_casimir_hol ph m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CR_SMOOTH_COMPACT_GL2C_LINEAR;
      MATCH_MP_TAC CR_U2_BI_INVARIANT_LINEAR_COMBINATION] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CR_SMOOTH_COMPACT_GL2C_LINEAR THEN
    ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC CR_U2_BI_INVARIANT_LINEAR_COMBINATION THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`cbd_real_wave h (ph:complex^2^2->complex)`;
    `\m. Cx(&2 + h pow 2) * (ph:complex^2^2->complex) m +
         --Cx(&4 * h pow 2) * local_casimir_hol ph m`;
    `Cx(&1)`; `--Cx(&1)`; `a1:real`; `a2:real`]
   CR_TWISTED_SPLIT_LINEAR) THEN
  ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`ph:complex^2^2->complex`;
    `local_casimir_hol (ph:complex^2^2->complex)`;
    `Cx(&2 + h pow 2)`; `--Cx(&4 * h pow 2)`; `a1:real`; `a2:real`]
   CR_TWISTED_SPLIT_LINEAR) THEN
  ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` RT2_K5_IV_TWISTED_CASIMIR) THEN
  ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "w" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[CX_ADD; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

(* The Euler iterates of the transform of ph with their supports in a box of *)
(* the open quadrant and a bound of the fifth one.                           *)
let CBDANN6_TRANSFORM_CHAIN = prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> ?(gs:num->real^2->complex) lo hi bd.
            &0 < lo /\ &0 < bd /\
            (!a1 a2. gs 0 (vector[a1; a2]) =
                     twisted_split_transform ph a1 a2) /\
            (!a1 a2. gs 2 (vector[a1; a2]) =
                     torus_euler_sq (twisted_split_transform ph) a1 a2) /\
            (!n v. ~(lo <= v$1 /\ v$1 <= hi /\ lo <= v$2 /\ v$2 <= hi)
                   ==> gs n v = Cx(&0)) /\
            (!n d t. ((\t:real^1. gs n (vector[d * exp(drop t);
                                               d * exp(--(drop t))]))
                      has_vector_derivative
                      gs (SUC n) (vector[d * exp(drop t);
                                         d * exp(--(drop t))]))
                     (at t)) /\
            (!v. norm(gs 5 v) <= bd)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_U2_IMP_SU2_BI_INVARIANT) THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` CR_TWISTED_SPLIT_SMOOTH) THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` CR_TWISTED_SPLIT_BOX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lo:real` (X_CHOOSE_THEN `hi:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "box")))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!v:real^2. v IN interval[vector[lo; lo],vector[hi; hi]] <=>
               lo <= v$1 /\ v$1 <= hi /\ lo <= v$2 /\ v$2 <= hi`
  (LABEL_TAC "mem") THENL
   [REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2; CONJ_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real^2. twisted_split_transform (ph:complex^2^2->complex)
                  (x$1) (x$2)`;
    `interval[vector[lo; lo]:real^2,vector[hi; hi]]`]
   SMOOTH_ON_TORUS_EULER_CHAIN) THEN
  ASM_REWRITE_TAC[CLOSED_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:num->real^2->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "ch"))) THEN
  MP_TAC(ISPECL
   [`(gs:num->real^2->complex) 5`;
    `interval[vector[lo; lo]:real^2,vector[hi; hi]]`]
   CBDANN6_SUPPORT_BOUND) THEN
  ANTS_TAC THENL
   [USE_THEN "mem" (fun th -> REWRITE_TAC[th; COMPACT_INTERVAL]) THEN
    USE_THEN "ch" (MP_TAC o SPEC `5`) THEN REWRITE_TAC[smooth_on] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `[]:num list`)
      (ASSUME_TAC o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a1 a2. twisted_split_transform (ph:complex^2^2->complex) a1 a2 =
            (gs:num->real^2->complex) 0 (vector[a1; a2])`
  (LABEL_TAC "t0") THENL
   [USE_THEN "g0" (fun th -> REWRITE_TAC[th; VECTOR_2]); ALL_TAC] THEN
  REMOVE_THEN "g0" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!a1 a2. (gs:num->real^2->complex) 2 (vector[a1; a2]) =
            torus_euler_sq
              (twisted_split_transform (ph:complex^2^2->complex)) a1 a2`
  (LABEL_TAC "g2") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[torus_euler_sq; LET_DEF; LET_END_DEF] THEN
    USE_THEN "t0" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ch" (fun th -> REWRITE_TAC
     [CONJUNCT1(CONJUNCT2(CONJUNCT2(SPEC_ALL th)))]) THEN
    REWRITE_TAC[TWO; ONE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`gs:num->real^2->complex`; `lo:real`; `hi:real`; `bd:real`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 3e. The transform of the second difference vanishes at the points whose   *)
(* three evaluation points lie outside the box of the support, and it is     *)
(* Lipschitz in a1 + a2 along a hyperbola with a constant of the order h^3   *)
(* (for abstract transforms tr, trp, es and Euler iterates gs).              *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_DIFFERENCE_VANISH = prove
 (`!(tr:real->real->complex) trp es (gs:num->real^2->complex) lo hi h.
      &0 < lo /\ abs h <= &1 /\
      (!a1 a2. &0 < a1 /\ &0 < a2
               ==> tr a1 a2 =
                   trp (a1 * exp h) (a2 * exp(--h)) +
                   trp (a1 * exp(--h)) (a2 * exp h) -
                   Cx(&2) * trp a1 a2 - Cx(h pow 2) * es a1 a2) /\
      (!a1 a2. gs 0 (vector[a1; a2]) = trp a1 a2) /\
      (!a1 a2. gs 2 (vector[a1; a2]) = es a1 a2) /\
      (!n v. ~(lo <= v$1 /\ v$1 <= hi /\ lo <= v$2 /\ v$2 <= hi)
             ==> gs n v = Cx(&0))
      ==> !a1 a2. &0 < a1 /\ &0 < a2 /\
                  (a1 * a2 < lo pow 2 \/ hi pow 2 < a1 * a2 \/
                   &2 * hi * exp(&1) + &1 <= a1 + a2)
                  ==> tr a1 a2 = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tf") (CONJUNCTS_THEN2 (LABEL_TAC "g0")
     (CONJUNCTS_THEN2 (LABEL_TAC "g2") (LABEL_TAC "van")))))) THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cond"))) THEN
  USE_THEN "tf" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "g0" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "g2" (fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN
   `exp(-- &1) <= exp h /\ exp(-- &1) <= exp(--h) /\
    exp(-- &1) <= exp(&0)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_EXP_0] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `(gs:num->real^2->complex) 0 (vector[a1 * exp h; a2 * exp(--h)]) =
    Cx(&0) /\
    gs 0 (vector[a1 * exp(--h); a2 * exp h]) = Cx(&0) /\
    gs 0 (vector[a1; a2]) = Cx(&0) /\
    gs 2 (vector[a1; a2]) = Cx(&0)`
   (fun th -> REWRITE_TAC[th] THEN CONV_TAC COMPLEX_RING) THEN
  REPEAT CONJ_TAC THEN USE_THEN "van" MATCH_MP_TAC THEN
  REWRITE_TAC[VECTOR_2] THEN MATCH_MP_TAC CBDANN6_BOX_OUT THEN
  MAP_EVERY EXISTS_TAC [`a1:real`; `a2:real`] THEN
  ASM_REWRITE_TAC[CR_EXP_SCALE_ARITH] THEN
  CONJ_TAC THEN GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
  (MATCH_MP_TAC REAL_LE_LMUL ORELSE
   (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL)) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* The transform of the second difference is Lipschitz in a1 + a2 along a    *)
(* hyperbola, with a constant of the order h^3.                              *)
let CBDANN6_DIFFERENCE_LIPSCHITZ = prove
 (`!(tr:real->real->complex) trp es (gs:num->real^2->complex) bd d h.
      &0 < d /\
      (!a1 a2. &0 < a1 /\ &0 < a2
               ==> tr a1 a2 =
                   trp (a1 * exp h) (a2 * exp(--h)) +
                   trp (a1 * exp(--h)) (a2 * exp h) -
                   Cx(&2) * trp a1 a2 - Cx(h pow 2) * es a1 a2) /\
      (!a1 a2. tr a2 a1 = tr a1 a2) /\
      (!a1 a2. gs 0 (vector[a1; a2]) = trp a1 a2) /\
      (!a1 a2. gs 2 (vector[a1; a2]) = es a1 a2) /\
      (!n d t. ((\t:real^1. gs n (vector[d * exp(drop t);
                                         d * exp(--(drop t))]))
                has_vector_derivative
                gs (SUC n) (vector[d * exp(drop t); d * exp(--(drop t))]))
               (at t)) /\
      (!v. norm(gs 5 v) <= bd)
      ==> !a1 a2 b1 b2.
             &0 < a1 /\ &0 < a2 /\ &0 < b1 /\ &0 < b2 /\
             sqrt a1 * sqrt a2 = d /\ sqrt b1 * sqrt b2 = d /\
             a1 + a2 <= b1 + b2
             ==> norm(tr a1 a2 - tr b1 b2) <=
                 (bd * abs h pow 3 / d) * ((b1 + b2) - (a1 + a2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tf")
   (CONJUNCTS_THEN2 (LABEL_TAC "sym") (CONJUNCTS_THEN2 (LABEL_TAC "g0")
     (CONJUNCTS_THEN2 (LABEL_TAC "g2")
       (CONJUNCTS_THEN2 (LABEL_TAC "dv") (LABEL_TAC "b5"))))))) THEN
  SUBGOAL_THEN
   `!t:real^1.
       (tr:real->real->complex) (d * exp(drop t)) (d * exp(--(drop t))) =
       (gs:num->real^2->complex) 0
          (vector[d * exp(drop(t + lift h));
                  d * exp(--(drop(t + lift h)))]) +
       gs 0 (vector[d * exp(drop(t - lift h));
                    d * exp(--(drop(t - lift h)))]) -
       Cx(&2) * gs 0 (vector[d * exp(drop t); d * exp(--(drop t))]) -
       Cx(drop(lift h) pow 2) *
       gs 2 (vector[d * exp(drop t); d * exp(--(drop t))])`
  (LABEL_TAC "tq") THENL
   [GEN_TAC THEN
    USE_THEN "tf" (MP_TAC o SPECL
     [`d * exp(drop(t:real^1))`; `d * exp(--(drop(t:real^1)))`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "g0" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "g2" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[DROP_ADD; DROP_SUB; LIFT_DROP; real_sub; REAL_NEG_ADD;
                REAL_NEG_NEG; REAL_EXP_ADD; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1. (gs:num->real^2->complex) 0
                  (vector[d * exp(drop t); d * exp(--(drop t))])`;
    `\t:real^1. (gs:num->real^2->complex) 1
                  (vector[d * exp(drop t); d * exp(--(drop t))])`;
    `\t:real^1. (gs:num->real^2->complex) 2
                  (vector[d * exp(drop t); d * exp(--(drop t))])`;
    `\t:real^1. (gs:num->real^2->complex) 3
                  (vector[d * exp(drop t); d * exp(--(drop t))])`;
    `\t:real^1. (gs:num->real^2->complex) 4
                  (vector[d * exp(drop t); d * exp(--(drop t))])`;
    `\t:real^1. (gs:num->real^2->complex) 5
                  (vector[d * exp(drop t); d * exp(--(drop t))])`;
    `bd:real`; `lift h`] CBDANN6_HYPERBOLA_DIFFERENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "dv" (MP_TAC o SPECL [`0`; `d:real`]) THEN
      CONV_TAC(DEPTH_CONV NUM_SUC_CONV) THEN REWRITE_TAC[];
      USE_THEN "dv" (MP_TAC o SPECL [`1`; `d:real`]) THEN
      CONV_TAC(DEPTH_CONV NUM_SUC_CONV) THEN REWRITE_TAC[];
      USE_THEN "dv" (MP_TAC o SPECL [`2`; `d:real`]) THEN
      CONV_TAC(DEPTH_CONV NUM_SUC_CONV) THEN REWRITE_TAC[];
      USE_THEN "dv" (MP_TAC o SPECL [`3`; `d:real`]) THEN
      CONV_TAC(DEPTH_CONV NUM_SUC_CONV) THEN REWRITE_TAC[];
      USE_THEN "dv" (MP_TAC o SPECL [`4`; `d:real`]) THEN
      CONV_TAC(DEPTH_CONV NUM_SUC_CONV) THEN REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      GEN_TAC THEN USE_THEN "tq" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[DROP_NEG; REAL_NEG_NEG] THEN
      USE_THEN "sym" MATCH_ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "hd")] THEN
  REMOVE_THEN "sym" (K ALL_TAC) THEN REMOVE_THEN "g0" (K ALL_TAC) THEN
  REMOVE_THEN "g2" (K ALL_TAC) THEN REMOVE_THEN "tf" (K ALL_TAC) THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`; `b1:real`; `b2:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`d:real`; `a1:real`; `a2:real`]
    CBDANN6_HYPERBOLA_POINT) THEN
  MP_TAC(SPECL [`d:real`; `b1:real`; `b2:real`]
    CBDANN6_HYPERBOLA_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:real^1`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^1`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) o CONJUNCT2) THEN
  UNDISCH_TAC `a1 + a2 <= b1 + b2` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "hd" (MP_TAC o SPECL [`y:real^1`; `x:real^1`]) THEN
  REWRITE_TAC[LIFT_DROP] THEN
  MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN
   `abs((exp(drop x) + exp(--(drop x))) -
        (exp(drop y) + exp(--(drop y)))) =
    ((d * exp(drop(y:real^1)) + d * exp(--(drop y))) -
     (d * exp(drop(x:real^1)) + d * exp(--(drop x)))) / d`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `exp(drop(x:real^1)) + exp(--(drop x)) <=
      exp(drop(y:real^1)) + exp(--(drop y))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `d:real` THEN
      ASM_REWRITE_TAC[REAL_ADD_LDISTRIB];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `a <= b ==> abs(a - b) = b - a`] THEN
    UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
    UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* 3f. The pointwise estimate: for |h| <= 1 the second difference D_h of ph  *)
(* is bounded by bd |h|^3 and vanishes outside the region lo^2 <= |det|^2 <= *)
(* hi^2, Frobenius norm (squared) at most 2 hi e + 1.                        *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_SECOND_DIFFERENCE_BOUND =
  let lemma = prove
   (`!p n b t d lo.
        &0 < p /\ &0 < lo /\ lo <= d /\ &0 <= b /\ &0 <= t /\
        p * n <= b * t / d
        ==> n <= b / (p * lo) * t`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `b * t / d <= b * t / lo` ASSUME_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `b / (p * lo) * t = (b * t / lo) / p` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < p` THEN UNDISCH_TAC `&0 < lo` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC) in
  prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> ?lo hi bd.
            &0 < lo /\ &0 < bd /\
            !h m. abs h <= &1
                  ==> (~(Cx(&1) * cbd_real_wave h ph m +
                         --Cx(&1) *
                         (Cx(&2 + h pow 2) * ph m +
                          --Cx(&4 * h pow 2) * local_casimir_hol ph m) =
                         Cx(&0))
                       ==> lo pow 2 <=
                           norm(ring_matrix_det complex_ring m) pow 2 /\
                           norm(ring_matrix_det complex_ring m) pow 2 <=
                           hi pow 2 /\
                           inv_frob_sq m <= &2 * hi * exp(&1) + &1) /\
                      norm(Cx(&1) * cbd_real_wave h ph m +
                           --Cx(&1) *
                           (Cx(&2 + h pow 2) * ph m +
                            --Cx(&4 * h pow 2) * local_casimir_hol ph m)) <=
                      bd * abs h pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` CBDANN6_TRANSFORM_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:num->real^2->complex`
   (X_CHOOSE_THEN `lo:real` (X_CHOOSE_THEN `hi:real`
     (X_CHOOSE_THEN `b5:real`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "g0") (CONJUNCTS_THEN2 (LABEL_TAC "g2")
           (CONJUNCTS_THEN2 (LABEL_TAC "van")
             (CONJUNCTS_THEN2 (LABEL_TAC "dv") (LABEL_TAC "b5")))))))))))
  THEN
  MAP_EVERY EXISTS_TAC [`lo:real`; `hi:real`; `b5 / (pi * lo)`] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; PI_POS] THEN
  MAP_EVERY X_GEN_TAC [`h:real`; `m:complex^2^2`] THEN DISCH_TAC THEN
  ABBREV_TAC
   `dh = \m:complex^2^2.
            Cx(&1) * cbd_real_wave h (ph:complex^2^2->complex) m +
            --Cx(&1) * (Cx(&2 + h pow 2) * ph m +
                        --Cx(&4 * h pow 2) * local_casimir_hol ph m)` THEN
  SUBGOAL_THEN
   `Cx(&1) * cbd_real_wave h (ph:complex^2^2->complex) m +
    --Cx(&1) * (Cx(&2 + h pow 2) * ph m +
                --Cx(&4 * h pow 2) * local_casimir_hol ph m) =
    (dh:complex^2^2->complex) m`
  SUBST1_TAC THENL [EXPAND_TAC "dh" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`ph:complex^2^2->complex`; `h:real`]
    CBDANN6_SECOND_DIFFERENCE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tf"))) THEN
  MP_TAC(SPEC `dh:complex^2^2->complex` CR_TWISTED_SPLIT_REGULAR) THEN
  ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT] THEN
  DISCH_THEN(LABEL_TAC "sym" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `&0 <= b5 / (pi * lo) * abs h pow 3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; PI_POS];
      MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_matrix_det complex_ring (m:complex^2^2) = Cx(&0)`
  THENL
   [MP_TAC(ISPECL [`dh:complex^2^2->complex`; `m:complex^2^2`]
      CBDANN6_SINGULAR_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_0];
    ALL_TAC] THEN
  ABBREV_TAC `d = norm(ring_matrix_det complex_ring (m:complex^2^2))` THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`twisted_split_transform (dh:complex^2^2->complex)`;
    `twisted_split_transform (ph:complex^2^2->complex)`;
    `torus_euler_sq (twisted_split_transform (ph:complex^2^2->complex))`;
    `gs:num->real^2->complex`; `lo:real`; `hi:real`; `h:real`]
   CBDANN6_DIFFERENCE_VANISH) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "vn")] THEN
  MP_TAC(ISPECL
   [`twisted_split_transform (dh:complex^2^2->complex)`;
    `twisted_split_transform (ph:complex^2^2->complex)`;
    `torus_euler_sq (twisted_split_transform (ph:complex^2^2->complex))`;
    `gs:num->real^2->complex`; `b5:real`; `d:real`; `h:real`]
   CBDANN6_DIFFERENCE_LIPSCHITZ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "lp")] THEN
  SUBGOAL_THEN
   `pi * norm((dh:complex^2^2->complex) m) <= b5 * abs h pow 3 / d`
  (LABEL_TAC "gam") THENL
   [MP_TAC(ISPECL
     [`dh:complex^2^2->complex`; `d:real`; `inv_frob_sq (m:complex^2^2)`;
      `b5 * abs h pow 3 / d`] CBDANN6_PROFILE_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REPEAT STRIP_TAC THEN USE_THEN "lp" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `m:complex^2^2`) THEN
      ASM_REWRITE_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `d pow 2 < lo pow 2 \/ hi pow 2 < d pow 2 \/
    &2 * hi * exp(&1) + &1 <= inv_frob_sq(m:complex^2^2)
    ==> (dh:complex^2^2->complex) m = Cx(&0)`
  (LABEL_TAC "zero") THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`dh:complex^2^2->complex`; `d:real`; `inv_frob_sq (m:complex^2^2)`;
      `&0`] CBDANN6_PROFILE_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`; `b1:real`; `b2:real`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `twisted_split_transform (dh:complex^2^2->complex) a1 a2 = Cx(&0) /\
        twisted_split_transform dh b1 b2 = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_SUB_REFL; COMPLEX_NORM_0;
                              REAL_MUL_LZERO; REAL_LE_REFL]) THEN
      CONJ_TAC THEN USE_THEN "vn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THENL
       [MP_TAC(SPECL [`d:real`; `a1:real`; `a2:real`]
          CBDANN6_HYPERBOLA_POINT);
        MP_TAC(SPECL [`d:real`; `b1:real`; `b2:real`]
          CBDANN6_HYPERBOLA_POINT)] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o SPEC `m:complex^2^2`) THEN
      ASM_REWRITE_TAC[REAL_LE_REFL; GSYM COMPLEX_NORM_ZERO] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= x /\ (&0 < x ==> &0 < p * x)
        ==> p * x <= &0 ==> x = &0`) THEN
      REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[PI_POS]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "zero" (MP_TAC o GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM]) THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM; REAL_NOT_LT; REAL_NOT_LE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(dh:complex^2^2->complex) m = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_0]; ALL_TAC] THEN
  MATCH_MP_TAC lemma THEN EXISTS_TAC `d:real` THEN
  ASM_SIMP_TAC[PI_POS; REAL_LT_IMP_LE; REAL_POW_LE; REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_EQ] THEN
  USE_THEN "zero" (MP_TAC o GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM]) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM; REAL_NOT_LT] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 3g. A majorant: a bi-U(2)-invariant test function that is bounded below   *)
(* on the matrices with lo^2 <= |det|^2 <= hi^2 and Frobenius norm (squared) *)
(* at most t1: the function exp(-1/s) of s = rho^2 - |v - (c,0)|^2 at v =    *)
(* (|det|^2, frob), for a large centre c and rho a little less than c        *)
(* (SMOOTH_ON_EXP_NEG_INV_DOT_SELF, CR_RANGE_CLASS).                         *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_MAJORANT = prove
 (`!lo hi t1.
      &0 < lo
      ==> ?(th:complex^2^2->complex) et.
             &0 < et /\ smooth_compact_gl2c th /\
             cbd_real_u2_bi_invariant th /\
             !m. lo pow 2 <= norm(ring_matrix_det complex_ring m) pow 2 /\
                 norm(ring_matrix_det complex_ring m) pow 2 <= hi pow 2 /\
                 inv_frob_sq m <= t1
                 ==> et <= norm(th m)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `nn = inv(lo pow 2) + abs(hi pow 2) + abs t1 + &1` THEN
  SUBGOAL_THEN
   `&1 <= nn /\ inv nn <= lo pow 2 /\ hi pow 2 <= nn /\ t1 <= nn`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < inv(lo pow 2)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_INV; REAL_POW_LT]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "nn" THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "nn" THEN REAL_ARITH_TAC;
      EXPAND_TAC "nn" THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "nn" THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `c = nn * (nn pow 2 + &1)` THEN
  SUBGOAL_THEN `&2 <= c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    MP_TAC(SPECL [`2`; `nn:real`] REAL_POW_LE_1) THEN
    MP_TAC(SPECL [`&1`; `nn:real`; `&2`; `nn pow 2 + &1`] REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `rho = c - inv(&2 * c)` THEN
  SUBGOAL_THEN `&0 < rho /\ rho < c /\ c pow 2 - &1 <= rho pow 2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&0 < inv(&2 * c) /\ inv(&2 * c) <= &1 /\ &2 * c * inv(&2 * c) = &1`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_MUL_RINV THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    EXPAND_TAC "rho" THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `inv(&2 * c)` REAL_LE_POW_2) THEN
      UNDISCH_TAC `&2 * c * inv(&2 * c) = &1` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `qf = \v:real^2.
           Cx(if &0 < rho pow 2 +
                      -- &1 * ((--(vector[c; &0]) + v) dot
                               (--(vector[c; &0]) + v))
              then exp(--inv(rho pow 2 +
                             -- &1 * ((--(vector[c; &0]) + v) dot
                                      (--(vector[c; &0]) + v))))
              else &0)` THEN
  SUBGOAL_THEN `smooth_on (:real^2) (qf:real^2->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "qf" THEN
    MP_TAC(ISPECL
     [`\x:real^2. Cx(if &0 < rho pow 2 + -- &1 * (x dot x)
                     then exp(--inv(rho pow 2 + -- &1 * (x dot x)))
                     else &0)`;
      `\x:real^2. x`; `--(vector[c; &0]):real^2`]
     SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
    REWRITE_TAC[SMOOTH_ON_EXP_NEG_INV_DOT_SELF; LINEAR_ID];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qf:real^2->complex` CR_RANGE_CLASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `cball(vector[c; &0]:real^2,rho)` THEN
    REWRITE_TAC[COMPACT_CBALL; IN_CBALL] THEN CONJ_TAC THEN
    X_GEN_TAC `x:real^2` THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`vector[c; &0] - x:real^2`; `1`] COMPONENT_LE_NORM) THEN
      REWRITE_TAC[VECTOR_SUB_COMPONENT; VECTOR_2; GSYM dist] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
      EXPAND_TAC "qf" THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `~(&0 < rho pow 2 +
                -- &1 * ((--(vector[c; &0]) + x) dot
                         (--(vector[c; &0]) + x:real^2)))`
       (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[GSYM NORM_POW_2] THEN
      MP_TAC(SPECL
       [`2`; `rho:real`; `norm(--(vector[c; &0]) + x:real^2)`]
       REAL_POW_LT2) THEN
      SUBGOAL_THEN
       `norm(--(vector[c; &0]) + x:real^2) = dist(vector[c; &0],x)`
      SUBST1_TAC THENL [CONV_TAC NORM_ARITH; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_EQ] THEN REAL_ARITH_TAC];
    STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\gx:complex^2^2.
        (qf:real^2->complex)
        (vector[norm(ring_matrix_det complex_ring gx) pow 2;
                inv_frob_sq gx])`;
    `exp(-- &1)`] THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN
  X_GEN_TAC `m:complex^2^2` THEN STRIP_TAC THEN
  EXPAND_TAC "qf" THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= inv_frob_sq(m:complex^2^2)` ASSUME_TAC THENL
   [REWRITE_TAC[inv_frob_sq] THEN
    SIMP_TAC[REAL_LE_ADD; REAL_LE_POW_2];
    ALL_TAC] THEN
  ABBREV_TAC
   `dq = norm(ring_matrix_det complex_ring (m:complex^2^2)) pow 2` THEN
  ABBREV_TAC `tq = inv_frob_sq (m:complex^2^2)` THEN
  REWRITE_TAC[DOT_2; VECTOR_ADD_COMPONENT; VECTOR_NEG_COMPONENT;
              VECTOR_2] THEN
  SUBGOAL_THEN
   `&1 <= rho pow 2 +
          -- &1 * ((--c + dq) * (--c + dq) + (-- &0 + tq) * (-- &0 + tq))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < inv nn /\ c * inv nn = nn pow 2 + &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
        EXPAND_TAC "c" THEN UNDISCH_TAC `&1 <= nn` THEN
        CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `nn pow 2 + &1 <= c * dq /\ dq pow 2 <= nn pow 2 /\
      tq pow 2 <= nn pow 2`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
         (fun th -> lhand(concl th) = `c * inv nn`)) THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
      UNDISCH_TAC `c pow 2 - &1 <= rho pow 2` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `sv = rho pow 2 +
         -- &1 * ((--c + dq) * (--c + dq) + (-- &0 + tq) * (-- &0 + tq))` THEN
  SUBGOAL_THEN `&0 < sv` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_EXP; REAL_EXP_MONO_LE;
              REAL_LE_NEG2] THEN
  MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 3h. The local theorem: a functional lf on the bi-U(2)-invariant test      *)
(* functions on GL2(C) that is linear, bounded on the functions below a      *)
(* multiple of a fixed one, not zero, an eigenfunctional of the wave         *)
(* operators with the scalars nu c and of the Casimir operator with the      *)
(* scalar lam, has nu c = cexp(c w) + cexp(-(c w)) with w^2 = 1 - 4 lam. The *)
(* composition of the wave operators gives d'Alembert's equation for nu, the *)
(* estimate of the second difference gives nu h = 2 + h^2 (1 - 4 lam) +      *)
(* O(h^3).                                                                   *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_SPH_CORE = prove
 (`!(lf:(complex^2^2->complex)->complex) (nu:real->complex) (lam:complex).
     (!ph c. smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
             ==> lf(cbd_real_wave c ph) = nu c * lf ph) /\
     (!ph. smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
           ==> lf(local_casimir_hol ph) = lam * lf ph) /\
     (!a b ph ps.
         smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
         smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps
         ==> lf(\x. a * ph x + b * ps x) = a * lf ph + b * lf ps) /\
     (!th. smooth_compact_gl2c th /\ cbd_real_u2_bi_invariant th
           ==> ?mj. !e ph.
                      smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
                      (!m. norm(ph m) <= e * norm(th m))
                      ==> norm(lf ph) <= e * mj) /\
     (?f. smooth_compact_gl2c f /\ cbd_real_u2_bi_invariant f /\
          ~(lf f = Cx(&0)))
     ==> ?w. w pow 2 = Cx(&1) - Cx(&4) * lam /\
             !c. nu c = cexp(Cx c * w) + cexp(--(Cx c * w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wv") (CONJUNCTS_THEN2 (LABEL_TAC "cs")
   (CONJUNCTS_THEN2 (LABEL_TAC "lin") (CONJUNCTS_THEN2 (LABEL_TAC "bd")
     (X_CHOOSE_THEN `f:complex^2^2->complex` STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `csqrt(Cx(&1) - Cx(&4) * lam)` THEN REWRITE_TAC[CSQRT] THEN
  SUBGOAL_THEN
   `!c. smooth_compact_gl2c (cbd_real_wave c (f:complex^2^2->complex)) /\
        cbd_real_u2_bi_invariant (cbd_real_wave c f) /\
        (lf:(complex^2^2->complex)->complex) (cbd_real_wave c f) =
        nu c * lf f`
  (LABEL_TAC "wf") THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`c:real`; `f:complex^2^2->complex`] CR_WAVE_CLASS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "wv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c c'. (nu:real->complex) c * nu c' = nu(c + c') + nu(c - c')`
  (LABEL_TAC "dal") THENL
   [REPEAT GEN_TAC THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `!a b w:complex. ~(w = Cx(&0)) /\ a * w = b * w ==> a = b`) THEN
    EXISTS_TAC `(lf:(complex^2^2->complex)->complex) f` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "wv" (MP_TAC o SPECL
     [`cbd_real_wave c' (f:complex^2^2->complex)`; `c:real`]) THEN
    ANTS_TAC THENL [USE_THEN "wf" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    MP_TAC(SPECL [`c:real`; `c':real`; `f:complex^2^2->complex`]
      CR_WAVE_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "lin" (MP_TAC o SPECL
     [`Cx(&1)`; `Cx(&1)`;
      `cbd_real_wave (c + c') (f:complex^2^2->complex)`;
      `cbd_real_wave (c - c') (f:complex^2^2->complex)`]) THEN
    ANTS_TAC THENL [USE_THEN "wf" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "wf" (fun th -> REWRITE_TAC[th]) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPEC `f:complex^2^2->complex` CBDANN6_SECOND_DIFFERENCE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lo:real` (X_CHOOSE_THEN `hi:real`
   (X_CHOOSE_THEN `b3:real`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sd")))))) THEN
  MP_TAC(SPECL [`lo:real`; `hi:real`; `&2 * hi * exp(&1) + &1`]
    CBDANN6_MAJORANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:complex^2^2->complex`
   (X_CHOOSE_THEN `et:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "maj")))))) THEN
  USE_THEN "bd" (MP_TAC o SPEC `th:complex^2^2->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mj:real` (LABEL_TAC "mj")) THEN
  MATCH_MP_TAC COMPLEX_DALEMBERT_CEXP THEN
  EXISTS_TAC
   `((b3 / et) * mj) / norm((lf:(complex^2^2->complex)->complex) f)` THEN
  REWRITE_TAC[CSQRT] THEN
  CONJ_TAC THENL [USE_THEN "dal" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `h:real` THEN DISCH_TAC THEN
  ABBREV_TAC
   `dh = \m:complex^2^2.
    Cx(&1) * cbd_real_wave h (f:complex^2^2->complex) m +
    --Cx(&1) * (Cx(&2 + h pow 2) * f m +
                --Cx(&4 * h pow 2) * local_casimir_hol f m)` THEN
  MP_TAC(SPECL [`f:complex^2^2->complex`; `h:real`]
    CBDANN6_SECOND_DIFFERENCE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(SPEC `f:complex^2^2->complex` CR_CASIMIR_HOL_U2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(lf:(complex^2^2->complex)->complex) dh =
    (nu h - Cx(&2) - Cx(h pow 2) * (Cx(&1) - Cx(&4) * lam)) * lf f`
  ASSUME_TAC THENL
   [EXPAND_TAC "dh" THEN
    USE_THEN "lin" (MP_TAC o SPECL
     [`Cx(&1)`; `--Cx(&1)`; `cbd_real_wave h (f:complex^2^2->complex)`;
      `\m:complex^2^2.
          Cx(&2 + h pow 2) * (f:complex^2^2->complex) m +
          --Cx(&4 * h pow 2) * local_casimir_hol f m`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [USE_THEN "wf" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CR_SMOOTH_COMPACT_GL2C_LINEAR;
        MATCH_MP_TAC CR_U2_BI_INVARIANT_LINEAR_COMBINATION] THEN
      ASM_REWRITE_TAC[ETA_AX];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "lin" (MP_TAC o SPECL
     [`Cx(&2 + h pow 2)`; `--Cx(&4 * h pow 2)`; `f:complex^2^2->complex`;
      `local_casimir_hol (f:complex^2^2->complex)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "cs" (MP_TAC o SPEC `f:complex^2^2->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "wf" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[CX_ADD; CX_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= b3 * abs h pow 3 / et` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_DIV; REAL_POW_LE; REAL_ABS_POS];
    ALL_TAC] THEN
  USE_THEN "mj" (MP_TAC o SPECL
   [`b3 * abs h pow 3 / et`; `dh:complex^2^2->complex`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:complex^2^2` THEN
    USE_THEN "sd" (MP_TAC o SPECL [`h:real`; `m:complex^2^2`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&1) * cbd_real_wave h (f:complex^2^2->complex) m +
      --Cx(&1) * (Cx(&2 + h pow 2) * f m +
                  --Cx(&4 * h pow 2) * local_casimir_hol f m) =
      (dh:complex^2^2->complex) m`
    SUBST1_TAC THENL [EXPAND_TAC "dh" THEN REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(dh:complex^2^2->complex) m = Cx(&0)` THEN
    ASM_REWRITE_TAC[] THENL
     [DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[COMPLEX_NORM_0] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      STRIP_TAC THEN
      USE_THEN "maj" (MP_TAC o SPEC `m:complex^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `(b3 * abs h pow 3 / et) * et` THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `(b3 * abs h pow 3 / et) * et = b3 * abs h pow 3`
        SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < et` THEN CONV_TAC REAL_FIELD;
          ASM_REWRITE_TAC[]];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN `&0 < norm((lf:(complex^2^2->complex)->complex) f)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((b3 / et) * mj) / norm((lf:(complex^2^2->complex)->complex) f) *
    abs h pow 3 =
    ((b3 * abs h pow 3 / et) * mj) / norm(lf f)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < et` THEN
    UNDISCH_TAC `&0 < norm((lf:(complex^2^2->complex)->complex) f)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ]);;

(* ========================================================================= *)
(* 4. ANN_WAVE_CASIMIR_SCALAR.                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* At one place, from the local theorem CBDANN6_SPH_CORE for the functional  *)
(* of 2g; then for all places with the square root w = csqrt(1 - 4 lam) (the *)
(* scalar is even in w).                                                     *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_WAVE_SCALAR_PLACE = prove
 (`!(k:A ring) (v:A->real) s0 xc ul s ev chi cht (u:ann6_ga->complex) y0
    lam (ft:(A->real)->complex^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\ cbd_level k s ul /\
     u IN cbd_class_space k s0 xc ul s (cbd_ktypes k) (ev,chi,cht) /\
     ~(u y0 = Cx(&0)) /\
     cbd_table_casimir k (cbd_ktypes k) (ev,chi,cht) lam /\
     (!w. w IN infinite_places k
          ==> smooth_compact_gl2c (ft w) /\ cbd_real_u2_bi_invariant (ft w)) /\
     ~(cht(cbd_arch_pure_tensor k ft) = Cx(&0))
     ==> ?w. w pow 2 = Cx(&1) - Cx(&4) * lam /\
             !c r fa.
                &0 < r /\ fa IN cbd_arch_accepted k
                ==> cht(cbd_arch_wave k v c r fa) =
                    (cexp(Cx c * w) + cexp(--(Cx c * w))) *
                    xc((arch_gl_incl_at k v
                         (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0))
                                    (Cx(inv r))))$1$1) *
                    cht fa`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\ph. (cht:(ann6_gi->complex)->complex)
            (cbd_arch_pure_tensor (k:A ring)
               (\w. if w = v then ph else ft w))`;
    `\c. (cht:(ann6_gi->complex)->complex)
           (cbd_arch_wave (k:A ring) v c (&1) (cbd_arch_pure_tensor k ft)) /
         cht(cbd_arch_pure_tensor k ft)`;
    `lam:complex`] CBDANN6_SPH_CORE) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\w. if w = v then (ft:(A->real)->complex^2^2->complex) v else ft w) =
    ft`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `w:A->real` THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN6_SLOT_WAVE_CHARACTER THEN
      W(fun gl -> let fv = cbdann6_fv gl in
        MAP_EVERY EXISTS_TAC
         [fv "s0"; fv "xc"; fv "ul"; fv "s"; fv "ev"; fv "chi"; fv "u";
          fv "y0"]) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN6_SLOT_CASIMIR_CHARACTER THEN
      W(fun gl -> let fv = cbdann6_fv gl in
        MAP_EVERY EXISTS_TAC
         [fv "s0"; fv "xc"; fv "ul"; fv "s"; fv "ev"; fv "chi"; fv "u";
          fv "y0"]) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN6_SLOT_LINEAR_CHARACTER THEN
      W(fun gl -> let fv = cbdann6_fv gl in
        MAP_EVERY EXISTS_TAC
         [fv "s0"; fv "xc"; fv "ul"; fv "s"; fv "ev"; fv "chi"; fv "u";
          fv "y0"]) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN6_SLOT_BOUND_CHARACTER THEN
      W(fun gl -> let fv = cbdann6_fv gl in
        MAP_EVERY EXISTS_TAC
         [fv "s0"; fv "xc"; fv "ul"; fv "s"; fv "ev"; fv "chi"; fv "u";
          fv "y0"]) THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `(ft:(A->real)->complex^2^2->complex) v` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nu"))) THEN
  EXISTS_TAC `w:complex` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:real`; `r:real`; `fa:ann6_gi->complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c ((ft:(A->real)->complex^2^2->complex) v) /\
    cbd_real_u2_bi_invariant (ft v)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c
      (cbd_real_wave c ((ft:(A->real)->complex^2^2->complex) v)) /\
    cbd_real_u2_bi_invariant (cbd_real_wave c (ft v))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:real`; `(ft:(A->real)->complex^2^2->complex) v`]
      CR_WAVE_CLASS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ft:(A->real)->complex^2^2->complex`]
    CBDANN6_TENSOR_ACCEPTED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `ft:(A->real)->complex^2^2->complex`;
    `cbd_real_wave c ((ft:(A->real)->complex^2^2->complex) v)`]
   CBDANN6_SLOT_ACCEPTED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cbd_arch_wave (k:A ring) v c r (cbd_arch_pure_tensor k ft) IN
    cbd_arch_accepted k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ANN_ARCH_WAVE_ACCEPTED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!t a b x f xr e.
        ~(t = Cx(&0)) /\ x * t = a * f /\ a = xr * b /\ b = e * t
        ==> x = e * xr * f`) THEN
  MAP_EVERY EXISTS_TAC
   [`(cht:(ann6_gi->complex)->complex)
       (cbd_arch_pure_tensor (k:A ring) ft)`;
    `(cht:(ann6_gi->complex)->complex)
       (cbd_arch_wave (k:A ring) v c r (cbd_arch_pure_tensor k ft))`;
    `(cht:(ann6_gi->complex)->complex)
       (cbd_arch_pure_tensor (k:A ring)
          (\w. if w = v then cbd_real_wave c (ft v) else ft w))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN6_WAVE_RATIO THEN
    W(fun gl -> let fv = cbdann6_fv gl in
      MAP_EVERY EXISTS_TAC
       [fv "s0"; fv "xc"; fv "ul"; fv "s"; fv "ev"; fv "chi"; fv "u";
        fv "y0"]) THEN
    ASM_REWRITE_TAC[];
    W(fun gl -> MP_TAC(ISPECL
       ([`k:A ring`; `v:A->real`; `r:real`] @ tl(cbdann6_cls gl) @
        [`cbd_arch_pure_tensor (k:A ring)
            (\w. if w = v then cbd_real_wave c (ft v) else ft w)`;
         `cbd_arch_wave (k:A ring) v c r (cbd_arch_pure_tensor k ft)`])
       CBDANN6_CENTRAL_TRANSLATE)) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; CBDANN5_ACCEPTED_IN_ALGEBRA] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `x:ann6_gi` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ANN_ARCH_WAVE_TENSOR; GSYM CBDANN6_SLOT_SCALE;
                 REAL_LT_IMP_NZ];
    W(fun gl -> let fv = cbdann6_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "v"; fv "s0"; fv "xc"; fv "ul"; fv "s"; fv "ev";
        fv "chi"; fv "cht"; fv "u"; fv "y0"; fv "ft";
        `(ft:(A->real)->complex^2^2->complex) v`; fv "c"]
       CBDANN6_SLOT_WAVE_CHARACTER)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REMOVE_THEN "nu" (MP_TAC o SPEC `c:real`) THEN REWRITE_TAC[]]);;

let ANN_WAVE_CASIMIR_SCALAR = prove
 (`!(k:A ring) xc nt ea eb chi chv lam.
     number_field k /\ real_infinite_places k = {} /\
     hecke_character k xc /\
     cbd_cuspidal k xc (cbd_ktypes k) ((nt,ea,eb),chi,chv) /\
     cbd_table_casimir k (cbd_ktypes k) ((nt,ea,eb),chi,chv) lam
     ==> ?w. w pow 2 = Cx(&1) - Cx(&4) * lam /\
             !v c r fa.
                v IN infinite_places k /\ &0 < r /\
                fa IN cbd_arch_accepted k
                ==> chv(cbd_arch_wave k v c r fa) =
                    (cexp(Cx c * w) + cexp(--(Cx c * w))) *
                    xc((arch_gl_incl_at k v
                         (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0))
                                    (Cx(inv r))))$1$1) *
                    chv fa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_cuspidal]) THEN
  DISCH_THEN(X_CHOOSE_THEN `ul:ann6_ga->bool`
    (X_CHOOSE_THEN `s:(A->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPEC `k:A ring` EXISTS_IS_SLAB_FUNDAMENTAL_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `alpha:real` (X_CHOOSE_THEN `beta:real`
    (X_CHOOSE_TAC `s0:ann6_ga->bool`))) THEN
  DISCH_THEN(MP_TAC o SPECL
    [`alpha:real`; `beta:real`; `s0:ann6_ga->bool`]) THEN
  ASM_REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:ann6_ga->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [FUN_EQ_THM] THEN
  REWRITE_TAC[NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `y0:ann6_ga`) THEN
  ASM_CASES_TAC
   `?fa. fa IN cbd_arch_accepted (k:A ring) /\
         ~((chv:(ann6_gi->complex)->complex) fa = Cx(&0))`
  THENL
   [ALL_TAC;
    EXISTS_TAC `csqrt(Cx(&1) - Cx(&4) * lam)` THEN REWRITE_TAC[CSQRT] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!fa. fa IN cbd_arch_accepted (k:A ring)
           ==> (chv:(ann6_gi->complex)->complex) fa = Cx(&0)`
     (fun th -> ASM_SIMP_TAC[th; ANN_ARCH_WAVE_ACCEPTED;
                             COMPLEX_MUL_RZERO]) THEN
    ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `fa0:ann6_gi->complex` STRIP_ASSUME_TAC) THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "s0"; fv "xc"; fv "ul"; fv "s";
      `(nt:A->bool,ea:(A->bool)->complex,eb:(A->bool)->complex)`;
      fv "chi"; fv "chv"; fv "u"; fv "y0"; fv "fa0"]
     CBDANN6_TENSOR_WITNESS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ft:(A->real)->complex^2^2->complex`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `csqrt(Cx(&1) - Cx(&4) * lam)` THEN REWRITE_TAC[CSQRT] THEN
  MAP_EVERY X_GEN_TAC
   [`v:A->real`; `c:real`; `r:real`; `fa:ann6_gi->complex`] THEN
  STRIP_TAC THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "v"; fv "s0"; fv "xc"; fv "ul"; fv "s";
      `(nt:A->bool,ea:(A->bool)->complex,eb:(A->bool)->complex)`;
      fv "chi"; fv "chv"; fv "u"; fv "y0"; fv "lam"; fv "ft"]
     CBDANN6_WAVE_SCALAR_PLACE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:complex` (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPECL [`c:real`; `r:real`; `fa:ann6_gi->complex`]))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `w = csqrt(Cx(&1) - Cx(&4) * lam) \/
    w = --csqrt(Cx(&1) - Cx(&4) * lam)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(COMPLEX_RING
     `!x y:complex. x pow 2 = y pow 2 ==> x = y \/ x = --y`) THEN
    ASM_REWRITE_TAC[CSQRT];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC COMPLEX_ADD_SYM]);;

(* ========================================================================= *)
(* 5. THE VALUE OF THE SCALAR: ANN_COMP_SCALAR_VALUE, ANN_COMP_NONZERO,      *)
(* ANN_ACCEPTED_WITNESS.                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 5a. The ideles t at the place v (the (1,1) entry of the scalar matrix t   *)
(* at v): they are multiplicative in t; a Hecke character that is positive   *)
(* on the ideles with finite part 1 takes the value rho^i at t^i, rho > 0.   *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_IDELE_MUL = prove
 (`!(k:A ring) (v:A->real) x y.
     v IN infinite_places k /\ real_infinite_places k = {} /\
     ~(x = &0) /\ ~(y = &0)
     ==> (arch_gl_incl_at k v
            (ring_mat2 (Cx(x * y)) (Cx(&0)) (Cx(&0)) (Cx(x * y))))$1$1 =
         ring_mul (adele_ring k)
           ((arch_gl_incl_at k v
               (ring_mat2 (Cx x) (Cx(&0)) (Cx(&0)) (Cx x)))$1$1)
           ((arch_gl_incl_at k v
               (ring_mat2 (Cx y) (Cx(&0)) (Cx(&0)) (Cx y)))$1$1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `x:real`]
    CBDANN6_CENTRAL_SCALAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `y:real`]
    CBDANN6_CENTRAL_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sy"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sx"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] ANN_ARCH_TRANSLATION) THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
  DISCH_THEN(MP_TAC o SPECL [`Cx x`; `Cx x`; `Cx y`; `Cx y`] o
    CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM CX_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "sx" (fun th -> GEN_REWRITE_TAC
    (LAND_CONV o LAND_CONV o LAND_CONV o LAND_CONV) [th]) THEN
  USE_THEN "sy" (fun th -> GEN_REWRITE_TAC
    (LAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV) [th]) THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_UNIT_IN_CARRIER;
               RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH]);;

let CBDANN6_IDELE_CHARACTER = prove
 (`!(k:A ring) (v:A->real) s0 xc ul s chis ev chi cht
    (u:ann6_ga->complex) t.
     v IN infinite_places k /\ real_infinite_places k = {} /\
     cbd_xi_positive k xc /\
     u IN cbd_class_space k s0 xc ul s chis (ev,chi,cht) /\ ~(t = &0)
     ==> &0 < Re(xc((arch_gl_incl_at k v
                      (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))$1$1)) /\
         !i. xc((arch_gl_incl_at k v
                  (ring_mat2 (Cx(t pow i)) (Cx(&0)) (Cx(&0))
                             (Cx(t pow i))))$1$1) =
             Cx(Re(xc((arch_gl_incl_at k v
                        (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))$1$1))
                pow i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CBDANN6_CLASS_CENTRAL) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "nz") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!x. ~(x = &0)
        ==> ring_unit (adele_ring (k:A ring))
              ((arch_gl_incl_at k v
                 (ring_mat2 (Cx x) (Cx(&0)) (Cx(&0)) (Cx x)))$1$1)`
  (LABEL_TAC "un") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `x:real`]
      CBDANN6_CENTRAL_SCALAR) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real((xc:ann6_ad->complex)
          ((arch_gl_incl_at (k:A ring) v
             (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))$1$1)) /\
    &0 < Re(xc((arch_gl_incl_at k v
                  (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))$1$1))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [cbd_xi_positive]) THEN
    ASM_SIMP_TAC[] THEN
    SIMP_TAC[arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV) [CX_POW] THEN
  FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [REAL]) THEN
  INDUCT_TAC THEN REWRITE_TAC[real_pow; complex_pow] THENL
   [SUBGOAL_THEN
     `(arch_gl_incl_at (k:A ring) v
         (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))))$1$1 =
      ring_1(adele_ring k)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->real`] ANN_ARCH_TRANSLATION) THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      SIMP_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP); ring_matrix_1;
               LAMBDA_BETA; DIMINDEX_2; ARITH];
      ALL_TAC] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `z = z * z /\ ~(z = Cx(&0)) ==> z = Cx(&1)`) THEN
    CONJ_TAC THENL
     [USE_THEN "mul" (MP_TAC o SPECL
       [`ring_1(adele_ring (k:A ring))`;
        `ring_1(adele_ring (k:A ring))`]) THEN
      SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1];
      USE_THEN "nz" MATCH_MP_TAC THEN REWRITE_TAC[RING_UNIT_1]];
    ASM_SIMP_TAC[CBDANN6_IDELE_MUL; REAL_POW_NZ] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    USE_THEN "mul" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[REAL_POW_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* 5b. The piece of i at infinity acts on the character by 2^(number of      *)
(* infinite places) times R^i, R the product of the values rho v of xc at    *)
(* the ideles sqrt(v a) at the places v, when every wave operator acts by    *)
(* twice the value of xc at the idele of its scaling.                        *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_WAVE_FOLD = prove
 (`!(k:A ring) (a:A) (xc:ann6_ad->complex)
    (chv:(ann6_gi->complex)->complex) (rho:(A->real)->real) (i:num).
     number_field k /\ real_infinite_places k = {} /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     (!v c r fa.
         v IN infinite_places k /\ &0 < r /\ fa IN cbd_arch_accepted k
         ==> chv(cbd_arch_wave k v c r fa) =
             Cx(&2) *
             xc((arch_gl_incl_at k v
                  (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0))
                             (Cx(inv r))))$1$1) *
             chv fa) /\
     (!v (n:num).
         v IN infinite_places k
         ==> xc((arch_gl_incl_at k v
                  (ring_mat2 (Cx(sqrt(v a) pow n)) (Cx(&0)) (Cx(&0))
                             (Cx(sqrt(v a) pow n))))$1$1) =
             Cx(rho v pow n))
     ==> !l. (!v. MEM v l ==> v IN infinite_places k)
             ==> !fb. fb IN cbd_arch_accepted k
                      ==> ITLIST (\v fb. cbd_arch_wave k v (&i * log(v a))
                                           (inv(sqrt(v a)) pow i) fb)
                                 l fb IN cbd_arch_accepted k /\
                          chv(ITLIST (\v fb. cbd_arch_wave k v
                                               (&i * log(v a))
                                               (inv(sqrt(v a)) pow i) fb)
                                     l fb) =
                          Cx(&2 pow (LENGTH l)) *
                          Cx(ITLIST (\v z. rho v * z) l (&1)) pow i *
                          chv fb`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ws") (LABEL_TAC "rho")))))) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; LENGTH; MEM] THENL
   [REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[real_pow; COMPLEX_POW_ONE; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "mem") THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "mem" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "ih")] THEN
  X_GEN_TAC `fb:ann6_gi->complex` THEN DISCH_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `fb:ann6_gi->complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->real) IN infinite_places k` ASSUME_TAC THENL
   [USE_THEN "mem" MATCH_MP_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(sqrt((h:A->real) a)) pow i` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC REAL_LT_INV THEN
    MATCH_MP_TAC SQRT_POS_LT THEN
    MP_TAC(ISPECL [`k:A ring`; `h:A->real`; `a:A`] INFINITE_PLACES_POS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ANN_ARCH_WAVE_ACCEPTED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ws" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[REAL_INV_POW; REAL_INV_INV] THEN
  USE_THEN "rho" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[real_pow; complex_pow; CX_MUL; CX_POW; COMPLEX_POW_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let CBDANN6_COMP_WAVE_SCALAR = prove
 (`!(k:A ring) (a:A) (xc:ann6_ad->complex)
    (chv:(ann6_gi->complex)->complex) (rho:(A->real)->real).
     number_field k /\ real_infinite_places k = {} /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     (!v c r fa.
         v IN infinite_places k /\ &0 < r /\ fa IN cbd_arch_accepted k
         ==> chv(cbd_arch_wave k v c r fa) =
             Cx(&2) *
             xc((arch_gl_incl_at k v
                  (ring_mat2 (Cx(inv r)) (Cx(&0)) (Cx(&0))
                             (Cx(inv r))))$1$1) *
             chv fa) /\
     (!v (n:num).
         v IN infinite_places k
         ==> xc((arch_gl_incl_at k v
                  (ring_mat2 (Cx(sqrt(v a) pow n)) (Cx(&0)) (Cx(&0))
                             (Cx(sqrt(v a) pow n))))$1$1) =
             Cx(rho v pow n))
     ==> !(i:num) fb.
            fb IN cbd_arch_accepted k
            ==> chv(cbd_comp_wave k a i fb) =
                Cx(&2 pow (CARD(infinite_places k))) *
                Cx(ITLIST (\v z. rho v * z)
                          (list_of_set(infinite_places k)) (&1)) pow i *
                chv fb`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `list_of_set(infinite_places (k:A ring))` o
    SPEC `i:num` o MATCH_MP CBDANN6_WAVE_FOLD) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_SIMP_TAC[MEM_LIST_OF_SET; FINITE_INFINITE_PLACES;
               LENGTH_LIST_OF_SET] THEN
  DISCH_THEN(MP_TAC o SPEC `fb:ann6_gi->complex`) THEN
  ASM_REWRITE_TAC[cbd_comp_wave] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 5c. The composite of the pieces of the parts of a list, and the           *)
(* archimedean map of the j-th term, on the character.                       *)
(* ------------------------------------------------------------------------- *)

let cbdann6_clsv (gl:goal) =
  let fv = cbdann6_fv gl in
  [fv "k"; fv "s0"; fv "xc"; fv "ul"; fv "s"; `cbd_ktypes (k:A ring)`;
   fv "ev"; fv "chi"; fv "chv"; fv "u"; fv "y0"];;

let CBDANN6_COMP_WAVE_FOLD = prove
 (`!(k:A ring) (a:A) (chv:(ann6_gi->complex)->complex) (om:num->complex).
     number_field k /\ real_infinite_places k = {} /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     (!(i:num) fb.
         fb IN cbd_arch_accepted k
         ==> chv(cbd_comp_wave k a i fb) = om i * chv fb)
     ==> !l fa. fa IN cbd_arch_accepted k
                ==> chv(ITLIST (\i fb. cbd_comp_wave k a i fb) l fa) =
                    ITLIST (\i z. om i * z) l (Cx(&1)) * chv fa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; COMPLEX_MUL_LID] THEN
  X_GEN_TAC `fa:ann6_gi->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ITLIST (\i fb. cbd_comp_wave (k:A ring) a i fb) t fa IN
    cbd_arch_accepted k`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `a:A`; `t:num list`]
      CBDANN5_COMP_ARCH_FOLD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let CBDANN6_COMP_ARCH_SCALAR = prove
 (`!(k:A ring) (a:A) s0 xc ul s ev chi chv (u:ann6_ga->complex) y0
    (om:num->complex) (j:num) fa.
     number_field k /\ real_infinite_places k = {} /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     u IN cbd_class_space k s0 xc ul s (cbd_ktypes k) (ev,chi,chv) /\
     ~(u y0 = Cx(&0)) /\
     (!(i:num) fb.
         fb IN cbd_arch_accepted k
         ==> chv(cbd_comp_wave k a i fb) = om i * chv fb) /\
     fa IN cbd_arch_accepted k
     ==> chv(cbd_comp_arch k a j fa) =
         Cx(FST(ITLIST
                 (\i cs. (--(inv(product (infinite_places k) (\v. v a))
                             pow i) /
                          &(i + SND cs) * FST cs,
                          i + SND cs))
                 (EL j (cbd_comp_list k a)) (&1,0))) *
         ITLIST (\i z. om i * z) (EL j (cbd_comp_list k a)) (Cx(&1)) *
         chv fa`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_comp_arch] THEN
  ABBREV_TAC `l = EL j (cbd_comp_list (k:A ring) a)` THEN
  ABBREV_TAC
   `cf = FST(ITLIST
              (\i cs. (--(inv(product (infinite_places (k:A ring))
                                (\v. v (a:A))) pow i) /
                       &(i + SND cs) * FST cs,
                       i + SND cs))
              l (&1,0))` THEN
  SUBGOAL_THEN
   `ITLIST (\i fb. cbd_comp_wave (k:A ring) a i fb) l fa IN
    cbd_arch_accepted k`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `a:A`; `l:num list`]
      CBDANN5_COMP_ARCH_FOLD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:ann6_gi. Cx cf *
                 ITLIST (\i fb. cbd_comp_wave (k:A ring) a i fb) l fa x) IN
    cbd_arch_algebra k (cbd_ktypes k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDANN5_ACCEPTED_IN_ALGEBRA THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ITLIST (\i fb. cbd_comp_wave (k:A ring) a i fb) l fa`;
      `Cx cf`] CBDANN5_ARCH_ACCEPTED_CMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun gl -> MP_TAC(ISPECL (cbdann6_clsv gl @
     [`Cx cf`; `Cx(&0)`;
      `ITLIST (\i fb. cbd_comp_wave (k:A ring) a i fb) l fa`;
      `ITLIST (\i fb. cbd_comp_wave (k:A ring) a i fb) l fa`;
      `\x:ann6_gi. Cx cf *
                   ITLIST (\i fb. cbd_comp_wave (k:A ring) a i fb) l fa x`])
     CBDANN6_CHARACTER_LINEAR)) THEN
  ASM_SIMP_TAC[CBDANN5_ACCEPTED_IN_ALGEBRA; CBDANN5_ARCH_ACCEPTED_CMUL;
               COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `chv:(ann6_gi->complex)->complex`;
                 `om:num->complex`] CBDANN6_COMP_WAVE_FOLD) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 5d. The primes of a nonzero integer are finite in number.                 *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_FINITE_ANN_PRIMES = prove
 (`!(k:A ring) a.
        number_field k /\ a IN ring_carrier(ring_of_integers k) /\
        ~(a = ring_0 k)
        ==> FINITE(cbd_ann_primes k a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `ideal_generated (ring_of_integers (k:A ring)) {a:A}`]
   DEDEKIND_IDEAL_FACTORIZATION) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_IDEAL_IDEAL_GENERATED;
               IDEAL_GENERATED_EQ_0; RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(a:A) IN {ring_0 (k:A ring)}` THEN
    ASM_REWRITE_TAC[IN_SING];
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SING_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* 5e. The term of Newton's recursion of the scalar; positivity of a product *)
(* along a list; the product over the primes of a of the Satake power sums.  *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_SCALAR_TERM = prove
 (`!(gam:real) (rp:real) (m:num) (n:num) (i:num).
        ODD m
        ==> --Cx(gam pow i) * (Cx(&2 pow n) * Cx rp pow i) *
            (Cx(&2) * (--Cx(&1)) pow i) pow m =
            --Cx(&(2 EXP (m + n))) * (--Cx(gam * rp)) pow i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((--Cx(&1)) pow i) pow m = (--Cx(&1)) pow i`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_POW_NEG; GSYM NOT_ODD; COMPLEX_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(--Cx(gam * rp)) pow i =
    (--Cx(&1)) pow i * Cx gam pow i * Cx rp pow i`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_MUL; CX_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_POW_MUL; GSYM REAL_OF_NUM_POW; CX_POW;
                  COMPLEX_POW_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let CBDANN6_ITLIST_POS = prove
 (`!(rho:B->real) l.
        (!v. MEM v l ==> &0 < rho v)
        ==> &0 < ITLIST (\v z. rho v * z) l (&1)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM; REAL_LT_01] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CBDANN6_SATAKE_FOLD = prove
 (`!(k:A ring) a (ea:(A->bool)->complex) (eb:(A->bool)->complex).
        number_field k /\ a IN ring_carrier(ring_of_integers k) /\
        ~(a = ring_0 k) /\
        (!p. p IN cbd_ann_primes k a
             ==> satake_pow complex_ring
                   (num_of_int
                     (dedekind_valuation (ring_of_integers k,k) I p a))
                   (ea p) (eb p) = --Cx(&2) /\
                 eb p pow
                 (num_of_int
                   (dedekind_valuation (ring_of_integers k,k) I p a)) =
                 Cx(&1))
        ==> !l. cproduct (cbd_ann_primes k a)
                  (\p. ITLIST
                         (\i z. satake_pow complex_ring
                                  (i * num_of_int
                                         (dedekind_valuation
                                            (ring_of_integers k,k) I p a))
                                  (ea p) (eb p) * z)
                         l (Cx(&1))) =
                ITLIST (\i z. (Cx(&2) * (--Cx(&1)) pow i) * z) l (Cx(&1))
                pow (CARD(cbd_ann_primes k a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] CBDANN6_FINITE_ANN_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM CPRODUCT_CONST] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP COMPLEX_SATAKE_POW_MULTIPLE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The term of a composition in the scalar of the companion (a real          *)
(* coefficient times a fold of the scalars om i of the pieces at infinity    *)
(* times the m-th power of a fold of the scalars sg i at the primes) is the  *)
(* term of Newton's recursion for q i = -(gm^i) * om i * (sg i)^m.           *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_TERM_FOLD = prove
 (`!(gm:real) (om:num->complex) (sg:num->complex) (m:num) (q:num->complex).
      (!i. --Cx(gm pow i) * om i * sg i pow m = q i)
      ==> !l. SND(ITLIST (\i cs. (--(gm pow i) / &(i + SND cs) * FST cs,
                                  i + SND cs))
                         l (&1,0)) =
              SND(ITLIST (\i cs. (inv(Cx(&(i + SND cs))) * q i * FST cs,
                                  i + SND cs))
                         l (Cx(&1),0)) /\
              Cx(FST(ITLIST (\i cs. (--(gm pow i) / &(i + SND cs) * FST cs,
                                     i + SND cs))
                            l (&1,0))) *
              ITLIST (\i z. om i * z) l (Cx(&1)) *
              ITLIST (\i z. sg i * z) l (Cx(&1)) pow m =
              FST(ITLIST (\i cs. (inv(Cx(&(i + SND cs))) * q i * FST cs,
                                  i + SND cs))
                         l (Cx(&1),0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; COMPLEX_POW_ONE; COMPLEX_MUL_LID] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o SYM)) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[CX_MUL; CX_DIV; CX_NEG; COMPLEX_POW_MUL; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* 5f. A nonzero member of the class of a cuspidal table; the scalar of the  *)
(* companion as the sum of Newton's recursion over the compositions.         *)
(* ------------------------------------------------------------------------- *)

let CBDANN6_CUSPIDAL_MEMBER = prove
 (`!(k:A ring) xc chis tb.
        number_field k /\ cbd_cuspidal k xc chis tb
        ==> ?ul s s0 (u:ann6_ga->complex) y0.
               u IN cbd_class_space k s0 xc ul s chis tb /\
               ~(u y0 = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cuspidal] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `ul:ann6_ga->bool`
    (X_CHOOSE_THEN `s:(A->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPEC `k:A ring` EXISTS_IS_SLAB_FUNDAMENTAL_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `alpha:real` (X_CHOOSE_THEN `beta:real`
    (X_CHOOSE_TAC `s0:ann6_ga->bool`))) THEN
  DISCH_THEN(MP_TAC o SPECL
    [`alpha:real`; `beta:real`; `s0:ann6_ga->bool`]) THEN
  ASM_REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:ann6_ga->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [FUN_EQ_THM] THEN
  REWRITE_TAC[NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `y0:ann6_ga`) THEN
  MAP_EVERY EXISTS_TAC
   [`ul:ann6_ga->bool`; `s:(A->bool)->bool`; `s0:ann6_ga->bool`;
    `u:ann6_ga->complex`; `y0:ann6_ga`] THEN
  ASM_REWRITE_TAC[]);;

let CBDANN6_COMP_SCALAR_SUM = prove
 (`!(k:A ring) a s0 xc ul s nt ea eb chi chv (u:ann6_ga->complex) y0
    (rp:real).
     number_field k /\ real_infinite_places k = {} /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     u IN cbd_class_space k s0 xc ul s (cbd_ktypes k)
            ((nt,ea,eb),chi,chv) /\
     ~(u y0 = Cx(&0)) /\
     cbd_table_spherical k (cbd_ktypes k) ((nt,ea,eb),chi,chv) /\
     ODD(CARD(cbd_ann_primes k a)) /\
     (!p. p IN cbd_ann_primes k a
          ==> satake_pow complex_ring
                (num_of_int
                  (dedekind_valuation (ring_of_integers k,k) I p a))
                (ea p) (eb p) = --Cx(&2) /\
              eb p pow
              (num_of_int
                (dedekind_valuation (ring_of_integers k,k) I p a)) =
              Cx(&1)) /\
     (!(i:num) fb.
         fb IN cbd_arch_accepted k
         ==> chv(cbd_comp_wave k a i fb) =
             (Cx(&2 pow (CARD(infinite_places k))) * Cx rp pow i) * chv fb)
     ==> cbd_comp_scalar k a ((nt,ea,eb),chi,chv) =
         Cx((&1 + inv(product (infinite_places k) (\v. v a)) * rp) pow
            (2 EXP (CARD(cbd_ann_primes k a) + CARD(infinite_places k))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE o
    GEN_REWRITE_RULE I [cbd_table_spherical]) THEN
  REWRITE_TAC[cbd_comp_scalar] THEN
  ABBREV_TAC
   `fa0:ann6_gi->complex =
    @fa. fa IN cbd_arch_accepted (k:A ring) /\
         ~((chv:(ann6_gi->complex)->complex) fa = Cx(&0))` THEN
  POP_ASSUM(K ALL_TAC) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a:A`; `ea:(A->bool)->complex`; `eb:(A->bool)->complex`]
   CBDANN6_SATAKE_FOLD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MP_TAC(GEN `j:num` (ISPECL
     [fv "k"; fv "a"; fv "s0"; fv "xc"; fv "ul"; fv "s";
      `(nt:A->bool,ea:(A->bool)->complex,eb:(A->bool)->complex)`;
      fv "chi"; fv "chv"; fv "u"; fv "y0";
      `\i:num. Cx(&2 pow (CARD(infinite_places (k:A ring)))) *
               Cx rp pow i`;
      `j:num`; fv "fa0"]
     CBDANN6_COMP_ARCH_SCALAR))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `!x y z:complex.
       z * (x * y * (chv:(ann6_gi->complex)->complex) fa0) / chv fa0 =
       x * y * z`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REPEAT GEN_TAC THEN
    UNDISCH_TAC `~((chv:(ann6_gi->complex)->complex) fa0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`inv(product (infinite_places (k:A ring)) (\v. v (a:A)))`;
    `\i:num. Cx(&2 pow (CARD(infinite_places (k:A ring)))) * Cx rp pow i`;
    `\i:num. Cx(&2) * (--Cx(&1)) pow i`;
    `CARD(cbd_ann_primes (k:A ring) a)`;
    `\i:num. --Cx(&(2 EXP (CARD(cbd_ann_primes (k:A ring) a) +
                            CARD(infinite_places k)))) *
             (--Cx(inv(product (infinite_places k) (\v. v a)) * rp))
             pow i`]
   CBDANN6_TERM_FOLD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CBDANN6_SCALAR_TERM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC
   [GEN `l:num list` (CONJUNCT2(SPEC `l:num list` th))]) THEN
  REWRITE_TAC[cbd_comp_card; cbd_comp_list] THEN
  ABBREV_TAC
   `cps = {l:num list |
           ALL (\i. 1 <= i) l /\
           ITLIST (\i n. i + n) l 0 <=
           2 EXP (CARD(cbd_ann_primes (k:A ring) a) +
                  CARD(infinite_places k))}` THEN
  SUBGOAL_THEN `FINITE(cps:num list->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "cps" THEN
    REWRITE_TAC[REWRITE_RULE[HAS_SIZE] COMPOSITIONS_UPTO_HAS_SIZE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LENGTH_LIST_OF_SET] THEN
  W(fun (_,w) ->
    MP_TAC(ISPECL [`cps:num list->bool`;
                   mk_abs(`l:num list`,
                     subst [`l:num list`,
                            `EL j (list_of_set (cps:num list->bool))`]
                       (body(rand(lhand w))))]
      VSUM_EL_LIST_OF_SET)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "cps" THEN
  REWRITE_TAC[COMPLEX_NEWTON_COMPOSITIONS_EQUAL_ROOTS] THEN
  REWRITE_TAC[CX_ADD; CX_POW]);;

(* ------------------------------------------------------------------------- *)
(* 5g. The value of the scalar of the companion (Lemma SC).                  *)
(* ------------------------------------------------------------------------- *)

let ANN_COMP_SCALAR_VALUE = prove
 (`!(k:A ring) a xc nt ea eb chi chv.
     (number_field k /\ real_infinite_places k = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)) /\
     hecke_character k xc /\ cbd_xi_positive k xc /\
     cbd_cuspidal k xc (cbd_ktypes k) ((nt,ea,eb),chi,chv) /\
     cbd_table_spherical k (cbd_ktypes k) ((nt,ea,eb),chi,chv) /\
     cbd_table_casimir k (cbd_ktypes k) ((nt,ea,eb),chi,chv)
       (Cx(&1 / &4)) /\
     ODD(CARD(cbd_ann_primes k a)) /\
     (!p. p IN cbd_ann_primes k a
          ==> satake_pow complex_ring
                (num_of_int
                  (dedekind_valuation (ring_of_integers k,k) I p a))
                (ea p) (eb p) = --Cx(&2) /\
              eb p pow
              (num_of_int
                (dedekind_valuation (ring_of_integers k,k) I p a)) =
              Cx(&1))
     ==> ?th. &0 < th /\
              cbd_comp_scalar k a ((nt,ea,eb),chi,chv) =
              Cx((&1 + th) pow
                 (2 EXP (CARD(cbd_ann_primes k a) +
                         CARD(infinite_places k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `xc:ann6_ad->complex`; `cbd_ktypes (k:A ring)`;
    `((nt:A->bool,ea:(A->bool)->complex,eb:(A->bool)->complex),
      chi:(A->real)->complex^2^2->complex,
      chv:(ann6_gi->complex)->complex)`]
   CBDANN6_CUSPIDAL_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ul:ann6_ga->bool`
   (X_CHOOSE_THEN `s:(A->bool)->bool`
     (X_CHOOSE_THEN `s0:ann6_ga->bool`
       (X_CHOOSE_THEN `u:ann6_ga->complex`
         (X_CHOOSE_THEN `y0:ann6_ga` STRIP_ASSUME_TAC))))) THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "xc"; fv "nt"; fv "ea"; fv "eb"; fv "chi"; fv "chv";
      `Cx(&1 / &4)`] ANN_WAVE_CASIMIR_SCALAR)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `w = Cx(&0)` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0;
              COMPLEX_RING `Cx(&1) + Cx(&1) = Cx(&2)`] THEN
  DISCH_THEN(LABEL_TAC "ws") THEN
  ABBREV_TAC
   `rho = \v:A->real.
            Re((xc:ann6_ad->complex)
               ((arch_gl_incl_at k v
                  (ring_mat2 (Cx(sqrt(v (a:A)))) (Cx(&0)) (Cx(&0))
                             (Cx(sqrt(v a)))))$1$1))` THEN
  SUBGOAL_THEN
   `(!v:A->real. v IN infinite_places k ==> &0 < rho v) /\
    (!(v:A->real) (n:num).
        v IN infinite_places k
        ==> (xc:ann6_ad->complex)
            ((arch_gl_incl_at k v
               (ring_mat2 (Cx(sqrt(v (a:A)) pow n)) (Cx(&0)) (Cx(&0))
                          (Cx(sqrt(v a) pow n))))$1$1) =
            Cx(rho v pow n))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `(!v:A->real. P v ==> Q v /\ !n:num. R v n)
      ==> (!v. P v ==> Q v) /\ (!v n. P v ==> R v n)`) THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN EXPAND_TAC "rho" THEN
    W(fun gl -> let fv = cbdann6_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "v"; fv "s0"; fv "xc"; fv "ul"; fv "s";
        `cbd_ktypes (k:A ring)`;
        `(nt:A->bool,ea:(A->bool)->complex,eb:(A->bool)->complex)`;
        fv "chi"; fv "chv"; fv "u"; `sqrt((v:A->real) (a:A))`]
       CBDANN6_IDELE_CHARACTER)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `a:A`] INFINITE_PLACES_POS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC
   `inv(product (infinite_places (k:A ring)) (\v. v (a:A))) *
    ITLIST (\v z. (rho:(A->real)->real) v * z)
           (list_of_set(infinite_places k)) (&1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC PRODUCT_POS_LT THEN
      ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
      X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `a:A`]
        INFINITE_PLACES_POS) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
      MATCH_MP_TAC CBDANN6_ITLIST_POS THEN
      ASM_SIMP_TAC[MEM_LIST_OF_SET; FINITE_INFINITE_PLACES]];
    ALL_TAC] THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "a"; fv "s0"; fv "xc"; fv "ul"; fv "s"; fv "nt";
      fv "ea"; fv "eb"; fv "chi"; fv "chv"; fv "u"; fv "y0";
      `ITLIST (\v z. (rho:(A->real)->real) v * z)
              (list_of_set(infinite_places (k:A ring))) (&1)`]
     CBDANN6_COMP_SCALAR_SUM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `fb:ann6_gi->complex`] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MP_TAC(ISPECL [fv "k"; fv "a"; fv "xc"; fv "chv"; fv "rho"]
      CBDANN6_COMP_WAVE_SCALAR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 5h. The scalar of the companion is not zero; the witness of a             *)
(* spherical table.                                                          *)
(* ------------------------------------------------------------------------- *)

let ANN_COMP_NONZERO = prove
 (`!(k:A ring) a.
     number_field k /\ real_infinite_places k = {} /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
     ==> (!xc nt ea eb chi chv.
             hecke_character k xc /\ cbd_xi_positive k xc /\
             cbd_cuspidal k xc (cbd_ktypes k) ((nt,ea,eb),chi,chv) /\
             cbd_table_spherical k (cbd_ktypes k) ((nt,ea,eb),chi,chv) /\
             cbd_table_casimir k (cbd_ktypes k) ((nt,ea,eb),chi,chv)
               (Cx(&1 / &4)) /\
             ODD(CARD(cbd_ann_primes k a)) /\
             (!p. p IN cbd_ann_primes k a
                  ==> satake_pow complex_ring
                        (num_of_int
                          (dedekind_valuation (ring_of_integers k,k) I p a))
                        (ea p) (eb p) = --Cx(&2) /\
                      eb p pow
                      num_of_int
                        (dedekind_valuation (ring_of_integers k,k) I p a) =
                      Cx(&1))
             ==> ~((cbd_comp_scalar k a) ((nt,ea,eb),chi,chv) = Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = cbdann6_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "a"; fv "xc"; fv "nt"; fv "ea"; fv "eb"; fv "chi";
      fv "chv"] ANN_COMP_SCALAR_VALUE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:real`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[CX_INJ; REAL_POW_EQ_0; DE_MORGAN_THM] THEN DISJ1_TAC THEN
  UNDISCH_TAC `&0 < th` THEN REAL_ARITH_TAC);;


remove_type_abbrev "ann6_ga";;
remove_type_abbrev "ann6_gi";;
remove_type_abbrev "ann6_ad";;
the_interface := cbd_ann_spherical_saved_interface;;
type_invention_error := cbd_ann_spherical_saved_tie;;

