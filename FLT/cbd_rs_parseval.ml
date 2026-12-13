(* ========================================================================= *)
(* Fourier analysis on the adelic quotient k\A of a number field k           *)
(* (Langlands-Tunnell). The integrals are over the fundamental box           *)
(* adelic_box k wb of an integral basis wb, with the Haar measure of the     *)
(* adeles restricted to the box and normalized to total                      *)
(* mass 1; the characters are x |-> psi(b x), b in k, psi the standard       *)
(* adelic character; CF(f,b) is the integral of f(x) psi(--(b x)).           *)
(*                                                                           *)
(*   ADELIC_BOX_CHARACTER_ORTHOGONAL         orthonormality of the           *)
(*                                           characters                      *)
(*   ADELIC_BOX_BESSEL_INEQUALITY            Bessel for continuous f         *)
(*   ADELIC_BOX_FOURIER_UNIQUE_FINITE_LEVEL  a continuous k-periodic f of    *)
(*                                           finite level whose coefficients *)
(*                                           all vanish is 0                 *)
(*   ADELIC_BOX_FOURIER_SERIES_FINITE_LEVEL  summable coefficients: f is the *)
(*                                           sum of its Fourier series       *)
(*   ADELIC_BOX_PARSEVAL_FINITE_LEVEL        the CF(f1,b) cnj(CF(f2,b)) sum  *)
(*                                           to the integral of f1 cnj(f2)   *)
(*   ADELIC_BOX_PARSEVAL_NORM_FINITE_LEVEL   the case f1 = f2, real form     *)
(*                                                                           *)
(* Uniqueness: scaling by a nonzero integer d of k reduces to level 1        *)
(* (invariance under the integral finite adeles; CBDRSF_SMALL_BOX,           *)
(* CBDRSF_SCALE_FACTS). At level 1 the coefficient at an integer combination *)
(* b of the trace-dual basis v of wb is unfolded with a tent window whose    *)
(* k-translates add up to 1 (CBDRSF_BOX_UNFOLD_WINDOW, from                  *)
(* ADELIC_BOX_INTEGRAL_PERIODIZATION), split into an infinite and a finite   *)
(* integral (CBDRSF_TENSOR_INTEGRAL, from ADELIC_FOURIER_PURE_TENSOR) and    *)
(* carried by the coordinates of the infinite adeles in the basis wb to the  *)
(* real shape ring, where SHAPE_PERIODIC_FOURIER_UNIQUE gives the value 0 at *)
(* every point (CBDRSF_LEVEL_ONE_COEFF, _POINT, _UNIQUE). The series: the    *)
(* sum of the series is continuous (uniform limit), k-periodic, of the same  *)
(* level, and has the coefficients of f (CBDRSF_SERIES_SUM); uniqueness.     *)
(* Parseval: the correlation H(y) = INT f1(x + y) cnj(f2 x) dx is continuous *)
(* (CONTINUOUS_MAP_PARAMETER_INTEGRAL), k-periodic, of the level of f1, and  *)
(* CF(H,b) = CF(f1,b) cnj(CF(f2,b)) by Fubini on the box times the box       *)
(* (CBDRSF_BOX_FUBINI) and the invariance of the box integral of a periodic  *)
(* function under translation (CBDRSF_BOX_INTEGRAL_TRANSLATE); these         *)
(* products are summable by Bessel; the series theorem for H at 0.           *)
(*                                                                           *)
(* The first sections hold copies, under the prefix CBDRSF_, of lemmas of    *)
(* files outside the needs closure of this file (FLT/thetawhittaker.ml,      *)
(* thetaaverage.ml, archseedc1.ml) and of local lemmas; four lemmas are      *)
(* general (REAL_TENT_PARTITION_UNITY, OPEN_IN_PREIMAGE_CASES_CLOPEN,        *)
(* CONTINUOUS_MAP_UNIFORM_APPROXIMATION, CONTINUOUS_MAP_PARAMETER_INTEGRAL). *)
(* ========================================================================= *)
(* Pruned for this repository: 82 of the 83 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* Loading. type_invention_error is switched off before every needs line     *)
(* (many files switch it on for their own text and leave it on, and some     *)
(* library files below them do not load with it); it is on for the text of   *)
(* this file and the value on entry is put back at the end.                  *)
(* FLT/adelicpoissonsb.ml comes first (100/fourier.ml is in its chain        *)
(* and loads only early).                                                    *)
(* ------------------------------------------------------------------------- *)

let cbd_rs_parseval_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/adelicpoissonsb.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := true;;

let cbd_rs_parseval_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The type of an adele of a field on the type A (an abbreviation for this   *)
(* file only: it is removed at the end).                                     *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("rsf_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ------------------------------------------------------------------------- *)
(* The hypothesis "n = measure_scale ..." on the measure of the box is       *)
(* turned round, so that rewriting with the assumptions keeps n; witnesses   *)
(* for the existential quantifiers that MATCH_MP_TAC leaves; goals "x IN s"  *)
(* from assumptions "x IN t", "t SUBSET s" and "measure_carrier n = t".      *)
(* (As the tactics THWH_BOX_TAC, THWH_EXISTS_TAC and THWH_IN_TAC of          *)
(* FLT/thetawhittaker.ml, which is not in the needs closure.)                *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_BOX_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    if is_var l && fst(dest_var l) = "n" then ASSUME_TAC(SYM th)
    else failwith "CBDRSF_BOX_TAC");;

let CBDRSF_EXISTS_TAC (tms:term list) : tactic =
  REPEAT(FIRST(map EXISTS_TAC tms));;

let CBDRSF_IN_TAC : tactic =
  fun (asl,w) ->
    let is2 c tm =
      match tm with
        Comb(Comb(Const(c',_),_),_) -> c' = c
      | _ -> false in
    let ths = map snd asl in
    let eqs = filter (fun th ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Const("measure_carrier",_),_)),_) -> true
      | _ -> false) ths in
    let ins = filter (fun th ->
      is2 "IN" (concl th) || is2 "SUBSET" (concl th)) ths in
    MESON_TAC(SUBSET :: map (REWRITE_RULE eqs) ins) (asl,w);;
(* ========================================================================= *)
(* Measure theory: copies of five theorems of the tree whose files are not   *)
(* in the needs closure of this file (their names there are in the comments; *)
(* the proofs are theirs).                                                   *)
(* ========================================================================= *)

(* THWH_MEASURE_SCALE_INTEGRAL of FLT/thetawhittaker.ml. *)

let CBDRSF_MEASURE_SCALE_INTEGRAL = prove
 (`!(m:A measure_space) c (f:A->real^N).
        &0 < c
        ==> (measure_integrable (measure_scale c m) f <=>
             measure_integrable m f) /\
            measure_integral (measure_scale c m) f =
            c % measure_integral m f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_measurable (measure_scale c m) (f:A->real^N) <=>
    measure_measurable m f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[measure_measurable; MEASURE_SCALE_COMPONENTS]; ALL_TAC] THEN
  ASM_CASES_TAC `measure_measurable m (f:A->real^N)` THENL
   [MATCH_MP_TAC APSB_AFP_VSCALE THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS];
    SUBGOAL_THEN
     `~measure_integrable m (f:A->real^N) /\
      ~measure_integrable (measure_scale c m) f`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[APSB_INTEGRABLE_IMP_MEASURABLE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_integral; VECTOR_MUL_RZERO]]);;

(* THAV_RADON_MEASURE_MEASURABLE_CONTINUOUS of FLT/thetaaverage.ml. *)

let CBDRSF_RADON_MEASURABLE_CONTINUOUS = prove
 (`!(top:A topology) (m:A measure_space) (f:A->real^N).
        radon_measure top m /\ continuous_map (top,euclidean) f
        ==> measure_measurable m f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
  REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONTINUOUS_MAP]) THEN
  DISCH_THEN(MP_TAC o SPEC `u:real^N->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[GSYM OPEN_IN] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[]);;

(* THAV_MEASURE_INTEGRABLE_RESTRICT_BOUNDED of FLT/thetaaverage.ml. *)

let CBDRSF_INTEGRABLE_RESTRICT_BOUNDED = prove
 (`!(m:A measure_space) (e:A->bool) (f:A->real^N) b.
        e IN measure_finite m /\ measure_measurable m f /\
        (!x. x IN e ==> norm(f x) <= b)
        ==> measure_integrable (restrict_measure m e) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(e:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  SUBGOAL_THEN
   `measure_measurable m
      (lift o (\x. if x IN e then (f:A->real^N) x$i else &0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
    ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
      [MEASURE_MEASURABLE_COMPONENTWISE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x. abs(if x IN e then (f:A->real^N) x$i else &0)`;
    `\x:A. if x IN e then (b:real) else &0`]
   MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`m:A measure_space`;
      `\x. if x IN e then (f:A->real^N) x$i else &0`]
     MEASURE_MEASURABLE_REAL_ABS) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_ABS_NUM; REAL_LE_REFL] THEN
    TRANS_TAC REAL_LE_TRANS `norm((f:A->real^N) x)` THEN
    ASM_SIMP_TAC[COMPONENT_LE_NORM]]);;

(* THAV_MEASURE_INTEGRAL_NORM_BOUND_SHARP of FLT/thetaaverage.ml. *)

let CBDRSF_INTEGRAL_NORM_BOUND = prove
 (`!(m:A measure_space) (h:A->complex) b.
        measure_carrier m IN measure_finite m /\ measure_integrable m h /\
        (!x. x IN measure_carrier m ==> norm(h x) <= b)
        ==> norm(measure_integral m h) <=
            b * measure_value m (measure_carrier m)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = measure_integral m (h:A->complex)` THEN
  SUBGOAL_THEN `?a. norm(a:complex) = &1 /\ a * c = Cx(norm c)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `c = Cx(&0)` THENL
     [EXISTS_TAC `Cx(&1)` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX; COMPLEX_MUL_RZERO; REAL_ABS_NUM];
      EXISTS_TAC `cnj c / Cx(norm(c:complex))` THEN
      REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX;
                  REAL_ABS_NORM] THEN
      ASM_SIMP_TAC[REAL_DIV_REFL; COMPLEX_NORM_ZERO] THEN
      REWRITE_TAC[complex_div;
        COMPLEX_RING `(a * b) * c:complex = (a * c) * b`] THEN
      REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_INV; GSYM CX_MUL;
                  CX_INJ] THEN
      ASM_SIMP_TAC[COMPLEX_NORM_ZERO; REAL_POW_2;
        REAL_FIELD `!x:real. ~(x = &0) ==> (x * x) * inv x = x`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `h:A->complex`; `a:complex`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. a * (h:A->complex) x`; `1`]
    MEASURE_INTEGRAL_COMPONENT) THEN
  ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[GSYM RE_DEF; RE_CX] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `b:real`]
    MEASURE_REAL_INTEGRAL_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `norm(a * (h:A->complex) x)` THEN CONJ_TAC THENL
   [MESON_TAC[COMPLEX_NORM_GE_RE_IM; REAL_ABS_LE; REAL_LE_TRANS];
    ASM_SIMP_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID]]);;

(* MEASURE_INTEGRAL_RESTRICT of FLT/torusfe.ml. *)

let CBDRSF_MEASURE_INTEGRAL_RESTRICT = prove
 (`!(m:A measure_space) (e:A->bool) (f:A->real^N).
        e IN measure_sets m
        ==> (measure_integrable (restrict_measure m e) f <=>
             measure_integrable m (\x. if x IN e then f x else vec 0)) /\
            measure_integral (restrict_measure m e) f =
            measure_integral m (\x. if x IN e then f x else vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[measure_integrable; measure_integral] THEN
  ASM_SIMP_TAC[COND_COMPONENT; VEC_COMPONENT;
    MEASURE_REAL_INTEGRAL_RESTRICT]);;
(* ========================================================================= *)
(* The adelic box and its normalized measure                                 *)
(*   n = measure_scale (inv(measure_value hm (adelic_box k wb)))             *)
(*                     (restrict_measure hm (adelic_box k wb))               *)
(* for a Haar measure hm of the adeles and an integral basis wb: the box     *)
(* lies in a compact set and has positive finite measure, n has total mass   *)
(* 1, integrals for n, continuous functions are integrable for n. (Copies of *)
(* six theorems THWH_.. of FLT/thetawhittaker.ml, which                      *)
(* is not in the needs closure.)                                             *)
(* ========================================================================= *)

let CBDRSF_INFINITE_BOX_NORM_BOUND = prove
 (`!(k:A ring) (w:num->A) (z:(A->complex)->complex) (e:A->complex).
       z IN infinite_adele_box k w /\ e IN complex_embeddings k
       ==> norm(z e) <=
           sum {i | i < extension_degree (subfield_generated k {},k) I}
               (\i. norm(e(w i)))`,
  REWRITE_TAC[infinite_adele_box; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_NORM_MUL;
              COMPLEX_NORM_CX] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

let CBDRSF_BOX_COMPACT_SUBSET = prove
 (`!(k:A ring) (w:num->A).
       number_field k
       ==> ?cs. compact_in (adele_topology k) cs /\ adelic_box k w SUBSET cs`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `r = sum (complex_embeddings (k:A ring))
       (\e. sum {i | i < extension_degree (subfield_generated k {},k) I}
                (\i. norm((e:A->complex)((w:num->A) i))))` THEN
  EXISTS_TAC
   `{z | z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
         !e. e IN complex_embeddings k ==> norm(z e) <= (r:real)} CROSS
    integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN
    REPEAT DISJ2_TAC THEN REWRITE_TAC[COMPACT_IN_INFINITE_ADELE_BOX] THEN
    MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                 RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
    ALL_TAC] THEN
  REWRITE_TAC[adelic_box; SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
              FST; SND] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [infinite_adele_box])
       THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    EXPAND_TAC "r" THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum {i | i < extension_degree (subfield_generated (k:A ring) {},k) I}
          (\i. norm((e:A->complex)((w:num->A) i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CBDRSF_INFINITE_BOX_NORM_BOUND THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`{e:A->complex}`; `complex_embeddings (k:A ring)`;
        `\e:A->complex.
           sum {i | i < extension_degree (subfield_generated (k:A ring)
                                            {},k) I}
               (\i. norm(e((w:num->A) i)))`] SUM_SUBSET_SIMPLE) THEN
      ASM_SIMP_TAC[SUM_SING; FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET;
                   EMPTY_SUBSET;
                   SUM_POS_LE; FINITE_NUMSEG_LT; NORM_POS_LE]]]);;

let CBDRSF_BOX_HAAR_POS = prove
 (`!(k:A ring) (w:num->A) (m:rsf_adele measure_space).
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m
       ==> &0 < measure_value m (adelic_box k w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m':rsf_adele measure_space.
      haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m'
      ==> adelic_box (k:A ring) w IN measure_sets m'`
  ASSUME_TAC THENL
   [REWRITE_TAC[haar_measure; radon_measure] THEN
    ASM_SMT_TAC[BOREL_IN_ADELIC_BOX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`]
    ADELIC_BOX_HAAR_MEASURE_NORMALIZED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:rsf_adele measure_space` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m0:rsf_adele measure_space`;
                 `m:rsf_adele measure_space`]
    ADELE_RING_HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `adelic_box (k:A ring) w`) THEN
  ASM_SIMP_TAC[REAL_MUL_RID]);;

let CBDRSF_BOX_MEASURE = prove
 (`!(k:A ring) hm wb n.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb))
        ==> adelic_box k wb IN measure_finite hm /\
            &0 < measure_value hm (adelic_box k wb) /\
            adelic_box k wb SUBSET ring_carrier(adele_ring k) /\
            measure_carrier n = adelic_box k wb /\
            measure_carrier n IN measure_finite n /\
            measure_value n (measure_carrier n) = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`]
    CBDRSF_BOX_COMPACT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:rsf_adele->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`; `hm:rsf_adele measure_space`]
    CBDRSF_BOX_HAAR_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `adelic_box (k:A ring) wb IN measure_sets hm` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `adelic_box (k:A ring) wb IN measure_finite hm` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `cs:rsf_adele->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(measure_value hm (adelic_box (k:A ring) wb))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    SIMP_TAC[adelic_box; SUBSET; IN_ELIM_THM];
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; RESTRICT_MEASURE];
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; RESTRICT_MEASURE; IN_ELIM_THM;
                 SUBSET_REFL];
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; RESTRICT_MEASURE; SUBSET_REFL;
                 REAL_MUL_LINV; REAL_LT_IMP_NZ]]);;

let CBDRSF_BOX_MEASURE_INTEGRAL = prove
 (`!(k:A ring) hm wb n (f:rsf_adele->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb))
        ==> (measure_integrable n f <=>
             measure_integrable (restrict_measure hm (adelic_box k wb)) f) /\
            measure_integral n f =
            Cx(inv(measure_value hm (adelic_box k wb))) *
            measure_integral (restrict_measure hm (adelic_box k wb)) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`; `hm:rsf_adele measure_space`]
    CBDRSF_BOX_HAAR_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CBDRSF_MEASURE_SCALE_INTEGRAL; REAL_LT_INV_EQ; COMPLEX_CMUL]);;

let CBDRSF_BOX_INTEGRABLE_CONTINUOUS = prove
 (`!(k:A ring) hm wb n (f:rsf_adele->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        continuous_map (adele_topology k,euclidean) f
        ==> measure_integrable n f`,
  REPEAT STRIP_TAC THEN CBDRSF_BOX_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`; `f:rsf_adele->complex`]
    CBDRSF_BOX_MEASURE_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`] CBDRSF_BOX_COMPACT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:rsf_adele->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `compact_in euclidean (IMAGE (f:rsf_adele->complex) cs)`
  MP_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CBDRSF_INTEGRABLE_RESTRICT_BOUNDED THEN
  EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDRSF_RADON_MEASURABLE_CONTINUOUS THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN
    ASM_SMT_TAC[haar_measure];
    ASM_SMT_TAC[SUBSET]]);;
(* ========================================================================= *)
(* The characters x |-> psi(a x), a in k, psi the standard character, of the *)
(* adeles modulo k, and their orthogonality on the box.                      *)
(* ========================================================================= *)

(* THWH_STANDARD_CHARACTER_MUL of FLT/thetawhittaker.ml. *)

let CBDRSF_CHARACTER_MUL = prove
 (`!(k:A ring) a.
        number_field k /\ a IN ring_carrier k
        ==> adelic_additive_character k
             (\x. standard_adelic_character k
                    (ring_mul (adele_ring k) (adele_map k a) x)) /\
            (!x. x IN ring_carrier(adele_ring k)
                 ==> norm(standard_adelic_character k
                           (ring_mul (adele_ring k) (adele_map k a) x)) =
                     &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_FIELD_MUL THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER]]);;

(* THWH_ADELIC_BOX_CHARACTER_INTEGRAL of FLT/thetawhittaker.ml. *)

let CBDRSF_BOX_CHARACTER_INTEGRAL = prove
 (`!(k:A ring) hm wb n be.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        be IN ring_carrier k
        ==> measure_integral n
              (\x. standard_adelic_character k
                     (ring_mul (adele_ring k) (adele_map k be) x)) =
            if be = ring_0 k then Cx(&1) else Cx(&0)`,
  REPEAT STRIP_TAC THEN CBDRSF_BOX_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "psi")
   (X_CHOOSE_THEN `x0:rsf_adele` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL
     [`n:rsf_adele measure_space`;
      `\x. standard_adelic_character (k:A ring)
             (ring_mul (adele_ring k) (adele_map k be) x)`;
      `\x:rsf_adele. Cx(&1)`] MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:rsf_adele) IN ring_carrier(adele_ring (k:A ring))`
      ASSUME_TAC THENL [CBDRSF_IN_TAC; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 th; RING_MUL_LZERO]) THEN
      USE_THEN "psi" (MP_TAC o GEN_REWRITE_RULE I
        [adelic_additive_character]) THEN
      SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`n:rsf_adele measure_space`; `Cx(&1)`]
      MEASURE_INTEGRAL_CONST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `n:rsf_adele measure_space`;
    `\x. standard_adelic_character (k:A ring)
           (ring_mul (adele_ring k) (adele_map k be) x)`]
   CBDRSF_BOX_MEASURE_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC(COMPLEX_RING `z = Cx(&0) ==> c * z = Cx(&0)`) THEN
  MP_TAC(ISPECL
   [`ring_additive_group(adele_ring (k:A ring))`;
    `hm:rsf_adele measure_space`;
    `IMAGE (adele_map (k:A ring)) (ring_carrier k)`;
    `adelic_box (k:A ring) wb`;
    `\x. standard_adelic_character (k:A ring)
           (ring_mul (adele_ring k) (adele_map k be) x)`;
    `\x:rsf_adele. Cx(&1)`;
    `ring_mul (adele_ring (k:A ring)) (adele_map k (ring_inv k be))
              (x0:rsf_adele)`]
   IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0) THEN
  REWRITE_TAC[COMPLEX_MUL_RID; ABELIAN_RING_ADDITIVE_GROUP;
              RING_ADDITIVE_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `be:A`] CBDRSF_CHARACTER_MUL) THEN
  ASM_REWRITE_TAC[adelic_additive_character] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[COUNTABLE_IMAGE; NUMBER_FIELD_CARRIER_COUNTABLE;
               FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; FORALL_IN_IMAGE;
                IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]);
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 k:A` THEN
      REWRITE_TAC[RING_0] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_neg k a:A` THEN ASM_SIMP_TAC[RING_NEG] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_NEG];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_add k a b:A` THEN
      ASM_SIMP_TAC[RING_ADD] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_ADD]];
    MATCH_MP_TAC ADELIC_BOX_FUNDAMENTAL_DOMAIN THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY];
    ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER; RING_INV];
    SUBGOAL_THEN
     `ring_mul (adele_ring (k:A ring)) (adele_map k be)
        (ring_mul (adele_ring k) (adele_map k (ring_inv k be))
                  (x0:rsf_adele)) = x0`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[RING_MUL_ASSOC; APSB_ADELE_MAP_CARRIER; RING_INV;
                   GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                   FIELD_MUL_RINV; RING_MUL_LID;
                   MATCH_MP RING_HOMOMORPHISM_1 th])]);;

(* ------------------------------------------------------------------------- *)
(* psi(--u) = cnj(psi u); continuity, norms, additivity and periodicity of   *)
(* x |-> psi(b x) and x |-> psi(--(b x)).                                    *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_RING_ALG_1 = prove
 (`!(r:B ring) a b x.
        a IN ring_carrier r /\ b IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r (ring_sub r a b) x =
            ring_add r (ring_mul r a x) (ring_neg r (ring_mul r b x))`,
  RING_TAC);;

let CBDRSF_CHARACTER_NEG = prove
 (`!(k:A ring) (u:rsf_adele).
        number_field k /\ u IN ring_carrier(adele_ring k)
        ==> standard_adelic_character k (ring_neg (adele_ring k) u) =
            cnj(standard_adelic_character k u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `standard_adelic_character (k:A ring)`;
                 `u:rsf_adele`] ADELIC_ADDITIVE_CHARACTER_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [adelic_additive_character]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add")
   (CONJUNCTS_THEN2 (LABEL_TAC "zero") (K ALL_TAC))) THEN
  MATCH_MP_TAC(COMPLEX_RING
   `!p q c:complex. c * p = Cx(&1) /\ p * q = Cx(&1) ==> q = c`) THEN
  EXISTS_TAC `standard_adelic_character (k:A ring) (u:rsf_adele)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_CNJ; COMPLEX_POW_ONE];
    REMOVE_THEN "add" (MP_TAC o SPECL
     [`u:rsf_adele`; `ring_neg (adele_ring (k:A ring)) (u:rsf_adele)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_NEG]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[RING_ADD_RNEG]]);;

let CBDRSF_CHARACTER_FACTS = prove
 (`!(k:A ring) b.
        number_field k /\ b IN ring_carrier k
        ==> continuous_map (adele_topology k,euclidean)
              (\x:rsf_adele. standard_adelic_character k
                     (ring_mul (adele_ring k) (adele_map k b) x)) /\
            continuous_map (adele_topology k,euclidean)
              (\x:rsf_adele. standard_adelic_character k
                     (ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) (adele_map k b) x))) /\
            (!x. x IN ring_carrier(adele_ring k)
                 ==> standard_adelic_character k
                       (ring_neg (adele_ring k)
                          (ring_mul (adele_ring k) (adele_map k b) x)) =
                     cnj(standard_adelic_character k
                          (ring_mul (adele_ring k) (adele_map k b) x))) /\
            (!x. x IN ring_carrier(adele_ring k)
                 ==> norm(standard_adelic_character k
                           (ring_mul (adele_ring k) (adele_map k b) x)) =
                     &1 /\
                     norm(standard_adelic_character k
                           (ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) (adele_map k b) x))) =
                     &1) /\
            (!x y. x IN ring_carrier(adele_ring k) /\
                   y IN ring_carrier(adele_ring k)
                   ==> standard_adelic_character k
                         (ring_mul (adele_ring k) (adele_map k b)
                            (ring_add (adele_ring k) x y)) =
                       standard_adelic_character k
                         (ring_mul (adele_ring k) (adele_map k b) x) *
                       standard_adelic_character k
                         (ring_mul (adele_ring k) (adele_map k b) y) /\
                       standard_adelic_character k
                         (ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) (adele_map k b)
                              (ring_add (adele_ring k) x y))) =
                       standard_adelic_character k
                         (ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) (adele_map k b) x)) *
                       standard_adelic_character k
                         (ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) (adele_map k b) y))) /\
            (!x a. x IN ring_carrier(adele_ring k) /\ a IN ring_carrier k
                   ==> standard_adelic_character k
                         (ring_mul (adele_ring k) (adele_map k b)
                            (ring_add (adele_ring k) x (adele_map k a))) =
                       standard_adelic_character k
                         (ring_mul (adele_ring k) (adele_map k b) x) /\
                       standard_adelic_character k
                         (ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) (adele_map k b)
                              (ring_add (adele_ring k) x (adele_map k a)))) =
                       standard_adelic_character k
                         (ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) (adele_map k b) x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `b:A`] CBDRSF_CHARACTER_MUL) THEN
  ASM_REWRITE_TAC[adelic_additive_character] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "zero")
     (CONJUNCTS_THEN2 (LABEL_TAC "triv") (LABEL_TAC "cont"))))
   (LABEL_TAC "nrm")) THEN
  SUBGOAL_THEN
   `!x:rsf_adele.
        x IN ring_carrier(adele_ring k)
        ==> ring_mul (adele_ring k) (adele_map (k:A ring) b) x IN
            ring_carrier(adele_ring k)`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:rsf_adele.
        x IN ring_carrier(adele_ring k)
        ==> standard_adelic_character (k:A ring)
              (ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) (adele_map k b) x)) =
            cnj(standard_adelic_character k
                 (ring_mul (adele_ring k) (adele_map k b) x))`
  (LABEL_TAC "neg") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDRSF_CHARACTER_NEG THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "cont" ACCEPT_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:rsf_adele. cnj(standard_adelic_character (k:A ring)
                      (ring_mul (adele_ring k) (adele_map k b) x))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY];
      MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN USE_THEN "cont" ACCEPT_TAC];
    USE_THEN "neg" ACCEPT_TAC;
    X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_CNJ];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD; CNJ_MUL];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `adele_map (k:A ring) a IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD; CNJ_MUL; COMPLEX_MUL_RID; CNJ_CX]]);;

(* ------------------------------------------------------------------------- *)
(* Orthogonality of the characters on the box.                               *)
(* ------------------------------------------------------------------------- *)

let ADELIC_BOX_CHARACTER_ORTHOGONAL = prove
 (`!(k:A ring) hm wb a b.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> measure_integral
              (measure_scale (inv(measure_value hm (adelic_box k wb)))
                             (restrict_measure hm (adelic_box k wb)))
              (\x. standard_adelic_character k
                     (ring_mul (adele_ring k) (adele_map k a) x) *
                   cnj(standard_adelic_character k
                        (ring_mul (adele_ring k) (adele_map k b) x))) =
            if a = b then Cx(&1) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                      (restrict_measure hm (adelic_box k wb))` THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [adelic_additive_character] o
    CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add") (K ALL_TAC)) THEN
  MP_TAC(ISPECL
   [`n:rsf_adele measure_space`;
    `\x. standard_adelic_character (k:A ring)
           (ring_mul (adele_ring k) (adele_map k a) x) *
         cnj(standard_adelic_character k
              (ring_mul (adele_ring k) (adele_map k b) x))`;
    `\x. standard_adelic_character (k:A ring)
           (ring_mul (adele_ring k) (adele_map k (ring_sub k a b)) x)`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:rsf_adele) IN ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL [CBDRSF_IN_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring (k:A ring)) (adele_map k (ring_sub k a b))
               (x:rsf_adele) =
      ring_add (adele_ring k)
        (ring_mul (adele_ring k) (adele_map k a) x)
        (ring_neg (adele_ring k)
           (ring_mul (adele_ring k) (adele_map k b) x))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
      MATCH_MP_TAC CBDRSF_RING_ALG_1 THEN
      ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring (k:A ring)) (adele_map k a) (x:rsf_adele) IN
      ring_carrier(adele_ring k) /\
      ring_mul (adele_ring k) (adele_map k b) x IN
      ring_carrier(adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_NEG; CBDRSF_CHARACTER_NEG];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`; `ring_sub k a b:A`]
    CBDRSF_BOX_CHARACTER_INTEGRAL) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]);;
(* ========================================================================= *)
(* Bessel's inequality on the box.                                           *)
(* ========================================================================= *)

(* The local lemma lp2_l103_cnj of MEASURE_BESSEL_INEQUALITY                 *)
(* (FLT/measurelp2.ml).                                                      *)

let CBDRSF_MEASURE_INTEGRAL_CNJ = prove
 (`!(m:A measure_space) (h:A->complex).
        measure_integrable m h
        ==> measure_integrable m (\x. cnj(h x)) /\
            measure_integral m (\x. cnj(h x)) = cnj(measure_integral m h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
              GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Im((h:A->complex) x)`]
    MEASURE_REAL_INTEGRAL_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[measure_integral; measure_integrable; DIMINDEX_2; FORALL_2;
              GSYM RE_DEF; GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_CNJ; IM_CNJ; RE_DEF; IM_DEF] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
  ASM_REWRITE_TAC[]);;

let CBDRSF_BOX_REAL_INTEGRABLE_CONTINUOUS = prove
 (`!(k:A ring) hm wb n (r:rsf_adele->real).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        continuous_map (adele_topology k,euclideanreal) r
        ==> measure_real_integrable n r`,
  REPEAT STRIP_TAC THEN CBDRSF_BOX_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`;
                 `\x:rsf_adele. Cx((r:rsf_adele->real) x)`]
    CBDRSF_BOX_INTEGRABLE_CONTINUOUS) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_CX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`n:rsf_adele measure_space`;
                 `\x:rsf_adele. Cx((r:rsf_adele->real) x)`; `1`]
    MEASURE_INTEGRAL_COMPONENT) THEN
  ASM_REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; RE_CX; ETA_AX] THEN
  SIMP_TAC[]);;

let ADELIC_BOX_BESSEL_INEQUALITY = prove
 (`!(k:A ring) hm wb (f:rsf_adele->complex) t.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) f /\
        FINITE t /\ t SUBSET ring_carrier k
        ==> sum t (\b. norm(measure_integral
                        (measure_scale
                          (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)))
                        (\x. f x *
                             standard_adelic_character k
                              (ring_neg (adele_ring k)
                                (ring_mul (adele_ring k) (adele_map k b)
                                          x)))) pow 2) <=
            measure_real_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\x. norm(f x) pow 2)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                      (restrict_measure hm (adelic_box k wb))` THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPEC `t:A->bool` FINITE_INDEX_NUMSEG) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = CARD(t:A->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `en:num->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "img"))) THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= N ==> (en:num->A) i IN ring_carrier k`
  (LABEL_TAC "enk") THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(t:A->bool) SUBSET ring_carrier k` THEN
    USE_THEN "img" SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= N /\ 1 <= j /\ j <= N
          ==> ((en:num->A) i = en j <=> i = j)`
  (LABEL_TAC "inj2") THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_NUMSEG];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum t (\b. norm(measure_integral n
                (\x. (f:rsf_adele->complex) x *
                     standard_adelic_character (k:A ring)
                      (ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) (adele_map k b) x)))) pow
               2) =
    sum (1..N) (\j. norm(measure_integral n
                (\x. (f:rsf_adele->complex) x *
                     cnj(standard_adelic_character (k:A ring)
                          (ring_mul (adele_ring k)
                             (adele_map k ((en:num->A) j)) x)))) pow 2)`
  SUBST1_TAC THENL
   [USE_THEN "img" SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [USE_THEN "inj" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[o_THM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC APSB_INTEQ THEN
    X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `(x:rsf_adele) IN ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL [CBDRSF_IN_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CBDRSF_CHARACTER_NEG THEN
    ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER];
    ALL_TAC] THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`n:rsf_adele measure_space`; `N:num`;
    `\(i:num) (x:rsf_adele).
        standard_adelic_character (k:A ring)
          (ring_mul (adele_ring k) (adele_map k ((en:num->A) i)) x)`;
    `f:rsf_adele->complex`] MEASURE_BESSEL_INEQUALITY) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CBDRSF_BOX_INTEGRABLE_CONTINUOUS THEN
    CBDRSF_EXISTS_TAC
     [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`k:A ring`; `(en:num->A) i`] CBDRSF_CHARACTER_FACTS) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN
      MP_TAC(SPECL [`k:A ring`; `(en:num->A) j`] CBDRSF_CHARACTER_FACTS) THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                   `(en:num->A) i`; `(en:num->A) j`]
      ADELIC_BOX_CHARACTER_ORTHOGONAL) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC CBDRSF_BOX_REAL_INTEGRABLE_CONTINUOUS THEN
    CBDRSF_EXISTS_TAC
     [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[ETA_AX];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC CBDRSF_BOX_INTEGRABLE_CONTINUOUS THEN
    CBDRSF_EXISTS_TAC
     [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN
    MP_TAC(SPECL [`k:A ring`; `(en:num->A) j`] CBDRSF_CHARACTER_FACTS) THEN
    ASM_SIMP_TAC[]]);;
(* ========================================================================= *)
(* Real coordinates on the infinite adeles: for an integral basis w of k and *)
(* a basis v of k that is dual to it for the trace form, the coordinates of  *)
(* an infinite adele z in the basis w are                                    *)
(*   cf z i = sum over the complex embeddings e of Re(z e * e(v i)).         *)
(* ========================================================================= *)

let CBDRSF_VSUM_PAIRING = prove
 (`!(s:B->bool) n (a:B->num->complex) (b:B->complex) (t:num->real).
        FINITE s
        ==> vsum s (\e. vsum {i | i < n} (\i. Cx(t i) * a e i) * b e) =
            vsum {i | i < n} (\i. Cx(t i) * vsum s (\e. a e i * b e))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_COMPLEX_LMUL;
               FINITE_NUMSEG_LT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* A basis of k dual to an integral basis for the trace form, read through   *)
(* the complex embeddings.                                                   *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_DUAL_BASIS = prove
 (`!(k:A ring) n (w:num->A).
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w
        ==> ?v. (!j. v j IN ring_carrier k) /\
                (!i j. i < n /\ j < n
                       ==> vsum (complex_embeddings k)
                                (\e. e(w i) * e(v j)) =
                           if i = j then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`]
    RING_OF_INTEGERS_FREE_BASIS_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!i. i < n ==> (w:num->A) i IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis] o
      check (fun th -> free_in `integer_ring` (concl th)));
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`]
    NUMBER_FIELD_INTEGRAL_BASIS_DISCRIMINANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `n:num`; `w:num->A`] ALGEBRA_TRACE_DUAL_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; FIELD_SUBFIELD_GENERATED;
                 RING_OF_INT_IN_SUBFIELD_GENERATED;
                 CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0; NUMBER_FIELD_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `v:num->A` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `e0:A->complex`) THEN
  SUBGOAL_THEN
   `vsum (complex_embeddings k)
         (\e:A->complex. e((w:num->A) i) * e((v:num->A) j)) =
    vsum (complex_embeddings k) (\e. e(ring_mul k (w i) (v j)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:A->complex` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e0:A->complex`;
                 `ring_mul k ((w:num->A) i) ((v:num->A) j)`]
    NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `(e0:A->complex) IN complex_embeddings k` THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED);
              CONJUNCT1(CONJUNCT2(CONJUNCT2 SUBFIELD_GENERATED))] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coordinates of a real combination of the embedded basis.              *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_COORD_UNIQUE = prove
 (`!(k:A ring) n (w:num->A) (v:num->A) (t:num->real)
    (z:(A->complex)->complex) j.
        number_field k /\
        (!i j. i < n /\ j < n
               ==> vsum (complex_embeddings k) (\e. e(w i) * e(v j)) =
                   if i = j then Cx(&1) else Cx(&0)) /\
        (!e. e IN complex_embeddings k
             ==> z e = vsum {i | i < n} (\i. Cx(t i) * e(w i))) /\
        j < n
        ==> sum (complex_embeddings k) (\e. Re(z e * e(v j))) = t j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  ASM_SIMP_TAC[GSYM RE_VSUM] THEN
  SUBGOAL_THEN
   `vsum (complex_embeddings k)
         (\e:A->complex. z e * e((v:num->A) j)) = Cx(t j)`
   (fun th -> REWRITE_TAC[th; RE_CX]) THEN
  TRANS_TAC EQ_TRANS
   `vsum (complex_embeddings k)
      (\e:A->complex.
          vsum {i | i < n} (\i. Cx(t i) * e((w:num->A) i)) *
          e((v:num->A) j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_embeddings (k:A ring)`; `n:num`;
    `\(e:A->complex) (i:num). e((w:num->A) i)`;
    `\e:A->complex. e((v:num->A) j)`; `t:num->real`]
   CBDRSF_VSUM_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum {i | i < n} (\i. if i = j then Cx((t:num->real) j) else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The facts about the coordinates that the rest of the file uses (so that   *)
(* their definition is not unfolded again): expansion, additivity, the       *)
(* coordinates of a combination, of a lattice point, continuity.             *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_COORD_FACTS = prove
 (`!(k:A ring) n (w:num->A) (v:num->A)
    (cf:((A->complex)->complex)->num->real).
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
        (!j. v j IN ring_carrier k) /\
        (!i j. i < n /\ j < n
               ==> vsum (complex_embeddings k) (\e. e(w i) * e(v j)) =
                   if i = j then Cx(&1) else Cx(&0)) /\
        (!z i. cf z i = sum (complex_embeddings k) (\e. Re(z e * e(v i))))
        ==> (!z e. z IN ring_carrier(infinite_adele_ring k) /\
                   e IN complex_embeddings k
                   ==> z e = vsum {i | i < n} (\i. Cx(cf z i) * e(w i))) /\
            (!z z' i. cf (ring_add (infinite_adele_ring k) z z') i =
                      cf z i + cf z' i) /\
            (!z z' i. cf (ring_sub (infinite_adele_ring k) z z') i =
                      cf z i - cf z' i) /\
            (!(t:num->real) z.
                (!e. e IN complex_embeddings k
                     ==> z e = vsum {i | i < n} (\i. Cx(t i) * e(w i)))
                ==> !i. i < n ==> cf z i = t i) /\
            (!(m:num->int) i.
                i < n
                ==> cf (infinite_adele_map k
                         (ring_sum k {i | i < n}
                            (\i. ring_mul k (ring_of_int k (m i)) (w i)))) i =
                    real_of_int(m i)) /\
            (!i. continuous_map (infinite_adele_topology k,euclideanreal)
                                (\z. cf z i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "def"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis]) THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(t:num->real) (z:(A->complex)->complex).
        (!e. e IN complex_embeddings k
             ==> z e = vsum {i | i < n} (\i. Cx(t i) * e((w:num->A) i)))
        ==> !i. i < n ==> (cf:((A->complex)->complex)->num->real) z i = t i`
  (LABEL_TAC "uniq") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "def" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CBDRSF_COORD_UNIQUE THEN
    CBDRSF_EXISTS_TAC [`n:num`; `w:num->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z z' i. (cf:((A->complex)->complex)->num->real)
               (ring_add (infinite_adele_ring (k:A ring)) z z') i =
             cf z i + cf z' i`
  (LABEL_TAC "add") THENL
   [REPEAT GEN_TAC THEN USE_THEN "def" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB; RE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z z' i. (cf:((A->complex)->complex)->num->real)
               (ring_sub (infinite_adele_ring (k:A ring)) z z') i =
             cf z i - cf z' i`
  (LABEL_TAC "sub") THENL
   [REPEAT GEN_TAC THEN USE_THEN "def" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GSYM SUM_SUB] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[INFINITE_ADELE_RING_SUB; RESTRICTION] THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB; RE_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. continuous_map (infinite_adele_topology (k:A ring),euclideanreal)
          (\z. (cf:((A->complex)->complex)->num->real) z i)`
  (LABEL_TAC "cont") THENL
   [GEN_TAC THEN USE_THEN "def" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `continuous_map (infinite_adele_topology (k:A ring),euclidean)
        (\z:(A->complex)->complex. z (e:A->complex) * e((v:num->A) i))`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_RMUL THEN
      MATCH_MP_TAC CONTINUOUS_MAP_INFINITE_ADELE_EVAL THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2;
                  GSYM RE_DEF] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "def" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!z e. z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
          e IN complex_embeddings k
          ==> z e = vsum {i | i < n}
                     (\i. Cx((cf:((A->complex)->complex)->num->real) z i) *
                          e((w:num->A) i))`
  (LABEL_TAC "exp") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`;
                   `z:(A->complex)->complex`]
      INFINITE_ADELE_REAL_COORDINATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num->real`
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "zt")) o EXISTENCE) THEN
    USE_THEN "uniq" (MP_TAC o SPECL
     [`t:num->real`; `z:(A->complex)->complex`]) THEN
    USE_THEN "zt" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    USE_THEN "zt" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(m:num->int) i.
        i < n
        ==> (cf:((A->complex)->complex)->num->real)
              (infinite_adele_map (k:A ring)
                 (ring_sum k {i | i < n}
                    (\i. ring_mul k (ring_of_int k (m i)) ((w:num->A) i))))
              i =
            real_of_int(m i)`
  (LABEL_TAC "lat") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "uniq" (MP_TAC o SPECL
     [`\i:num. real_of_int((m:num->int) i)`;
      `infinite_adele_map (k:A ring)
         (ring_sum k {i | i < n}
            (\i. ring_mul k (ring_of_int k ((m:num->int) i))
                            ((w:num->A) i)))`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[infinite_adele_map; RESTRICTION] THEN
      MATCH_MP_TAC COMPLEX_EMBEDDINGS_INTEGER_COMBINATION THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
(* ========================================================================= *)
(* The tent functions of the integer translates add up to 1; the lattice of  *)
(* the integers of k in the coordinates.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a finite index set s and a point y, the products of the tent          *)
(* functions max 0 (1 - abs(y i - m i)) over i in s, summed over the         *)
(* integer points m, add up to 1; all but finitely many terms vanish.        *)
(* (The local lets AU3_TENT_PARTITION_1, _1Z and AU3_TENT_PARTITION of       *)
(* FLT/shapepoisson.ml and latticepoisson.ml, with their proofs.)            *)
(* ------------------------------------------------------------------------- *)

let REAL_TENT_PARTITION_UNITY =
  let lemma1 = prove
   (`!t:real. ?a:int.
       !u. FINITE u /\ a IN u /\ (a + &1) IN u
           ==> sum u (\i. max (&0) (&1 - abs(t - real_of_int i))) = &1`,
    GEN_TAC THEN EXISTS_TAC `int_of_real(floor t)` THEN
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `a = int_of_real(floor t)` THEN
    SUBGOAL_THEN `real_of_int a = floor t` ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN MATCH_MP_TAC REAL_OF_INT_OF_REAL THEN
      REWRITE_TAC[FLOOR];
      ALL_TAC] THEN
    MP_TAC(SPEC `t:real` FLOOR) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\i:int. max (&0) (&1 - abs(t - real_of_int i))`;
                   `{a:int, a + &1}`; `u:int->bool`] SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `i:int` THEN BETA_TAC THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
      SUBGOAL_THEN `i <= a - &1 \/ a + &2 <= (i:int)` MP_TAC THENL
       [ASM_INT_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[int_le; int_sub_th; int_add_th; int_of_num_th] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; INT_ARITH `~((a:int) = a + &1)`] THEN
    REWRITE_TAC[int_add_th; int_of_num_th] THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC) in
  let lemma2 = prove
   (`!t:real. ?a:int.
       (!u. FINITE u /\ a IN u /\ (a + &1) IN u
            ==> sum u (\i. max (&0) (&1 - abs(t - real_of_int i))) = &1) /\
       (!i. ~(i = a) /\ ~(i = a + &1)
            ==> max (&0) (&1 - abs(t - real_of_int i)) = &0)`,
    GEN_TAC THEN MP_TAC(SPEC `t:real` lemma1) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:int` THEN
    DISCH_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:int` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `{a:int, a + &1}`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(i:int) INSERT {a:int, a + &1}`) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT] THEN
    SUBGOAL_THEN `~((i:int) IN {a, a + &1})` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]; ALL_TAC] THEN
    SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REAL_ARITH_TAC) in
  prove
   (`!(s:K->bool) (y:K->real).
       FINITE s
       ==> ?p. FINITE p /\ p SUBSET cartesian_product s (\i:K. (:int)) /\
               !u. FINITE u /\ p SUBSET u /\
                   u SUBSET cartesian_product s (\i:K. (:int))
                   ==> sum u (\m. product s
                            (\i. max (&0)
                                   (&1 - abs(y i - real_of_int(m i))))) =
                       &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(GEN `t:real` (SPEC `t:real` lemma2)) THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM; FORALL_AND_THM] THEN
    X_GEN_TAC `a:real->int` THEN STRIP_TAC THEN
    EXISTS_TAC `cartesian_product s
                  (\i:K. {(a:real->int)((y:K->real) i), a(y i) + &1})` THEN
    SUBGOAL_THEN
     `FINITE(cartesian_product s
              (\i:K. {(a:real->int)((y:K->real) i), a(y i) + &1}))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
      ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:K->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_CARTESIAN_PRODUCT; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u:(K->int)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\m:K->int. product s
         (\i. max (&0) (&1 - abs((y:K->real) i - real_of_int(m i))))`;
      `cartesian_product s
         (\i:K. {(a:real->int)((y:K->real) i), a(y i) + &1})`;
      `u:(K->int)->bool`] SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:K->int` THEN STRIP_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[PRODUCT_EQ_0] THEN
      UNDISCH_TAC `~((m:K->int) IN cartesian_product s
                      (\i:K. {(a:real->int)((y:K->real) i), a(y i) + &1}))`
      THEN
      SUBGOAL_THEN `(m:K->int) IN cartesian_product s (\i:K. (:int))` MP_TAC
      THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`s:K->bool`;
                   `\i:K. {(a:real->int)((y:K->real) i), a(y i) + &1}`;
                   `\(i:K) (j:int).
                       max (&0) (&1 - abs((y:K->real) i - real_of_int j))`]
      PRODUCT_SUM_CARTESIAN_PRODUCT) THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC PRODUCT_EQ_1 THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    BETA_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT]);;

(* ------------------------------------------------------------------------- *)
(* A sum over the support of f inside s, when the support is covered by the  *)
(* injective image of a finite set p on which the sum is 1.                  *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_SUM_FINITE_SUPPORT_IMAGE = prove
 (`!(f:B->real) (s:B->bool) (p:C->bool) (h:C->B).
        FINITE p /\ IMAGE h p SUBSET s /\
        (!a. a IN s /\ ~(f a = &0) ==> a IN IMAGE h p) /\
        (!x y. x IN p /\ y IN p /\ h x = h y ==> x = y) /\
        sum p (\x. f(h x)) = &1
        ==> FINITE {a | a IN s /\ ~(f a = &0)} /\
            sum {a | a IN s /\ ~(f a = &0)} f = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `{a:B | a IN s /\ ~(f a = &0)} SUBSET IMAGE (h:C->B) p`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `IMAGE (h:C->B) p` THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `sum (IMAGE (h:C->B) p) f` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM SET_TAC[]];
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* The integers of k are the integer combinations of an integral basis.      *)
(* (The first is the local lemma sumok_lemma of INFINITE_ADELE_BOX_INTEGER_  *)
(* TRANSLATE, FLT/adelic_box.ml; the second follows okzero_lemma.)           *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_LATTICE_POINT = prove
 (`!(k:A ring) n (w:num->A) (c:num->int).
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w
        ==> ring_sum k {i | i < n}
              (\i. ring_mul k (ring_of_int k (c i)) (w i)) IN
            ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m j. j < n
          ==> ring_mul k (ring_of_int k m) ((w:num->A) j) IN
              ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `ring_of_int (k:A ring) m`;
                   `(w:num->A) j`] RING_MUL) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    UNDISCH_TAC
     `free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n
                 (w:num->A)` THEN
    REWRITE_TAC[free_basis] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `{i:num | i < n}`;
    `\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i)`]
   RING_SUM_RING_OF_INTEGERS) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[RING_SUM]);;

let CBDRSF_LATTICE_SURJ = prove
 (`!(k:A ring) n (w:num->A) a.
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
        a IN ring_carrier(ring_of_integers k)
        ==> ?c:num->int.
                a = ring_sum k {i | i < n}
                      (\i. ring_mul k (ring_of_int k (c i)) (w i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m j. j < n
          ==> ring_mul k (ring_of_int k m) ((w:num->A) j) IN
              ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `ring_of_int (k:A ring) m`;
                   `(w:num->A) j`] RING_MUL) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    UNDISCH_TAC
     `free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n
                 (w:num->A)` THEN
    REWRITE_TAC[free_basis] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A` o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [free_basis]) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` MP_TAC) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `{i:num | i < n}`;
    `\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i)`]
   RING_SUM_RING_OF_INTEGERS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(fun th -> EXISTS_TAC `c:num->int` THEN ACCEPT_TAC th));;

(* ------------------------------------------------------------------------- *)
(* The tent function of the coordinates, summed over the translates by the   *)
(* integers of k, is 1, and only finitely many translates do not vanish.     *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_TENT_LATTICE = prove
 (`!(k:A ring) n (w:num->A) (cf:((A->complex)->complex)->num->real) z.
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
        (!z z' i. cf (ring_add (infinite_adele_ring k) z z') i =
                  cf z i + cf z' i) /\
        (!(m:num->int) i.
            i < n
            ==> cf (infinite_adele_map k
                     (ring_sum k {i | i < n}
                        (\i. ring_mul k (ring_of_int k (m i)) (w i)))) i =
                real_of_int(m i))
        ==> FINITE {a | a IN ring_carrier(ring_of_integers k) /\
                        ~(product {i | i < n}
                           (\i. max (&0)
                                 (&1 - abs(cf (ring_add (infinite_adele_ring k)
                                           z (infinite_adele_map k a)) i))) =
                          &0)} /\
            sum {a | a IN ring_carrier(ring_of_integers k) /\
                     ~(product {i | i < n}
                        (\i. max (&0)
                              (&1 - abs(cf (ring_add (infinite_adele_ring k)
                                        z (infinite_adele_map k a)) i))) =
                       &0)}
                (\a. product {i | i < n}
                      (\i. max (&0)
                            (&1 - abs(cf (ring_add (infinite_adele_ring k)
                                      z (infinite_adele_map k a)) i)))) =
            &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "lat0"))) THEN
  MP_TAC(ISPECL
   [`{i:num | i < n}`;
    `\i:num. --((cf:((A->complex)->complex)->num->real) z i)`]
   REAL_TENT_PARTITION_UNITY) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(num->int)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "part")))) THEN
  SUBGOAL_THEN
   `?la:(num->int)->A.
        !m. la m = ring_sum k {i | i < n}
                     (\i. ring_mul k (ring_of_int k (m i)) ((w:num->A) i))`
  (X_CHOOSE_THEN `la:(num->int)->A` (LABEL_TAC "la")) THENL
   [EXISTS_TAC
     `\m:num->int. ring_sum (k:A ring) {i | i < n}
                    (\i. ring_mul k (ring_of_int k (m i)) ((w:num->A) i))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "lat0" (fun lat ->
    USE_THEN "la" (fun th -> LABEL_TAC "lat" (REWRITE_RULE[GSYM th] lat))) THEN
  SUBGOAL_THEN
   `!m:num->int. (la m:A) IN ring_carrier(ring_of_integers k)`
  (LABEL_TAC "pt") THENL
   [GEN_TAC THEN USE_THEN "la" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CBDRSF_LATTICE_POINT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier(ring_of_integers k)
          ==> ?m:num->int.
                 m IN cartesian_product {i:num | i < n} (\i. (:int)) /\
                 a = la m`
  (LABEL_TAC "surj") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `a:A`]
      CBDRSF_LATTICE_SURJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
    EXISTS_TAC `RESTRICTION {i:num | i < n} (c:num->int)` THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    USE_THEN "la" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:num->int.
        product {i | i < n}
         (\i. max (&0)
               (&1 - abs((cf:((A->complex)->complex)->num->real)
                          (ring_add (infinite_adele_ring k) z
                             (infinite_adele_map k ((la:(num->int)->A) m)))
                          i))) =
        product {i | i < n}
         (\i. max (&0) (&1 - abs(--(cf z i) - real_of_int(m i))))`
  (LABEL_TAC "key") THENL
   [GEN_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "add" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "lat" (MP_TAC o SPECL [`m:num->int`; `i:num`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\a:A. product {i | i < n}
            (\i. max (&0)
                  (&1 - abs((cf:((A->complex)->complex)->num->real)
                             (ring_add (infinite_adele_ring k) z
                                (infinite_adele_map k a)) i)))`;
    `ring_carrier(ring_of_integers (k:A ring))`;
    `p:(num->int)->bool`; `la:(num->int)->A`]
   CBDRSF_SUM_FINITE_SUPPORT_IMAGE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "pt" MATCH_ACCEPT_TAC;
    X_GEN_TAC `a:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nz")) THEN
    USE_THEN "surj" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num->int`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `m:num->int` THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `(m:num->int) IN p` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "nz" MP_TAC THEN
    USE_THEN "key" (fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "part" (fun th ->
      MP_TAC(SPEC `(m:num->int) INSERT p` th) THEN
      MP_TAC(SPEC `p:(num->int)->bool` th)) THEN
    ASM_SIMP_TAC[FINITE_INSERT; SUBSET_REFL; INSERT_SUBSET; SUM_CLAUSES;
                 SET_RULE `(s:(num->int)->bool) SUBSET x INSERT s`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[REAL_ARITH `x + &1 = &1 <=> x = &0`];
    MAP_EVERY X_GEN_TAC [`m:num->int`; `m':num->int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC [`{i:num | i < n}`; `\i:num. (:int)`] THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      ASM SET_TAC[];
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      GEN_REWRITE_TAC I [int_eq] THEN
      USE_THEN "lat" (MP_TAC o SPECL [`m:num->int`; `i:num`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "eq" SUBST1_TAC THEN
      USE_THEN "lat" (MP_TAC o SPECL [`m':num->int`; `i:num`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REAL_ARITH_TAC];
    USE_THEN "key" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "part" (MP_TAC o SPEC `p:(num->int)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; DISCH_THEN ACCEPT_TAC]]);;
(* ========================================================================= *)
(* Unfolding with a window: if the translates of a real function win by the  *)
(* elements of k add up to 1 at every point of the box (finitely many terms) *)
(* then for a k-periodic function gg the integral of gg * win over the       *)
(* adeles is the integral of gg over the box (from ADELIC_BOX_INTEGRAL_      *)
(* PERIODIZATION of FLT/adelicpoisson.ml).                                   *)
(* ========================================================================= *)

let CBDRSF_FIELD_ENUMERATION = prove
 (`!k:A ring.
        number_field k
        ==> ?R:num->A. IMAGE R (:num) = ring_carrier k /\
                       (!i j. R i = R j ==> i = j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `ring_carrier(k:A ring)` COUNTABLE_AS_INJECTIVE_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_CARRIER_COUNTABLE] THEN
    MATCH_MP_TAC RING_CHAR_INFINITE THEN ASM_MESON_TAC[number_field];
    MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[]]);;

let CBDRSF_BOX_UNFOLD_WINDOW = prove
 (`!(k:A ring) hm wb (gg:rsf_adele->complex) (win:rsf_adele->real).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> gg(ring_add (adele_ring k) x (adele_map k b)) = gg x) /\
        (!t. t IN adelic_box k wb
             ==> FINITE {a | a IN ring_carrier k /\
                             ~(win(ring_add (adele_ring k) t
                                     (adele_map k a)) = &0)} /\
                 sum {a | a IN ring_carrier k /\
                          ~(win(ring_add (adele_ring k) t
                                  (adele_map k a)) = &0)}
                     (\a. win(ring_add (adele_ring k) t (adele_map k a))) =
                 &1) /\
        measure_integrable hm (\x. gg x * Cx(win x))
        ==> measure_integral hm (\x. gg x * Cx(win x)) =
            measure_integral (restrict_measure hm (adelic_box k wb)) gg`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "per")
     (CONJUNCTS_THEN2 (LABEL_TAC "win") ASSUME_TAC))))) THEN
  MP_TAC(SPEC `k:A ring` CBDRSF_FIELD_ENUMERATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "Rimg") (LABEL_TAC "Rinj"))) THEN
  SUBGOAL_THEN `!n. (R:num->A) n IN ring_carrier k` (LABEL_TAC "Rk") THENL
   [USE_THEN "Rimg" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                   (restrict_measure hm (adelic_box k wb))`]
   CBDRSF_BOX_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `measure_carrier(restrict_measure hm (adelic_box (k:A ring) wb)) =
    adelic_box k wb`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`; `R:num->A`;
    `\x:rsf_adele. (gg:rsf_adele->complex) x * Cx(win x)`]
   ADELIC_BOX_INTEGRAL_PERIODIZATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "Rinj" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC APSB_INTEQ THEN
  X_GEN_TAC `t:rsf_adele` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:rsf_adele) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (gg:rsf_adele->complex)
          (ring_add (adele_ring k) t (adele_map k ((R:num->A) n))) = gg t`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN USE_THEN "per" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "win" (MP_TAC o SPEC `t:rsf_adele`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Lfin") (LABEL_TAC "Lsum")) THEN
  ABBREV_TAC
   `idx = {n:num | ~((win:rsf_adele->real)
                     (ring_add (adele_ring k) t
                        (adele_map k ((R:num->A) n))) = &0)}` THEN
  SUBGOAL_THEN `FINITE(idx:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "idx" THEN
    MP_TAC(ISPECL
     [`R:num->A`;
      `{a | a IN ring_carrier k /\
            ~((win:rsf_adele->real)
               (ring_add (adele_ring k) t (adele_map (k:A ring) a)) = &0)}`]
     FINITE_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "Rinj" ACCEPT_TAC; USE_THEN "Lfin" ACCEPT_TAC];
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum idx (\n. (win:rsf_adele->real)
                 (ring_add (adele_ring k) t (adele_map k ((R:num->A) n)))) =
    &1`
  ASSUME_TAC THENL
   [USE_THEN "Lsum" (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    SUBGOAL_THEN
     `{a | a IN ring_carrier k /\
           ~((win:rsf_adele->real)
              (ring_add (adele_ring k) t (adele_map (k:A ring) a)) = &0)} =
      IMAGE (R:num->A) idx`
    SUBST1_TAC THENL
     [EXPAND_TAC "idx" THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
        USE_THEN "Rimg" (SUBST1_TAC o SYM) THEN
        REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
        EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `n:num`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[]];
      W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL
       [USE_THEN "Rinj" MP_TAC THEN MESON_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. (gg:rsf_adele->complex) t *
          Cx(win(ring_add (adele_ring k) t (adele_map k ((R:num->A) n)))))
     sums gg t) (:num)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\n. (gg:rsf_adele->complex) t *
           Cx(win(ring_add (adele_ring k) t (adele_map k ((R:num->A) n))))`;
      `idx:num->bool`; `(:num)`] SERIES_FINITE_SUPPORT) THEN
    REWRITE_TAC[INTER_UNIV; IN_UNIV] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "idx" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; VSUM_CX; COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_summable (from 0)
     (\n. norm((gg:rsf_adele->complex) t *
               Cx(win(ring_add (adele_ring k) t
                        (adele_map k ((R:num->A) n))))))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[real_summable; FROM_0] THEN
    EXISTS_TAC
     `sum idx (\n. norm((gg:rsf_adele->complex) t *
                       Cx(win(ring_add (adele_ring k) t
                                (adele_map k ((R:num->A) n))))))` THEN
    MP_TAC(ISPECL
     [`\n. norm((gg:rsf_adele->complex) t *
                Cx(win(ring_add (adele_ring k) t
                         (adele_map k ((R:num->A) n)))))`;
      `idx:num->bool`; `(:num)`] REAL_SERIES_FINITE_SUPPORT) THEN
    REWRITE_TAC[INTER_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "idx" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_NORM_0];
    REWRITE_TAC[FROM_0] THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tent window: the tent function of the coordinates of FST x - z0 times *)
(* the indicator of the integral finite adeles at SND x. Its translates by k *)
(* at a point (z1,y1) with y1 integral are those of the tent function by the *)
(* integers of k, so they add up to 1.                                       *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_RING_ALG_2 = prove
 (`!(r:B ring) y a.
        y IN ring_carrier r /\ a IN ring_carrier r
        ==> ring_sub r (ring_add r y a) y = a`,
  RING_TAC);;

let CBDRSF_TENT_WINDOW = prove
 (`!(k:A ring) n (w:num->A) (cf:((A->complex)->complex)->num->real)
    (win:rsf_adele->real) z0 z1 y1.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
        (!z z' i. cf (ring_add (infinite_adele_ring k) z z') i =
                  cf z i + cf z' i) /\
        (!z z' i. cf (ring_sub (infinite_adele_ring k) z z') i =
                  cf z i - cf z' i) /\
        (!(m:num->int) i.
            i < n
            ==> cf (infinite_adele_map k
                     (ring_sum k {i | i < n}
                        (\i. ring_mul k (ring_of_int k (m i)) (w i)))) i =
                real_of_int(m i)) /\
        y1 IN integral_finite_adeles(ring_of_integers k) /\
        (!x. win x =
             product {i | i < n}
              (\i. max (&0)
                    (&1 - abs(cf (ring_sub (infinite_adele_ring k)
                                           (FST x) z0) i))) *
             (if SND x IN integral_finite_adeles(ring_of_integers k)
              then &1 else &0))
        ==> FINITE {a | a IN ring_carrier k /\
                        ~(win(ring_add (adele_ring k) (z1,y1)
                                (adele_map k a)) = &0)} /\
            sum {a | a IN ring_carrier k /\
                     ~(win(ring_add (adele_ring k) (z1,y1)
                             (adele_map k a)) = &0)}
                (\a. win(ring_add (adele_ring k) (z1,y1) (adele_map k a))) =
            &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "sub")
     (CONJUNCTS_THEN2 (LABEL_TAC "lat")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wdef"))))))) THEN
  MP_TAC(CONJUNCT2(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `y1 IN ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subring_of]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> finite_adele_map (ring_of_integers k,k) I a IN
            ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  (LABEL_TAC "afc") THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> (win:rsf_adele->real)
              (ring_add (adele_ring k) (z1,y1) (adele_map k a)) =
            if a IN ring_carrier(ring_of_integers k)
            then product {i | i < n}
                  (\i. max (&0)
                        (&1 - abs((cf:((A->complex)->complex)->num->real)
                                   (ring_add (infinite_adele_ring k)
                                      (ring_sub (infinite_adele_ring k) z1 z0)
                                      (infinite_adele_map k a)) i)))
            else &0`
  (LABEL_TAC "val") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "wdef" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[adele_ring; adele_map; PROD_RING; FST; SND] THEN
    SUBGOAL_THEN
     `ring_add (finite_adele_ring (ring_of_integers k)) y1
        (finite_adele_map (ring_of_integers k,k) I a) IN
      integral_finite_adeles(ring_of_integers (k:A ring)) <=>
      a IN ring_carrier(ring_of_integers k)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`;
                     `a:A`] FINITE_ADELE_MAP_INTEGRAL) THEN
      ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EQ_TAC THEN DISCH_TAC THENL
       [MP_TAC(ISPECL
         [`finite_adele_ring(ring_of_integers (k:A ring))`;
          `integral_finite_adeles(ring_of_integers (k:A ring))`;
          `ring_add (finite_adele_ring (ring_of_integers k)) y1
             (finite_adele_map (ring_of_integers k,k) I (a:A))`;
          `y1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
         IN_SUBRING_SUB) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC CBDRSF_RING_ALG_2 THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_RID] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "add" (fun a -> USE_THEN "sub" (fun s -> REWRITE_TAC[a; s])) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "wdef" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier k /\
         ~((win:rsf_adele->real)
            (ring_add (adele_ring k) (z1,y1) (adele_map k a)) = &0)} =
    {a | a IN ring_carrier(ring_of_integers k) /\
         ~(product {i | i < n}
            (\i. max (&0)
                  (&1 - abs((cf:((A->complex)->complex)->num->real)
                             (ring_add (infinite_adele_ring k)
                                (ring_sub (infinite_adele_ring k) z1 z0)
                                (infinite_adele_map k a)) i))) = &0)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:A` THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier(ring_of_integers k)` THENL
     [SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ASM_CASES_TAC `(a:A) IN ring_carrier k` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `n:num`; `w:num->A`;
    `cf:((A->complex)->complex)->num->real`;
    `ring_sub (infinite_adele_ring (k:A ring)) z1 z0`]
   CBDRSF_TENT_LATTICE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; USE_THEN "add" ACCEPT_TAC;
      USE_THEN "lat" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM th])) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;
(* ========================================================================= *)
(* Integrability of continuous functions with compact support; indicators of *)
(* sets that are open and closed; the splitting of the integral of a tensor  *)
(* over the adeles; the support of the tent window.                          *)
(* ========================================================================= *)

(* The local let AU3_CONT_COMPACT_INTEGRABLE of FLT/shapepoisson.ml and      *)
(* latticepoisson.ml (with its two local lemmas).                            *)

let CBDRSF_CONTINUOUS_COMPACT_INTEGRABLE =
  let lemma1 = prove
   (`!m (f:A->real) cs b.
          measure_measurable m (lift o f) /\ cs IN measure_finite m /\
          (!x. x IN measure_carrier m /\ x IN cs ==> abs(f x) <= b) /\
          (!x. x IN measure_carrier m /\ ~(x IN cs) ==> f x = &0)
          ==> measure_real_integrable m f /\
              abs(measure_real_integral m f) <= b * measure_value m cs`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `cs:A->bool`; `b:real`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`;
                   `\x:A. if x IN cs then (b:real) else &0`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_ABS_0; REAL_LE_REFL];
      STRIP_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable m (f:A->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`;
                   `f:A->real`] MEASURE_REAL_INTEGRAL_SUB) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`;
                   `f:A->real`] MEASURE_REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      MEASURE_REAL_INTEGRAL_POS_LE)) SUBST1_TAC) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REAL_ARITH_TAC; DISCH_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      MEASURE_REAL_INTEGRAL_POS_LE)) SUBST1_TAC) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REAL_ARITH_TAC; DISCH_TAC] THEN
    ASM_REAL_ARITH_TAC) in
  let lemma2 = prove
   (`!m (f:A->complex) cs b.
          measure_measurable m f /\ cs IN measure_finite m /\
          (!x. x IN measure_carrier m /\ x IN cs ==> norm(f x) <= b) /\
          (!x. x IN measure_carrier m /\ ~(x IN cs) ==> f x = Cx(&0))
          ==> measure_integrable m f /\
              norm(measure_integral m f) <= &2 * b * measure_value m cs`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 2
          ==> measure_real_integrable m (\x:A. (f:A->complex) x$i) /\
              abs(measure_real_integral m (\x. f x$i)) <=
              b * measure_value m cs`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC lemma1 THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `lift o (\x:A. f x$i) = (\v:complex. lift(v$i)) o f`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
        ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_LIFT_COMPONENT];
        ASM_MESON_TAC[COMPONENT_LE_NORM; REAL_LE_TRANS];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable m (f:A->complex)` ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPEC `measure_integral m (f:A->complex)` COMPLEX_NORM_LE_RE_IM)
    THEN
    REWRITE_TAC[RE_DEF; IM_DEF] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `2:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `1:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `1:num` th) THEN MP_TAC(SPEC `2:num` th)) THEN
    REWRITE_TAC[ARITH] THEN REAL_ARITH_TAC) in
  prove
   (`!(top:A topology) (m:A measure_space) (f:A->complex) cs.
       radon_measure top m /\ continuous_map (top,euclidean) f /\
       compact_in top cs /\
       (!x. x IN topspace top /\ ~(x IN cs) ==> f x = Cx(&0))
       ==> measure_integrable m f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?b. !x:A. x IN cs ==> norm((f:A->complex) x) <= b`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `compact(IMAGE (f:A->complex) cs)` MP_TAC THENL
       [REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
        MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
        REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `cs:A->bool`;
                   `b:real`] lemma2) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[CBDRSF_RADON_MEASURABLE_CONTINUOUS];
      ASM_SMT_TAC[radon_measure];
      ASM_MESON_TAC[];
      ASM_SMT_TAC[radon_measure]]);;

(* ------------------------------------------------------------------------- *)
(* The preimage of any set under a function that takes one value on a set    *)
(* that is open and closed and another value off it is open.                 *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_PREIMAGE_CASES_CLOPEN = prove
 (`!top (s:A->bool) (a:B) b t.
        open_in top s /\ closed_in top s
        ==> open_in top {x | x IN topspace top /\
                             (if x IN s then a else b) IN t}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [closed_in]) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN topspace top /\ (if x IN s then a else b:B) IN t} =
    {x | x IN s /\ a IN t} UNION {x | x IN topspace top DIFF s /\ b IN t}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_DIFF] THEN
    X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    MATCH_MP_TAC OPEN_IN_UNION THEN CONJ_TAC THENL
     [ASM_CASES_TAC `(a:B) IN t` THEN
      ASM_REWRITE_TAC[EMPTY_GSPEC; OPEN_IN_EMPTY;
                      SET_RULE `{x:A | x IN s} = s`];
      ASM_CASES_TAC `(b:B) IN t` THEN
      ASM_REWRITE_TAC[EMPTY_GSPEC; OPEN_IN_EMPTY;
                      SET_RULE `{x:A | x IN s} = s`]]]);;

(* ------------------------------------------------------------------------- *)
(* The indicator of the integral finite adeles is a Schwartz-Bruhat function *)
(* on the finite adeles, and it is continuous as a function on the adeles.   *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_INDICATOR_SCHWARTZ_BRUHAT = prove
 (`!k:A ring.
        number_field k
        ==> schwartz_bruhat (finite_adele_topology(ring_of_integers k))
              (\y. if y IN integral_finite_adeles(ring_of_integers k)
                   then Cx(&1) else Cx(&0)) /\
            continuous_map (adele_topology k,euclidean)
              (\x:rsf_adele.
                   if SND x IN integral_finite_adeles(ring_of_integers k)
                   then Cx(&1) else Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_INTEGRAL_FINITE_ADELES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CLOSED_IN_INTEGRAL_FINITE_ADELES) THEN
  SUBGOAL_THEN
   `!t. open_in (finite_adele_topology(ring_of_integers (k:A ring)))
         {y | y IN topspace(finite_adele_topology(ring_of_integers k)) /\
              (if y IN integral_finite_adeles(ring_of_integers k)
               then Cx(&1) else Cx(&0)) IN t}`
  (LABEL_TAC "lc") THENL
   [GEN_TAC THEN MATCH_MP_TAC OPEN_IN_PREIMAGE_CASES_CLOPEN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
     [USE_THEN "lc" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `{y | y IN topspace(finite_adele_topology(ring_of_integers (k:A ring))) /\
           ~((if y IN integral_finite_adeles(ring_of_integers k)
              then Cx(&1) else Cx(&0)) = Cx(&0))} =
      integral_finite_adeles(ring_of_integers k)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
      ASM_MESON_TAC[OPEN_IN_SUBSET; SUBSET];
      ASM_SIMP_TAC[CLOSURE_OF_CLOSED_IN] THEN
      MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]];
    SUBGOAL_THEN
     `(\x:rsf_adele.
          if SND x IN integral_finite_adeles(ring_of_integers (k:A ring))
          then Cx(&1) else Cx(&0)) =
      (\y. if y IN integral_finite_adeles(ring_of_integers k)
           then Cx(&1) else Cx(&0)) o SND`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `finite_adele_topology(ring_of_integers (k:A ring))` THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND] THEN
    REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
    X_GEN_TAC `u:complex->bool` THEN DISCH_TAC THEN
    USE_THEN "lc" MATCH_ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The integral of a tensor over the adeles (ADELIC_FOURIER_PURE_TENSOR of   *)
(* FLT/adelicinversion.ml at the frequency 0).                               *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_TENSOR_INTEGRAL = prove
 (`!(k:A ring) hm mi nu.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        haar_measure (ring_additive_group(infinite_adele_ring k))
                     (infinite_adele_topology k) mi /\
        haar_measure
          (ring_additive_group(finite_adele_ring(ring_of_integers k)))
          (finite_adele_topology(ring_of_integers k)) nu
        ==> ?c. &0 < c /\
                !gi hf.
                   continuous_map (infinite_adele_topology k,euclidean) gi /\
                   measure_integrable mi gi /\
                   schwartz_bruhat
                     (finite_adele_topology(ring_of_integers k)) hf
                   ==> measure_integral hm (\x. gi(FST x) * hf(SND x)) =
                       Cx c * measure_integral mi gi *
                       measure_integral nu hf`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`;
                 `mi:((A->complex)->complex) measure_space`;
                 `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                     measure_space`] ADELIC_FOURIER_PURE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "T")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`gi:((A->complex)->complex)->complex`;
    `hf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `standard_adelic_character (k:A ring) (ring_0(adele_ring k)) = Cx(&1)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [adelic_additive_character]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `standard_adelic_character (k:A ring)
      (ring_0(infinite_adele_ring k),
       ring_0(finite_adele_ring(ring_of_integers k))) = Cx(&1)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [adelic_additive_character]) THEN
    REWRITE_TAC[adele_ring; PROD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (hm:rsf_adele measure_space) =
    ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (mi:((A->complex)->complex) measure_space) =
    ring_carrier(infinite_adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier
     (nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool) measure_space) =
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  USE_THEN "T" (MP_TAC o SPECL
   [`standard_adelic_character (k:A ring)`;
    `gi:((A->complex)->complex)->complex`;
    `hf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `ring_0(adele_ring (k:A ring))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!a a' i1 i1' i2 i2' (c:complex).
        a = a' /\ i1 = i1' /\ i2 = i2'
        ==> a = c * i1 * i2 ==> a' = c * i1' * i2'`) THEN
  SUBGOAL_THEN
   `FST(ring_0(adele_ring (k:A ring))) = ring_0(infinite_adele_ring k) /\
    SND(ring_0(adele_ring k)) =
    ring_0(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; PROD_RING; FST; SND]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC APSB_INTEQ THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_NEG_0; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The tent function of the coordinates of z - z0 vanishes off a bounded set *)
(* of infinite adeles, and it is continuous.                                 *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_TENT_SUPPORT = prove
 (`!(k:A ring) n (w:num->A) (cf:((A->complex)->complex)->num->real) z0.
        number_field k /\
        (!z e. z IN ring_carrier(infinite_adele_ring k) /\
               e IN complex_embeddings k
               ==> z e = vsum {i | i < n} (\i. Cx(cf z i) * e(w i))) /\
        z0 IN ring_carrier(infinite_adele_ring k)
        ==> ?r. !z. z IN ring_carrier(infinite_adele_ring k) /\
                    ~(product {i | i < n}
                       (\i. max (&0)
                             (&1 - abs(cf (ring_sub (infinite_adele_ring k)
                                                    z z0) i))) = &0)
                    ==> !e. e IN complex_embeddings k ==> norm(z e) <= r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "exp") ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  EXISTS_TAC
   `sum (complex_embeddings (k:A ring))
        (\e. norm((z0:(A->complex)->complex) e) +
             sum {i | i < n} (\i. norm(e((w:num->A) i))))` THEN
  X_GEN_TAC `z:(A->complex)->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SIMP_TAC[PRODUCT_EQ_0; FINITE_NUMSEG_LT; IN_ELIM_THM; NOT_EXISTS_THM] THEN
  DISCH_THEN(LABEL_TAC "nz") THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `norm((z0:(A->complex)->complex) e) +
    sum {i | i < n} (\i. norm((e:A->complex)((w:num->A) i)))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(z:(A->complex)->complex) e =
      z0 e + ring_sub (infinite_adele_ring k) z z0 e`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INFINITE_ADELE_RING_SUB; RESTRICTION] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(b:complex) <= c ==> norm(a + b) <= norm a + c`) THEN
    USE_THEN "exp" (MP_TAC o SPECL
     [`ring_sub (infinite_adele_ring (k:A ring)) z z0`; `e:A->complex`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ilt") THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    USE_THEN "nz" (MP_TAC o SPEC `i:num`) THEN
    USE_THEN "ilt" (fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL
     [`{e:A->complex}`; `complex_embeddings (k:A ring)`;
      `\e:A->complex.
         norm((z0:(A->complex)->complex) e) +
         sum {i | i < n} (\i. norm(e((w:num->A) i)))`] SUM_SUBSET_SIMPLE) THEN
    ASM_SIMP_TAC[SUM_SING; SING_SUBSET; SUM_POS_LE; FINITE_NUMSEG_LT;
                 NORM_POS_LE; REAL_LE_ADD]]);;

let CBDRSF_TENT_CONTINUOUS = prove
 (`!(k:A ring) n (cf:((A->complex)->complex)->num->real) z0.
        (!i. continuous_map (infinite_adele_topology k,euclideanreal)
                            (\z. cf z i)) /\
        z0 IN ring_carrier(infinite_adele_ring k)
        ==> continuous_map (infinite_adele_topology k,euclideanreal)
             (\z. product {i | i < n}
                   (\i. max (&0)
                         (&1 - abs(cf (ring_sub (infinite_adele_ring k)
                                                z z0) i))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_PRODUCT THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
  REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
  REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN
  SUBGOAL_THEN
   `(\z. (cf:((A->complex)->complex)->num->real)
           (ring_sub (infinite_adele_ring (k:A ring)) z z0) i) =
    (\u. cf u i) o (\z. ring_sub (infinite_adele_ring k) z z0)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
  REWRITE_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING; CONTINUOUS_MAP_ID;
              CONTINUOUS_MAP_CONST] THEN
  DISJ2_TAC THEN
  MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
  REWRITE_TAC[topological_ring] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;
(* ========================================================================= *)
(* The coordinates as an isomorphism of topological groups from the infinite *)
(* adeles onto the real shape ring of the index set {i | i < n}:             *)
(*   ps z = (the coordinates of z, the empty family),                        *)
(*   ph x = the real combination of the embedded basis with coefficients     *)
(*          FST x.                                                           *)
(* ========================================================================= *)

let CBDRSF_COORD_ISOMORPHISM = prove
 (`!(k:A ring) n (w:num->A) (cf:((A->complex)->complex)->num->real)
    (ph:(num->real)#(num->complex)->(A->complex)->complex)
    (ps:((A->complex)->complex)->(num->real)#(num->complex)).
        number_field k /\
        (!j. j < n ==> w j IN ring_carrier k) /\
        (!z e. z IN ring_carrier(infinite_adele_ring k) /\
               e IN complex_embeddings k
               ==> z e = vsum {i | i < n} (\i. Cx(cf z i) * e(w i))) /\
        (!z z' i. cf (ring_add (infinite_adele_ring k) z z') i =
                  cf z i + cf z' i) /\
        (!(t:num->real) z.
            (!e. e IN complex_embeddings k
                 ==> z e = vsum {i | i < n} (\i. Cx(t i) * e(w i)))
            ==> !i. i < n ==> cf z i = t i) /\
        (!i. continuous_map (infinite_adele_topology k,euclideanreal)
                            (\z. cf z i)) /\
        (!x. ph x = RESTRICTION (complex_embeddings k)
                      (\e. vsum {i | i < n} (\i. Cx(FST x i) * e(w i)))) /\
        (!z. ps z = (RESTRICTION {i | i < n} (\i. cf z i),
                     RESTRICTION {} (\i:num. Cx(&0))))
        ==> (!x. ph x IN ring_carrier(infinite_adele_ring k)) /\
            (!x i. i < n ==> cf (ph x) i = FST x i) /\
            (!z. ps z IN ring_carrier(mixed_shape_ring {i | i < n} {})) /\
            (!z. z IN ring_carrier(infinite_adele_ring k)
                 ==> ph(ps z) = z) /\
            (!x. x IN ring_carrier(mixed_shape_ring {i | i < n} {})
                 ==> ps(ph x) = x) /\
            continuous_map (mixed_shape_topology {i | i < n} {},
                            infinite_adele_topology k) ph /\
            group_isomorphism
              (ring_additive_group(infinite_adele_ring k),
               ring_additive_group(mixed_shape_ring {i | i < n} {})) ps /\
            homeomorphic_map
              (infinite_adele_topology k,
               mixed_shape_topology {i | i < n} {}) ps /\
            (!x v. v < n
                   ==> ph(RESTRICTION {i | i < n}
                            (\j. if j = v then FST x j + &1 else FST x j),
                          SND x) =
                       ring_add (infinite_adele_ring k) (ph x)
                                (infinite_adele_map k (w v)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "exp") (CONJUNCTS_THEN2 (LABEL_TAC "add")
     (CONJUNCTS_THEN2 (LABEL_TAC "uniq") (CONJUNCTS_THEN2 (LABEL_TAC "cont")
       (CONJUNCTS_THEN2 (LABEL_TAC "dph") (LABEL_TAC "dps")))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  SUBGOAL_THEN
   `topspace(infinite_adele_topology (k:A ring)) =
    ring_carrier(infinite_adele_ring k)`
  (LABEL_TAC "ts") THENL
   [MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    REWRITE_TAC[topological_ring] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(num->real)#(num->complex).
        (ph x:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)`
  (LABEL_TAC "phc") THENL
   [GEN_TAC THEN USE_THEN "dph" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier k) (cnj o e) IN complex_embeddings (k:A ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CNJ_MUL; CNJ_CX; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:(num->real)#(num->complex)) i.
        i < n
        ==> (cf:((A->complex)->complex)->num->real) (ph x) i = FST x i`
  (LABEL_TAC "cfph") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "uniq" (MP_TAC o SPECL
     [`FST(x:(num->real)#(num->complex))`;
      `(ph:(num->real)#(num->complex)->(A->complex)->complex) x`]) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      USE_THEN "dph" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:(A->complex)->complex.
        (ps z:(num->real)#(num->complex)) IN
        ring_carrier(mixed_shape_ring {i | i < n} {})`
  (LABEL_TAC "psc") THENL
   [GEN_TAC THEN USE_THEN "dps" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                RESTRICTION_IN_CARTESIAN_PRODUCT; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_UNIV; NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(infinite_adele_ring (k:A ring))
        ==> (ph:(num->real)#(num->complex)->(A->complex)->complex)
              (ps z) = z`
  (LABEL_TAC "phps") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "dph" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "dps" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FST; RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
     [UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
      SIMP_TAC[];
      X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      USE_THEN "exp" (MP_TAC o SPECL
       [`z:(A->complex)->complex`; `e:A->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(mixed_shape_ring {i:num | i < n} {})
        ==> (ps:((A->complex)->complex)->(num->real)#(num->complex))
              (ph x) = x`
  (LABEL_TAC "psph") THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`xr:num->real`; `xc:num->complex`] THEN
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
                CARTESIAN_PRODUCT_EMPTY; IN_SING] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV] THEN STRIP_TAC THEN
    USE_THEN "dps" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_UNIQUE; IN_ELIM_THM] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "cfph" (MP_TAC o SPECL
       [`(xr,xc):(num->real)#(num->complex)`; `i:num`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[FST]];
      FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z1 z2. (ps:((A->complex)->complex)->(num->real)#(num->complex))
              (ring_add (infinite_adele_ring (k:A ring)) z1 z2) =
            ring_add (mixed_shape_ring {i | i < n} {}) (ps z1) (ps z2)`
  (LABEL_TAC "psadd") THENL
   [REPEAT GEN_TAC THEN
    USE_THEN "dps" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
                REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; PAIR_EQ;
                RESTRICTION_EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    USE_THEN "add" (fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (mixed_shape_topology {i:num | i < n} {},
                    infinite_adele_topology (k:A ring))
      (ph:(num->real)#(num->complex)->(A->complex)->complex)`
  (LABEL_TAC "phcont") THENL
   [REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "phc" MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    USE_THEN "dph" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_RMUL THEN
    MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
    REWRITE_TAC[mixed_shape_topology] THEN
    SUBGOAL_THEN
     `(\x:(num->real)#(num->complex). FST x i) = (\f:num->real. f i) o FST`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology {i:num | i < n} (\v:num. euclideanreal)` THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MP_TAC(ISPECL [`\v:num. euclideanreal`; `{i:num | i < n}`; `i:num`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (infinite_adele_topology (k:A ring),
                    mixed_shape_topology {i:num | i < n} {})
      (ps:((A->complex)->complex)->(num->real)#(num->complex))`
  (LABEL_TAC "pscont") THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\z:(A->complex)->complex.
         (RESTRICTION {i | i < n}
            (\i. (cf:((A->complex)->complex)->num->real) z i),
          RESTRICTION {} (\i:num. Cx(&0)))` THEN
    CONJ_TAC THENL
     [USE_THEN "dps" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    REWRITE_TAC[mixed_shape_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF;
                FST; SND] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION];
      REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
      REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; NOT_IN_EMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:(num->real)#(num->complex)) v.
        v < n
        ==> (ph:(num->real)#(num->complex)->(A->complex)->complex)
              (RESTRICTION {i | i < n}
                 (\j. if j = v then FST x j + &1 else FST x j),
               SND x) =
            ring_add (infinite_adele_ring (k:A ring)) (ph x)
                     (infinite_adele_map k ((w:num->A) v))`
  (LABEL_TAC "phper") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "dph" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INFINITE_ADELE_RING; infinite_adele_map; FST;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `vsum {i | i < n}
        (\i. Cx(FST (x:(num->real)#(num->complex)) i) *
             (e:A->complex)((w:num->A) i) +
             (if i = v then e(w v) else vec 0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[CX_ADD; COMPLEX_VEC_0] THEN
      CONV_TAC COMPLEX_RING;
      SIMP_TAC[VSUM_ADD; FINITE_NUMSEG_LT; VSUM_DELTA; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "dph" (K ALL_TAC) THEN REMOVE_THEN "dps" (K ALL_TAC) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "phc" ACCEPT_TAC;
    USE_THEN "cfph" ACCEPT_TAC;
    USE_THEN "psc" ACCEPT_TAC;
    USE_THEN "phps" ACCEPT_TAC;
    USE_THEN "psph" ACCEPT_TAC;
    USE_THEN "phcont" ACCEPT_TAC;
    REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM;
                RING_ADDITIVE_GROUP] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "psc" MATCH_ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "psadd" MATCH_ACCEPT_TAC;
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN GEN_TAC THEN DISCH_TAC THEN
        USE_THEN "psc" MATCH_ACCEPT_TAC;
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN
        X_GEN_TAC `x:(num->real)#(num->complex)` THEN DISCH_TAC THEN
        EXISTS_TAC
         `(ph:(num->real)#(num->complex)->(A->complex)->complex) x` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN USE_THEN "psph" MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "phc" MATCH_ACCEPT_TAC]];
      MAP_EVERY X_GEN_TAC
       [`z1:(A->complex)->complex`; `z2:(A->complex)->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
      USE_THEN "phps" (MP_TAC o SPEC `z1:(A->complex)->complex`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "eq" SUBST1_TAC THEN
      USE_THEN "phps" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
    EXISTS_TAC `ph:(num->real)#(num->complex)->(A->complex)->complex` THEN
    REWRITE_TAC[TOPSPACE_MIXED_SHAPE] THEN
    USE_THEN "ts" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pscont" ACCEPT_TAC; USE_THEN "phcont" ACCEPT_TAC;
      USE_THEN "phps" ACCEPT_TAC; USE_THEN "psph" ACCEPT_TAC];
    USE_THEN "phper" ACCEPT_TAC]);;
(* ========================================================================= *)
(* The Fourier coefficients of a function of level one in the coordinates.   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Translation invariance of an integral for a Haar measure.                 *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_HAAR_INTEGRAL_TRANSLATE = prove
 (`!(G:B group) top (m:B measure_space) (q:B->complex) a.
        haar_measure G top m /\ a IN group_carrier G
        ==> measure_integral m (\x. q(group_mul G a x)) =
            measure_integral m q`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `a:B`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`group_mul (G:B group) a`; `group_carrier (G:B group)`;
                 `m:B measure_space`; `q:B->complex`]
    MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The integer combinations b of the dual basis v lie in the codifferent,    *)
(* and the character z |-> psi(--(b z),0) of the infinite adeles is the      *)
(* exponential of the coordinates.                                           *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_CHARACTER_COORD = prove
 (`!(k:A ring) n (w:num->A) (v:num->A)
    (cf:((A->complex)->complex)->num->real) (m:num->int) z.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
        (!j. v j IN ring_carrier k) /\
        (!i j. i < n /\ j < n
               ==> vsum (complex_embeddings k) (\e. e(w i) * e(v j)) =
                   if i = j then Cx(&1) else Cx(&0)) /\
        (!z i. cf z i = sum (complex_embeddings k) (\e. Re(z e * e(v i)))) /\
        z IN ring_carrier(infinite_adele_ring k)
        ==> ring_sum k {i | i < n}
              (\i. ring_mul k (ring_of_int k (m i)) (v i)) IN
            number_field_codifferent (subfield_generated k {},k) I /\
            standard_adelic_character k
              (ring_neg (infinite_adele_ring k)
                 (ring_mul (infinite_adele_ring k)
                    (infinite_adele_map k
                       (ring_sum k {i | i < n}
                          (\i. ring_mul k (ring_of_int k (m i)) (v i))))
                    z),
               ring_0(finite_adele_ring(ring_of_integers k))) =
            cexp(--(Cx(&2 * pi) * ii *
                    Cx(sum {i | i < n} (\i. cf z i * real_of_int(m i)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dual")
     (CONJUNCTS_THEN2 (LABEL_TAC "def") ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis]) THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `b = ring_sum k {i | i < n}
          (\i. ring_mul k (ring_of_int k ((m:num->int) i))
                          ((v:num->A) i))` THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings k
        ==> e(b:A) = vsum {i | i < n}
                      (\i. Cx(real_of_int((m:num->int) i)) * e((v:num->A) i))`
  (LABEL_TAC "eb") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "b" THEN
    MATCH_MP_TAC COMPLEX_EMBEDDINGS_INTEGER_COMBINATION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `b:A`]
      NUMBER_FIELD_CODIFFERENT_INTEGRAL_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `algebra_trace (subfield_generated k {},k) I
        (ring_mul k b ((w:num->A) i)) = ring_of_int k ((m:num->int) i)`
     (fun th -> REWRITE_TAC[th; RING_OF_INT_IN_RING_OF_INTEGERS]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `e0:A->complex`) THEN
    MP_TAC(ISPECL [`k:A ring`; `e0:A->complex`]
      COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                     `k:A ring`; `ring_mul k b ((w:num->A) i)`]
        ALGEBRA_TRACE_NORM_IN_CARRIER) THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      REWRITE_TAC[RING_OF_INT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `e0:A->complex`;
                   `ring_mul k b ((w:num->A) i)`]
      NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th;
                  COMPLEX_RING_OF_INT]) THEN
    TRANS_TAC EQ_TRANS
     `vsum (complex_embeddings k)
        (\e:A->complex.
            vsum {j | j < n}
              (\j. Cx(real_of_int((m:num->int) j)) * e((v:num->A) j)) *
            e((w:num->A) i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "eb" (MP_TAC o SPEC `e:A->complex`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      UNDISCH_TAC `(e:A->complex) IN complex_embeddings k` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o CONJUNCT1) THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`complex_embeddings (k:A ring)`; `n:num`;
      `\(e:A->complex) (j:num). e((v:num->A) j)`;
      `\e:A->complex. e((w:num->A) i)`;
      `\j:num. real_of_int((m:num->int) j)`] CBDRSF_VSUM_PAIRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum {j | j < n}
        (\j. if j = i then Cx(real_of_int((m:num->int) i)) else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `vsum (complex_embeddings k)
          (\e:A->complex. e((v:num->A) j) * e((w:num->A) i)) =
        if j = i then Cx(&1) else Cx(&0)`
      SUBST1_TAC THENL
       [ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
        USE_THEN "dual" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_CASES_TAC `j:num = i` THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_neg (infinite_adele_ring k)
       (ring_mul (infinite_adele_ring k) (infinite_adele_map k (b:A)) z)`]
   STANDARD_ADELIC_CHARACTER_INFINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_NEG THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_RNEG; GSYM CX_NEG] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum (complex_embeddings k)
        (\e:A->complex. --Re(e(b:A) * (z:(A->complex)->complex) e))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[INFINITE_ADELE_RING; infinite_adele_map; RESTRICTION] THEN
    REWRITE_TAC[RE_NEG];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_NEG; REAL_EQ_NEG2] THEN
  USE_THEN "def" (fun th -> REWRITE_TAC[th]) THEN
  TRANS_TAC EQ_TRANS
   `Re(vsum {i | i < n}
        (\i. Cx(real_of_int((m:num->int) i)) *
             vsum (complex_embeddings k)
                  (\e:A->complex. e((v:num->A) i) * z e)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RE_VSUM] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`complex_embeddings (k:A ring)`; `n:num`;
      `\(e:A->complex) (i:num). e((v:num->A) i)`;
      `\e:A->complex. (z:(A->complex)->complex) e`;
      `\i:num. real_of_int((m:num->int) i)`] CBDRSF_VSUM_PAIRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "eb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[RE_VSUM; FINITE_NUMSEG_LT; RE_MUL_CX] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* For b in the codifferent the character x |-> psi(--(b x)) does not see    *)
(* the finite component of x when that is integral (ADELIC_CHARACTER_        *)
(* FINITE_PART_CODIFFERENT of FLT/adelicdual.ml).                            *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_CHARACTER_FINITE_TRIVIAL = prove
 (`!(k:A ring) b (z:(A->complex)->complex)
    (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        number_field k /\
        b IN number_field_codifferent (subfield_generated k {},k) I /\
        z IN ring_carrier(infinite_adele_ring k) /\
        y IN integral_finite_adeles(ring_of_integers k)
        ==> standard_adelic_character k
              (ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) (adele_map k b) (z,y))) =
            standard_adelic_character k
              (ring_neg (infinite_adele_ring k)
                 (ring_mul (infinite_adele_ring k)
                           (infinite_adele_map k b) z),
               ring_0(finite_adele_ring(ring_of_integers k)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(b:A) IN number_field_codifferent (subfield_generated k {},k) I` THEN
    REWRITE_TAC[NUMBER_FIELD_CODIFFERENT_PRIME_SUBFIELD; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `y IN ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subring_of]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers k,k) I (b:A) IN
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `infinite_adele_map k (b:A) IN ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[adele_ring; adele_map; PROD_RING] THEN
  ABBREV_TAC
   `u = ring_neg (infinite_adele_ring k)
          (ring_mul (infinite_adele_ring k) (infinite_adele_map k (b:A)) z)`
  THEN
  ABBREV_TAC
   `yv = ring_neg (finite_adele_ring(ring_of_integers k))
          (ring_mul (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I (b:A)) y)` THEN
  SUBGOAL_THEN
   `(u:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k) /\
    (yv:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "yv"] THEN ASM_SIMP_TAC[RING_NEG; RING_MUL];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`((u:(A->complex)->complex),
      ring_0(finite_adele_ring(ring_of_integers (k:A ring))))`;
    `(ring_0(infinite_adele_ring (k:A ring)),
      (yv:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`] o
   CONJUNCT1 o GEN_REWRITE_RULE I [adelic_additive_character]) THEN
  REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
  ASM_SIMP_TAC[RING_0; RING_ADD_RZERO; RING_ADD_LZERO] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `standard_adelic_character (k:A ring)`; `b:A`]
    ADELIC_CHARACTER_FINITE_PART_CODIFFERENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[STANDARD_ADELIC_CHARACTER_INFINITE;
                 MIXED_SPACE_TRACE_EMBEDDING_SUM];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_neg (finite_adele_ring(ring_of_integers (k:A ring))) y`)] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RNEG] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID]);;

(* The local let au3_cexpc of FLT/shapepoisson.ml, latticepoisson.ml.        *)

let CBDRSF_CONTINUOUS_MAP_CEXP_PHASE = prove
 (`!(top:B topology) (r:B->real).
        continuous_map (top,euclideanreal) r
        ==> continuous_map (top,(euclidean:complex topology))
             (\x. cexp(--(Cx(&2 * pi) * ii * Cx(r x))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:B. cexp(--(Cx(&2 * pi) * ii * Cx(r x)))) =
    (\z. cexp(--(Cx(&2 * pi) * ii * z))) o (\x. Cx(r x))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `(euclidean:complex topology)` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_CX; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
  SUBGOAL_THEN
   `(\z. cexp(--(Cx(&2 * pi) * ii * z))) =
    cexp o (\z. --(Cx(&2 * pi) * ii * z))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
  SIMP_TAC[CONTINUOUS_ON_NEG; CONTINUOUS_ON_COMPLEX_MUL; CONTINUOUS_ON_CONST;
           CONTINUOUS_ON_ID]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients in the coordinates: for f continuous, k-periodic and     *)
(* invariant under the integral finite adeles, with vanishing coefficients   *)
(* on the box, the integrals over the infinite adeles of                     *)
(*   f(u,0) * (the character of the integer vector m) * tent(u - z0)         *)
(* vanish. (The window unfolding gives the integral over the adeles of       *)
(* f * psi(--(b x)) * window, which is a tensor: CBDRSF_TENSOR_INTEGRAL.)    *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_LEVEL_ONE_COEFF = prove
 (`!(k:A ring) hm wb n (v:num->A) (cf:((A->complex)->complex)->num->real)
    mi nu c (f:rsf_adele->complex) z0 (m:num->int).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        extension_degree (subfield_generated k {},k) I = n /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n wb /\
        (!j. v j IN ring_carrier k) /\
        (!i j. i < n /\ j < n
               ==> vsum (complex_embeddings k) (\e. e(wb i) * e(v j)) =
                   if i = j then Cx(&1) else Cx(&0)) /\
        (!z i. cf z i = sum (complex_embeddings k) (\e. Re(z e * e(v i)))) /\
        haar_measure (ring_additive_group(infinite_adele_ring k))
                     (infinite_adele_topology k) mi /\
        haar_measure
          (ring_additive_group(finite_adele_ring(ring_of_integers k)))
          (finite_adele_topology(ring_of_integers k)) nu /\
        measure_value nu (integral_finite_adeles(ring_of_integers k)) = &1 /\
        &0 < c /\
        (!gi hf.
            continuous_map (infinite_adele_topology k,euclidean) gi /\
            measure_integrable mi gi /\
            schwartz_bruhat (finite_adele_topology(ring_of_integers k)) hf
            ==> measure_integral hm (\x. gi(FST x) * hf(SND x)) =
                Cx c * measure_integral mi gi * measure_integral nu hf) /\
        continuous_map (adele_topology k,euclidean) f /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> f(ring_add (adele_ring k) x (adele_map k b)) = f x) /\
        (!x y. x IN ring_carrier(adele_ring k) /\
               y IN integral_finite_adeles(ring_of_integers k)
               ==> f(ring_add (adele_ring k) x
                       (ring_0(infinite_adele_ring k),y)) = f x) /\
        (!b. b IN ring_carrier k
             ==> measure_integral
                  (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                 (restrict_measure hm (adelic_box k wb)))
                  (\x. f x *
                       standard_adelic_character k
                        (ring_neg (adele_ring k)
                          (ring_mul (adele_ring k) (adele_map k b) x))) =
                 Cx(&0)) /\
        z0 IN ring_carrier(infinite_adele_ring k)
        ==> measure_integral mi
              (\u. f(u,ring_0(finite_adele_ring(ring_of_integers k))) *
                   cexp(--(Cx(&2 * pi) * ii *
                           Cx(sum {i | i < n}
                                  (\i. cf u i * real_of_int(m i))))) *
                   Cx(product {i | i < n}
                       (\i. max (&0)
                             (&1 - abs(cf (ring_sub (infinite_adele_ring k)
                                                    u z0) i))))) =
            Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dual")
   (CONJUNCTS_THEN2 (LABEL_TAC "def") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tens")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fper")
   (CONJUNCTS_THEN2 (LABEL_TAC "flev") (CONJUNCTS_THEN2 (LABEL_TAC "fco")
     ASSUME_TAC)))))))))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `n:num`; `wb:num->A`; `v:num->A`;
    `cf:((A->complex)->complex)->num->real`] CBDRSF_COORD_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "dual" ACCEPT_TAC; USE_THEN "def" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "exp") (CONJUNCTS_THEN2
   (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
     (LABEL_TAC "uniq") (CONJUNCTS_THEN2 (LABEL_TAC "lat")
       (LABEL_TAC "cont")))))) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(infinite_adele_ring (k:A ring))
        ==> ring_sum k {i | i < n}
              (\i. ring_mul k (ring_of_int k ((m:num->int) i))
                              ((v:num->A) i)) IN
            number_field_codifferent (subfield_generated k {},k) I /\
            standard_adelic_character k
              (ring_neg (infinite_adele_ring k)
                 (ring_mul (infinite_adele_ring k)
                    (infinite_adele_map k
                       (ring_sum k {i | i < n}
                          (\i. ring_mul k (ring_of_int k (m i)) (v i))))
                    z),
               ring_0(finite_adele_ring(ring_of_integers k))) =
            cexp(--(Cx(&2 * pi) * ii *
                    Cx(sum {i | i < n}
                        (\i. (cf:((A->complex)->complex)->num->real) z i *
                             real_of_int(m i)))))`
  (LABEL_TAC "chi") THENL
   [X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDRSF_CHARACTER_COORD THEN EXISTS_TAC `wb:num->A` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "dual" ACCEPT_TAC; USE_THEN "def" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "def" (K ALL_TAC) THEN REMOVE_THEN "dual" (K ALL_TAC) THEN
  ABBREV_TAC
   `b = ring_sum k {i | i < n}
          (\i. ring_mul k (ring_of_int k ((m:num->int) i))
                          ((v:num->A) i))` THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:A) IN number_field_codifferent (subfield_generated k {},k) I`
  ASSUME_TAC THENL
   [USE_THEN "chi" (MP_TAC o SPEC `ring_0(infinite_adele_ring (k:A ring))`)
    THEN REWRITE_TAC[RING_0] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(LABEL_TAC "tsA" o MATCH_MP TOPSPACE_ADELE_TOPOLOGY) THEN
  SUBGOAL_THEN
   `topspace(infinite_adele_topology (k:A ring)) =
    ring_carrier(infinite_adele_ring k)`
  (LABEL_TAC "tsI") THENL
   [MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    REWRITE_TAC[topological_ring] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `radon_measure (adele_topology (k:A ring))
                  (hm:rsf_adele measure_space) /\
    measure_carrier hm = ring_carrier(adele_ring k)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mcA")) THENL
   [MP_TAC(ASSUME
     `haar_measure (ring_additive_group(adele_ring (k:A ring)))
                   (adele_topology k) (hm:rsf_adele measure_space)`) THEN
    REWRITE_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `radon_measure (infinite_adele_topology (k:A ring))
                  (mi:((A->complex)->complex) measure_space) /\
    measure_carrier mi = ring_carrier(infinite_adele_ring k)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mcI")) THENL
   [MP_TAC(ASSUME
     `haar_measure (ring_additive_group(infinite_adele_ring (k:A ring)))
                   (infinite_adele_topology k)
                   (mi:((A->complex)->complex) measure_space)`) THEN
    REWRITE_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?tn. !u. tn u =
             product {i | i < n}
              (\i. max (&0)
                    (&1 - abs((cf:((A->complex)->complex)->num->real)
                               (ring_sub (infinite_adele_ring (k:A ring))
                                         u z0) i)))`
  (X_CHOOSE_THEN `tn:((A->complex)->complex)->real` (LABEL_TAC "dtn")) THENL
   [EXISTS_TAC
     `\u. product {i | i < n}
           (\i. max (&0)
                 (&1 - abs((cf:((A->complex)->complex)->num->real)
                            (ring_sub (infinite_adele_ring (k:A ring))
                                      u z0) i)))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "dtn" (fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN
   `continuous_map (infinite_adele_topology (k:A ring),euclideanreal)
                   (tn:((A->complex)->complex)->real)`
  (LABEL_TAC "tcont") THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\u. product {i | i < n}
           (\i. max (&0)
                 (&1 - abs((cf:((A->complex)->complex)->num->real)
                            (ring_sub (infinite_adele_ring (k:A ring))
                                      u z0) i)))` THEN
    CONJ_TAC THENL
     [USE_THEN "dtn" (fun th -> REWRITE_TAC[th]);
      MATCH_MP_TAC CBDRSF_TENT_CONTINUOUS THEN CONJ_TAC THENL
       [USE_THEN "cont" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `n:num`; `wb:num->A`;
    `cf:((A->complex)->complex)->num->real`;
    `z0:(A->complex)->complex`] CBDRSF_TENT_SUPPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; USE_THEN "exp" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "dtn" (fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` (LABEL_TAC "supp")) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
        ~(!e. e IN complex_embeddings k ==> norm(z e) <= r)
        ==> (tn:((A->complex)->complex)->real) z = &0`
  (LABEL_TAC "supp0") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_TAC THEN
    USE_THEN "supp" (MP_TAC o SPEC `z:(A->complex)->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?win:rsf_adele->real.
        !x. win x =
            (tn:((A->complex)->complex)->real)(FST x) *
            (if SND x IN integral_finite_adeles(ring_of_integers (k:A ring))
             then &1 else &0)`
  (X_CHOOSE_THEN `win:rsf_adele->real` (LABEL_TAC "dwin")) THENL
   [EXISTS_TAC
     `\x:rsf_adele.
         (tn:((A->complex)->complex)->real)(FST x) *
         (if SND x IN integral_finite_adeles(ring_of_integers (k:A ring))
          then &1 else &0)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN adelic_box (k:A ring) wb
        ==> FINITE {a | a IN ring_carrier k /\
                        ~((win:rsf_adele->real)
                           (ring_add (adele_ring k) t (adele_map k a)) =
                          &0)} /\
            sum {a | a IN ring_carrier k /\
                     ~(win(ring_add (adele_ring k) t (adele_map k a)) = &0)}
                (\a. win(ring_add (adele_ring k) t (adele_map k a))) = &1`
  (LABEL_TAC "wpart") THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`z1:(A->complex)->complex`;
      `y1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    REWRITE_TAC[adelic_box; IN_ELIM_THM; FST; SND] THEN STRIP_TAC THEN
    MATCH_MP_TAC CBDRSF_TENT_WINDOW THEN
    CBDRSF_EXISTS_TAC
     [`n:num`; `wb:num->A`; `cf:((A->complex)->complex)->num->real`;
      `z0:(A->complex)->complex`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "add" ACCEPT_TAC; USE_THEN "sub" ACCEPT_TAC;
      USE_THEN "lat" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "dwin" (fun th ->
        USE_THEN "dtn" (fun th2 -> REWRITE_TAC[th; th2]))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?gb:rsf_adele->complex.
        !x. gb x =
            f x *
            standard_adelic_character (k:A ring)
              (ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) (adele_map k (b:A)) x))`
  (X_CHOOSE_THEN `gb:rsf_adele->complex` (LABEL_TAC "dgb")) THENL
   [EXISTS_TAC
     `\x:rsf_adele.
         (f:rsf_adele->complex) x *
         standard_adelic_character (k:A ring)
           (ring_neg (adele_ring k)
              (ring_mul (adele_ring k) (adele_map k (b:A)) x))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `b:A`] CBDRSF_CHARACTER_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "chc")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "chper")))))) THEN
  SUBGOAL_THEN
   `continuous_map (adele_topology (k:A ring),euclidean)
                   (gb:rsf_adele->complex)`
  (LABEL_TAC "gbcont") THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:rsf_adele.
         (f:rsf_adele->complex) x *
         standard_adelic_character (k:A ring)
           (ring_neg (adele_ring k)
              (ring_mul (adele_ring k) (adele_map k (b:A)) x))` THEN
    CONJ_TAC THENL
     [USE_THEN "dgb" (fun th -> REWRITE_TAC[th]);
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[ETA_AX]; USE_THEN "chc" ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x a. x IN ring_carrier(adele_ring (k:A ring)) /\ a IN ring_carrier k
          ==> (gb:rsf_adele->complex)
                (ring_add (adele_ring k) x (adele_map k a)) = gb x`
  (LABEL_TAC "gbper") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "dgb" (fun th -> REWRITE_TAC[th]) THEN
    BINOP_TAC THENL
     [USE_THEN "fper" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "chper" (MP_TAC o SPECL [`x:rsf_adele`; `a:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (adele_topology (k:A ring),euclidean)
                   (\x:rsf_adele. Cx(win x))`
  (LABEL_TAC "wcont") THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:rsf_adele.
         Cx((tn:((A->complex)->complex)->real)(FST x)) *
         (if SND x IN integral_finite_adeles(ring_of_integers (k:A ring))
          then Cx(&1) else Cx(&0))` THEN
    CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "dwin" (fun th -> REWRITE_TAC[th]) THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; COMPLEX_MUL_RID;
                      COMPLEX_MUL_RZERO];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
        SUBGOAL_THEN
         `(\x:rsf_adele. (tn:((A->complex)->complex)->real)(FST x)) =
          tn o FST`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
        REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST] THEN
        USE_THEN "tcont" ACCEPT_TAC;
        ASM_SIMP_TAC[CBDRSF_INDICATOR_SCHWARTZ_BRUHAT]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                   (restrict_measure hm (adelic_box k wb))`]
   CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `measure_integral (restrict_measure hm (adelic_box (k:A ring) wb))
                     (gb:rsf_adele->complex) = Cx(&0)`
  (LABEL_TAC "I1") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
      `measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                     (restrict_measure hm (adelic_box k wb))`;
      `gb:rsf_adele->complex`] CBDRSF_BOX_MEASURE_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SYM o CONJUNCT2) THEN
    SUBGOAL_THEN
     `measure_integral
        (measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                       (restrict_measure hm (adelic_box k wb)))
        (gb:rsf_adele->complex) = Cx(&0)`
    SUBST1_TAC THENL
     [USE_THEN "fco" (MP_TAC o SPEC `b:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      USE_THEN "dgb" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_INV_EQ_0] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable hm
      (\x:rsf_adele. (gb:rsf_adele->complex) x * Cx(win x))`
  (LABEL_TAC "gwint") THENL
   [MATCH_MP_TAC CBDRSF_CONTINUOUS_COMPACT_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC
     [`adele_topology (k:A ring)`;
      `{z | z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
            !e. e IN complex_embeddings k ==> norm(z e) <= r} CROSS
       integral_finite_adeles(ring_of_integers k)`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [USE_THEN "gbcont" (fun th -> REWRITE_TAC[th; ETA_AX]);
        USE_THEN "wcont" ACCEPT_TAC];
      REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN
      REPEAT DISJ2_TAC THEN REWRITE_TAC[COMPACT_IN_INFINITE_ADELE_BOX] THEN
      MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                   RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      USE_THEN "tsA" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC
       [`z1:(A->complex)->complex`;
        `y1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (STRIP_ASSUME_TAC o REWRITE_RULE[adele_ring; PROD_RING; IN_CROSS])
       (LABEL_TAC "out")) THEN
      USE_THEN "dwin" (fun th -> REWRITE_TAC[th; FST; SND]) THEN
      ASM_CASES_TAC
       `y1 IN integral_finite_adeles(ring_of_integers (k:A ring))` THENL
       [ALL_TAC; ASM_REWRITE_TAC[REAL_MUL_RZERO; COMPLEX_MUL_RZERO]] THEN
      SUBGOAL_THEN `(tn:((A->complex)->complex)->real) z1 = &0`
       (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; COMPLEX_MUL_RZERO]) THEN
      USE_THEN "supp0" MATCH_MP_TAC THEN
      REMOVE_THEN "out" MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `gb:rsf_adele->complex`; `win:rsf_adele->real`]
   CBDRSF_BOX_UNFOLD_WINDOW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[];
      USE_THEN "gbper" ACCEPT_TAC; USE_THEN "wpart" ACCEPT_TAC;
      USE_THEN "gwint" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "I1" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "I0") THEN
  SUBGOAL_THEN
   `?q0. !u. q0 u =
             (f:rsf_adele->complex)
               (u,ring_0(finite_adele_ring(ring_of_integers (k:A ring)))) *
             cexp(--(Cx(&2 * pi) * ii *
                     Cx(sum {i | i < n}
                         (\i. (cf:((A->complex)->complex)->num->real) u i *
                              real_of_int((m:num->int) i))))) *
             Cx(tn u)`
  (X_CHOOSE_THEN `q0:((A->complex)->complex)->complex` (LABEL_TAC "dq"))
  THENL
   [EXISTS_TAC
     `\u. (f:rsf_adele->complex)
            (u,ring_0(finite_adele_ring(ring_of_integers (k:A ring)))) *
          cexp(--(Cx(&2 * pi) * ii *
                  Cx(sum {i | i < n}
                      (\i. (cf:((A->complex)->complex)->num->real) u i *
                           real_of_int((m:num->int) i))))) *
          Cx((tn:((A->complex)->complex)->real) u)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "dq" (fun th -> REWRITE_TAC[GSYM th; ETA_AX]) THEN
  SUBGOAL_THEN
   `continuous_map (infinite_adele_topology (k:A ring),euclidean)
                   (q0:((A->complex)->complex)->complex)`
  (LABEL_TAC "qcont") THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\u. (f:rsf_adele->complex)
            (u,ring_0(finite_adele_ring(ring_of_integers (k:A ring)))) *
          cexp(--(Cx(&2 * pi) * ii *
                  Cx(sum {i | i < n}
                      (\i. (cf:((A->complex)->complex)->num->real) u i *
                           real_of_int((m:num->int) i))))) *
          Cx((tn:((A->complex)->complex)->real) u)` THEN
    CONJ_TAC THENL
     [USE_THEN "dq" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\u. (f:rsf_adele->complex)
               (u,ring_0(finite_adele_ring(ring_of_integers (k:A ring))))) =
        f o (\u. (u,ring_0(finite_adele_ring(ring_of_integers k))))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND;
                  CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
      DISJ2_TAC THEN ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; RING_0];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CBDRSF_CONTINUOUS_MAP_CEXP_PHASE THEN
        MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN
        REWRITE_TAC[FINITE_NUMSEG_LT] THEN X_GEN_TAC `i:num` THEN
        DISCH_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_RMUL THEN
        USE_THEN "cont" MATCH_ACCEPT_TAC;
        MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
        USE_THEN "tcont" (fun th -> REWRITE_TAC[th; ETA_AX])]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable mi (q0:((A->complex)->complex)->complex)`
  (LABEL_TAC "qint") THENL
   [MATCH_MP_TAC CBDRSF_CONTINUOUS_COMPACT_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC
     [`infinite_adele_topology (k:A ring)`;
      `{z | z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
            !e. e IN complex_embeddings k ==> norm(z e) <= r}`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "qcont" ACCEPT_TAC;
      REWRITE_TAC[COMPACT_IN_INFINITE_ADELE_BOX];
      USE_THEN "tsI" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
      X_GEN_TAC `z1:(A->complex)->complex` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "out")) THEN
      USE_THEN "dq" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `(tn:((A->complex)->complex)->real) z1 = &0`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
      USE_THEN "supp0" MATCH_MP_TAC THEN
      REMOVE_THEN "out" MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral nu
      (\y. if y IN integral_finite_adeles(ring_of_integers (k:A ring))
           then Cx(&1) else Cx(&0)) = Cx(&1)`
  (LABEL_TAC "nuint") THENL
   [SUBGOAL_THEN
     `(\y. if y IN integral_finite_adeles(ring_of_integers (k:A ring))
           then Cx(&1) else Cx(&0)) =
      (\y. Cx(if y IN integral_finite_adeles(ring_of_integers k)
              then &1 else &0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MEASURE_INTEGRAL_CX; CX_INJ] THEN
    MP_TAC(ISPECL
     [`nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool) measure_space`;
      `integral_finite_adeles(ring_of_integers (k:A ring))`; `&1`]
     MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPEC
       `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool) measure_space`
       MEASURE_SPACE) THEN
      DISCH_THEN(MP_TAC o SPEC
        `integral_finite_adeles(ring_of_integers (k:A ring))` o
        el 4 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ];
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "tens" (MP_TAC o SPECL
   [`q0:((A->complex)->complex)->complex`;
    `\y. if y IN integral_finite_adeles(ring_of_integers (k:A ring))
         then Cx(&1) else Cx(&0)`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "qcont" ACCEPT_TAC; USE_THEN "qint" ACCEPT_TAC;
      ASM_SIMP_TAC[CBDRSF_INDICATOR_SCHWARTZ_BRUHAT]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `measure_integral hm
      (\x:rsf_adele.
          (q0:((A->complex)->complex)->complex)(FST x) *
          (if SND x IN integral_finite_adeles(ring_of_integers (k:A ring))
           then Cx(&1) else Cx(&0))) =
    measure_integral hm (\x. (gb:rsf_adele->complex) x * Cx(win x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC APSB_INTEQ THEN
    USE_THEN "mcA" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC
     [`z1:(A->complex)->complex`;
      `y1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      REWRITE_RULE[adele_ring; PROD_RING; IN_CROSS]) THEN
    USE_THEN "dwin" (fun th -> REWRITE_TAC[th; FST; SND]) THEN
    ASM_CASES_TAC
     `y1 IN integral_finite_adeles(ring_of_integers (k:A ring))` THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; COMPLEX_MUL_RZERO; REAL_MUL_RID;
                    COMPLEX_MUL_RID] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN BINOP_TAC THENL
     [CONV_TAC SYM_CONV THEN
      USE_THEN "flev" (MP_TAC o SPECL
       [`((z1:(A->complex)->complex),
          ring_0(finite_adele_ring(ring_of_integers (k:A ring))))`;
        `y1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
        ASM_REWRITE_TAC[RING_0];
        REWRITE_TAC[adele_ring; PROD_RING] THEN
        ASM_SIMP_TAC[RING_ADD_RZERO; RING_ADD_LZERO]];
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`k:A ring`; `b:A`; `z1:(A->complex)->complex`;
        `y1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
       CBDRSF_CHARACTER_FINITE_TRIVIAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "chi" (MP_TAC o SPEC `z1:(A->complex)->complex`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]];
    ALL_TAC] THEN
  USE_THEN "I0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "nuint" (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RID]) THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ]);;
(* ========================================================================= *)
(* From the vanishing coefficients to the value at a point (z0,0): the       *)
(* integrals of CBDRSF_LEVEL_ONE_COEFF are translated to the window at 0 and *)
(* carried to the real shape ring, where SHAPE_PERIODIC_FOURIER_UNIQUE       *)
(* applies.                                                                  *)
(* ========================================================================= *)

(* A copy of MEASURE_INTEGRAL_COMPLEX_LMUL_ALL (FLT/archseedc1.ml,           *)
(* outside the needs closure of this file).                                  *)

let CBDRSF_MEASURE_INTEGRAL_COMPLEX_LMUL_ALL = prove
 (`!(m:B measure_space) (f:B->complex) c.
        measure_integral m (\x. c * f x) = c * measure_integral m f`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `measure_integrable m (f:B->complex)` THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]; ALL_TAC] THEN
  ASM_CASES_TAC `c = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~measure_integrable m (\x:B. c * (f:B->complex) x)`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `inv c:complex` o
      MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                 ETA_AX];
    ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Translation of the coefficient integrals: the window centred at z0        *)
(* becomes the window centred at 0 and the function is translated.           *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_COEFF_TRANSLATE = prove
 (`!(k:A ring) n (cf:((A->complex)->complex)->num->real) mi
    (f:rsf_adele->complex).
        haar_measure (ring_additive_group(infinite_adele_ring k))
                     (infinite_adele_topology k) mi /\
        (!z z' i. cf (ring_add (infinite_adele_ring k) z z') i =
                  cf z i + cf z' i) /\
        (!z z' i. cf (ring_sub (infinite_adele_ring k) z z') i =
                  cf z i - cf z' i) /\
        (!z0 (m:num->int).
            z0 IN ring_carrier(infinite_adele_ring k)
            ==> measure_integral mi
                  (\u. f(u,ring_0(finite_adele_ring(ring_of_integers k))) *
                       cexp(--(Cx(&2 * pi) * ii *
                               Cx(sum {i | i < n}
                                      (\i. cf u i * real_of_int(m i))))) *
                       Cx(product {i | i < n}
                           (\i. max (&0)
                                 (&1 - abs(cf (ring_sub
                                     (infinite_adele_ring k) u z0) i))))) =
                Cx(&0))
        ==> !z0 (m:num->int).
              z0 IN ring_carrier(infinite_adele_ring k)
              ==> measure_integral mi
                   (\z. f(ring_add (infinite_adele_ring k) z0 z,
                          ring_0(finite_adele_ring(ring_of_integers k))) *
                        cexp(--(Cx(&2 * pi) * ii *
                                Cx(sum {i | i < n}
                                       (\i. cf z i * real_of_int(m i))))) *
                        Cx(product {i | i < n}
                            (\i. max (&0) (&1 - abs(cf z i))))) =
                  Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "add")
   (CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "co")))) THEN
  MAP_EVERY X_GEN_TAC [`z0:(A->complex)->complex`; `m:num->int`] THEN
  DISCH_TAC THEN
  USE_THEN "co" (MP_TAC o SPECL
   [`z0:(A->complex)->complex`; `m:num->int`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`ring_additive_group(infinite_adele_ring (k:A ring))`;
      `infinite_adele_topology (k:A ring)`;
      `mi:((A->complex)->complex)measure_space`;
      rand(lhand(concl th));
      `z0:(A->complex)->complex`] CBDRSF_HAAR_INTEGRAL_TRANSLATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_ADDITIVE_GROUP]; ALL_TAC] THEN
    REWRITE_TAC[th; RING_ADDITIVE_GROUP]) THEN
  MATCH_MP_TAC(MESON[COMPLEX_MUL_RZERO]
   `!c. b = c * a ==> a = Cx(&0) ==> b = Cx(&0)`) THEN
  EXISTS_TAC
   `cexp(Cx(&2 * pi) * ii *
         Cx(sum {i | i < n}
             (\i. (cf:((A->complex)->complex)->num->real) z0 i *
                  real_of_int((m:num->int) i))))` THEN
  REWRITE_TAC[GSYM CBDRSF_MEASURE_INTEGRAL_COMPLEX_LMUL_ALL] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `z:(A->complex)->complex` THEN
  USE_THEN "sub" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "add" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[REAL_ARITH `(a + b) - a:real = b`; REAL_ADD_RDISTRIB] THEN
  SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; CX_ADD] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(u:complex) * v = t ==> x * t * y = u * x * v * y`) THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  MATCH_ACCEPT_TAC(COMPLEX_RING
   `(a:complex) * i * s0 + --(a * i * (s0 + s)) = --(a * i * s)`));;

(* ------------------------------------------------------------------------- *)
(* A function of level 1 that is periodic under k is periodic under the      *)
(* integers of k embedded in the infinite adeles alone.                      *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_LEVEL_ONE_INTEGER_TRANSLATE = prove
 (`!(k:A ring) (f:rsf_adele->complex) z a.
        number_field k /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> f(ring_add (adele_ring k) x (adele_map k b)) = f x) /\
        (!x y. x IN ring_carrier(adele_ring k) /\
               y IN integral_finite_adeles(ring_of_integers k)
               ==> f(ring_add (adele_ring k) x
                       (ring_0(infinite_adele_ring k),y)) = f x) /\
        z IN ring_carrier(infinite_adele_ring k) /\
        a IN ring_carrier(ring_of_integers k)
        ==> f(ring_add (infinite_adele_ring k) z (infinite_adele_map k a),
              ring_0(finite_adele_ring(ring_of_integers k))) =
            f(z,ring_0(finite_adele_ring(ring_of_integers k)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fper")
   (CONJUNCTS_THEN2 (LABEL_TAC "flev") STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers k,k) I (a:A) IN
    integral_finite_adeles(ring_of_integers (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`;
                   `a:A`] FINITE_ADELE_MAP_INTEGRAL) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `af = finite_adele_map (ring_of_integers k,k) I (a:A)` THEN
  SUBGOAL_THEN
   `af IN ring_carrier(finite_adele_ring(ring_of_integers (k:A ring))) /\
    ring_neg (finite_adele_ring(ring_of_integers k)) af IN
    integral_finite_adeles(ring_of_integers k) /\
    ring_neg (finite_adele_ring(ring_of_integers k)) af IN
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subring_of]) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
      MATCH_MP_TAC IN_SUBRING_NEG THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "fper" (MP_TAC o SPECL
   [`(z,ring_neg (finite_adele_ring(ring_of_integers (k:A ring))) af)
     :rsf_adele`; `a:A`]) THEN
  USE_THEN "flev" (MP_TAC o SPECL
   [`(z,ring_0(finite_adele_ring(ring_of_integers (k:A ring)))):rsf_adele`;
    `ring_neg (finite_adele_ring(ring_of_integers (k:A ring))) af`]) THEN
  REMOVE_THEN "fper" (K ALL_TAC) THEN REMOVE_THEN "flev" (K ALL_TAC) THEN
  ASM_REWRITE_TAC[adele_ring; adele_map; PROD_RING; IN_CROSS; RING_0] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_ADD_LZERO; RING_ADD_LNEG] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The value at a point (z0,0) of a function of level 1 whose translated     *)
(* coefficient integrals vanish.                                             *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_LEVEL_ONE_POINT = prove
 (`!(k:A ring) n (w:num->A) (cf:((A->complex)->complex)->num->real) mi
    (f:rsf_adele->complex) z0.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
        (!z e. z IN ring_carrier(infinite_adele_ring k) /\
               e IN complex_embeddings k
               ==> z e = vsum {i | i < n} (\i. Cx(cf z i) * e(w i))) /\
        (!z z' i. cf (ring_add (infinite_adele_ring k) z z') i =
                  cf z i + cf z' i) /\
        (!(t:num->real) z.
            (!e. e IN complex_embeddings k
                 ==> z e = vsum {i | i < n} (\i. Cx(t i) * e(w i)))
            ==> !i. i < n ==> cf z i = t i) /\
        (!i. continuous_map (infinite_adele_topology k,euclideanreal)
                            (\z. cf z i)) /\
        haar_measure (ring_additive_group(infinite_adele_ring k))
                     (infinite_adele_topology k) mi /\
        continuous_map (adele_topology k,euclidean) f /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> f(ring_add (adele_ring k) x (adele_map k b)) = f x) /\
        (!x y. x IN ring_carrier(adele_ring k) /\
               y IN integral_finite_adeles(ring_of_integers k)
               ==> f(ring_add (adele_ring k) x
                       (ring_0(infinite_adele_ring k),y)) = f x) /\
        (!z0 (m:num->int).
              z0 IN ring_carrier(infinite_adele_ring k)
              ==> measure_integral mi
                   (\z. f(ring_add (infinite_adele_ring k) z0 z,
                          ring_0(finite_adele_ring(ring_of_integers k))) *
                        cexp(--(Cx(&2 * pi) * ii *
                                Cx(sum {i | i < n}
                                       (\i. cf z i * real_of_int(m i))))) *
                        Cx(product {i | i < n}
                            (\i. max (&0) (&1 - abs(cf z i))))) =
                  Cx(&0)) /\
        z0 IN ring_carrier(infinite_adele_ring k)
        ==> f(z0,ring_0(finite_adele_ring(ring_of_integers k))) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "exp") (CONJUNCTS_THEN2 (LABEL_TAC "add")
   (CONJUNCTS_THEN2 (LABEL_TAC "uniq") (CONJUNCTS_THEN2 (LABEL_TAC "cont")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fper") (CONJUNCTS_THEN2 (LABEL_TAC "flev")
   (CONJUNCTS_THEN2 (LABEL_TAC "co") ASSUME_TAC))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN
   `!j. j < n ==> (w:num->A) j IN ring_carrier(ring_of_integers k)`
  (LABEL_TAC "wint") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k`
  (LABEL_TAC "wk") THENL
   [USE_THEN "wint" MP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace(infinite_adele_topology (k:A ring)) =
    ring_carrier(infinite_adele_ring k)`
  (LABEL_TAC "tsI") THENL
   [MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    REWRITE_TAC[topological_ring] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> infinite_adele_map k a IN ring_carrier(infinite_adele_ring k)`
  (LABEL_TAC "imc") THENL
   [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (mi:((A->complex)->complex)measure_space) =
    ring_carrier(infinite_adele_ring (k:A ring))`
  (LABEL_TAC "mcI") THENL
   [MP_TAC(ASSUME
     `haar_measure (ring_additive_group(infinite_adele_ring (k:A ring)))
                   (infinite_adele_topology k)
                   (mi:((A->complex)->complex)measure_space)`) THEN
    REWRITE_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ph:(num->real)#(num->complex)->(A->complex)->complex.
        !x. ph x = RESTRICTION (complex_embeddings (k:A ring))
                     (\e. vsum {i | i < n}
                            (\i. Cx(FST x i) * e((w:num->A) i)))`
  (X_CHOOSE_THEN
    `ph:(num->real)#(num->complex)->(A->complex)->complex`
    (LABEL_TAC "dph")) THENL
   [EXISTS_TAC
     `\x:(num->real)#(num->complex).
         RESTRICTION (complex_embeddings (k:A ring))
           (\e. vsum {i | i < n} (\i. Cx(FST x i) * e((w:num->A) i)))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ps:((A->complex)->complex)->(num->real)#(num->complex).
        !z. ps z = (RESTRICTION {i | i < n}
                      (\i. (cf:((A->complex)->complex)->num->real) z i),
                    RESTRICTION {} (\i:num. Cx(&0)))`
  (X_CHOOSE_THEN
    `ps:((A->complex)->complex)->(num->real)#(num->complex)`
    (LABEL_TAC "dps")) THENL
   [EXISTS_TAC
     `\z:(A->complex)->complex.
         (RESTRICTION {i | i < n}
            (\i. (cf:((A->complex)->complex)->num->real) z i),
          RESTRICTION {} (\i:num. Cx(&0)))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `n:num`; `w:num->A`;
    `cf:((A->complex)->complex)->num->real`;
    `ph:(num->real)#(num->complex)->(A->complex)->complex`;
    `ps:((A->complex)->complex)->(num->real)#(num->complex)`]
   CBDRSF_COORD_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; USE_THEN "wk" ACCEPT_TAC;
      USE_THEN "exp" ACCEPT_TAC; USE_THEN "add" ACCEPT_TAC;
      USE_THEN "uniq" ACCEPT_TAC; USE_THEN "cont" ACCEPT_TAC;
      USE_THEN "dph" ACCEPT_TAC; USE_THEN "dps" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "phc") (CONJUNCTS_THEN2
   (LABEL_TAC "cfph") (CONJUNCTS_THEN2 (LABEL_TAC "psc") (CONJUNCTS_THEN2
   (LABEL_TAC "phps") (CONJUNCTS_THEN2 (LABEL_TAC "psph") (CONJUNCTS_THEN2
   (LABEL_TAC "phcont") (CONJUNCTS_THEN2 (LABEL_TAC "psiso")
   (CONJUNCTS_THEN2 (LABEL_TAC "pshom") (LABEL_TAC "phper"))))))))) THEN
  SUBGOAL_THEN
   `!z v. v < n
          ==> FST((ps:((A->complex)->complex)->(num->real)#(num->complex))
                  z) v =
              (cf:((A->complex)->complex)->num->real) z v`
  (LABEL_TAC "psfst") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "dps" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[FST; RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  REMOVE_THEN "dph" (K ALL_TAC) THEN REMOVE_THEN "dps" (K ALL_TAC) THEN
  REMOVE_THEN "uniq" (K ALL_TAC) THEN REMOVE_THEN "exp" (K ALL_TAC) THEN
  ABBREV_TAC
   `mq = pushforward_measure
          (ps:((A->complex)->complex)->(num->real)#(num->complex))
          (ring_carrier(mixed_shape_ring {i:num | i < n} {}))
          (mi:((A->complex)->complex)measure_space)` THEN
  SUBGOAL_THEN
   `haar_measure (ring_additive_group(mixed_shape_ring {i:num | i < n} {}))
                 (mixed_shape_topology {i:num | i < n} {})
                 (mq:((num->real)#(num->complex))measure_space)`
  ASSUME_TAC THENL
   [EXPAND_TAC "mq" THEN
    MP_TAC(ISPECL
     [`ring_additive_group(infinite_adele_ring (k:A ring))`;
      `ring_additive_group(mixed_shape_ring {i:num | i < n} {})`;
      `infinite_adele_topology (k:A ring)`;
      `mixed_shape_topology {i:num | i < n} {}`;
      `ps:((A->complex)->complex)->(num->real)#(num->complex)`;
      `mi:((A->complex)->complex)measure_space`]
     HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; USE_THEN "psiso" ACCEPT_TAC;
      USE_THEN "pshom" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{i:num | i < n}`;
    `mq:((num->real)#(num->complex))measure_space`;
    `\x:(num->real)#(num->complex).
        (f:rsf_adele->complex)
          (ring_add (infinite_adele_ring (k:A ring)) z0
             ((ph:(num->real)#(num->complex)->(A->complex)->complex) x),
           ring_0(finite_adele_ring(ring_of_integers k)))`]
   SHAPE_PERIODIC_FOURIER_UNIQUE) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\x:(num->real)#(num->complex).
            (f:rsf_adele->complex)
              (ring_add (infinite_adele_ring (k:A ring)) z0
                 ((ph:(num->real)#(num->complex)->(A->complex)->complex)
                  x),
               ring_0(finite_adele_ring(ring_of_integers k)))) =
        f o (\x. (ring_add (infinite_adele_ring k) z0 (ph x),
                  ring_0(finite_adele_ring(ring_of_integers k))))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRED] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN
        ASM_REWRITE_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING;
                        CONTINUOUS_MAP_CONST; ETA_AX];
        ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_FINITE_ADELE_TOPOLOGY;
                     RING_0]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:(num->real)#(num->complex)`; `v:num`] THEN
      STRIP_TAC THEN
      USE_THEN "phper" (MP_TAC o SPECL
       [`x:(num->real)#(num->complex)`; `v:num`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `ring_add (infinite_adele_ring (k:A ring)) z0
          (ring_add (infinite_adele_ring k)
             ((ph:(num->real)#(num->complex)->(A->complex)->complex) x)
             (infinite_adele_map k ((w:num->A) v))) =
        ring_add (infinite_adele_ring k)
          (ring_add (infinite_adele_ring k) z0 (ph x))
          (infinite_adele_map k (w v))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_ADD_ASSOC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "imc" MATCH_MP_TAC THEN USE_THEN "wk" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC CBDRSF_LEVEL_ONE_INTEGER_TRANSLATE THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; USE_THEN "fper" ACCEPT_TAC;
        USE_THEN "flev" ACCEPT_TAC;
        MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[];
        USE_THEN "wint" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `kap:(num->real)#(num->complex)` THEN STRIP_TAC THEN
    EXPAND_TAC "mq" THEN
    W(fun (_,gl) ->
      MP_TAC(ISPECL
       [`ps:((A->complex)->complex)->(num->real)#(num->complex)`;
        `ring_carrier(mixed_shape_ring {i:num | i < n} {})`;
        `mi:((A->complex)->complex)measure_space`;
        rand(lhand gl)] MEASURE_INTEGRAL_PUSHFORWARD)) THEN
    ANTS_TAC THENL
     [USE_THEN "psc" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[o_DEF] THEN
    USE_THEN "co" (MP_TAC o SPECL
     [`z0:(A->complex)->complex`;
      `\i:num. int_of_real(FST (kap:(num->real)#(num->complex)) i)`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    MATCH_MP_TAC APSB_INTEQ THEN
    USE_THEN "mcI" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
    USE_THEN "phps" (MP_TAC o SPEC `z:(A->complex)->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(MESON[]
     `s = s' /\ p = p'
      ==> a * cexp(--(c * ii * Cx s)) * Cx p =
          a * cexp(--(c * ii * Cx s')) * Cx p'`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "psfst" (fun th -> ASM_SIMP_TAC[th; REAL_OF_INT_OF_REAL]);
      MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "psfst" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:(num->real)#(num->complex)->(A->complex)->complex)
      (ring_0(mixed_shape_ring {i:num | i < n} {})) =
    ring_0(infinite_adele_ring (k:A ring))`
  SUBST1_TAC THENL
   [USE_THEN "psiso" (MP_TAC o CONJUNCT1 o
      REWRITE_RULE[GROUP_ISOMORPHISM]) THEN
    REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
    USE_THEN "phps" MATCH_MP_TAC THEN REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO]);;
(* ========================================================================= *)
(* A neighbourhood of 0 in the finite adeles contains a multiple d O^ of the *)
(* integral finite adeles, d a nonzero element of the Dedekind domain.       *)
(* Top-level copies of the local lemmas LCS_COMMON_NONZERO,                  *)
(* LCS_ADIC_MAP_IN_POW, LCS_COMPONENT and LCS_SMALL_BOX of                   *)
(* FLT/adelicpoisson.ml (inside the proof of                                 *)
(* FINITE_ADELE_LOCALLY_CONSTANT_COSET_SUM), which cannot be used by name;   *)
(* two bound variables renamed.                                              *)
(* ========================================================================= *)

let CBDRSF_COMMON_NONZERO = prove
 (`!(r:A ring) (sq:(A->bool)->bool).
     integral_domain r /\ FINITE sq /\
     (!P. P IN sq ==> ring_ideal r P /\ ~(P = {ring_0 r}))
     ==> ?gq. gq IN ring_carrier r /\ ~(gq = ring_0 r) /\
              !P. P IN sq ==> gq IN P`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN EXISTS_TAC `ring_1 r:A` THEN
    ASM_MESON_TAC[RING_1; integral_domain];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `s:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `gq:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?a:A. a IN p /\ ~(a = ring_0 r)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = {ring_0 r:A})` THEN
    REWRITE_TAC[EXTENSION; IN_SING] THEN ASM_MESON_TAC[IN_RING_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_ideal; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul r (gq:A) a` THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; IN_RING_IDEAL_LMUL;
               IN_RING_IDEAL_RMUL]);;

let CBDRSF_ADIC_MAP_IN_POW = prove
 (`!(r:A ring) j n a.
        noetherian_ring r /\ ring_ideal r j /\ a IN ring_carrier r
        ==> (adic_completion_ring_map r j a IN
             ideal_pow (adic_completion_ring r j)
              (ideal_generated (adic_completion_ring r j)
                (IMAGE (adic_completion_ring_map r j) j)) n <=>
             a IN ideal_pow r j n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IDEAL_POW_ADIC_COMPLETION_RING] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `adic_completion_ring_map r j (a:A) IN
    ring_carrier(adic_completion_ring r j)`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP];
    ALL_TAC] THEN
  REWRITE_TAC[adic_completion_ring_map] THEN
  MATCH_MP_TAC RING_COSET_EQ_IDEAL THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]);;

let CBDRSF_ADELE_MAP_COMPONENT = prove
 (`!(r:A ring) (k:B ring) (h:A->B) d z P.
     dedekind_domain r /\ field_of_fractions (r,k) h /\ d IN ring_carrier r /\
     prime_ideal r P /\ ~(P = {ring_0 r})
     ==> ring_mul (finite_adele_ring r) (finite_adele_map (r,k) h (h d)) z P =
         ring_mul (fraction_ring(adic_completion_ring r P))
          (ring_fractionate (adic_completion_ring r P)
            {a | ring_regular (adic_completion_ring r P) a}
            (adic_completion_ring_map r P d))
          (z P)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FINITE_ADELE_RING; finite_adele_map; RESTRICTION; IN_ELIM_THM]
      THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_SIMP_TAC[]);;

let CBDRSF_SMALL_BOX = prove
 (`!(r:A ring) (k:B ring) (h:A->B) u.
     dedekind_domain r /\ field_of_fractions (r,k) h /\
     open_in (finite_adele_topology r) u /\ ring_0(finite_adele_ring r) IN u
     ==> ?d. d IN ring_carrier r /\ ~(d = ring_0 r) /\
             IMAGE (ring_mul (finite_adele_ring r)
                     (finite_adele_map (r,k) h (h d)))
                   (integral_finite_adeles r) SUBSET u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_NOETHERIAN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`r:A ring`;
    `u:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
    OPEN_IN_FINITE_ADELE_TOPOLOGY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_0(finite_adele_ring(r:A ring))`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
   `v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!P. prime_ideal r P /\ ~(P = {ring_0 r})
        ==> ring_0(fraction_ring(adic_completion_ring r P)) IN
            (v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_0(finite_adele_ring(r:A ring)) IN
      cartesian_product {P | prime_ideal r P /\ ~(P = {ring_0 r})}
       (v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool)` THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; FINITE_ADELE_RING;
                RESTRICTION] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n. !P. prime_ideal r P /\ ~(P = {ring_0 r})
        ==> !N z. n P <= N /\
                  z IN ring_carrier(fraction_ring(adic_completion_ring r P))
                      /\
                  ring_sub (fraction_ring(adic_completion_ring r P))
                   (ring_0(fraction_ring(adic_completion_ring r P))) z IN
                  IMAGE (ring_fractionate (adic_completion_ring r P)
                          {a | ring_regular (adic_completion_ring r P) a})
                        (ideal_pow (adic_completion_ring r P)
                          (ideal_generated (adic_completion_ring r P)
                            (IMAGE (adic_completion_ring_map r P) P)) N)
                  ==> z IN
                      (v:(A->bool)->((num->A->bool)#
                          (num->A->bool)->bool)->bool)
                      P`
  (X_CHOOSE_THEN `n:(A->bool)->num` (LABEL_TAC "nb")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:(A->bool)->num`;
   `{P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
         ~((v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P =
           IMAGE (ring_fractionate (adic_completion_ring r P)
                   {a | ring_regular (adic_completion_ring r P) a})
                 (ring_carrier(adic_completion_ring r P)))}`]
   UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(ISPECL [`r:A ring`;
   `{P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
         ~((v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P =
           IMAGE (ring_fractionate (adic_completion_ring r P)
                   {a | ring_regular (adic_completion_ring r P) a})
                 (ring_carrier(adic_completion_ring r P)))}`]
   CBDRSF_COMMON_NONZERO) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; PRIME_IMP_RING_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `gq:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_pow r (gq:A) N` THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
   (SET_RULE `(s:C->bool) SUBSET u ==> !x. x IN s ==> x IN u`)) THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN CONJ_TAC THENL
   [SIMP_TAC[FINITE_ADELE_RING; EXTENSIONAL; IN_ELIM_THM; RESTRICTION];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CBDRSF_ADELE_MAP_COMPONENT; RING_POW] THEN
  UNDISCH_TAC `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
               integral_finite_adeles r` THEN
  REWRITE_TAC[integral_finite_adeles; cartesian_product; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->A->bool` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_ideal r (P:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `adic_completion_ring_map r P (ring_pow r (gq:A) N) IN
                ring_carrier(adic_completion_ring r P)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
    RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)])
      THEN
  ASM_CASES_TAC
   `(v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P =
    IMAGE (ring_fractionate (adic_completion_ring r P)
            {a | ring_regular (adic_completion_ring r P) a})
          (ring_carrier(adic_completion_ring r P))` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  USE_THEN "nb" (MP_TAC o SPEC `P:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `N:num` THEN
  SUBGOAL_THEN
   `ring_mul (adic_completion_ring r P)
     (adic_completion_ring_map r P (ring_pow r (gq:A) N)) w IN
    ideal_pow (adic_completion_ring r P)
     (ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) P)) N`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; CBDRSF_ADIC_MAP_IN_POW; RING_POW] THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_fractionate (adic_completion_ring r P)
     {a | ring_regular (adic_completion_ring r P) a}
     (ring_mul (adic_completion_ring r P)
       (adic_completion_ring_map r P (ring_pow r (gq:A) N)) w) IN
    ring_carrier(fraction_ring(adic_completion_ring r P))`
  ASSUME_TAC THENL
   [REWRITE_TAC[fraction_ring] THEN MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER
       THEN
    ASM_SIMP_TAC[RING_MULTSYS_REGULAR; RING_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_LZERO] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_NEG th); RING_MUL]) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_NEG; RING_IDEAL_IDEAL_POW]);;
(* ========================================================================= *)
(* Uniqueness of the Fourier coefficients on the adelic quotient: first for  *)
(* functions of level 1 (invariant under the integral finite adeles), then   *)
(* for every finite level by scaling with a nonzero integer d of k.          *)
(* ========================================================================= *)

let CBDRSF_LEVEL_ONE_UNIQUE = prove
 (`!(k:A ring) hm wb (f:rsf_adele->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) f /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> f(ring_add (adele_ring k) x (adele_map k b)) = f x) /\
        (!x y. x IN ring_carrier(adele_ring k) /\
               y IN integral_finite_adeles(ring_of_integers k)
               ==> f(ring_add (adele_ring k) x
                       (ring_0(infinite_adele_ring k),y)) = f x) /\
        (!b. b IN ring_carrier k
             ==> measure_integral
                  (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                 (restrict_measure hm (adelic_box k wb)))
                  (\x. f x *
                       standard_adelic_character k
                        (ring_neg (adele_ring k)
                          (ring_mul (adele_ring k) (adele_map k b) x))) =
                 Cx(&0))
        ==> !x. x IN ring_carrier(adele_ring k) ==> f x = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fper") (CONJUNCTS_THEN2 (LABEL_TAC "flev")
     (LABEL_TAC "fco"))))))) THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `wb:num->A`] CBDRSF_DUAL_BASIS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dual"))) THEN
  SUBGOAL_THEN
   `?cf:((A->complex)->complex)->num->real.
        !z i. cf z i = sum (complex_embeddings (k:A ring))
                           (\e. Re(z e * e((v:num->A) i)))`
  (X_CHOOSE_THEN `cf:((A->complex)->complex)->num->real`
    (LABEL_TAC "def")) THENL
   [EXISTS_TAC
     `\(z:(A->complex)->complex) (i:num).
         sum (complex_embeddings (k:A ring))
             (\e. Re(z e * e((v:num->A) i)))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `n:num`; `wb:num->A`; `v:num->A`;
    `cf:((A->complex)->complex)->num->real`] CBDRSF_COORD_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "exp") (CONJUNCTS_THEN2
   (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
     (LABEL_TAC "uniq") (CONJUNCTS_THEN2 (LABEL_TAC "lat")
       (LABEL_TAC "cont")))))) THEN
  MP_TAC(ISPEC `k:A ring` INFINITE_ADELE_RING_HAAR) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `mi:((A->complex)->complex)measure_space`) THEN
  MP_TAC(ISPEC `k:A ring` FINITE_ADELE_RING_HAAR) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`
   STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`;
    `mi:((A->complex)->complex)measure_space`;
    `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`]
   CBDRSF_TENSOR_INTEGRAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tens"))) THEN
  SUBGOAL_THEN
   `!z0. z0 IN ring_carrier(infinite_adele_ring (k:A ring))
         ==> (f:rsf_adele->complex)
               (z0,ring_0(finite_adele_ring(ring_of_integers k))) = Cx(&0)`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `z0:(A->complex)->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDRSF_LEVEL_ONE_POINT THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `wb:num->A`; `cf:((A->complex)->complex)->num->real`;
      `mi:((A->complex)->complex)measure_space`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC CBDRSF_COEFF_TRANSLATE THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MAP_EVERY X_GEN_TAC [`z1:(A->complex)->complex`; `m:num->int`] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC CBDRSF_LEVEL_ONE_COEFF THEN
    MAP_EVERY EXISTS_TAC
     [`hm:rsf_adele measure_space`; `wb:num->A`; `v:num->A`;
      `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
      `c:real`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
   ["exp"; "add"; "sub"; "uniq"; "lat"; "cont"; "dual"; "def"; "tens";
    "fco"] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`z1:(A->complex)->complex`;
    `y1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`; `(z1,y1):rsf_adele`]
    ADELIC_BOX_UNIQUE_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [adelic_box]) THEN
  REWRITE_TAC[IN_ELIM_THM; adele_ring; adele_map; PROD_RING; FST; SND] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `z1 IN ring_carrier(infinite_adele_ring (k:A ring)) /\
    y1 IN ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(z1,y1) IN ring_carrier(adele_ring (k:A ring))` THEN
    REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS];
    ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `infinite_adele_map k (b:A) IN ring_carrier(infinite_adele_ring k) /\
    finite_adele_map (ring_of_integers k,k) I b IN
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (finite_adele_ring(ring_of_integers k)) y1
      (finite_adele_map (ring_of_integers k,k) I (b:A)) IN
    integral_finite_adeles(ring_of_integers k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_add (finite_adele_ring(ring_of_integers k)) y1
        (finite_adele_map (ring_of_integers k,k) I (b:A)) =
      ring_add (finite_adele_ring(ring_of_integers k))
        (finite_adele_map (ring_of_integers k,k) I b) y1`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "fper" (MP_TAC o SPECL [`(z1,y1):rsf_adele`; `b:A`]) THEN
  USE_THEN "flev" (MP_TAC o SPECL
   [`(ring_add (infinite_adele_ring k) z1 (infinite_adele_map k (b:A)),
      ring_0(finite_adele_ring(ring_of_integers k))):rsf_adele`;
    `ring_add (finite_adele_ring(ring_of_integers k)) y1
       (finite_adele_map (ring_of_integers k,k) I (b:A))`]) THEN
  USE_THEN "pt" (MP_TAC o SPEC
   `ring_add (infinite_adele_ring k) z1 (infinite_adele_map k (b:A))`) THEN
  REMOVE_THEN "fper" (K ALL_TAC) THEN REMOVE_THEN "flev" (K ALL_TAC) THEN
  REMOVE_THEN "pt" (K ALL_TAC) THEN
  ASM_REWRITE_TAC[adele_ring; adele_map; PROD_RING; IN_CROSS; RING_0] THEN
  ASM_SIMP_TAC[RING_ADD; RING_ADD_RZERO; RING_ADD_LZERO] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Scaling by a nonzero element d of k: x |-> f(d x) is continuous and       *)
(* periodic with f, and its coefficient at b is that of f at b / d.          *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_SCALE_FACTS = prove
 (`!(k:A ring) hm wb (f:rsf_adele->complex) d.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) f /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> f(ring_add (adele_ring k) x (adele_map k b)) = f x) /\
        d IN ring_carrier k /\ ~(d = ring_0 k)
        ==> continuous_map (adele_topology k,euclidean)
              (\x. f(ring_mul (adele_ring k) (adele_map k d) x)) /\
            (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
                   ==> f(ring_mul (adele_ring k) (adele_map k d)
                          (ring_add (adele_ring k) x (adele_map k b))) =
                       f(ring_mul (adele_ring k) (adele_map k d) x)) /\
            (!b. b IN ring_carrier k
                 ==> measure_integral
                      (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                     (restrict_measure hm (adelic_box k wb)))
                      (\x. f(ring_mul (adele_ring k) (adele_map k d) x) *
                           standard_adelic_character k
                            (ring_neg (adele_ring k)
                              (ring_mul (adele_ring k) (adele_map k b) x))) =
                     measure_integral
                      (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                     (restrict_measure hm (adelic_box k wb)))
                      (\x. f x *
                           standard_adelic_character k
                            (ring_neg (adele_ring k)
                              (ring_mul (adele_ring k)
                                 (adele_map k (ring_div k b d)) x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fper") STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(LABEL_TAC "tsA" o MATCH_MP TOPSPACE_ADELE_TOPOLOGY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `adele_map k (d:A) IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x:rsf_adele. (f:rsf_adele->complex)
          (ring_mul (adele_ring (k:A ring)) (adele_map k d) x)) =
      f o (\x. ring_mul (adele_ring k) (adele_map k d) x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID];
    MAP_EVERY X_GEN_TAC [`x:rsf_adele`; `b:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring (k:A ring)) (adele_map k d)
        (ring_add (adele_ring k) x (adele_map k b)) =
      ring_add (adele_ring k)
        (ring_mul (adele_ring k) (adele_map k d) x)
        (adele_map k (ring_mul k d b))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[RING_ADD_LDISTRIB; APSB_ADELE_MAP_CARRIER;
                     MATCH_MP RING_HOMOMORPHISM_MUL th]);
      ALL_TAC] THEN
    USE_THEN "fper" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `\x:rsf_adele. (f:rsf_adele->complex) x *
         standard_adelic_character k
          (ring_neg (adele_ring k)
            (ring_mul (adele_ring k) (adele_map k (ring_div k b d)) x))`;
    `d:A`] ADELIC_BOX_COND_INTEGRAL_MUL_ADELE_MAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MAP_EVERY X_GEN_TAC [`q:A`; `x:rsf_adele`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_add (adele_ring (k:A ring)) (adele_map k q) x =
      ring_add (adele_ring k) x (adele_map k q)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_div k (b:A) d`]
      CBDRSF_CHARACTER_FACTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:rsf_adele`; `q:A`] o last o CONJUNCTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "fper" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC
   `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                      (restrict_measure hm (adelic_box k wb))` THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC APSB_INTEQ THEN
  X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:rsf_adele) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL [CBDRSF_IN_TAC; ALL_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (adele_map k (ring_div k (b:A) d))
      (ring_mul (adele_ring k) (adele_map k d) x) =
    ring_mul (adele_ring k)
      (adele_map k (ring_mul k (ring_div k b d) d)) x`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[RING_MUL_ASSOC; APSB_ADELE_MAP_CARRIER; RING_DIV;
                   MATCH_MP RING_HOMOMORPHISM_MUL th]);
    ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness at finite level.                                               *)
(* ------------------------------------------------------------------------- *)

let ADELIC_BOX_FOURIER_UNIQUE_FINITE_LEVEL = prove
 (`!(k:A ring) hm wb (f:rsf_adele->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) f /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> f(ring_add (adele_ring k) x (adele_map k b)) = f x) /\
        (?v. open_in (finite_adele_topology (ring_of_integers k)) v /\
             ring_0(finite_adele_ring(ring_of_integers k)) IN v /\
             !x y. x IN ring_carrier(adele_ring k) /\ y IN v
                   ==> f(ring_add (adele_ring k) x
                           (ring_0(infinite_adele_ring k),y)) = f x) /\
        (!b. b IN ring_carrier k
             ==> measure_integral
                  (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                 (restrict_measure hm (adelic_box k wb)))
                  (\x. f x *
                       standard_adelic_character k
                        (ring_neg (adele_ring k)
                          (ring_mul (adele_ring k) (adele_map k b) x))) =
                 Cx(&0))
        ==> !x. x IN ring_carrier(adele_ring k) ==> f x = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fper") (CONJUNCTS_THEN2
     (X_CHOOSE_THEN
       `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "flev"))))
     (LABEL_TAC "fco"))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`;
    `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
   CBDRSF_SMALL_BOX) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[I_THM; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dbox")))) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `adele_map k (d:A) IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `f:rsf_adele->complex`; `d:A`] CBDRSF_SCALE_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sper") (LABEL_TAC "sco"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `\x:rsf_adele. (f:rsf_adele->complex)
        (ring_mul (adele_ring (k:A ring)) (adele_map k d) x)`]
   CBDRSF_LEVEL_ONE_UNIQUE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MAP_EVERY X_GEN_TAC
       [`x:rsf_adele`;
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_mul (adele_ring (k:A ring)) (adele_map k d)
          (ring_add (adele_ring k) x (ring_0(infinite_adele_ring k),y)) =
        ring_add (adele_ring k)
          (ring_mul (adele_ring k) (adele_map k d) x)
          (ring_0(infinite_adele_ring k),
           ring_mul (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I d) y)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `(ring_0(infinite_adele_ring (k:A ring)),y) IN
          ring_carrier(adele_ring k)`
        ASSUME_TAC THENL
         [REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
          MP_TAC(ISPEC `ring_of_integers (k:A ring)`
            INTEGRAL_FINITE_ADELES_SUBRING) THEN
          REWRITE_TAC[subring_of; SUBSET] THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[RING_ADD_LDISTRIB] THEN AP_TERM_TAC THEN
        REWRITE_TAC[adele_ring; adele_map; PROD_RING; PAIR_EQ] THEN
        MATCH_MP_TAC RING_MUL_RZERO THEN
        MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "flev" MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL];
        USE_THEN "dbox" (MATCH_MP_TAC o
          REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
        FIRST_ASSUM ACCEPT_TAC];
      X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      USE_THEN "sco" (MP_TAC o SPEC `b:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "fco" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_DIV]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "van") THEN
  X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN
  USE_THEN "van" (MP_TAC o SPEC
   `ring_mul (adele_ring (k:A ring)) (adele_map k (ring_inv k d)) x`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER; RING_INV]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[RING_MUL_ASSOC; APSB_ADELE_MAP_CARRIER; RING_INV;
                 GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                 FIELD_MUL_RINV; RING_MUL_LID;
                 MATCH_MP RING_HOMOMORPHISM_1 th]));;
(* ========================================================================= *)
(* The normalized integral over the box of a continuous k-periodic function  *)
(* is invariant under translation by any adele: the translate of the         *)
(* indicator of the box is again a window whose k-translates add up to 1.    *)
(* ========================================================================= *)

let CBDRSF_HAAR_INTEGRABLE_TRANSLATE = prove
 (`!(G:B group) top (m:B measure_space) (q:B->complex) a.
        haar_measure G top m /\ a IN group_carrier G
        ==> (measure_integrable m (\x. q(group_mul G a x)) <=>
             measure_integrable m q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `a:B`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`group_mul (G:B group) a`; `group_carrier (G:B group)`;
                 `m:B measure_space`; `q:B->complex`]
    MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let CBDRSF_RING_ALG_3 = prove
 (`!(r:B ring) t a u.
        t IN ring_carrier r /\ a IN ring_carrier r /\ u IN ring_carrier r
        ==> ring_sub r (ring_add r t a) u = ring_add r a (ring_sub r t u)`,
  RING_TAC);;

let CBDRSF_RING_ALG_4 = prove
 (`!(r:B ring) x u.
        x IN ring_carrier r /\ u IN ring_carrier r
        ==> ring_sub r (ring_add r u x) u = x`,
  RING_TAC);;

let CBDRSF_BOX_TRANSLATE_WINDOW = prove
 (`!(k:A ring) wb (u0:rsf_adele) t.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        u0 IN ring_carrier(adele_ring k) /\ t IN ring_carrier(adele_ring k)
        ==> FINITE {a | a IN ring_carrier k /\
                        ~((if ring_sub (adele_ring k)
                                (ring_add (adele_ring k) t (adele_map k a))
                                u0 IN adelic_box k wb
                           then &1 else &0) = &0)} /\
            sum {a | a IN ring_carrier k /\
                     ~((if ring_sub (adele_ring k)
                             (ring_add (adele_ring k) t (adele_map k a))
                             u0 IN adelic_box k wb
                        then &1 else &0) = &0)}
                (\a. if ring_sub (adele_ring k)
                          (ring_add (adele_ring k) t (adele_map k a))
                          u0 IN adelic_box k wb
                     then &1 else &0) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`;
                 `ring_sub (adele_ring (k:A ring)) t u0`]
    ADELIC_BOX_UNIQUE_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC)
   (LABEL_TAC "uq")) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> ring_sub (adele_ring k)
              (ring_add (adele_ring k) t (adele_map k a)) u0 =
            ring_add (adele_ring k) (adele_map k (a:A))
              (ring_sub (adele_ring k) t u0)`
  (LABEL_TAC "alg") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDRSF_RING_ALG_3 THEN
    ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier k /\
         ~((if ring_sub (adele_ring k)
                 (ring_add (adele_ring k) t (adele_map k a))
                 u0 IN adelic_box k wb
            then &1 else &0) = &0)} = {a0:A}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `a:A` THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier k` THENL
     [USE_THEN "alg" (MP_TAC o SPEC `a:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_CASES_TAC
       `ring_add (adele_ring k) (adele_map k (a:A))
          (ring_sub (adele_ring k) t u0) IN adelic_box k wb` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_SING; SUM_SING] THEN
  USE_THEN "alg" (MP_TAC o SPEC `a0:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let CBDRSF_BOX_INTEGRAL_TRANSLATE = prove
 (`!(k:A ring) hm wb (q:rsf_adele->complex) u0.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) q /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> q(ring_add (adele_ring k) x (adele_map k b)) = q x) /\
        u0 IN ring_carrier(adele_ring k)
        ==> measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\x. q(ring_add (adele_ring k) x u0)) =
            measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb))) q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "per") ASSUME_TAC))))) THEN
  ABBREV_TAC
   `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                      (restrict_measure hm (adelic_box k wb))` THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "tsA" o MATCH_MP TOPSPACE_ADELE_TOPOLOGY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  SUBGOAL_THEN
   `measure_carrier (hm:rsf_adele measure_space) =
    ring_carrier(adele_ring (k:A ring))`
  (LABEL_TAC "mcA") THENL
   [MP_TAC(ASSUME
     `haar_measure (ring_additive_group(adele_ring (k:A ring)))
                   (adele_topology k) (hm:rsf_adele measure_space)`) THEN
    REWRITE_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (adele_topology (k:A ring),euclidean)
      (\x:rsf_adele. (q:rsf_adele->complex)
                       (ring_add (adele_ring k) x u0))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\x:rsf_adele. (q:rsf_adele->complex)
          (ring_add (adele_ring (k:A ring)) x u0)) =
      q o (\x. ring_add (adele_ring k) x u0)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `n:rsf_adele measure_space`;
    `\x:rsf_adele. (q:rsf_adele->complex)
                     (ring_add (adele_ring (k:A ring)) x u0)`]
   CBDRSF_BOX_INTEGRABLE_CONTINUOUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `n:rsf_adele measure_space`;
    `\x:rsf_adele. (q:rsf_adele->complex)
                     (ring_add (adele_ring (k:A ring)) x u0)`]
   CBDRSF_BOX_MEASURE_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `n:rsf_adele measure_space`; `q:rsf_adele->complex`]
   CBDRSF_BOX_MEASURE_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `measure_integrable hm
      (\x:rsf_adele. (q:rsf_adele->complex) x *
           Cx(if ring_sub (adele_ring (k:A ring)) x u0 IN adelic_box k wb
              then &1 else &0)) /\
    measure_integral hm
      (\x. q x * Cx(if ring_sub (adele_ring k) x u0 IN adelic_box k wb
                    then &1 else &0)) =
    measure_integral (restrict_measure hm (adelic_box k wb))
      (\x. q(ring_add (adele_ring k) x u0))`
  STRIP_ASSUME_TAC THENL
   [W(fun (_,gl) ->
      let wfn = rand(lhand gl) in
      MP_TAC(ISPECL
       [`ring_additive_group(adele_ring (k:A ring))`;
        `adele_topology (k:A ring)`; `hm:rsf_adele measure_space`;
        wfn; `u0:rsf_adele`] CBDRSF_HAAR_INTEGRABLE_TRANSLATE) THEN
      MP_TAC(ISPECL
       [`ring_additive_group(adele_ring (k:A ring))`;
        `adele_topology (k:A ring)`; `hm:rsf_adele measure_space`;
        wfn; `u0:rsf_adele`] CBDRSF_HAAR_INTEGRAL_TRANSLATE)) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    W(fun (_,gl) ->
      MP_TAC(ISPECL
       [`hm:rsf_adele measure_space`;
        `\x:rsf_adele.
            if x IN adelic_box (k:A ring) wb
            then (q:rsf_adele->complex)(ring_add (adele_ring k) x u0)
            else vec 0`;
        rand(lhand gl)] MEASURE_INTEGRAL_EQ_ON)) THEN
    ANTS_TAC THENL
     [USE_THEN "mcA" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:rsf_adele`; `u0:rsf_adele`]
        CBDRSF_RING_ALG_4) THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `u0:rsf_adele`; `x:rsf_adele`]
        RING_ADD_SYM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL
     [`hm:rsf_adele measure_space`; `adelic_box (k:A ring) wb`;
      `\x:rsf_adele. (q:rsf_adele->complex)
                       (ring_add (adele_ring (k:A ring)) x u0)`]
     CBDRSF_MEASURE_INTEGRAL_RESTRICT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(rand(concl th)) &&
    is_abs(rand(rand(concl th))) &&
    fst(dest_const(fst(strip_comb(lhand(concl th))))) =
    "measure_integral")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `q:rsf_adele->complex`;
    `\x:rsf_adele. if ring_sub (adele_ring (k:A ring)) x u0 IN
                      adelic_box k wb then &1 else &0`]
   CBDRSF_BOX_UNFOLD_WINDOW) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `t:rsf_adele` THEN DISCH_TAC THEN
  MATCH_MP_TAC CBDRSF_BOX_TRANSLATE_WINDOW THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  FIRST_ASSUM ACCEPT_TAC);;
(* ========================================================================= *)
(* The Fourier series of a continuous k-periodic function of finite level    *)
(* with summable coefficients converges to the function.                     *)
(* ========================================================================= *)

(* A function that is uniformly approximated by continuous functions is      *)
(* continuous.                                                               *)

let CONTINUOUS_MAP_UNIFORM_APPROXIMATION = prove
 (`!(top:A topology) (f:A->real^N).
        (!e. &0 < e
             ==> ?h. continuous_map (top,euclidean) h /\
                     !x. x IN topspace top ==> dist(h x,f x) < e)
        ==> continuous_map (top,euclidean) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
  REWRITE_TAC[IN_MBALL; EUCLIDEAN_METRIC; IN_UNIV] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r / &3`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A->real^N`
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "ap"))) THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
  REWRITE_TAC[IN_MBALL; EUCLIDEAN_METRIC; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `r / &3`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "nb"))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:A) IN topspace top` ASSUME_TAC THENL
   [ASM_MESON_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
  REMOVE_THEN "ap" (fun th ->
    MP_TAC(SPEC `x:A` th) THEN MP_TAC(SPEC `y:A` th)) THEN
  REMOVE_THEN "nb" (MP_TAC o SPEC `y:A`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of a function that is invariant under translation by y0  *)
(* vanish unless the character is trivial at y0.                             *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_UNIT_ALG = prove
 (`!c e e'. e' * c = c /\ e' = cnj e /\ norm e = &1 ==> c * e = c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `cnj e * e = Cx(&1)` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_CNJ] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_RING]);;

let CBDRSF_COEFF_INVARIANT = prove
 (`!(k:A ring) hm wb (f:rsf_adele->complex) b y0.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) f /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> f(ring_add (adele_ring k) x (adele_map k b)) = f x) /\
        b IN ring_carrier k /\ y0 IN ring_carrier(adele_ring k) /\
        (!x. x IN ring_carrier(adele_ring k)
             ==> f(ring_add (adele_ring k) x y0) = f x)
        ==> measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\x. f x *
                  standard_adelic_character k
                   (ring_neg (adele_ring k)
                     (ring_mul (adele_ring k) (adele_map k b) x))) *
            standard_adelic_character k
              (ring_mul (adele_ring k) (adele_map k b) y0) =
            measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\x. f x *
                  standard_adelic_character k
                   (ring_neg (adele_ring k)
                     (ring_mul (adele_ring k) (adele_map k b) x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fper") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "finv")))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] CBDRSF_CHARACTER_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cn")
   (CONJUNCTS_THEN2 (LABEL_TAC "cj") (CONJUNCTS_THEN2 (LABEL_TAC "nm")
   (CONJUNCTS_THEN2 (LABEL_TAC "ad") (LABEL_TAC "pe")))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `\x:rsf_adele. (f:rsf_adele->complex) x *
        standard_adelic_character k
          (ring_neg (adele_ring k)
            (ring_mul (adele_ring k) (adele_map k (b:A)) x))`;
    `y0:rsf_adele`] CBDRSF_BOX_INTEGRAL_TRANSLATE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN REWRITE_TAC[ETA_AX] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "cn" ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`x:rsf_adele`; `c:A`] THEN STRIP_TAC THEN
      USE_THEN "pe" (MP_TAC o SPECL [`x:rsf_adele`; `c:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "fper" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral
     (measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                    (restrict_measure hm (adelic_box k wb)))
     (\x. (f:rsf_adele->complex)(ring_add (adele_ring k) x y0) *
          standard_adelic_character k
           (ring_neg (adele_ring k)
             (ring_mul (adele_ring k) (adele_map k b)
                (ring_add (adele_ring k) x y0)))) =
    standard_adelic_character k
     (ring_neg (adele_ring k)
       (ring_mul (adele_ring k) (adele_map k b) y0)) *
    measure_integral
     (measure_scale (inv(measure_value hm (adelic_box k wb)))
                    (restrict_measure hm (adelic_box k wb)))
     (\x. f x *
          standard_adelic_character k
           (ring_neg (adele_ring k)
             (ring_mul (adele_ring k) (adele_map k b) x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CBDRSF_MEASURE_INTEGRAL_COMPLEX_LMUL_ALL] THEN
    ABBREV_TAC
     `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                        (restrict_measure hm (adelic_box k wb))` THEN
    MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                   `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC APSB_INTEQ THEN
    X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:rsf_adele) IN ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL [CBDRSF_IN_TAC; ALL_TAC] THEN
    USE_THEN "finv" (MP_TAC o SPEC `x:rsf_adele`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ad" (MP_TAC o SPECL [`x:rsf_adele`; `y0:rsf_adele`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC CBDRSF_UNIT_ALG THEN
  EXISTS_TAC
   `standard_adelic_character k
     (ring_neg (adele_ring k)
       (ring_mul (adele_ring k) (adele_map k (b:A)) y0))` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "cj" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "nm" (MP_TAC o SPEC `y0:rsf_adele`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of a finite combination of characters.                   *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_DIST_ZERO = prove
 (`!a b:real^N. (!e. &0 < e ==> dist(a,b) < e) ==> a = b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM DIST_EQ_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `dist(a:real^N,b)`) THEN
  MP_TAC(ISPECL [`a:real^N`; `b:real^N`] DIST_POS_LE) THEN REAL_ARITH_TAC);;

let CBDRSF_POLY_COEFF = prove
 (`!(k:A ring) hm wb (c:A->complex) u b0.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        FINITE u /\ u SUBSET ring_carrier k /\ b0 IN ring_carrier k
        ==> measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\x. vsum u
                   (\b. c b *
                        standard_adelic_character k
                         (ring_mul (adele_ring k) (adele_map k b) x)) *
                  standard_adelic_character k
                   (ring_neg (adele_ring k)
                     (ring_mul (adele_ring k) (adele_map k b0) x))) =
            if b0 IN u then c b0 else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `b0:A`] CBDRSF_CHARACTER_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cn")
   (CONJUNCTS_THEN2 (LABEL_TAC "cj") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `!b. b IN u
        ==> continuous_map (adele_topology (k:A ring),euclidean)
              (\x:rsf_adele.
                   (c:A->complex) b *
                   standard_adelic_character k
                    (ring_mul (adele_ring k) (adele_map k b) x) *
                   standard_adelic_character k
                    (ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) (adele_map k b0) x)))`
  (LABEL_TAC "tc") THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "cn" ACCEPT_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `b:A`] CBDRSF_CHARACTER_FACTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`]
    ADELIC_BOX_CHARACTER_ORTHOGONAL) THEN
  ABBREV_TAC
   `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                      (restrict_measure hm (adelic_box k wb))` THEN
  DISCH_THEN(LABEL_TAC "orth") THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN u
        ==> measure_integral n
              (\x:rsf_adele.
                   (c:A->complex) b *
                   standard_adelic_character k
                    (ring_mul (adele_ring k) (adele_map k b) x) *
                   standard_adelic_character k
                    (ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) (adele_map k b0) x))) =
            if b = b0 then c b0 else Cx(&0)`
  (LABEL_TAC "term") THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
        check (fun th -> is_var(lhand(concl th)))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[CBDRSF_MEASURE_INTEGRAL_COMPLEX_LMUL_ALL] THEN
    SUBGOAL_THEN
     `measure_integral n
       (\x:rsf_adele.
            standard_adelic_character k
             (ring_mul (adele_ring k) (adele_map k (b:A)) x) *
            standard_adelic_character k
             (ring_neg (adele_ring k)
               (ring_mul (adele_ring k) (adele_map k b0) x))) =
      if b = b0 then Cx(&1) else Cx(&0)`
    SUBST1_TAC THENL
     [USE_THEN "orth" (MP_TAC o SPECL [`b:A`; `b0:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC APSB_INTEQ THEN
      X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN USE_THEN "cj" MATCH_MP_TAC THEN CBDRSF_IN_TAC;
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:rsf_adele.
        vsum u
         (\b. (c:A->complex) b *
              standard_adelic_character k
               (ring_mul (adele_ring k) (adele_map k b) x)) *
        standard_adelic_character k
         (ring_neg (adele_ring k)
           (ring_mul (adele_ring k) (adele_map k b0) x))) =
    (\x. vsum u
          (\b. c b *
               standard_adelic_character k
                (ring_mul (adele_ring k) (adele_map k b) x) *
               standard_adelic_character k
                (ring_neg (adele_ring k)
                  (ring_mul (adele_ring k) (adele_map k b0) x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:rsf_adele` THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:rsf_adele measure_space`;
    `\(b:A) (x:rsf_adele).
        (c:A->complex) b *
        standard_adelic_character k
         (ring_mul (adele_ring k) (adele_map k b) x) *
        standard_adelic_character k
         (ring_neg (adele_ring k)
           (ring_mul (adele_ring k) (adele_map k b0) x))`;
    `u:A->bool`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDRSF_BOX_INTEGRABLE_CONTINUOUS THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "tc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  TRANS_TAC EQ_TRANS
   `vsum u (\b:A. if b = b0 then (c:A->complex) b0 else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    USE_THEN "term" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[VSUM_DELTA; COMPLEX_VEC_0]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of a series of characters with a summable family of coefficients  *)
(* c whose terms are invariant under v: it is continuous, k-periodic,        *)
(* invariant under v, and its coefficients are the c b.                      *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_SERIES_SUM = prove
 (`!(k:A ring) hm wb (c:A->complex) v.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        family_summable (ring_carrier k) c /\
        v SUBSET ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        (!b y. b IN ring_carrier k /\ y IN v
               ==> c b *
                   standard_adelic_character k
                    (ring_mul (adele_ring k) (adele_map k b)
                       (ring_0(infinite_adele_ring k),y)) = c b)
        ==> ?gs. continuous_map (adele_topology k,euclidean) gs /\
                 (!x b. x IN ring_carrier(adele_ring k) /\
                        b IN ring_carrier k
                        ==> gs(ring_add (adele_ring k) x (adele_map k b)) =
                            gs x) /\
                 (!x y. x IN ring_carrier(adele_ring k) /\ y IN v
                        ==> gs(ring_add (adele_ring k) x
                                 (ring_0(infinite_adele_ring k),y)) = gs x) /\
                 (!b. b IN ring_carrier k
                      ==> measure_integral
                           (measure_scale
                             (inv(measure_value hm (adelic_box k wb)))
                             (restrict_measure hm (adelic_box k wb)))
                           (\x. gs x *
                                standard_adelic_character k
                                 (ring_neg (adele_ring k)
                                   (ring_mul (adele_ring k) (adele_map k b)
                                             x))) = c b) /\
                 (!x. x IN ring_carrier(adele_ring k)
                      ==> ((\b. c b *
                                standard_adelic_character k
                                 (ring_mul (adele_ring k) (adele_map k b) x))
                           family_sums gs x) (ring_carrier k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lev")))))) THEN
  FIRST_ASSUM(LABEL_TAC "tsA" o MATCH_MP TOPSPACE_ADELE_TOPOLOGY) THEN
  SUBGOAL_THEN
   `!x b. x IN ring_carrier(adele_ring (k:A ring)) /\ b IN ring_carrier k
          ==> norm((c:A->complex) b *
                   standard_adelic_character k
                    (ring_mul (adele_ring k) (adele_map k b) x)) =
              norm(c b)`
  (LABEL_TAC "bd") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `b:A`] CBDRSF_CHARACTER_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:rsf_adele` o el 3 o CONJUNCTS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_summable (ring_carrier (k:A ring))
                    (\b. lift(norm((c:A->complex) b)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[FAMILY_SUMMABLE_NORM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(adele_ring (k:A ring))
        ==> ((\b. (c:A->complex) b *
                  standard_adelic_character k
                   (ring_mul (adele_ring k) (adele_map k b) x))
             family_sums
             family_sum (ring_carrier k)
              (\b. c b *
                   standard_adelic_character k
                    (ring_mul (adele_ring k) (adele_map k b) x)))
            (ring_carrier k)`
  (LABEL_TAC "sums") THENL
   [X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN
    REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM] THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\b:A. norm((c:A->complex) b)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    USE_THEN "bd" (MP_TAC o SPECL [`x:rsf_adele`; `b:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. &0 < e
        ==> ?t. FINITE t /\ t SUBSET ring_carrier (k:A ring) /\
                !z u. z IN ring_carrier(adele_ring k) /\
                      FINITE u /\ t SUBSET u /\ u SUBSET ring_carrier k
                      ==> dist(vsum u
                                (\b. (c:A->complex) b *
                                     standard_adelic_character k
                                      (ring_mul (adele_ring k)
                                                (adele_map k b) z)),
                               family_sum (ring_carrier k)
                                (\b. c b *
                                     standard_adelic_character k
                                      (ring_mul (adele_ring k)
                                                (adele_map k b) z))) < e`
  (LABEL_TAC "unif") THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ring_carrier (k:A ring)`;
      `\(z:rsf_adele) (b:A).
          (c:A->complex) b *
          standard_adelic_character k
           (ring_mul (adele_ring k) (adele_map k b) z)`;
      `\b:A. norm((c:A->complex) b)`; `e:real`]
     FAMILY_SUM_COMPARISON_UNIFORM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "u"))) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`z:rsf_adele`; `u:A->bool`] THEN STRIP_TAC THEN
    USE_THEN "u" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    USE_THEN "bd" (MP_TAC o SPECL [`z:rsf_adele`; `b:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. FINITE u /\ u SUBSET ring_carrier (k:A ring)
        ==> continuous_map (adele_topology k,euclidean)
              (\z:rsf_adele.
                   vsum u
                    (\b. (c:A->complex) b *
                         standard_adelic_character k
                          (ring_mul (adele_ring k) (adele_map k b) z)))`
  (LABEL_TAC "pc") THENL
   [X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
    MP_TAC(ISPECL [`k:A ring`; `b:A`] CBDRSF_CHARACTER_FACTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
        check (fun th -> is_var(lhand(concl th)))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (adele_topology (k:A ring),euclidean)
      (\x:rsf_adele.
           family_sum (ring_carrier k)
            (\b. (c:A->complex) b *
                 standard_adelic_character k
                  (ring_mul (adele_ring k) (adele_map k b) x)))`
  (LABEL_TAC "gcont") THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_UNIFORM_APPROXIMATION THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    USE_THEN "unif" (MP_TAC o SPEC `e:real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "u")))) THEN
    EXISTS_TAC
     `\z:rsf_adele.
          vsum t
           (\b. (c:A->complex) b *
                standard_adelic_character k
                 (ring_mul (adele_ring k) (adele_map k b) z))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "pc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "tsA" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN
      USE_THEN "u" MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x:rsf_adele.
        family_sum (ring_carrier (k:A ring))
         (\b. (c:A->complex) b *
              standard_adelic_character k
               (ring_mul (adele_ring k) (adele_map k b) x))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "gcont" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:rsf_adele`; `a:A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC FAMILY_SUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `b:A`] CBDRSF_CHARACTER_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:rsf_adele`; `a:A`] o last o CONJUNCTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC; ALL_TAC;
    USE_THEN "sums" ACCEPT_TAC] THENL
   [MAP_EVERY X_GEN_TAC
     [`x:rsf_adele`;
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(ring_0(infinite_adele_ring (k:A ring)),y) IN
      ring_carrier(adele_ring k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
        check (fun th -> is_var(lhand(concl th)))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC FAMILY_SUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `b:A`] CBDRSF_CHARACTER_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`x:rsf_adele`;
      `(ring_0(infinite_adele_ring (k:A ring)),y):rsf_adele`] o
     el 4 o CONJUNCTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    USE_THEN "lev" (MP_TAC o SPECL
     [`b:A`; `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONV_TAC COMPLEX_RING;
    X_GEN_TAC `b0:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDRSF_DIST_ZERO THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    USE_THEN "unif" (MP_TAC o SPEC `e / &2`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "u")))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
      `c:A->complex`; `(b0:A) INSERT t`; `b0:A`] CBDRSF_POLY_COEFF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[dist] THEN
    MP_TAC(ISPECL [`k:A ring`; `b0:A`] CBDRSF_CHARACTER_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "cn0" (el 1 (CONJUNCTS th)) THEN
      LABEL_TAC "nm0" (el 3 (CONJUNCTS th))) THEN
    ABBREV_TAC
     `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                        (restrict_measure hm (adelic_box k wb))` THEN
    MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                   `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    W(fun (_,gl) ->
      let gt = rand(lhand(rand(lhand gl)))
      and st = rand(rand(rand(lhand gl))) in
      MP_TAC(ISPECL [`n:rsf_adele measure_space`; gt; st]
        MEASURE_INTEGRAL_SUB)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CBDRSF_BOX_INTEGRABLE_CONTINUOUS THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
      CONJ_TAC THEN TRY(USE_THEN "cn0" ACCEPT_TAC) THENL
       [USE_THEN "gcont" ACCEPT_TAC;
        USE_THEN "pc" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET]];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    W(fun (_,gl) ->
      MP_TAC(ISPECL [`n:rsf_adele measure_space`; rand(rand(lhand gl));
                     `e / &2`] CBDRSF_INTEGRAL_NORM_BOUND)) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:rsf_adele) IN ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
        check (fun th -> not(is_var(lhand(concl th))))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL] THEN
    USE_THEN "nm0" (MP_TAC o SPEC `x:rsf_adele`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[REAL_MUL_RID; GSYM dist] THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    USE_THEN "u" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The series theorem.                                                       *)
(* ------------------------------------------------------------------------- *)

let ADELIC_BOX_FOURIER_SERIES_FINITE_LEVEL = prove
 (`!(k:A ring) hm wb (f:rsf_adele->complex) x.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) f /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> f(ring_add (adele_ring k) x (adele_map k b)) = f x) /\
        (?v. open_in (finite_adele_topology (ring_of_integers k)) v /\
             ring_0(finite_adele_ring(ring_of_integers k)) IN v /\
             !x y. x IN ring_carrier(adele_ring k) /\ y IN v
                   ==> f(ring_add (adele_ring k) x
                           (ring_0(infinite_adele_ring k),y)) = f x) /\
        family_summable (ring_carrier k)
         (\b. measure_integral
               (measure_scale (inv(measure_value hm (adelic_box k wb)))
                              (restrict_measure hm (adelic_box k wb)))
               (\x. f x *
                    standard_adelic_character k
                     (ring_neg (adele_ring k)
                       (ring_mul (adele_ring k) (adele_map k b) x)))) /\
        x IN ring_carrier(adele_ring k)
        ==> ((\b. measure_integral
                   (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                  (restrict_measure hm (adelic_box k wb)))
                   (\x. f x *
                        standard_adelic_character k
                         (ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) (adele_map k b) x))) *
                  standard_adelic_character k
                   (ring_mul (adele_ring k) (adele_map k b) x))
             family_sums f x) (ring_carrier k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fper") (CONJUNCTS_THEN2
     (X_CHOOSE_THEN
       `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "flev"))))
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN
   `v SUBSET ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`finite_adele_topology(ring_of_integers (k:A ring))`;
      `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
     OPEN_IN_SUBSET) THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `\b:A. measure_integral
            (measure_scale (inv(measure_value hm (adelic_box k wb)))
                           (restrict_measure hm (adelic_box k wb)))
            (\x. (f:rsf_adele->complex) x *
                 standard_adelic_character k
                  (ring_neg (adele_ring k)
                    (ring_mul (adele_ring k) (adele_map k b) x)))`;
    `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
   CBDRSF_SERIES_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MAP_EVERY X_GEN_TAC
     [`b:A`; `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    STRIP_TAC THEN MATCH_MP_TAC CBDRSF_COEFF_INVARIANT THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `z:rsf_adele` THEN DISCH_TAC THEN
      USE_THEN "flev" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:rsf_adele->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gper")
   (CONJUNCTS_THEN2 (LABEL_TAC "glev") (CONJUNCTS_THEN2 (LABEL_TAC "gco")
     (LABEL_TAC "gsum")))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `\x:rsf_adele. (f:rsf_adele->complex) x - gs x`]
   ADELIC_BOX_FOURIER_UNIQUE_FINITE_LEVEL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN REWRITE_TAC[ETA_AX] THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`z:rsf_adele`; `b:A`] THEN STRIP_TAC THEN
      BINOP_TAC THENL
       [USE_THEN "fper" MATCH_MP_TAC; USE_THEN "gper" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC
       `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MAP_EVERY X_GEN_TAC
       [`z:rsf_adele`;
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
      STRIP_TAC THEN BINOP_TAC THENL
       [USE_THEN "flev" MATCH_MP_TAC; USE_THEN "glev" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
      MP_TAC(ISPECL [`k:A ring`; `b:A`] CBDRSF_CHARACTER_FACTS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(LABEL_TAC "cn" o el 1 o CONJUNCTS) THEN
      ABBREV_TAC
       `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                          (restrict_measure hm (adelic_box k wb))` THEN
      W(fun (_,gl) ->
        let xv,bod = dest_abs(rand(lhand gl)) in
        MP_TAC(ISPECL
         [`n:rsf_adele measure_space`; mk_abs(xv,lhand bod);
          mk_abs(xv,rand bod)] MEASURE_INTEGRAL_SUB)) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC CBDRSF_BOX_INTEGRABLE_CONTINUOUS THEN
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`] THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
        REWRITE_TAC[ETA_AX] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      USE_THEN "gco" (MP_TAC o SPEC `b:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_SUB_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:rsf_adele`) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "gsum" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
(* ========================================================================= *)
(* Fubini on the box times the box for a function that is continuous on the  *)
(* product of two copies of the adeles: the product of the Haar measure with *)
(* itself is a Radon measure of the product topology, the function is        *)
(* bounded on the compact closure of the rectangle, so that its cut-off is   *)
(* integrable for the product measure (PROD_FUBINI_VECTOR and _SWAP).        *)
(* ========================================================================= *)

let CBDRSF_BOX_FUBINI = prove
 (`!(k:A ring) hm wb (q:rsf_adele#rsf_adele->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map
          (prod_topology (adele_topology k) (adele_topology k),euclidean) q
        ==> measure_integral (restrict_measure hm (adelic_box k wb))
              (\y. measure_integral (restrict_measure hm (adelic_box k wb))
                     (\x. q(x,y))) =
            measure_integral (restrict_measure hm (adelic_box k wb))
              (\x. measure_integral (restrict_measure hm (adelic_box k wb))
                     (\y. q(x,y)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SECOND_COUNTABLE_ADELE_TOPOLOGY) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                   (restrict_measure hm (adelic_box k wb))`]
   CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`] CBDRSF_BOX_COMPACT_SUBSET) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:rsf_adele->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `bx = adelic_box (k:A ring) wb` THEN
  SUBGOAL_THEN `(bx:rsf_adele->bool) IN measure_sets hm` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `radon_measure
      (prod_topology (adele_topology (k:A ring)) (adele_topology k))
      (prod_measure (hm:rsf_adele measure_space) hm)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RADON_MEASURE_PROD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(bx:rsf_adele->bool) CROSS bx IN
    measure_finite (prod_measure (hm:rsf_adele measure_space) hm) /\
    bx CROSS bx IN measure_sets (prod_measure hm hm)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROD_MEASURE_RECTANGLE; PROD_RECTANGLE_SETS]; ALL_TAC] THEN
  ABBREV_TAC `pm = prod_measure (hm:rsf_adele measure_space) hm` THEN
  SUBGOAL_THEN
   `?b. !p. p IN (bx:rsf_adele->bool) CROSS bx
            ==> norm((q:rsf_adele#rsf_adele->complex) p) <= b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`prod_topology (adele_topology (k:A ring)) (adele_topology k)`;
      `euclidean:complex topology`;
      `q:rsf_adele#rsf_adele->complex`;
      `(cs:rsf_adele->bool) CROSS cs`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS; COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[bounded; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable pm
      (\p. if p IN (bx:rsf_adele->bool) CROSS bx
           then (q:rsf_adele#rsf_adele->complex) p else vec 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`pm:(rsf_adele#rsf_adele)measure_space`;
                   `(bx:rsf_adele->bool) CROSS bx`;
                   `q:rsf_adele#rsf_adele->complex`]
      CBDRSF_MEASURE_INTEGRAL_RESTRICT) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MATCH_MP_TAC CBDRSF_INTEGRABLE_RESTRICT_BOUNDED THEN
    EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDRSF_RADON_MEASURABLE_CONTINUOUS THEN
    EXISTS_TAC
     `prod_topology (adele_topology (k:A ring)) (adele_topology k)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`hm:rsf_adele measure_space`; `hm:rsf_adele measure_space`;
    `\p. if p IN (bx:rsf_adele->bool) CROSS bx
         then (q:rsf_adele#rsf_adele->complex) p else vec 0`]
   PROD_FUBINI_VECTOR_SWAP) THEN
  MP_TAC(ISPECL
   [`hm:rsf_adele measure_space`; `hm:rsf_adele measure_space`;
    `\p. if p IN (bx:rsf_adele->bool) CROSS bx
         then (q:rsf_adele#rsf_adele->complex) p else vec 0`]
   PROD_FUBINI_VECTOR) THEN
  ASM_REWRITE_TAC[IN_CROSS] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(TRANS (CONJUNCT2(CONJUNCT2 th2))
                 (SYM(CONJUNCT2(CONJUNCT2 th1)))))) THEN
  SUBGOAL_THEN
   `(\x. measure_integral hm
           (\y. if x IN (bx:rsf_adele->bool) /\ y IN bx
                then (q:rsf_adele#rsf_adele->complex)(x,y) else vec 0)) =
    (\x. if x IN bx
         then measure_integral (restrict_measure hm bx) (\y. q(x,y))
         else vec 0) /\
    (\y. measure_integral hm
           (\x. if x IN (bx:rsf_adele->bool) /\ y IN bx
                then (q:rsf_adele#rsf_adele->complex)(x,y) else vec 0)) =
    (\y. if y IN bx
         then measure_integral (restrict_measure hm bx) (\x. q(x,y))
         else vec 0)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:rsf_adele` THEN
      ASM_CASES_TAC `(x:rsf_adele) IN bx` THEN
      ASM_REWRITE_TAC[MEASURE_INTEGRAL_0] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`hm:rsf_adele measure_space`; `bx:rsf_adele->bool`;
        `\y:rsf_adele. (q:rsf_adele#rsf_adele->complex)(x,y)`]
       CBDRSF_MEASURE_INTEGRAL_RESTRICT) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `y:rsf_adele` THEN
      ASM_CASES_TAC `(y:rsf_adele) IN bx` THEN
      ASM_REWRITE_TAC[MEASURE_INTEGRAL_0] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`hm:rsf_adele measure_space`; `bx:rsf_adele->bool`;
        `\x:rsf_adele. (q:rsf_adele#rsf_adele->complex)(x,y)`]
       CBDRSF_MEASURE_INTEGRAL_RESTRICT) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM CBDRSF_MEASURE_INTEGRAL_RESTRICT]);;
(* ========================================================================= *)
(* Continuity of an integral in a parameter: the integrand is continuous on  *)
(* the product and the measure is finite with carrier inside a compact set.  *)
(* ========================================================================= *)

let CONTINUOUS_MAP_PARAMETER_INTEGRAL = prove
 (`!(top:A topology) (top':B topology) (m:A measure_space)
    (q:A#B->complex) cs.
        compact_in top cs /\ measure_carrier m SUBSET cs /\
        measure_carrier m IN measure_finite m /\
        continuous_map (prod_topology top top',euclidean) q /\
        (!y. y IN topspace top' ==> measure_integrable m (\x. q(x,y)))
        ==> continuous_map (top',euclidean)
              (\y. measure_integral m (\x. q(x,y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mc")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "int"))))) THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
  REWRITE_TAC[IN_MBALL; EUCLIDEAN_METRIC; IN_UNIV] THEN
  X_GEN_TAC `y0:B` THEN DISCH_TAC THEN X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `measure_carrier (m:A measure_space)`]
    MEASURE_VALUE_POS) THEN
  ABBREV_TAC `mv = measure_value m (measure_carrier (m:A measure_space))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < mv + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < r / (mv + &1) /\ r / (mv + &1) * mv < r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV] THEN
    REWRITE_TAC[REAL_ARITH `r / d * mv = (r * mv) / d`] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < r ==> r * mv < r * (mv + &1)`) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `e = r / (mv + &1)` THEN
  SUBGOAL_THEN
   `open_in (prod_topology top top')
      {z:A#B | z IN topspace(prod_topology top top') /\
               (q z - q(FST z,(y0:B)):complex) IN ball(vec 0,e)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:complex topology` THEN
    REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN
     `(\x:A#B. (q:A#B->complex)(FST x,(y0:B))) = q o (\x. (FST x,y0))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) (top':B topology)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_FST; ETA_AX;
                    CONTINUOUS_MAP_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`top:A topology`; `top':B topology`; `cs:A->bool`; `y0:B`;
    `{z:A#B | z IN topspace(prod_topology top top') /\
              (q z - q(FST z,(y0:B)):complex) IN ball(vec 0,e)}`]
   TUBE_LEMMA_LEFT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_SING; IN_ELIM_THM;
                TOPSPACE_PROD_TOPOLOGY; FST] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:B`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[VECTOR_SUB_REFL; CENTRE_IN_BALL] THEN
    ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool` (X_CHOOSE_THEN `v:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cu") (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "tube"))))))) THEN
  EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN topspace top'` ASSUME_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `\x:A. (q:A#B->complex)(x,y0)`;
    `\x:A. (q:A#B->complex)(x,y)`] MEASURE_INTEGRAL_SUB) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN USE_THEN "int" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `e * mv:real` THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "mv" THEN
  MATCH_MP_TAC CBDRSF_INTEGRAL_NORM_BOUND THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  USE_THEN "tube" (MP_TAC o SPEC `(x:A,y:B)` o REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; IN_BALL; DIST_0] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    USE_THEN "cu" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    USE_THEN "mc" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN CONV_TAC NORM_ARITH]);;
(* ========================================================================= *)
(* Parseval at finite level: the correlation                                 *)
(*   H(y) = INT f1(x + y) * cnj(f2 x) dx  (normalized integral over the box) *)
(* is continuous, k-periodic and invariant where f1 is, and its coefficient  *)
(* at b is CF(f1,b) * cnj(CF(f2,b)) (Fubini and the invariance of the box    *)
(* integral under translation); these products are summable (Bessel), so     *)
(* the series theorem at 0 gives the identity.                               *)
(* ========================================================================= *)

let CBDRSF_CONTINUOUS_TRANSLATE = prove
 (`!(k:A ring) (f:rsf_adele->complex) u0.
        number_field k /\ continuous_map (adele_topology k,euclidean) f /\
        u0 IN ring_carrier(adele_ring k)
        ==> continuous_map (adele_topology k,euclidean)
              (\x. f(ring_add (adele_ring k) x u0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPSPACE_ADELE_TOPOLOGY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  SUBGOAL_THEN
   `(\x:rsf_adele. (f:rsf_adele->complex)
        (ring_add (adele_ring (k:A ring)) x u0)) =
    f o (\x. ring_add (adele_ring k) x u0)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID]);;

let CBDRSF_UNIT_ALG_2 = prove
 (`!u p e e'. e' = cnj e /\ norm e = &1 ==> u * p = e * u * p * e'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `e * cnj e = Cx(&1)` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_CNJ] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_RING]);;

let CBDRSF_BOX_FUBINI_SCALED = prove
 (`!(k:A ring) hm wb (q:rsf_adele#rsf_adele->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map
          (prod_topology (adele_topology k) (adele_topology k),euclidean) q
        ==> measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\y. measure_integral
                   (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                  (restrict_measure hm (adelic_box k wb)))
                   (\x. q(x,y))) =
            measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\x. measure_integral
                   (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                  (restrict_measure hm (adelic_box k wb)))
                   (\y. q(x,y)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!h:rsf_adele->complex.
        measure_integral
         (measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                        (restrict_measure hm (adelic_box k wb))) h =
        Cx(inv(measure_value hm (adelic_box k wb))) *
        measure_integral (restrict_measure hm (adelic_box k wb)) h`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
      `measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                     (restrict_measure hm (adelic_box k wb))`;
      `h:rsf_adele->complex`] CBDRSF_BOX_MEASURE_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CBDRSF_MEASURE_INTEGRAL_COMPLEX_LMUL_ALL] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CBDRSF_BOX_FUBINI THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of a translate.                                          *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_COEFF_SHIFT = prove
 (`!(k:A ring) hm wb (f:rsf_adele->complex) b x.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) f /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> f(ring_add (adele_ring k) x (adele_map k b)) = f x) /\
        b IN ring_carrier k /\ x IN ring_carrier(adele_ring k)
        ==> measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\y. f(ring_add (adele_ring k) x y) *
                  standard_adelic_character k
                   (ring_neg (adele_ring k)
                     (ring_mul (adele_ring k) (adele_map k b) y))) =
            standard_adelic_character k
              (ring_mul (adele_ring k) (adele_map k b) x) *
            measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\y. f y *
                  standard_adelic_character k
                   (ring_neg (adele_ring k)
                     (ring_mul (adele_ring k) (adele_map k b) y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fper")
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] CBDRSF_CHARACTER_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cn")
   (CONJUNCTS_THEN2 (LABEL_TAC "cj") (CONJUNCTS_THEN2 (LABEL_TAC "nm")
   (CONJUNCTS_THEN2 (LABEL_TAC "ad") (LABEL_TAC "pe")))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `\x:rsf_adele. (f:rsf_adele->complex) x *
        standard_adelic_character k
          (ring_neg (adele_ring k)
            (ring_mul (adele_ring k) (adele_map k (b:A)) x))`;
    `x:rsf_adele`] CBDRSF_BOX_INTEGRAL_TRANSLATE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN REWRITE_TAC[ETA_AX] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "cn" ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`z:rsf_adele`; `c:A`] THEN STRIP_TAC THEN
      USE_THEN "pe" (MP_TAC o SPECL [`z:rsf_adele`; `c:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "fper" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM CBDRSF_MEASURE_INTEGRAL_COMPLEX_LMUL_ALL] THEN
  ABBREV_TAC
   `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                      (restrict_measure hm (adelic_box k wb))` THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC APSB_INTEQ THEN
  X_GEN_TAC `y:rsf_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y:rsf_adele) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL [CBDRSF_IN_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:rsf_adele`; `y:rsf_adele`]
    RING_ADD_SYM) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ad" (MP_TAC o SPECL [`y:rsf_adele`; `x:rsf_adele`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC CBDRSF_UNIT_ALG_2 THEN CONJ_TAC THENL
   [USE_THEN "cj" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "nm" (MP_TAC o SPEC `x:rsf_adele`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The correlation: continuity and invariance.                               *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_CORRELATION_KERNEL_CONTINUOUS = prove
 (`!(k:A ring) (f1:rsf_adele->complex) (f2:rsf_adele->complex).
        number_field k /\
        continuous_map (adele_topology k,euclidean) f1 /\
        continuous_map (adele_topology k,euclidean) f2
        ==> continuous_map
             (prod_topology (adele_topology k) (adele_topology k),euclidean)
             (\p. f1(ring_add (adele_ring k) (FST p) (SND p)) *
                  cnj(f2(FST p)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\p:rsf_adele#rsf_adele. (f1:rsf_adele->complex)
          (ring_add (adele_ring (k:A ring)) (FST p) (SND p))) =
      f1 o (\p. ring_add (adele_ring k) (FST p) (SND p))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX];
    MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_OF_FST]]);;

let CBDRSF_CORRELATION_CONTINUOUS = prove
 (`!(k:A ring) hm wb (f1:rsf_adele->complex) (f2:rsf_adele->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) f1 /\
        continuous_map (adele_topology k,euclidean) f2
        ==> continuous_map (adele_topology k,euclidean)
             (\y. measure_integral
                   (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                  (restrict_measure hm (adelic_box k wb)))
                   (\x. f1(ring_add (adele_ring k) x y) * cnj(f2 x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`] CBDRSF_BOX_COMPACT_SUBSET) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:rsf_adele->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                      (restrict_measure hm (adelic_box k wb))` THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPSPACE_ADELE_TOPOLOGY) THEN
  MP_TAC(ISPECL
   [`adele_topology (k:A ring)`; `adele_topology (k:A ring)`;
    `n:rsf_adele measure_space`;
    `\p:rsf_adele#rsf_adele.
        (f1:rsf_adele->complex)
          (ring_add (adele_ring (k:A ring)) (FST p) (SND p)) *
        cnj((f2:rsf_adele->complex)(FST p))`;
    `cs:rsf_adele->bool`] CONTINUOUS_MAP_PARAMETER_INTEGRAL) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CBDRSF_CORRELATION_KERNEL_CONTINUOUS THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:rsf_adele` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDRSF_BOX_INTEGRABLE_CONTINUOUS THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CBDRSF_CONTINUOUS_TRANSLATE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN REWRITE_TAC[ETA_AX] THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

let CBDRSF_CORRELATION_INVARIANT = prove
 (`!(k:A ring) hm wb (f1:rsf_adele->complex) (f2:rsf_adele->complex) y u.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        y IN ring_carrier(adele_ring k) /\
        u IN ring_carrier(adele_ring k) /\
        (!x. x IN ring_carrier(adele_ring k)
             ==> f1(ring_add (adele_ring k) x u) = f1 x)
        ==> measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\x. f1(ring_add (adele_ring k) x (ring_add (adele_ring k) y u)) *
                  cnj(f2 x)) =
            measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\x. f1(ring_add (adele_ring k) x y) * cnj(f2 x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv")))))) THEN
  ABBREV_TAC
   `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                      (restrict_measure hm (adelic_box k wb))` THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC APSB_INTEQ THEN
  X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:rsf_adele) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL [CBDRSF_IN_TAC; ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:rsf_adele`; `y:rsf_adele`;
                 `u:rsf_adele`] RING_ADD_ASSOC) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN USE_THEN "inv" MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of the correlation.                                      *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_MEASURE_INTEGRAL_COMPLEX_RMUL_ALL = prove
 (`!(m:B measure_space) (f:B->complex) c.
        measure_integral m (\x. f x * c) = measure_integral m f * c`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  REWRITE_TAC[CBDRSF_MEASURE_INTEGRAL_COMPLEX_LMUL_ALL]);;

let CBDRSF_CORRELATION_COEFF = prove
 (`!(k:A ring) hm wb (f1:rsf_adele->complex) (f2:rsf_adele->complex) b.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) f1 /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> f1(ring_add (adele_ring k) x (adele_map k b)) = f1 x) /\
        continuous_map (adele_topology k,euclidean) f2 /\
        b IN ring_carrier k
        ==> measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\y. measure_integral
                   (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                  (restrict_measure hm (adelic_box k wb)))
                   (\x. f1(ring_add (adele_ring k) x y) * cnj(f2 x)) *
                  standard_adelic_character k
                   (ring_neg (adele_ring k)
                     (ring_mul (adele_ring k) (adele_map k b) y))) =
            measure_integral
             (measure_scale (inv(measure_value hm (adelic_box k wb)))
                            (restrict_measure hm (adelic_box k wb)))
             (\x. f1 x *
                  standard_adelic_character k
                   (ring_neg (adele_ring k)
                     (ring_mul (adele_ring k) (adele_map k b) x))) *
            cnj(measure_integral
                 (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                (restrict_measure hm (adelic_box k wb)))
                 (\x. f2 x *
                      standard_adelic_character k
                       (ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) (adele_map k b) x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fper")
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] CBDRSF_CHARACTER_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cn")
   (CONJUNCTS_THEN2 (LABEL_TAC "cj") (K ALL_TAC)))) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV)
   [GSYM CBDRSF_MEASURE_INTEGRAL_COMPLEX_RMUL_ALL] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `\p:rsf_adele#rsf_adele.
        ((f1:rsf_adele->complex)
           (ring_add (adele_ring (k:A ring)) (FST p) (SND p)) *
         cnj((f2:rsf_adele->complex)(FST p))) *
        standard_adelic_character k
         (ring_neg (adele_ring k)
           (ring_mul (adele_ring k) (adele_map k (b:A)) (SND p)))`]
   CBDRSF_BOX_FUBINI_SCALED) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CBDRSF_CORRELATION_KERNEL_CONTINUOUS THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`euclidean:complex topology`; `adele_topology (k:A ring)`;
        `adele_topology (k:A ring)`;
        `\y:rsf_adele.
            standard_adelic_character k
             (ring_neg (adele_ring k)
               (ring_mul (adele_ring k) (adele_map k (b:A)) y))`]
       CONTINUOUS_MAP_OF_SND) THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISJ2_TAC THEN USE_THEN "cn" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                   (restrict_measure hm (adelic_box k wb))`;
    `\x:rsf_adele. (f2:rsf_adele->complex) x *
        standard_adelic_character k
         (ring_neg (adele_ring k)
           (ring_mul (adele_ring k) (adele_map k (b:A)) x))`]
   CBDRSF_MEASURE_INTEGRAL_CNJ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CBDRSF_BOX_INTEGRABLE_CONTINUOUS THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN REWRITE_TAC[ETA_AX] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "cn" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[GSYM CBDRSF_MEASURE_INTEGRAL_COMPLEX_LMUL_ALL] THEN
  ABBREV_TAC
   `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                      (restrict_measure hm (adelic_box k wb))` THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                 `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC APSB_INTEQ THEN
  X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:rsf_adele) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL [CBDRSF_IN_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING `((u:complex) * c) * e = c * (u * e)`;
              CBDRSF_MEASURE_INTEGRAL_COMPLEX_LMUL_ALL] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `f1:rsf_adele->complex`; `b:A`; `x:rsf_adele`] CBDRSF_COEFF_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "cj" (MP_TAC o SPEC `x:rsf_adele`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CNJ_MUL; CNJ_CNJ] THEN
  MATCH_ACCEPT_TAC(COMPLEX_RING `(a:complex) * p * c = c * a * p`));;

(* ------------------------------------------------------------------------- *)
(* The products of the coefficients of two continuous functions are          *)
(* summable (Bessel).                                                        *)
(* ------------------------------------------------------------------------- *)

let CBDRSF_AMGM = prove
 (`!a b. a * b <= (a pow 2 + b pow 2) * inv(&2)`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `a - b:real` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

let CBDRSF_COEFF_PRODUCT_SUMMABLE = prove
 (`!(k:A ring) hm wb (f1:rsf_adele->complex) (f2:rsf_adele->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) f1 /\
        continuous_map (adele_topology k,euclidean) f2
        ==> family_summable (ring_carrier k)
             (\b. measure_integral
                   (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                  (restrict_measure hm (adelic_box k wb)))
                   (\x. f1 x *
                        standard_adelic_character k
                         (ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) (adele_map k b) x))) *
                  cnj(measure_integral
                       (measure_scale
                         (inv(measure_value hm (adelic_box k wb)))
                         (restrict_measure hm (adelic_box k wb)))
                       (\x. f2 x *
                            standard_adelic_character k
                             (ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) (adele_map k b)
                                         x)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  EXISTS_TAC
   `(measure_real_integral
      (measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                     (restrict_measure hm (adelic_box k wb)))
      (\x. norm((f1:rsf_adele->complex) x) pow 2) +
     measure_real_integral
      (measure_scale (inv(measure_value hm (adelic_box k wb)))
                     (restrict_measure hm (adelic_box k wb)))
      (\x. norm((f2:rsf_adele->complex) x) pow 2)) / &2` THEN
  X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `f1:rsf_adele->complex`; `t:A->bool`] ADELIC_BOX_BESSEL_INEQUALITY) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `f2:rsf_adele->complex`; `t:A->bool`] ADELIC_BOX_BESSEL_INEQUALITY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s <= (s1 + s2) / &2
    ==> s2 <= i2 ==> s1 <= i1 ==> s <= (i1 + i2) / &2`) THEN
  ASM_SIMP_TAC[GSYM SUM_ADD] THEN
  REWRITE_TAC[real_div; GSYM SUM_RMUL] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ] THEN
  MATCH_ACCEPT_TAC CBDRSF_AMGM);;

(* ------------------------------------------------------------------------- *)
(* Parseval at finite level.                                                 *)
(* ------------------------------------------------------------------------- *)

let ADELIC_BOX_PARSEVAL_FINITE_LEVEL = prove
 (`!(k:A ring) hm wb (f1:rsf_adele->complex) (f2:rsf_adele->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        continuous_map (adele_topology k,euclidean) f1 /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> f1(ring_add (adele_ring k) x (adele_map k b)) = f1 x) /\
        (?v. open_in (finite_adele_topology (ring_of_integers k)) v /\
             ring_0(finite_adele_ring(ring_of_integers k)) IN v /\
             !x y. x IN ring_carrier(adele_ring k) /\ y IN v
                   ==> f1(ring_add (adele_ring k) x
                            (ring_0(infinite_adele_ring k),y)) = f1 x) /\
        continuous_map (adele_topology k,euclidean) f2 /\
        (!x b. x IN ring_carrier(adele_ring k) /\ b IN ring_carrier k
               ==> f2(ring_add (adele_ring k) x (adele_map k b)) = f2 x) /\
        (?v. open_in (finite_adele_topology (ring_of_integers k)) v /\
             ring_0(finite_adele_ring(ring_of_integers k)) IN v /\
             !x y. x IN ring_carrier(adele_ring k) /\ y IN v
                   ==> f2(ring_add (adele_ring k) x
                            (ring_0(infinite_adele_ring k),y)) = f2 x)
        ==> ((\b. measure_integral
                   (measure_scale (inv(measure_value hm (adelic_box k wb)))
                                  (restrict_measure hm (adelic_box k wb)))
                   (\x. f1 x *
                        standard_adelic_character k
                         (ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) (adele_map k b) x))) *
                  cnj(measure_integral
                       (measure_scale
                         (inv(measure_value hm (adelic_box k wb)))
                         (restrict_measure hm (adelic_box k wb)))
                       (\x. f2 x *
                            standard_adelic_character k
                             (ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) (adele_map k b)
                                         x)))))
             family_sums
             measure_integral
              (measure_scale (inv(measure_value hm (adelic_box k wb)))
                             (restrict_measure hm (adelic_box k wb)))
              (\x. f1 x * cnj(f2 x))) (ring_carrier k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fper1") (CONJUNCTS_THEN2
     (X_CHOOSE_THEN
       `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "flev1"))))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fper2")
       (K ALL_TAC))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN
   `v SUBSET ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`finite_adele_topology(ring_of_integers (k:A ring))`;
      `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
     OPEN_IN_SUBSET) THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `\y:rsf_adele.
        measure_integral
         (measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                        (restrict_measure hm (adelic_box k wb)))
         (\x. (f1:rsf_adele->complex)(ring_add (adele_ring k) x y) *
              cnj((f2:rsf_adele->complex) x))`;
    `ring_0(adele_ring (k:A ring))`]
   ADELIC_BOX_FOURIER_SERIES_FINITE_LEVEL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC CBDRSF_CORRELATION_CONTINUOUS THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`y:rsf_adele`; `c:A`] THEN STRIP_TAC THEN
      MATCH_MP_TAC CBDRSF_CORRELATION_INVARIANT THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC APSB_ADELE_MAP_CARRIER THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN
        USE_THEN "fper1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      EXISTS_TAC
       `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MAP_EVERY X_GEN_TAC
       [`y:rsf_adele`;
        `w:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
      STRIP_TAC THEN MATCH_MP_TAC CBDRSF_CORRELATION_INVARIANT THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN
        USE_THEN "flev1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL
       [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
        `f1:rsf_adele->complex`; `f2:rsf_adele->complex`]
       CBDRSF_COEFF_PRODUCT_SUMMABLE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(MESON[FAMILY_SUMMABLE_EQ]
       `(!x. x IN s ==> f x = h x)
        ==> family_summable s f ==> family_summable s (h:A->complex)`) THEN
      X_GEN_TAC `b:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CBDRSF_CORRELATION_COEFF THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral
     (measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                    (restrict_measure hm (adelic_box k wb)))
     (\x. (f1:rsf_adele->complex)
            (ring_add (adele_ring k) x (ring_0(adele_ring k))) *
          cnj((f2:rsf_adele->complex) x)) =
    measure_integral
     (measure_scale (inv(measure_value hm (adelic_box k wb)))
                    (restrict_measure hm (adelic_box k wb)))
     (\x. f1 x * cnj(f2 x))`
  SUBST1_TAC THENL
   [ABBREV_TAC
     `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                        (restrict_measure hm (adelic_box k wb))` THEN
    MP_TAC(ISPECL [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
                   `n:rsf_adele measure_space`] CBDRSF_BOX_MEASURE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC APSB_INTEQ THEN
    X_GEN_TAC `x:rsf_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:rsf_adele) IN ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL [CBDRSF_IN_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[FAMILY_SUMS_EQ]
   `(!x. x IN s ==> f x = h x)
    ==> (f family_sums l) s ==> ((h:A->complex) family_sums l) s`) THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:rsf_adele measure_space`; `wb:num->A`;
    `f1:rsf_adele->complex`; `f2:rsf_adele->complex`; `b:A`]
   CBDRSF_CORRELATION_COEFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; APSB_ADELE_MAP_CARRIER] THEN
  MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[adelic_additive_character] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT1 th)); COMPLEX_MUL_RID]));;

(* ------------------------------------------------------------------------- *)
(* The end: the type abbreviation is removed, the interface and the value of *)
(* type_invention_error on entry are put back.                               *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "rsf_adele";;
the_interface := cbd_rs_parseval_saved_interface;;
type_invention_error := cbd_rs_parseval_saved_tie;;
